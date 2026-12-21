import MLKEM.KEM

/-!
# CRYSTALS-Kyber, round 3

The NIST round-3 submission (specification version 3.02, 4 August 2021) that
FIPS 203 later standardized as ML-KEM, in its SHAKE/SHA-3 instantiation (the
deprecated "90s" variant based on AES and SHA-2 is not included).

Kyber and ML-KEM are **not** interoperable: the same seeds give different keys,
and the same ciphertext gives a different shared secret. Kyber's public-key
scheme `Kyber.CPAPKE` is FIPS 203's K-PKE (`MLKEM.KPKE`) except that key
generation hashes `G(d)` rather than `G(d ‖ k)`. The KEM differs in its
Fujisaki–Okamoto transform:

| | Kyber (round 3) | ML-KEM (FIPS 203) |
|---|---|---|
| encapsulation randomness `m` | hashed first: `m ← H(m)` | used as is |
| shared secret | `KDF(K̄ ‖ H(c))` with `(K̄, r) := G(m ‖ H(pk))` | `K` with `(K, r) ← G(m ‖ H(ek))` |
| implicit rejection | `KDF(z ‖ H(c))` | `J(z ‖ c)` |
| input checks | none (only lengths, here) | §7.2 and §7.3 |

`H`, `G` and the XOF and PRF are the same SHA-3 functions as in ML-KEM, and
`KDF` is SHAKE256 with a 32-byte output. Algorithm numbers below are those of the
Kyber specification. Its byte strings `sk + 12·k·n/8` (an offset into `sk`) are
written as `extract` slices.
-/

namespace MLKEM.Kyber

/-- Kyber512 (NIST security level 1): the same numbers as ML-KEM-512. -/
def kyber512 : ParamSet := { mlkem512 with name := "Kyber512" }

/-- Kyber768 (NIST security level 3): the same numbers as ML-KEM-768. -/
def kyber768 : ParamSet := { mlkem768 with name := "Kyber768" }

/-- Kyber1024 (NIST security level 5): the same numbers as ML-KEM-1024. -/
def kyber1024 : ParamSet := { mlkem1024 with name := "Kyber1024" }

/-- The three round-3 parameter sets. -/
def allParamSets : List ParamSet := [kyber512, kyber768, kyber1024]

/-- `KDF(x) = SHAKE256(x)`, with the 32-byte output length of the shared secret. -/
def KDF (x : ByteArray) : ByteArray := Keccak.shake256 x 32

/-- **Algorithm 7** `Kyber.CCAKEM.KeyGen()`, with its randomness given explicitly:
`d` is the 32-byte seed drawn by `Kyber.CPAPKE.KeyGen` (Algorithm 4, line 1), and
`z` the 32-byte rejection secret. Returns `(pk, sk)`. -/
def keyGenInternal (p : ParamSet) (d z : ByteArray) : ByteArray × ByteArray :=
                                                      -- 1: z ← B³²  (given)
  let (pk, sk') := kpkeKeyGen p d (kyber := true)     -- 2: (pk, sk') := Kyber.CPAPKE.KeyGen()
  let sk        := sk' ++ pk ++ H pk ++ z             -- 3: sk := (sk' ‖ pk ‖ H(pk) ‖ z)
  (pk, sk)                                            -- 4: return (pk, sk)

/-- **Algorithm 8** `Kyber.CCAKEM.Enc(pk)`, with the 32 random bytes `m` of line 1
given explicitly. Returns `(K, c)`. -/
def encapsInternal (p : ParamSet) (pk m : ByteArray) : ByteArray × ByteArray :=
                                                      -- 1: m ← B³²  (given)
  let m         := H m                                -- 2: m ← H(m)  (do not send output of system RNG)
  let (Kbar, r) := G (m ++ H pk)                      -- 3: (K̄, r) := G(m ‖ H(pk))
  let c         := kpkeEncrypt p pk m r               -- 4: c := Kyber.CPAPKE.Enc(pk, m, r)
  let K         := KDF (Kbar ++ H c)                  -- 5: K := KDF(K̄ ‖ H(c))
  (K, c)                                              -- 6: return (c, K)

/-- **Algorithm 9** `Kyber.CCAKEM.Dec(c, sk)`: the 32-byte shared secret. An invalid
ciphertext gives the pseudorandom `KDF(z ‖ H(c))` instead. -/
def decapsInternal (p : ParamSet) (sk c : ByteArray) : ByteArray :=
  let k  := p.k
  let pk := sk.extract (384 * k) (768 * k + 32)                  -- 1: pk := sk + 12·k·n/8
  let h  := sk.extract (768 * k + 32) (768 * k + 64)             -- 2: h := sk + 24·k·n/8 + 32
  let z  := sk.extract (768 * k + 64) (768 * k + 96)             -- 3: z := sk + 24·k·n/8 + 64
  let m' := kpkeDecrypt p (sk.extract 0 (384 * k)) c             -- 4: m' := Kyber.CPAPKE.Dec(sk, c)
  let (Kbar', r') := G (m' ++ h)                                 -- 5: (K̄', r') := G(m' ‖ h)
  let c' := kpkeEncrypt p pk m' r'                               -- 6: c' := Kyber.CPAPKE.Enc(pk, m', r')
  if c == c' then                                                -- 7: if c = c' then
    KDF (Kbar' ++ H c)                                           -- 8:   return K := KDF(K̄' ‖ H(c))
  else                                                           -- 9: else
    KDF (z ++ H c)                                               -- 10:  return K := KDF(z ‖ H(c))

/-! ## Public interface

Round-3 Kyber defines no input checks; only the lengths are checked here. -/

/-- `Kyber.CCAKEM.KeyGen()` with fresh randomness. -/
def keyGen (p : ParamSet) : IO (ByteArray × ByteArray) := do
  let d ← randomBytes 32
  let z ← randomBytes 32
  return keyGenInternal p d z

/-- `Kyber.CCAKEM.Enc(pk)` with fresh randomness: returns `(K, c)`. -/
def encaps (p : ParamSet) (pk : ByteArray) : IO (ByteArray × ByteArray) := do
  if pk.size != p.ekLen then
    throw (IO.userError s!"public key has length {pk.size}, expected {p.ekLen}")
  return encapsInternal p pk (← randomBytes 32)

/-- `Kyber.CCAKEM.Dec(c, sk)`, after checking the lengths of `sk` and `c`. -/
def decaps (p : ParamSet) (sk c : ByteArray) : Except String ByteArray := do
  if sk.size != p.dkLen then throw s!"secret key has length {sk.size}, expected {p.dkLen}"
  if  c.size != p.ctLen then throw s!"ciphertext has length {c.size}, expected {p.ctLen}"
  return decapsInternal p sk c

end MLKEM.Kyber
