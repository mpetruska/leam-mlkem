import MLKEM.KPKE

/-!
# ML-KEM (FIPS 203, §6 and §7)

The CCA-secure key-encapsulation mechanism, built from K-PKE with the
Fujisaki–Okamoto transform and *implicit rejection*: decapsulating an invalid
ciphertext yields a pseudorandom key `J(z ‖ c)` rather than an error.

Deterministic internal algorithms (§6), useful for testing:
* `keyGenInternal` - Algorithm 16
* `encapsInternal` - Algorithm 17
* `decapsInternal` - Algorithm 18

The public interface (§7), with randomness and input checking:
* `keyGen` - Algorithm 19
* `encaps` - Algorithm 20 (with the encapsulation-key check of §7.2)
* `decaps` - Algorithm 21 (with the decapsulation input checks of §7.3)
-/

namespace MLKEM

/-! ## Internal algorithms (FIPS 203, §6) -/

/-- **Algorithm 16** `ML-KEM.KeyGen_internal(d, z)`: from two 32-byte seeds, derive
the encapsulation key `ek` (`384k + 32` bytes) and the decapsulation key `dk`
(`768k + 96` bytes). -/
def keyGenInternal (p : ParamSet) (d z : ByteArray) : ByteArray × ByteArray :=
  let (ekPKE, dkPKE) := kpkeKeyGen p d                    -- 1: (ek_PKE, dk_PKE) ← K-PKE.KeyGen(d)
  let ek := ekPKE                                         -- 2: ek ← ek_PKE
  let dk := dkPKE ++ ek ++ H ek ++ z                      -- 3: dk ← (dk_PKE ‖ ek ‖ H(ek) ‖ z)
  (ek, dk)                                                -- 4: return (ek, dk)

/-- **Algorithm 17** `ML-KEM.Encaps_internal(ek, m)`: with the 32-byte randomness `m`,
return a 32-byte shared secret `K` and a ciphertext `c`. -/
def encapsInternal (p : ParamSet) (ek m : ByteArray) : ByteArray × ByteArray :=
  let (K, r) := G (m ++ H ek)                             -- 1: (K, r) ← G(m ‖ H(ek))
  let c := kpkeEncrypt p ek m r                           -- 2: c ← K-PKE.Encrypt(ek, m, r)
  (K, c)                                                  -- 3: return (K, c)

/-- **Algorithm 18** `ML-KEM.Decaps_internal(dk, c)`: return the 32-byte shared
secret. If `c` is not a valid encapsulation, the result is the "implicit
rejection" key `K̄ = J(z ‖ c)`. -/
def decapsInternal (p : ParamSet) (dk c : ByteArray) : ByteArray :=
  let k        := p.k
  let dkPKE    := dk.extract 0 (384 * k)                     -- 1: dk_PKE ← dk[0 : 384k]
  let ekPKE    := dk.extract (384 * k) (768 * k + 32)        -- 2: ek_PKE ← dk[384k : 768k + 32]
  let h        := dk.extract (768 * k + 32) (768 * k + 64)   -- 3: h ← dk[768k + 32 : 768k + 64]
  let z        := dk.extract (768 * k + 64) (768 * k + 96)   -- 4: z ← dk[768k + 64 : 768k + 96]
  let m'       := kpkeDecrypt p dkPKE c                      -- 5: m' ← K-PKE.Decrypt(dk_PKE, c)
  let (K', r') := G (m' ++ h)                                -- 6: (K', r') ← G(m' ‖ h)
  let Kbar     := J (z ++ c)                                 -- 7: K̄ ← J(z ‖ c)
  let c'       := kpkeEncrypt p ekPKE m' r'                  -- 8: c' ← K-PKE.Encrypt(ek_PKE, m', r')
  if c != c' then Kbar else K'                               -- 9–11: if c ≠ c' then K' ← K̄
                                                             -- 12: return K'

/-! ## Input checking (FIPS 203, §7.2 and §7.3) -/

/-- The encapsulation-key check of §7.2: the *type check* (length `384k + 32`)
and the *modulus check* (every encoded coefficient is less than `q`, i.e.
`ByteEncode₁₂(ByteDecode₁₂(ek[0:384k])) = ek[0:384k]`). -/
def checkEncapsKey (p : ParamSet) (ek : ByteArray) : Except String Unit := do
  if ek.size != p.ekLen then
    throw s!"encapsulation key has length {ek.size}, expected {p.ekLen}"
  let encoded := ek.extract 0 (384 * p.k)
  let test    := encodeVec12 (decodeVec12 p.k encoded)
  if test != encoded then
    throw "encapsulation key fails the modulus check"

/-- The checks of §7.3 that concern the decapsulation key alone: the
*decapsulation-key type check* (length `768k + 96`) and the *hash check*
`H(dk[384k : 768k+32]) = dk[768k+32 : 768k+64]`. -/
def checkDecapsKey (p : ParamSet) (dk : ByteArray) : Except String Unit := do
  if dk.size != p.dkLen then
    throw s!"decapsulation key has length {dk.size}, expected {p.dkLen}"
  let test := H (dk.extract (384 * p.k) (768 * p.k + 32))
  if test != dk.extract (768 * p.k + 32) (768 * p.k + 64) then
    throw "decapsulation key fails the hash check"

/-- All decapsulation input checks of §7.3: the *ciphertext type check*
(length `32(du·k + dv)`) followed by `checkDecapsKey`. -/
def checkDecapsInputs (p : ParamSet) (dk c : ByteArray) : Except String Unit := do
  if c.size != p.ctLen then
    throw s!"ciphertext has length {c.size}, expected {p.ctLen}"
  checkDecapsKey p dk

/-! ## Public interface (FIPS 203, §7) -/

/-- Draw `n` random bytes from the operating system's CSPRNG. -/
def randomBytes (n : Nat) : IO ByteArray := IO.getRandomBytes n.toUSize

/-- **Algorithm 19** `ML-KEM.KeyGen()`: generate a fresh key pair `(ek, dk)`. -/
def keyGen (p : ParamSet) : IO (ByteArray × ByteArray) := do
  let d ← randomBytes 32                                  -- 1: d ←$ B^32
  let z ← randomBytes 32                                  -- 2: z ←$ B^32
  if d.size != 32 || z.size != 32 then                    -- 3: if d = NULL or z = NULL
    throw (IO.userError "random bit generation failed")   -- 4:   return ⊥
  return keyGenInternal p d z                             -- 6–7: (ek, dk) ← KeyGen_internal(d, z)

/-- **Algorithm 20** `ML-KEM.Encaps(ek)`: check `ek` (§7.2), then return a fresh
shared secret `K` and its encapsulation `c`. -/
def encaps (p : ParamSet) (ek : ByteArray) : IO (ByteArray × ByteArray) := do
  match checkEncapsKey p ek with
  | .error msg => throw (IO.userError msg)
  | .ok () => pure ()
  let m ← randomBytes 32                                  -- 1: m ←$ B^32
  if m.size != 32 then                                    -- 2: if m = NULL
    throw (IO.userError "random bit generation failed")   -- 3:   return ⊥
  return encapsInternal p ek m                            -- 5–6: (K, c) ← Encaps_internal(ek, m)

/-- **Algorithm 21** `ML-KEM.Decaps(dk, c)`: check the inputs (§7.3), then return
the shared secret `K'`. -/
def decaps (p : ParamSet) (dk c : ByteArray) : Except String ByteArray := do
  checkDecapsInputs p dk c
  return decapsInternal p dk c                            -- 1–2: K' ← Decaps_internal(dk, c)

end MLKEM
