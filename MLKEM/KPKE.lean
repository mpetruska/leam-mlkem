import MLKEM.Params
import MLKEM.Hash
import MLKEM.Encode
import MLKEM.Sample
import MLKEM.NTT

/-!
# The K-PKE component scheme (FIPS 203, §5)

K-PKE is the underlying CPA-secure public-key encryption scheme. It is
**not** approved for use on its own; ML-KEM (in `MLKEM.KEM`) builds a
CCA-secure KEM from it using the Fujisaki–Okamoto transform.

* `kpkeKeyGen`  - Algorithm 13
* `kpkeEncrypt` - Algorithm 14
* `kpkeDecrypt` - Algorithm 15

Notation: `ByteArray.extract a b` is the FIPS 203 slice `B[a : b]`, and `++` is
concatenation `‖`.
-/

namespace MLKEM

/-- `ByteEncode_12` applied to each polynomial of a vector, concatenated. -/
def encodeVec12 (v : Array Poly) : ByteArray :=
  v.foldl (fun acc f => acc ++ byteEncode 12 f.toNats) ByteArray.empty

/-- `ByteDecode_12` applied to each 384-byte chunk of `B`, giving `k` polynomials. -/
def decodeVec12 (k : Nat) (B : ByteArray) : Array Poly :=
  (Array.range k).map fun i => Poly.ofNats (byteDecode 12 (B.extract (384 * i) (384 * (i + 1))))

/-- Generate the matrix `Â ∈ T_q^(k×k)` from the seed `ρ`:
`Â[i, j] ← SampleNTT(ρ ‖ j ‖ i)` (note the order of `j` and `i`). -/
def generateMatrix (k : Nat) (ρ : ByteArray) : Array (Array Poly) :=
  (Array.range k).map fun i =>
    (Array.range k).map fun j =>
      sampleNTT ((ρ.push j.toUInt8).push i.toUInt8)

/-- **Algorithm 13** `K-PKE.KeyGen(d)`: from a 32-byte seed `d`, derive an
encryption key `ek_PKE` (`384k + 32` bytes) and a decryption key `dk_PKE`
(`384k` bytes).

With `kyber := true` this is instead `Kyber.CPAPKE.KeyGen` of round-3
CRYSTALS-Kyber (Algorithm 4 of its specification), which differs only in line 1:
Kyber hashes `G(d)`, without the byte `k` that FIPS 203 appends for domain
separation. (Encryption and decryption are the same in both.) -/
def kpkeKeyGen (p : ParamSet) (d : ByteArray) (kyber : Bool := false) : ByteArray × ByteArray := Id.run do
  let k           := p.k
  let seed        := if kyber then d else d.push k.toUInt8
  let (ρ, σ)      := G seed                                  -- 1: (ρ, σ) ← G(d ‖ k)   (Kyber: G(d))
  let mut N : Nat := 0                                       -- 2: N ← 0
  let AHat        := generateMatrix k ρ                      -- 3–7: Â[i,j] ← SampleNTT(ρ ‖ j ‖ i)
  let mut s : Array Poly := #[]
  for _ in [0:k] do                                          -- 8: for (i ← 0; i < k; i++)
    s := s.push (samplePolyCBD p.η₁ (PRF p.η₁ σ N.toUInt8))  -- 9: s[i] ← SamplePolyCBD_η₁(PRF_η₁(σ, N))
    N := N + 1                                               -- 10: N ← N + 1
  let mut e : Array Poly := #[]
  for _ in [0:k] do                                          -- 12: for (i ← 0; i < k; i++)
    e := e.push (samplePolyCBD p.η₁ (PRF p.η₁ σ N.toUInt8))  -- 13: e[i] ← SamplePolyCBD_η₁(PRF_η₁(σ, N))
    N := N + 1                                               -- 14: N ← N + 1
  let sHat  := vecNTT s                                      -- 16: ŝ ← NTT(s)
  let eHat  := vecNTT e                                      -- 17: ê ← NTT(e)
  let tHat  := vecAdd (matVecNTT AHat sHat) eHat             -- 18: t̂ ← Â ∘ ŝ + ê
  let ekPKE := encodeVec12 tHat ++ ρ                         -- 19: ek_PKE ← ByteEncode₁₂(t̂) ‖ ρ
  let dkPKE := encodeVec12 sHat                              -- 20: dk_PKE ← ByteEncode₁₂(ŝ)
  return (ekPKE, dkPKE)                                      -- 21: return (ek_PKE, dk_PKE)

/-- **Algorithm 14** `K-PKE.Encrypt(ek_PKE, m, r)`: encrypt the 32-byte message `m`
under `ek_PKE` using the 32-byte randomness `r`, giving a `32(du·k + dv)`-byte
ciphertext. -/
def kpkeEncrypt (p : ParamSet) (ekPKE m r : ByteArray) : ByteArray := Id.run do
  let k    := p.k
  let mut N : Nat := 0                                         -- 1: N ← 0
  let tHat := decodeVec12 k (ekPKE.extract 0 (384 * k))        -- 2: t̂ ← ByteDecode₁₂(ek_PKE[0 : 384k])
  let ρ    := ekPKE.extract (384 * k) (384 * k + 32)           -- 3: ρ ← ek_PKE[384k : 384k + 32]
  let AHat := generateMatrix k ρ                               -- 4–8: Â[i,j] ← SampleNTT(ρ ‖ j ‖ i)
  let mut y : Array Poly := #[]
  for _ in [0:k] do                                            -- 9: for (i ← 0; i < k; i++)
    y := y.push (samplePolyCBD p.η₁ (PRF p.η₁ r N.toUInt8))    -- 10: y[i] ← SamplePolyCBD_η₁(PRF_η₁(r, N))
    N := N + 1                                                 -- 11: N ← N + 1
  let mut e₁ : Array Poly := #[]
  for _ in [0:k] do                                            -- 13: for (i ← 0; i < k; i++)
    e₁ := e₁.push (samplePolyCBD p.η₂ (PRF p.η₂ r N.toUInt8))  -- 14: e₁[i] ← SamplePolyCBD_η₂(PRF_η₂(r, N))
    N := N + 1                                                 -- 15: N ← N + 1
  let e₂   := samplePolyCBD p.η₂ (PRF p.η₂ r N.toUInt8)        -- 17: e₂ ← SamplePolyCBD_η₂(PRF_η₂(r, N))
  let yHat := vecNTT y                                         -- 18: ŷ ← NTT(y)
  let u    := vecAdd (vecNTTInverse (matVecNTT (transpose AHat) yHat)) e₁
                                                               -- 19: u ← NTT⁻¹(Â^T ∘ ŷ) + e₁
  let μ  := Poly.decompress 1 (byteDecode 1 m)                 -- 20: μ ← Decompress₁(ByteDecode₁(m))
  let v  := nttInverse (dotNTT tHat yHat) + e₂ + μ             -- 21: v ← NTT⁻¹(t̂^T ∘ ŷ) + e₂ + μ
  let c₁ := u.foldl (fun acc uᵢ =>                             -- 22: c₁ ← ByteEncode_du(Compress_du(u))
    acc ++ byteEncode p.du (Poly.compress p.du uᵢ)) ByteArray.empty
  let c₂ := byteEncode p.dv (Poly.compress p.dv v)             -- 23: c₂ ← ByteEncode_dv(Compress_dv(v))
  return c₁ ++ c₂                                              -- 24: return c ← (c₁ ‖ c₂)

/-- **Algorithm 15** `K-PKE.Decrypt(dk_PKE, c)`: recover the 32-byte message from
a ciphertext. -/
def kpkeDecrypt (p : ParamSet) (dkPKE c : ByteArray) : ByteArray :=
  let k    := p.k
  let c₁   := c.extract 0 (32 * p.du * k)                  -- 1: c₁ ← c[0 : 32·du·k]
  let c₂   := c.extract (32 * p.du * k) (32 * (p.du * k + p.dv))
                                                           -- 2: c₂ ← c[32·du·k : 32(du·k + dv)]
  let u'   := (Array.range k).map fun i =>                 -- 3: u' ← Decompress_du(ByteDecode_du(c₁))
    Poly.decompress p.du (byteDecode p.du (c₁.extract (32 * p.du * i) (32 * p.du * (i + 1))))
  let v'   := Poly.decompress p.dv (byteDecode p.dv c₂)    -- 4: v' ← Decompress_dv(ByteDecode_dv(c₂))
  let sHat := decodeVec12 k dkPKE                          -- 5: ŝ ← ByteDecode₁₂(dk_PKE)
  let w    := v' - nttInverse (dotNTT sHat (vecNTT u'))    -- 6: w ← v' − NTT⁻¹(ŝ^T ∘ NTT(u'))
  byteEncode 1 (Poly.compress 1 w)                         -- 7: m ← ByteEncode₁(Compress₁(w))

end MLKEM
