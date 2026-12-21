import MLKEM.Poly

/-!
# The Number-Theoretic Transform (FIPS 203, §4.3)

`ζ = 17` is a primitive 256-th root of unity modulo `q`. Since
`q − 1 = 3328 = 2^8 · 13`, `Z_q` has primitive 256-th roots of unity but no
primitive 512-th ones, so `X^256 + 1` does not split into linear factors:
it splits into 128 quadratic factors `X² − ζ^(2·BitRev₇(i)+1)`. The NTT of
`f ∈ R_q` is therefore a list of 128 degree-one polynomials, stored as the
256 coefficients `f̂[2i], f̂[2i+1]`.

* `ntt`              - Algorithm 9
* `nttInverse`       - Algorithm 10
* `multiplyNTTs`     - Algorithm 11
* `baseCaseMultiply` - Algorithm 12

Lean identifiers cannot carry a hat accent, so `f̂` is spelled `fHat` in code.
The loop `for start in List.range' 0 (128 / len) (2 * len)` visits
`start = 0, 2·len, 4·len, …` while `start < 256`, as in the pseudocode.
-/

namespace MLKEM

/-- `ζ = 17`, a primitive 256-th root of unity in `Z_q`. -/
def ζ : Zq := 17

/-- `BitRev₇(r)`: reverse the 7-bit binary representation of `r ∈ [0, 128)`:
bit `i` of `r` becomes bit `6 − i` of the result. -/
def bitRev7 (r : Nat) : Nat :=
  (List.range 7).foldl (fun acc i => acc + ((r / 2 ^ i) % 2) * 2 ^ (6 - i)) 0

/-- The table `ζ^BitRev₇(i) mod q` for `i = 0, …, 127` (FIPS 203, Appendix A). -/
def zetas : Array Zq := (Array.range 128).map fun i => ζ ^ bitRev7 i

/-- The table `ζ^(2·BitRev₇(i) + 1) mod q` for `i = 0, …, 127` (FIPS 203, Appendix A),
used by `MultiplyNTTs`. -/
def gammas : Array Zq := (Array.range 128).map fun i => ζ ^ (2 * bitRev7 i + 1)

/-- `128⁻¹ mod q = 3303`, the final scaling factor of the inverse NTT. -/
def inv128 : Zq := 3303

/-- **Algorithm 9** `NTT(f)`: computes `f̂ ∈ T_q` from `f ∈ R_q`. -/
def ntt (f : Poly) : Poly := Id.run do
  let mut fHat := f.toArray                               -- 1: f̂ ← f
  let mut i := 1                                          -- 2: i ← 1
  for len in [128, 64, 32, 16, 8, 4, 2] do                -- 3: for (len ← 128; len ≥ 2; len ← len/2)
    for start in List.range' 0 (128 / len) (2 * len) do   -- 4:   for (start ← 0; start < 256; start ← start + 2·len)
      let zeta := zetas[i]!                               -- 5:     zeta ← ζ^BitRev₇(i) mod q
      i := i + 1                                          -- 6:     i ← i + 1
      for j in [start:start + len] do                     -- 7:     for (j ← start; j < start + len; j++)
        let t := zeta * fHat[j + len]!                    -- 8:       t ← zeta · f̂[j + len]
        fHat := fHat.set! (j + len) (fHat[j]! - t)        -- 9:       f̂[j + len] ← f̂[j] − t
        fHat := fHat.set! j (fHat[j]! + t)                -- 10:      f̂[j] ← f̂[j] + t
  return Vector.ofFn fun k => fHat[k]!                    -- 14: return f̂

/-- **Algorithm 10** `NTT⁻¹(f̂)`: computes `f ∈ R_q` from `f̂ ∈ T_q`. -/
def nttInverse (fHat : Poly) : Poly := Id.run do
  let mut f := fHat.toArray                               -- 1: f ← f̂
  let mut i := 127                                        -- 2: i ← 127
  for len in [2, 4, 8, 16, 32, 64, 128] do                -- 3: for (len ← 2; len ≤ 128; len ← 2·len)
    for start in List.range' 0 (128 / len) (2 * len) do   -- 4:   for (start ← 0; start < 256; start ← start + 2·len)
      let zeta := zetas[i]!                               -- 5:     zeta ← ζ^BitRev₇(i) mod q
      i := i - 1                                          -- 6:     i ← i − 1
      for j in [start:start + len] do                     -- 7:     for (j ← start; j < start + len; j++)
        let t := f[j]!                                    -- 8:       t ← f[j]
        f := f.set! j (t + f[j + len]!)                   -- 9:       f[j] ← t + f[j + len]
        f := f.set! (j + len) (zeta * (f[j + len]! - t))  -- 10:      f[j + len] ← zeta · (f[j + len] − t)
  return Vector.ofFn fun k => inv128 * f[k]!              -- 14: f ← f · 3303 mod q

/-- **Algorithm 12** `BaseCaseMultiply(a₀, a₁, b₀, b₁, γ)`: the product of
`a₀ + a₁X` and `b₀ + b₁X` modulo `X² − γ`. -/
def baseCaseMultiply (a₀ a₁ b₀ b₁ γ : Zq) : Zq × Zq :=
  let c₀ := a₀ * b₀ + a₁ * b₁ * γ                         -- 1: c₀ ← a₀·b₀ + a₁·b₁·γ
  let c₁ := a₀ * b₁ + a₁ * b₀                             -- 2: c₁ ← a₀·b₁ + a₁·b₀
  (c₀, c₁)

/-- **Algorithm 11** `MultiplyNTTs(f̂, ĝ)`: the product in `T_q`, i.e. the NTT
representation of the product `f · g` in `R_q`. -/
def multiplyNTTs (fHat gHat : Poly) : Poly := Id.run do
  let mut hHat : Array Zq := Array.replicate 256 0
  for i in [0:128] do                                     -- 1: for (i ← 0; i < 128; i++)
    let (c₀, c₁) := baseCaseMultiply                      -- 2:   (ĥ[2i], ĥ[2i+1]) ← BaseCaseMultiply(
      fHat[2 * i]! fHat[2 * i + 1]!                       --        f̂[2i], f̂[2i+1],
      gHat[2 * i]! gHat[2 * i + 1]!                       --        ĝ[2i], ĝ[2i+1],
      gammas[i]!                                          --        ζ^(2·BitRev₇(i)+1))
    hHat := hHat.set! (2 * i) c₀
    hHat := hHat.set! (2 * i + 1) c₁
  return Vector.ofFn fun k => hHat[k]!                    -- 4: return ĥ

/-! ## Linear algebra over `T_q`

FIPS 203, §2.4.7: for a matrix `Â ∈ T_q^(k×k)` and vectors `û, v̂ ∈ T_q^k`,
`Â ∘ û` is the matrix–vector product and `û^T ∘ v̂` the dot product, where
every product of two entries is `MultiplyNTTs`. -/

/-- Apply the NTT to every entry of a vector. -/
def vecNTT (v : Array Poly) : Array Poly := v.map ntt

/-- Apply the inverse NTT to every entry of a vector. -/
def vecNTTInverse (vHat : Array Poly) : Array Poly := vHat.map nttInverse

/-- The dot product `û^T ∘ v̂ = Σ_j û[j] × v̂[j]` in `T_q`. -/
def dotNTT (uHat vHat : Array Poly) : Poly := Id.run do
  let mut acc := Poly.zero
  for j in [0:uHat.size] do
    acc := acc + multiplyNTTs uHat[j]! vHat[j]!
  return acc

/-- The matrix–vector product `Â ∘ û` in `T_q`: entry `i` is `Σ_j Â[i,j] × û[j]`. -/
def matVecNTT (AHat : Array (Array Poly)) (uHat : Array Poly) : Array Poly :=
  AHat.map fun row => dotNTT row uHat

/-- The transpose of a square matrix: `(Â^T)[i,j] = Â[j,i]`. -/
def transpose (AHat : Array (Array Poly)) : Array (Array Poly) :=
  (Array.range AHat.size).map fun i => (Array.range AHat.size).map fun j => AHat[j]![i]!

end MLKEM
