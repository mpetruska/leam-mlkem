import MLKEM.Field
import MLKEM.Encode

/-!
# Polynomials in `R_q = Z_q[X] / (X^256 + 1)` (FIPS 203, §2.4.4)

A polynomial `f = f₀ + f₁X + ⋯ + f₂₅₅X²⁵⁵` is stored as its coefficient vector.
The same type is used for elements of the NTT domain `T_q` (FIPS 203 calls
those `f̂`); which interpretation is meant is clear from context.

A *vector* of `k` polynomials (an element of `R_q^k` or `T_q^k`) is an
`Array Poly` of size `k`, and a `k × k` matrix is an `Array (Array Poly)`
stored row by row.
-/

namespace MLKEM

/-- A polynomial in `R_q` (or an element of `T_q`): 256 coefficients in `Z_q`. -/
abbrev Poly := Vector Zq 256

namespace Poly

/-- The zero polynomial. -/
def zero : Poly := Vector.replicate 256 0

/-- Coefficient-wise addition. -/
def add (f g : Poly) : Poly := Vector.ofFn fun i => f[i] + g[i]

/-- Coefficient-wise subtraction. -/
def sub (f g : Poly) : Poly := Vector.ofFn fun i => f[i] - g[i]

instance : Add Poly := ⟨add⟩
instance : Sub Poly := ⟨sub⟩

/-- Schoolbook multiplication in `R_q = Z_q[X] / (X^256 + 1)`, using `X^256 = −1`.
This is *not* used by ML-KEM itself (which multiplies in the NTT domain); it
serves as a reference against which the NTT-based multiplication is tested. -/
def mulSchoolbook (f g : Poly) : Poly := Id.run do
  let mut h : Array Zq := Array.replicate 256 0
  for i in [0:256] do
    for j in [0:256] do
      let prod := f[i]! * g[j]!
      if i + j < 256
        then h := h.set! (i + j) (h[i + j]! + prod)
        else h := h.set! (i + j - 256) (h[i + j - 256]! - prod)   -- X^256 = −1
  return Vector.ofFn fun i => h[i]!

/-- Apply `Compress_d` to every coefficient. -/
def compress (d : Nat) (f : Poly) : Vector Nat 256 := f.map (MLKEM.compress d)

/-- Apply `Decompress_d` to every coefficient. -/
def decompress (d : Nat) (F : Vector Nat 256) : Poly := F.map (MLKEM.decompress d)

/-- The coefficients as natural numbers in `[0, q)`. -/
def toNats (f : Poly) : Vector Nat 256 := f.map Fin.val

/-- Interpret natural numbers as coefficients, reducing modulo `q`. -/
def ofNats (F : Vector Nat 256) : Poly := F.map Zq.ofNat

end Poly

/-- Add two vectors of polynomials component-wise. -/
def vecAdd (u v : Array Poly) : Array Poly := Array.zipWith (· + ·) u v

end MLKEM
