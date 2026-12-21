import MLKEM.Hash
import MLKEM.Encode
import MLKEM.Poly

/-!
# Sampling (FIPS 203, §4.2.2)

* `sampleNTT`     - Algorithm 7: uniform sampling of an element of `T_q`
  from a seed, by rejection sampling on the output of SHAKE128.
* `samplePolyCBD` - Algorithm 8: sampling from the centered binomial
  distribution `D_η(R_q)` from a byte string of length `64·η`.
-/

namespace MLKEM

/-- **Algorithm 7** `SampleNTT(B)`: given a 34-byte input `B = ρ ‖ j ‖ i`, return
a pseudorandom element `â ∈ T_q` by rejection sampling 12-bit values. -/
def sampleNTT (B : ByteArray) : Poly := Id.run do
  let mut ctx := XOF.init                                 -- 1: ctx ← XOF.Init()
  ctx := XOF.absorb ctx B                                 -- 2: ctx ← XOF.Absorb(ctx, B)
  let mut aHat : Array Zq := Array.replicate 256 0
  let mut j := 0                                          -- 3: j ← 0
  while j < 256 do                                        -- 4: while j < 256 do
    let (ctx', C) := XOF.squeeze ctx 3                    -- 5:   (ctx, C) ← XOF.Squeeze(ctx, 3)
    ctx := ctx'
    let C₀ := C[0]!.toNat
    let C₁ := C[1]!.toNat
    let C₂ := C[2]!.toNat
    let d₁ := C₀ + 256 * (C₁ % 16)                        -- 6:   d₁ ← C[0] + 256·(C[1] mod 16)
    let d₂ := C₁ / 16 + 16 * C₂                           -- 7:   d₂ ← ⌊C[1]/16⌋ + 16·C[2]
    if d₁ < q then                                        -- 8:   if d₁ < q then
      aHat := aHat.set! j (Zq.ofNat d₁)                   -- 9:     â[j] ← d₁
      j := j + 1                                          -- 10:    j ← j + 1
    if d₂ < q ∧ j < 256 then                              -- 12:  if d₂ < q and j < 256 then
      aHat := aHat.set! j (Zq.ofNat d₂)                   -- 13:    â[j] ← d₂
      j := j + 1                                          -- 14:    j ← j + 1
  return Vector.ofFn fun k => aHat[k]!                    -- 17: return â

/-- **Algorithm 8** `SamplePolyCBD_η(B)`: given `64·η` bytes, return a polynomial
whose coefficients are each a difference of two sums of `η` bits, i.e. are
distributed according to the centered binomial distribution on `[−η, η]`. -/
def samplePolyCBD (η : Nat) (B : ByteArray) : Poly := Id.run do
  let b := bytesToBits B                                  -- 1: b ← BytesToBits(B)
  let mut f : Array Zq := Array.replicate 256 0
  for i in [0:256] do                                     -- 2: for (i ← 0; i < 256; i++)
    let mut x := 0                                        -- 3:   x ← Σ_{j=0}^{η−1} b[2iη + j]
    for j in [0:η] do
      if b[2 * i * η + j]! then x := x + 1
    let mut y := 0                                        -- 4:   y ← Σ_{j=0}^{η−1} b[2iη + η + j]
    for j in [0:η] do
      if b[2 * i * η + η + j]! then y := y + 1
    f := f.set! i (Zq.ofInt (x - y : Int))                -- 5:   f[i] ← x − y mod q
  return Vector.ofFn fun k => f[k]!                       -- 7: return f

end MLKEM
