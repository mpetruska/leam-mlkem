import Tests.Harness
import Tests.NTTVectors

/-! # Tests for the NTT, polynomial arithmetic and sampling (FIPS 203, §4.2.2 and §4.3) -/

namespace Tests

open MLKEM

def nttTests : TestM Unit := suite "NTT and sampling (§4.2.2, §4.3)" do
  -- FIPS 203, Appendix A: both tables, every entry.
  check "zetas = Appendix A (all 128 entries)" (zetas == NTTVectors.appendixAZetas.map Zq.ofInt)
  check "gammas = Appendix A (all 128 entries, −x read as q − x)"
    (gammas == NTTVectors.appendixAGammas.map Zq.ofInt)
  -- BitRev₇(127) = 127 and ζ^128 = −1, so zetas[127] = ζ^127 = −ζ⁻¹.
  check "zetas[127] · ζ = −1" (zetas[127]! * ζ == -1)
  check "BitRev₇ is an involution" ((List.range 128).all fun i => bitRev7 (bitRev7 i) == i)

  for t in [0:20] do
    let f := testPoly s!"f{t}"
    let g := testPoly s!"g{t}"
    check s!"NTT⁻¹(NTT(f)) = f  [#{t}]" (nttInverse (ntt f) == f)
    check s!"NTT(NTT⁻¹(f)) = f  [#{t}]" (ntt (nttInverse f) == f)
    check s!"NTT is linear  [#{t}]" (ntt (f + g) == ntt f + ntt g)
    check s!"NTT⁻¹(NTT(f) × NTT(g)) = f · g in R_q  [#{t}]"
      (nttInverse (multiplyNTTs (ntt f) (ntt g)) == Poly.mulSchoolbook f g)

  -- X · X^255 = X^256 = −1 in R_q.
  let X : Poly := Poly.zero.set 1 1
  let X255 : Poly := Poly.zero.set 255 1
  check "X · X^255 = −1 in R_q (schoolbook)" (Poly.mulSchoolbook X X255 == Poly.zero.set 0 (-1))
  check "X · X^255 = −1 in R_q (via NTT)"
    (nttInverse (multiplyNTTs (ntt X) (ntt X255)) == Poly.zero.set 0 (-1))

  -- SampleNTT produces coefficients in [0, q) and is deterministic in its seed.
  let ρ := testBytes "rho" 32
  let a := sampleNTT ((ρ.push 0).push 1)
  check "SampleNTT is deterministic" (a == sampleNTT ((ρ.push 0).push 1))
  check "SampleNTT depends on the indices" (a != sampleNTT ((ρ.push 1).push 0))

  -- SamplePolyCBD_η produces coefficients in [−η, η].
  for η in [2, 3] do
    let f := samplePolyCBD η (testBytes s!"cbd{η}" (64 * η))
    check s!"SamplePolyCBD_{η} coefficients lie in [−{η}, {η}]"
      (f.toList.all fun c => c.val ≤ η ∨ c.val ≥ q - η)
    -- All-zero input bytes give the zero polynomial.
    check s!"SamplePolyCBD_{η}(0…0) = 0"
      (samplePolyCBD η (ByteArray.mk (Array.replicate (64 * η) 0)) == Poly.zero)

end Tests
