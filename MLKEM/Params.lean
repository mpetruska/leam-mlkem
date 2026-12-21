/-!
# ML-KEM parameters (FIPS 203, §2.4 and §8)

The global constants `n = 256` and `q = 3329`, and the three approved
parameter sets ML-KEM-512, ML-KEM-768 and ML-KEM-1024 (FIPS 203, Table 2).
-/

namespace MLKEM

/-- The degree of the ring `R_q = Z_q[X] / (X^n + 1)`: `n = 256`. -/
def n : Nat := 256

/-- The prime modulus `q = 3329 = 2^8 · 13 + 1`. -/
def q : Nat := 3329

/-- An ML-KEM parameter set (FIPS 203, Table 2).

* `k`  : the module rank (number of polynomials in a vector),
* `η₁`, `η₂` : widths of the centered binomial distributions,
* `du`, `dv` : number of bits kept when compressing `u` and `v`. -/
structure ParamSet where
  name : String
  k    : Nat
  η₁   : Nat
  η₂   : Nat
  du   : Nat
  dv   : Nat
  deriving Repr, BEq, Inhabited

/-- ML-KEM-512 (security category 1). -/
def mlkem512 : ParamSet :=
  { name := "ML-KEM-512", k := 2, η₁ := 3, η₂ := 2, du := 10, dv := 4 }

/-- ML-KEM-768 (security category 3). -/
def mlkem768 : ParamSet :=
  { name := "ML-KEM-768", k := 3, η₁ := 2, η₂ := 2, du := 10, dv := 4 }

/-- ML-KEM-1024 (security category 5). -/
def mlkem1024 : ParamSet :=
  { name := "ML-KEM-1024", k := 4, η₁ := 2, η₂ := 2, du := 11, dv := 5 }

/-- All approved parameter sets. -/
def allParamSets : List ParamSet := [mlkem512, mlkem768, mlkem1024]

namespace ParamSet

/-- Byte length of an encapsulation key: `384·k + 32` (FIPS 203, Table 3). -/
def ekLen (p : ParamSet) : Nat := 384 * p.k + 32

/-- Byte length of a decapsulation key: `768·k + 96`. -/
def dkLen (p : ParamSet) : Nat := 768 * p.k + 96

/-- Byte length of a ciphertext: `32·(du·k + dv)`. -/
def ctLen (p : ParamSet) : Nat := 32 * (p.du * p.k + p.dv)

/-- Look a parameter set up by its security size (`512`, `768` or `1024`)
or by its full name. -/
def ofString? (s : String) : Option ParamSet :=
  allParamSets.find? fun p => p.name == s || p.name == s!"ML-KEM-{s}"

end ParamSet

end MLKEM
