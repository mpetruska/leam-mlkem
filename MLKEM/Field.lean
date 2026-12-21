import MLKEM.Params

/-!
# The field `Z_q` (FIPS 203, §2.3)

Elements of `Z_q` are represented by Lean's `Fin q`, i.e. a natural number
in `[0, q)` together with a proof that it is in range. The core library
already implements modular `+`, `-`, `*` and negation on `Fin q`, so every
arithmetic operation below is automatically reduced modulo `q`.
-/

namespace MLKEM

instance : NeZero q := ⟨by decide⟩

/-- The field `Z_q` with `q = 3329`. -/
abbrev Zq := Fin q

namespace Zq

/-- Reduce a natural number modulo `q`. -/
def ofNat (x : Nat) : Zq := ⟨x % q, Nat.mod_lt _ (by decide)⟩

/-- Reduce an integer modulo `q` (the result is in `[0, q)` even for negative `x`). -/
def ofInt (x : Int) : Zq := ofNat (x % (q : Int)).toNat

/-- `a ^ e` in `Z_q`, by square-and-multiply. -/
def pow (a : Zq) (e : Nat) : Zq :=
  if e = 0
    then 1
    else
      let h := pow (a * a) (e / 2)
      if e % 2 = 0 then h else a * h
termination_by e
decreasing_by omega

instance : HPow Zq Nat Zq := ⟨pow⟩

end Zq

end MLKEM
