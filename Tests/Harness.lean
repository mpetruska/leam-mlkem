import MLKEM

/-!
# A minimal test harness

Tests run in `TestM`, which counts passes and failures. A failing check prints
its name and does not stop the run, so one run reports every failure.
-/

namespace Tests

structure Counters where
  passed : Nat := 0
  failed : Nat := 0

abbrev TestM := StateT Counters IO

/-- Record the outcome of one check. -/
def check (name : String) (ok : Bool) (detail : String := "") : TestM Unit := do
  if ok then
    modify fun c => { c with passed := c.passed + 1 }
  else
    modify fun c => { c with failed := c.failed + 1 }
    let extra := if detail.isEmpty then "" else s!" ({detail})"
    IO.eprintln s!"   FAIL: {name}{extra}"

/-- Check that two byte strings are equal, showing both in hex on failure. -/
def checkBytes (name : String) (actual expected : ByteArray) : TestM Unit :=
  check name (actual == expected)
    s!"got {MLKEM.Hex.encode actual}, expected {MLKEM.Hex.encode expected}"

/-- Whether `r` succeeded with a value that satisfies `p`. -/
def okWith (r : Except String α) (p : α → Bool) : Bool :=
  match r with
  | .ok a => p a
  | .error _ => false

/-- Run a named group of checks and print a one-line summary for it. -/
def suite (title : String) (body : TestM Unit) : TestM Unit := do
  let before ← get
  let start ← IO.monoMsNow
  body
  let after ← get
  let ms := (← IO.monoMsNow) - start
  let status := if after.failed == before.failed then "ok  " else "FAIL"
  IO.println s!"[{status}] {title}: {after.passed - before.passed} passed, \
    {after.failed - before.failed} failed ({ms} ms)"

/-- Deterministic pseudorandom test bytes, derived from a label with SHAKE256. -/
def testBytes (label : String) (len : Nat) : ByteArray :=
  MLKEM.Keccak.shake256 label.toUTF8 len

/-- A deterministic pseudorandom polynomial with coefficients spread over all of `Z_q`. -/
def testPoly (label : String) : MLKEM.Poly :=
  let B := testBytes label 512
  Vector.ofFn fun i => MLKEM.Zq.ofNat (B[2 * i.val]!.toNat + 256 * B[2 * i.val + 1]!.toNat)

end Tests
