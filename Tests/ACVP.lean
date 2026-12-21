import Tests.Harness

/-!
# NIST ACVP known-answer tests

Runs the test vectors in `test/vectors/acvp-*.txt`, which `scripts/FetchACVP.lean`
(`lake exe fetch_acvp`) extracts from the NIST ACVP-Server repository. Each line
is one test case; see that file for the format.
-/

namespace Tests

open MLKEM

/-- The directory holding the vector files: `$MLKEM_VECTORS`, or `test/vectors`
relative to the working directory (the package root under `lake test`). -/
def vectorDir : IO System.FilePath := do
  return (← IO.getEnv "MLKEM_VECTORS").getD "test/vectors"

/-- Read the non-comment, non-empty lines of a vector file, split on spaces. -/
def readVectors (name : String) : IO (Array (Array String)) := do
  let path := (← vectorDir) / name
  let lines ← IO.FS.lines path
  return lines.filterMap fun l =>
    let l := l.trimAscii.toString
    if l.isEmpty || l.startsWith "#" then none
    else some ((l.splitOn " ").toArray)

/-- Run `f` on every line of a vector file whose first field is `kind`. -/
def forVectors (file kind : String) (f : String → ParamSet → Array String → TestM Unit) :
    TestM Unit := do
  let rows ← readVectors file
  check s!"{file} is not empty" (rows.size > 0)
  for row in rows do
    match row[0]?, row[1]?, row[2]?.bind ParamSet.ofString? with
    | some k, some tcId, some p =>
      if k == kind then f tcId p (row.extract 3 row.size)
      else check s!"{file}: unexpected record kind {k}" false
    | _, _, _ => check s!"{file}: malformed line" false (" ".intercalate (row.toList.take 3))

def acvpTests : TestM Unit := suite "NIST ACVP vectors (keyGen, encaps, decaps, key checks)" do
  -- keyGen: (d, z) ↦ (ek, dk)
  forVectors "acvp-keygen.txt" "keygen" fun tc p f => do
    let (ek, dk) := keyGenInternal p (Hex.decode! f[0]!) (Hex.decode! f[1]!)
    checkBytes s!"keyGen tcId {tc} ({p.name}): ek" ek (Hex.decode! f[2]!)
    checkBytes s!"keyGen tcId {tc} ({p.name}): dk" dk (Hex.decode! f[3]!)
  -- encapsulation: (ek, m) ↦ (c, K)
  forVectors "acvp-encaps.txt" "encaps" fun tc p f => do
    let (K, c) := encapsInternal p (Hex.decode! f[0]!) (Hex.decode! f[1]!)
    checkBytes s!"encaps tcId {tc} ({p.name}): c" c (Hex.decode! f[2]!)
    checkBytes s!"encaps tcId {tc} ({p.name}): K" K (Hex.decode! f[3]!)
  -- decapsulation: (dk, c) ↦ K, including implicit rejection of modified ciphertexts
  forVectors "acvp-decaps.txt" "decaps" fun tc p f => do
    match decaps p (Hex.decode! f[0]!) (Hex.decode! f[1]!) with
    | .ok K => checkBytes s!"decaps tcId {tc} ({p.name}): K" K (Hex.decode! f[2]!)
    | .error e => check s!"decaps tcId {tc} ({p.name})" false e
  -- encapsulation-key check (§7.2)
  forVectors "acvp-ekcheck.txt" "ekcheck" fun tc p f => do
    let accepted := checkEncapsKey p (Hex.decode! f[0]!) matches .ok _
    check s!"ek check tcId {tc} ({p.name})" (accepted == (f[1]! == "1"))
  -- decapsulation-key check (§7.3)
  forVectors "acvp-dkcheck.txt" "dkcheck" fun tc p f => do
    let accepted := checkDecapsKey p (Hex.decode! f[0]!) matches .ok _
    check s!"dk check tcId {tc} ({p.name})" (accepted == (f[1]! == "1"))

end Tests
