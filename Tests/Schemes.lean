import Tests.Harness

/-!
# The same checks for every scheme

Every scheme in `MLKEM.allSchemes`, through the common `Scheme` interface that
the command-line tool uses: declared sizes, round trips with fixed and with fresh
randomness, rejection of wrong-sized inputs, and a changed secret for a changed
ciphertext.
-/

namespace Tests

open MLKEM

def schemeTests : TestM Unit := suite "All schemes through the common interface" do
  let names := allSchemes.map (·.name.toLower)
  check s!"{allSchemes.length} schemes with distinct names" (names.eraseDups.length == names.length)
  for s in allSchemes do
    check s!"found by name  [{s.name}]" ((Scheme.find? s.name).map (·.name) == some s.name)
    for alias in s.aliases do
      check s!"found by alias {alias}  [{s.name}]" ((Scheme.find? alias).map (·.name) == some s.name)
    for t in [0:2] do
      let tag := s!"{s.name} #{t}"
      match s.keyGenDerand (testBytes s!"key {tag}" s.keySeedLen) with
      | .error e => check s!"keyGen  [{tag}]" false e
      | .ok (ek, dk) =>
        check s!"|ek|, |dk| as declared  [{tag}]" (ek.size == s.ekLen && dk.size == s.dkLen)
        match s.encapsDerand ek (testBytes s!"encaps {tag}" s.encapsSeedLen) with
        | .error e => check s!"encaps  [{tag}]" false e
        | .ok (K, c) =>
          check s!"|c|, |K| as declared  [{tag}]" (c.size == s.ctLen && K.size == s.ssLen)
          check s!"decaps(dk, c) = K  [{tag}]" (okWith (s.decaps dk c) (· == K))
          check s!"a tampered ciphertext gives another key or an error  [{tag}]"
            (match s.decaps dk (c.set! 0 (c[0]! ^^^ 1)) with | .ok K' => K' != K | .error _ => true)
          check s!"decaps rejects a ciphertext of the wrong length  [{tag}]" (s.decaps dk (c.push 0) matches .error _)
          check s!"encaps rejects an ek of the wrong length  [{tag}]"
            (s.encapsDerand (ek.push 0) (testBytes "e" s.encapsSeedLen) matches .error _)
    check s!"keyGen rejects a seed of the wrong length  [{s.name}]"
      (s.keyGenDerand (testBytes "k" (s.keySeedLen + 1)) matches .error _)
    let (ek, dk) ← s.keyGen
    let (K, c) ← s.encaps ek
    check s!"decaps(dk, encaps(ek)) = K with fresh randomness  [{s.name}]" (okWith (s.decaps dk c) (· == K))

end Tests
