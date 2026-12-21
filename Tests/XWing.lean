import Tests.Harness
import Tests.XWingVectors

/-! # Tests for X-Wing (draft-connolly-cfrg-xwing-kem-11) -/

namespace Tests

open MLKEM Tests.XWingVectors

def xwingTests : TestM Unit := suite "X-Wing (draft-connolly-cfrg-xwing-kem-11)" do
  checkBytes "XWingLabel is 5c2e2f2f5e5c" XWing.label (Hex.decode! "5c2e2f2f5e5c")
  for v in vectors do
    let tag := v.sk.take 8
    let (sk, pk) := XWing.generateKeyPairDerand (Hex.decode! v.sk)
    checkBytes s!"Appendix C: GenerateKeyPairDerand(sk).pk  [sk {tag}…]" pk (Hex.decode! v.pk)
    check s!"Appendix C: the decapsulation key is the seed  [sk {tag}…]" (sk == Hex.decode! v.sk)
    match XWing.encapsulateDerand pk (Hex.decode! v.eseed) with
    | .error e => check s!"Appendix C: EncapsulateDerand  [sk {tag}…]" false e
    | .ok (ss, ct) =>
      checkBytes s!"Appendix C: EncapsulateDerand(pk, eseed).ct  [sk {tag}…]" ct (Hex.decode! v.ct)
      checkBytes s!"Appendix C: EncapsulateDerand(pk, eseed).ss  [sk {tag}…]" ss (Hex.decode! v.ss)
    check s!"Appendix C: Decapsulate(ct, sk) = ss  [sk {tag}…]"
      (okWith (XWing.decapsulate (Hex.decode! v.ct) sk) (· == Hex.decode! v.ss))

  -- The combiner binds both ciphertext parts: changing either changes the secret.
  let v := vectors[0]!
  let (sk, ct, ss) := (Hex.decode! v.sk, Hex.decode! v.ct, Hex.decode! v.ss)
  check "a tampered ML-KEM ciphertext changes the secret"
    (okWith (XWing.decapsulate (ct.set! 0 (ct[0]! ^^^ 1)) sk) (· != ss))
  check "a tampered X25519 ciphertext changes the secret"
    (okWith (XWing.decapsulate (ct.set! 1100 (ct[1100]! ^^^ 1)) sk) (· != ss))
  -- Expanding the key gives the ML-KEM-768 and X25519 key pairs of §5.2.
  let (skM, skX, pkM, pkX) := XWing.expandDecapsulationKey sk
  let expanded := Keccak.shake256 sk 96
  check "expandDecapsulationKey: ML-KEM-768 keys from SHAKE256(sk)[0:64]"
    (keyGenInternal mlkem768 (expanded.extract 0 32) (expanded.extract 32 64) == (pkM, skM))
  check "expandDecapsulationKey: pk_X = X25519(sk_X, 9) with sk_X = SHAKE256(sk)[64:96]"
    (skX == expanded.extract 64 96 && pkX == X25519.publicKey skX)
  -- Input checks.
  let pk := Hex.decode! v.pk
  let eseed := Hex.decode! v.eseed
  let badPk := (pk.set! 0 0xFF).set! 1 (pk[1]! ||| 0x0F)
  check "Encapsulate fails the FIPS 203 §7.2 check on a bad pk_M"
    (XWing.encapsulateDerand badPk eseed matches .error _)
  check "Encapsulate rejects a pk of the wrong length" (XWing.encapsulateDerand (pk.push 0) eseed matches .error _)
  check "Decapsulate rejects a ct of the wrong length" (XWing.decapsulate (ct.push 0) sk matches .error _)
  check "Decapsulate rejects an sk of the wrong length" (XWing.decapsulate ct (sk.push 0) matches .error _)

end Tests
