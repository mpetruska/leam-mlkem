import Tests.Harness

/-! # Behavioural tests for K-PKE and ML-KEM (FIPS 203, §5–§7) -/

namespace Tests

open MLKEM

/-- Flip the bits `mask` of byte `i`. -/
def flipByte (b : ByteArray) (i : Nat) (mask : UInt8 := 0x01) : ByteArray :=
  b.set! i (b[i]! ^^^ mask)

def kemTests : TestM Unit := suite "K-PKE and ML-KEM (§5–§7)" do
  for p in allParamSets do
    for t in [0:5] do
      let tag := s!"{p.name} #{t}"
      let d := testBytes s!"d {tag}" 32
      let z := testBytes s!"z {tag}" 32
      let m := testBytes s!"m {tag}" 32

      -- K-PKE alone: decryption inverts encryption.
      let (ekPKE, dkPKE) := kpkeKeyGen p d
      let r := testBytes s!"r {tag}" 32
      let c := kpkeEncrypt p ekPKE m r
      checkBytes s!"K-PKE.Decrypt(K-PKE.Encrypt(m)) = m  [{tag}]" (kpkeDecrypt p dkPKE c) m

      -- ML-KEM: sizes, round trip, and the embedded parts of dk.
      let (ek, dk) := keyGenInternal p d z
      let (K, c) := encapsInternal p ek m
      check s!"|ek| = 384k + 32  [{tag}]" (ek.size == p.ekLen)
      check s!"|dk| = 768k + 96  [{tag}]" (dk.size == p.dkLen)
      check s!"|c| = 32(du·k + dv)  [{tag}]" (c.size == p.ctLen)
      check s!"|K| = 32  [{tag}]" (K.size == 32)
      checkBytes s!"dk contains ek  [{tag}]" (dk.extract (384 * p.k) (768 * p.k + 32)) ek
      checkBytes s!"dk ends with z  [{tag}]" (dk.extract (768 * p.k + 64) (768 * p.k + 96)) z
      checkBytes s!"Decaps(dk, c) = K  [{tag}]" (decapsInternal p dk c) K
      check s!"generated ek passes the §7.2 checks  [{tag}]" (checkEncapsKey p ek matches .ok _)
      check s!"generated dk, c pass the §7.3 checks  [{tag}]"
        (checkDecapsInputs p dk c matches .ok _)

      -- Implicit rejection: a modified ciphertext decapsulates to J(z ‖ c').
      for pos in [0, c.size / 2, c.size - 1] do
        let c' := flipByte c pos
        let K' := decapsInternal p dk c'
        checkBytes s!"tampered c (byte {pos}) gives K̄ = J(z ‖ c')  [{tag}]" K' (J (z ++ c'))
        check s!"tampered c (byte {pos}) does not give K  [{tag}]" (K' != K)

    -- Input checking (§7.2, §7.3).
    let (ek, dk) := keyGenInternal p (testBytes "d" 32) (testBytes "z" 32)
    let (_, c) := encapsInternal p ek (testBytes "m" 32)
    let isError : Except String Unit → Bool := fun r => r matches .error _
    check s!"ek too short is rejected  [{p.name}]" (isError (checkEncapsKey p (ek.extract 0 (ek.size - 1))))
    check s!"ek too long is rejected  [{p.name}]" (isError (checkEncapsKey p (ek.push 0)))
    -- Set the first 12-bit coefficient of t̂ to 4095 ≥ q: fails the modulus check.
    let badEk := (ek.set! 0 0xFF).set! 1 (ek[1]! ||| 0x0F)
    check s!"ek with a coefficient ≥ q is rejected  [{p.name}]" (isError (checkEncapsKey p badEk))
    -- Changing ρ (the last 32 bytes) does not affect the modulus check.
    check s!"ek with modified ρ is accepted  [{p.name}]" (!isError (checkEncapsKey p (flipByte ek (ek.size - 1))))
    check s!"c of the wrong length is rejected  [{p.name}]" (isError (checkDecapsInputs p dk (c.push 0)))
    check s!"dk of the wrong length is rejected  [{p.name}]" (isError (checkDecapsInputs p (dk.push 0) c))
    check s!"dk with a modified H(ek) is rejected  [{p.name}]"
      (isError (checkDecapsInputs p (flipByte dk (768 * p.k + 40)) c))
    check s!"dk with a modified ek is rejected  [{p.name}]"
      (isError (checkDecapsInputs p (flipByte dk (384 * p.k + 5)) c))

    -- The randomized public interface (Algorithms 19–21).
    let (ek, dk) ← keyGen p
    let (K, c) ← encaps p ek
    check s!"Decaps(dk, Encaps(ek)) = K with fresh randomness  [{p.name}]"
      (match decaps p dk c with | .ok K' => K' == K | .error _ => false)
    let failed ← (do let _ ← encaps p badEk; pure false : IO Bool).catchExceptions fun _ => pure true
    check s!"Encaps refuses an invalid ek  [{p.name}]" failed

end Tests
