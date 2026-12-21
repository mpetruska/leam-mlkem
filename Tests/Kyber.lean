import Tests.Harness
import Tests.SHA256
import Tests.AES
import Tests.NistDRBG

/-!
# Tests for round-3 CRYSTALS-Kyber

The main check regenerates NIST's complete known-answer files for Kyber512,
Kyber768 and Kyber1024 (100 test cases each, `PQCkemKAT_{1632,2400,3168}.rsp`),
byte for byte as `PQCgenKAT_kem.c` writes them, and compares two SHA-256 hashes
with published values:

* the hash of the whole file, to that of the file in NIST's round-3 submission
  package (`NIST-PQ-Submission-Kyber-20201001/KAT/kyber512/PQCkemKAT_1632.rsp` etc. in
  https://csrc.nist.gov/CSRC/media/Projects/post-quantum-cryptography/documents/round-3/submissions/Kyber-Round3.zip);
* the hash of the first test case alone (from `count = 0` to the end of its `ss`
  line), to the `nistkat-sha256` that the Kyber team published in
  https://github.com/pq-crystals/kyber/blob/6449083994ac95e65226171dd87f6149fd49626a/Kyber512_META.yml
  (and `Kyber768_META.yml`, `Kyber1024_META.yml`), at the head of its `round3` branch.

The randomness comes from NIST's AES-256 generator (`Tests.NistDRBG`). Within
each test case the reference code draws, in this order: `d` (in
`indcpa_keypair`), `z` (in `crypto_kem_keypair`), then `m` (in `crypto_kem_enc`).
-/

namespace Tests

open MLKEM

/-- For each parameter set: the SHA-256 of NIST's whole known-answer file, and the
`nistkat-sha256` of its first test case. -/
def kyberKATHashes : List (ParamSet × String × String) := [
  (Kyber.kyber512,  "e9c2bd37133fcb40772f81559f14b1f58dccd1c816701be9ba6214d43baf4547",
                    "bb0481d3325d828817900b709d23917cefbc10026fc857f098979451f67bb0ca"),
  (Kyber.kyber768,  "a1e122cad3c24bc51622e4c242d8b8acbcd3f618fee4220400605ca8f9ea02c2",
                    "89e82a5bf2d4ddb2c6444e10409e6d9ca65dafbca67d1a0db2c9b54920a29172"),
  (Kyber.kyber1024, "89248f2f33f7f4f7051729111f3049c409a933ec904aedadf035f30fa5646cd5",
                    "5afcf2a568ad32d49b55105b032af1850f03f3888ff9e2a72f4059c58e968f60")]

/-- Upper-case hex, as `fprintBstr` in `PQCgenKAT_kem.c` prints it. -/
def hexUpper (b : ByteArray) : String := (Hex.encode b).toUpper

/-- The 100 test cases of NIST's known-answer file for `p`, each as the text that
`PQCgenKAT_kem.c` writes for it (without the blank line that follows), and the
number of cases in which decapsulation did not return the encapsulated key. -/
def kyberKATCases (p : ParamSet) : Array String × Nat := Id.run do
  let mut master := NistDRBG.DRBG.init (ByteArray.mk ((Array.range 48).map (·.toUInt8)))
  let mut cases := #[]
  let mut failures := 0
  for count in [0:100] do
    let (master', seed) := master.generate 48
    master := master'
    let rng := NistDRBG.DRBG.init seed
    let (rng, d) := rng.generate 32
    let (rng, z) := rng.generate 32
    let (_, m) := rng.generate 32
    let (pk, sk) := Kyber.keyGenInternal p d z
    let (ss, ct) := Kyber.encapsInternal p pk m
    if Kyber.decapsInternal p sk ct != ss then failures := failures + 1
    cases := cases.push s!"count = {count}\nseed = {hexUpper seed}\npk = {hexUpper pk}\n\
      sk = {hexUpper sk}\nct = {hexUpper ct}\nss = {hexUpper ss}\n"
  return (cases, failures)

def kyberTests : TestM Unit := do
  suite "Test support: SHA-256, AES-256, NIST's KAT generator" do
    checkBytes "SHA-256(\"\")" (SHA256.sha256 ByteArray.empty)
      (Hex.decode! "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")
    checkBytes "SHA-256(\"abc\")" (SHA256.sha256 "abc".toUTF8)
      (Hex.decode! "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
    checkBytes "SHA-256, two blocks (FIPS 180-4 example)"
      (SHA256.sha256 "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8)
      (Hex.decode! "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")
    check "SHA-256 constants: K₀, K₆₃ and H₀⁽⁰⁾ computed from the primes"
      (SHA256.K[0]! == 0x428a2f98 && SHA256.K[63]! == 0xc67178f2 && SHA256.H0[0]! == 0x6a09e667)
    check "AES S-box: S(00) = 63, S(53) = ed (FIPS 197, §5.1.1)"
      (AES.sbox[0]! == 0x63 && AES.sbox[0x53]! == 0xed)
    checkBytes "AES-256 (FIPS 197, Appendix C.3)"
      (AES.encryptBlock (ByteArray.mk ((Array.range 32).map (·.toUInt8)))
        (Hex.decode! "00112233445566778899aabbccddeeff"))
      (Hex.decode! "8ea2b7ca516745bfeafc49904b496089")
    let master := NistDRBG.DRBG.init (ByteArray.mk ((Array.range 48).map (·.toUInt8)))
    checkBytes "the first KAT seed (count = 0)" (master.generate 48).2
      (Hex.decode! "061550234d158c5ec95595fe04ef7a25767f2e24cc2bc479d09d86dc9abcfde7056a8c266f9ef97ed08541dbd2e1ffa1")

  suite "CRYSTALS-Kyber round 3: NIST known-answer files (3 × 100 cases)" do
    for (p, fileHash, firstCaseHash) in kyberKATHashes do
      let (cases, failures) := kyberKATCases p
      -- The file: a header line, a blank line, then each case followed by a blank line.
      let file := cases.foldl (fun acc c => acc ++ c ++ "\n") s!"# {p.name}\n\n"
      check s!"{p.name}: decapsulation recovers the key in all 100 cases" (failures == 0) s!"{failures} failed"
      checkBytes s!"{p.name}: SHA-256 of NIST's PQCkemKAT_{p.dkLen}.rsp" (SHA256.sha256 file.toUTF8)
        (Hex.decode! fileHash)
      checkBytes s!"{p.name}: SHA-256 of its first case (nistkat-sha256)" (SHA256.sha256 cases[0]!.toUTF8)
        (Hex.decode! firstCaseHash)

  suite "CRYSTALS-Kyber round 3: behaviour" do
    for p in Kyber.allParamSets do
      let (d, z, m) := (testBytes s!"d {p.name}" 32, testBytes s!"z {p.name}" 32, testBytes s!"m {p.name}" 32)
      let (pk, sk) := Kyber.keyGenInternal p d z
      let (K, c) := Kyber.encapsInternal p pk m
      check s!"|pk|, |sk|, |c|, |K| as for ML-KEM  [{p.name}]"
        (pk.size == p.ekLen && sk.size == p.dkLen && c.size == p.ctLen && K.size == 32)
      checkBytes s!"Dec(sk, Enc(pk)) = K  [{p.name}]" (Kyber.decapsInternal p sk c) K
      let c' := c.set! 0 (c[0]! ^^^ 1)
      checkBytes s!"tampered c gives KDF(z ‖ H(c'))  [{p.name}]" (Kyber.decapsInternal p sk c')
        (Kyber.KDF (z ++ H c'))
      -- Kyber is not ML-KEM: G(d) instead of G(d ‖ k), and a different transform.
      let mlkemParams := (allParamSets.find? (·.k == p.k)).get!
      let (ekML, _) := keyGenInternal mlkemParams d z
      check s!"the same d gives a different public key than ML-KEM  [{p.name}]" (pk != ekML)
      let (KML, cML) := encapsInternal mlkemParams pk m
      check s!"the same pk and m give a different c and K than ML-KEM  [{p.name}]" (c != cML && K != KML)
      check s!"Kyber's sk embeds pk, H(pk) and z like ML-KEM's dk  [{p.name}]"
        (sk.extract (384 * p.k) (768 * p.k + 32) == pk && sk.extract (768 * p.k + 32) (768 * p.k + 64) == H pk
          && sk.extract (768 * p.k + 64) (768 * p.k + 96) == z)
      check s!"decaps rejects a ciphertext of the wrong length  [{p.name}]"
        (Kyber.decaps p sk (c.push 0) matches .error _)
      let (pk, sk) ← Kyber.keyGen p
      let (K, c) ← Kyber.encaps p pk
      check s!"Dec(sk, Enc(pk)) = K with fresh randomness  [{p.name}]"
        (match Kyber.decaps p sk c with | .ok K' => K' == K | .error _ => false)

end Tests
