import Tests.Harness
import Tests.KeccakVectors

/-! # Tests for SHA-3, SHAKE and the incremental XOF -/

namespace Tests

open MLKEM MLKEM.Keccak Tests.KeccakVectors

def keccakTests : TestM Unit := suite "SHA-3 / SHAKE (FIPS 202)" do
  for v in vectors do
    let m := message v.len
    checkBytes s!"SHA3-256, {v.len} bytes" (sha3_256 m) (Hex.decode! v.sha3_256)
    checkBytes s!"SHA3-512, {v.len} bytes" (sha3_512 m) (Hex.decode! v.sha3_512)
    checkBytes s!"SHAKE128, {v.len} bytes" (shake128 m 32) (Hex.decode! v.shake128_32)
    checkBytes s!"SHAKE256, {v.len} bytes" (shake256 m 64) (Hex.decode! v.shake256_64)
  checkBytes "SHA3-256(\"abc\")" (sha3_256 "abc".toUTF8) (Hex.decode! sha3_256_abc)
  checkBytes "SHA3-512(\"abc\")" (sha3_512 "abc".toUTF8) (Hex.decode! sha3_512_abc)
  checkBytes "SHAKE128, 400-byte output" (shake128 (message 5) 400) (Hex.decode! shake128Long)
  checkBytes "SHAKE256, 300-byte output" (shake256 (message 5) 300) (Hex.decode! shake256Long)

  -- The incremental interface used by SampleNTT: absorbing in pieces and
  -- squeezing 3 bytes at a time must give the same stream as one-shot SHAKE128.
  let m := message 200
  let mut ctx := XOF.absorb (XOF.absorb XOF.init (m.extract 0 50)) (m.extract 50 200)
  let mut stream := ByteArray.empty
  for _ in [0:200] do
    let (ctx', C) := XOF.squeeze ctx 3
    ctx := ctx'
    stream := stream ++ C
  checkBytes "XOF: chunked absorb + 3-byte squeezes = SHAKE128" stream (shake128 m 600)

  -- The FIPS 203 wrappers.
  let s := testBytes "seed" 32
  checkBytes "H = SHA3-256" (H s) (sha3_256 s)
  checkBytes "J = SHAKE256 with 32-byte output" (J s) (shake256 s 32)
  let (a, b) := G s
  checkBytes "G = SHA3-512 split in halves" (a ++ b) (sha3_512 s)
  checkBytes "PRF_2 = SHAKE256(s ‖ b), 128 bytes" (PRF 2 s 7) (shake256 (s.push 7) 128)
  check "PRF_3 output length is 192 bytes" ((PRF 3 s 0).size == 192)

end Tests
