import Tests.Harness

/-! # Tests for bit/byte conversion, compression and encoding (FIPS 203, §4.2.1) -/

namespace Tests

open MLKEM

/-- A pseudorandom vector of 256 integers in `[0, m)`. -/
def testInts (label : String) (m : Nat) : Vector Nat 256 :=
  let B := testBytes label 512
  Vector.ofFn fun i => (B[2 * i.val]!.toNat + 256 * B[2 * i.val + 1]!.toNat) % m

/-- The distance between `a` and `b` in `Z_q`, i.e. `|a − b mod± q|`. -/
def zqDist (a b : Zq) : Nat :=
  let d := (a - b).val
  min d (q - d)

def encodeTests : TestM Unit := suite "Encoding and compression (§4.2.1)" do
  -- Algorithms 3 and 4 are mutually inverse.
  let B := testBytes "bits" 100
  checkBytes "BitsToBytes ∘ BytesToBits = id" (bitsToBytes (bytesToBits B)) B
  check "BytesToBits is least-significant-bit first"
    (bytesToBits (ByteArray.mk #[0x01, 0x80]) ==
      #[true, false, false, false, false, false, false, false,
        false, false, false, false, false, false, false, true])

  -- ByteDecode_d ∘ ByteEncode_d = id, and ByteEncode_d ∘ ByteDecode_d = id for d < 12.
  for d in [1:13] do
    let F := testInts s!"F{d}" (encodeModulus d)
    let enc := byteEncode d F
    check s!"ByteEncode_{d} output has 32·d bytes" (enc.size == 32 * d)
    check s!"ByteDecode_{d} ∘ ByteEncode_{d} = id" (byteDecode d enc == F)
    if d < 12 then
      let B := testBytes s!"B{d}" (32 * d)
      checkBytes s!"ByteEncode_{d} ∘ ByteDecode_{d} = id" (byteEncode d (byteDecode d B)) B
  -- ByteDecode_12 reduces modulo q: the 12-bit value 4095 decodes to 4095 mod q = 766.
  check "ByteDecode_12 reduces modulo q"
    ((byteDecode 12 (ByteArray.mk (Array.replicate 384 0xFF)))[0]! == 4095 % q)

  -- Compression: exhaustively over Z_q, for every d used by ML-KEM.
  for d in [1, 4, 5, 10, 11] do
    -- |Decompress_d(Compress_d(x)) − x mod± q| ≤ ⌈q / 2^(d+1)⌋. FIPS 203 (§4.2.1) says this
    -- only in words; the bound is eq. (2) of the Kyber specification v3.02, §1.1.
    let bound := (q + 2 ^ (d + 1) / 2) / 2 ^ (d + 1)
    let mut worst := 0
    for x in [0:q] do
      let xz := Zq.ofNat x
      worst := max worst (zqDist (decompress d (compress d xz)) xz)
    check s!"Decompress_{d} ∘ Compress_{d} error ≤ {bound}" (worst ≤ bound) s!"max error {worst}"
    -- Compress_d(Decompress_d(y)) = y for every y ∈ Z_{2^d}.
    let mut allOk := true
    for y in [0:2 ^ d] do
      if compress d (decompress d y) != y then allOk := false
    check s!"Compress_{d} ∘ Decompress_{d} = id" allOk
  -- Spot values: Compress_1 rounds to the nearer of 0 and ⌈q/2⌋ = 1665.
  check "Compress_1(832) = 0" (compress 1 (Zq.ofNat 832) == 0)
  check "Compress_1(833) = 1" (compress 1 (Zq.ofNat 833) == 1)
  check "Compress_1(2496) = 1" (compress 1 (Zq.ofNat 2496) == 1)
  check "Compress_1(2497) = 0" (compress 1 (Zq.ofNat 2497) == 0)
  check "Decompress_1(1) = 1665" (decompress 1 1 == Zq.ofNat 1665)

end Tests
