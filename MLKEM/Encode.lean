import MLKEM.Field

/-!
# Conversion, compression and encoding (FIPS 203, §4.2.1)

* `bitsToBytes`, `bytesToBits` - Algorithms 3 and 4.
* `compress`, `decompress` - the maps `Compress_d` and `Decompress_d`.
* `byteEncode`, `byteDecode` - Algorithms 5 and 6.

Bit strings are `Array Bool`; integer arrays `F ∈ Z_m^256` are `Vector Nat 256`.
-/

namespace MLKEM

/-- **Algorithm 3** `BitsToBytes(b)`: pack a bit array of length `8ℓ` into `ℓ`
bytes, least significant bit first. -/
def bitsToBytes (b : Array Bool) : ByteArray := Id.run do
  let ℓ     := b.size / 8
  let mut B := Array.replicate ℓ 0
  for i in [0:8 * ℓ] do
    -- B[⌊i/8⌋] ← B[⌊i/8⌋] + b[i] · 2^(i mod 8)
    B := B.set! (i / 8) (B[i / 8]! + (if b[i]! then 1 else 0) * 2 ^ (i % 8))
  return ByteArray.mk (B.map Nat.toUInt8)

/-- **Algorithm 4** `BytesToBits(B)`: unpack `ℓ` bytes into `8ℓ` bits,
least significant bit first. -/
def bytesToBits (B : ByteArray) : Array Bool := Id.run do
  let mut C := B.data.map UInt8.toNat
  let mut b := Array.replicate (8 * B.size) false
  for i in [0:B.size] do
    for j in [0:8] do
      b := b.set! (8 * i + j) (C[i]! % 2 == 1)   -- b[8i + j] ← C[i] mod 2
      C := C.set! i (C[i]! / 2)                  -- C[i] ← C[i] / 2
  return b

/-- `Compress_d : Z_q → Z_{2^d}`, `x ↦ ⌈(2^d / q) · x⌋ mod 2^d` (FIPS 203, eq. 4.7).

Rounding to the nearest integer (ties up) is computed exactly with integers:
`⌈a/b⌋ = ⌊(2a + b) / 2b⌋`, here with `a = 2^d·x` and `b = q`. -/
def compress (d : Nat) (x : Zq) : Nat :=
  ((2 ^ (d + 1) * x.val + q) / (2 * q)) % 2 ^ d

/-- `Decompress_d : Z_{2^d} → Z_q`, `y ↦ ⌈(q / 2^d) · y⌋` (FIPS 203, eq. 4.8). -/
def decompress (d : Nat) (y : Nat) : Zq :=
  Zq.ofNat ((2 * q * y + 2 ^ d) / 2 ^ (d + 1))

/-- The modulus `m` of the integers handled by `ByteEncode_d` / `ByteDecode_d`:
`m = 2^d` for `d < 12` and `m = q` for `d = 12`. -/
def encodeModulus (d : Nat) : Nat := if d < 12 then 2 ^ d else q

/-- **Algorithm 5** `ByteEncode_d(F)`: encode 256 `d`-bit integers into `32·d` bytes. -/
def byteEncode (d : Nat) (F : Vector Nat 256) : ByteArray := Id.run do
  let mut b := Array.replicate (256 * d) false
  for i in [0:256] do
    let mut a := F[i]! % encodeModulus d           -- a ← F[i] ∈ Z_m
    for j in [0:d] do
      b := b.set! (i * d + j) (a % 2 == 1)         -- b[i·d + j] ← a mod 2
      a := a / 2                                   -- a ← (a − b[i·d + j]) / 2
  return bitsToBytes b

/-- **Algorithm 6** `ByteDecode_d(B)`: decode `32·d` bytes into 256 integers modulo `m`.
For `d = 12` the result is reduced modulo `q`. -/
def byteDecode (d : Nat) (B : ByteArray) : Vector Nat 256 := Id.run do
  let b     := bytesToBits B
  let mut F := Vector.replicate 256 0
  for i in [0:256] do
    let mut x := 0
    for j in [0:d] do
      if b[i * d + j]! then x := x + 2 ^ j         -- Σ_j b[i·d + j] · 2^j
    F := F.set! i (x % encodeModulus d)
  return F

end MLKEM
