/-!
# SHA-256 (FIPS 180-4), for the tests

Only the tests need SHA-256: the published fingerprints of NIST's round-3 Kyber
known-answer files are SHA-256 hashes (see `Tests.Kyber`). Function names follow
RFC 6234 (`BSIG0` = `Σ₀`, `SSIG0` = `σ₀`, ...).

As in `MLKEM.Keccak`, the constants are computed from their definitions rather
than typed in: the round constants `K` are the first 32 bits of the fractional
parts of the cube roots of the first 64 primes, and the initial hash value `H⁽⁰⁾`
the same for the square roots of the first 8 primes (FIPS 180-4, §4.2.2 and §5.3.3).
-/

namespace Tests.SHA256

/-- The largest `r` with `r ^ k ≤ x`, found bit by bit from the top. -/
def iroot (k x : Nat) : Nat := Id.run do
  let mut r := 0
  for i in (List.range (x.log2 / k + 1)).reverse do
    if (r + 2 ^ i) ^ k ≤ x then r := r + 2 ^ i
  return r

/-- The first `count` primes, by trial division. -/
def firstPrimes (count : Nat) : List Nat :=
  ((List.range 1000).filter fun m => m ≥ 2 && (List.range' 2 (m - 2)).all (m % · != 0)).take count

/-- `K₀ … K₆₃`: `⌊frac(∛p) · 2³²⌋ = ⌊∛(p · 2⁹⁶)⌋ mod 2³²` for the first 64 primes. -/
def K : Array UInt32 :=
  (firstPrimes 64).toArray.map fun p => (iroot 3 (p * 2 ^ 96) % 2 ^ 32).toUInt32

/-- `H⁽⁰⁾`: `⌊frac(√p) · 2³²⌋ = ⌊√(p · 2⁶⁴)⌋ mod 2³²` for the first 8 primes. -/
def H0 : Array UInt32 :=
  (firstPrimes 8).toArray.map fun p => (iroot 2 (p * 2 ^ 64) % 2 ^ 32).toUInt32

def rotr (x : UInt32) (n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32 - n))
def ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
def maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def bsig0 (x : UInt32) : UInt32 := rotr x 2 ^^^ rotr x 13 ^^^ rotr x 22
def bsig1 (x : UInt32) : UInt32 := rotr x 6 ^^^ rotr x 11 ^^^ rotr x 25
def ssig0 (x : UInt32) : UInt32 := rotr x 7 ^^^ rotr x 18 ^^^ (x >>> 3)
def ssig1 (x : UInt32) : UInt32 := rotr x 17 ^^^ rotr x 19 ^^^ (x >>> 10)

/-- The big-endian 32-bit word at byte offset `i`. -/
def word (b : ByteArray) (i : Nat) : UInt32 :=
  (b[i]!.toUInt32 <<< 24) ||| (b[i + 1]!.toUInt32 <<< 16) ||| (b[i + 2]!.toUInt32 <<< 8) ||| b[i + 3]!.toUInt32

/-- Padding (§5.1.1): append `0x80`, zeros, and the message length in bits as a
64-bit big-endian integer, to a multiple of 64 bytes. -/
def pad (msg : ByteArray) : ByteArray := Id.run do
  let mut b := msg.push 0x80
  while b.size % 64 != 56 do
    b := b.push 0
  let bits := 8 * msg.size
  for i in [0:8] do
    b := b.push (bits >>> (8 * (7 - i))).toUInt8
  return b

/-- Process one 64-byte block at offset `off` (§6.2.2). -/
def compress (H : Array UInt32) (block : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut W : Array UInt32 := #[]
  for t in [0:16] do
    W := W.push (word block (off + 4 * t))
  for t in [16:64] do
    W := W.push (ssig1 W[t - 2]! + W[t - 7]! + ssig0 W[t - 15]! + W[t - 16]!)
  let mut a := H[0]!
  let mut b := H[1]!
  let mut c := H[2]!
  let mut d := H[3]!
  let mut e := H[4]!
  let mut f := H[5]!
  let mut g := H[6]!
  let mut h := H[7]!
  for t in [0:64] do
    let T₁ := h + bsig1 e + ch e f g + K[t]! + W[t]!
    let T₂ := bsig0 a + maj a b c
    h := g
    g := f
    f := e
    e := d + T₁
    d := c
    c := b
    b := a
    a := T₁ + T₂
  return #[H[0]! + a, H[1]! + b, H[2]! + c, H[3]! + d, H[4]! + e, H[5]! + f, H[6]! + g, H[7]! + h]

/-- `SHA-256(msg)`, 32 bytes. -/
def sha256 (msg : ByteArray) : ByteArray := Id.run do
  let b := pad msg
  let mut H := H0
  for i in [0:b.size / 64] do
    H := compress H b (64 * i)
  let mut out := ByteArray.empty
  for w in H do
    for j in [0:4] do
      out := out.push (w >>> (8 * (3 - j).toUInt32)).toUInt8
  return out

end Tests.SHA256
