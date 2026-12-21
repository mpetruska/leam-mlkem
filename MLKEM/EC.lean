/-!
# Elliptic-curve Diffie–Hellman over NIST P-256 and P-384

The prime curves `y² = x³ − 3x + b` over `GF(p)` of NIST SP 800-186, called
secp256r1 and secp384r1 in SEC 2 (TLS's names). This file gives point
arithmetic, the point encoding of SEC 1, public-key validation, key-pair
generation (FIPS 186-5) and the ECDH primitive (SEC 1, §3.3.1).

Points are kept in affine coordinates `(x, y)`, plus the point at infinity `O`,
the group's identity. Every addition or doubling divides once, and division
inverts by Fermat's little theorem (`a⁻¹ = a^(p−2)`). That is slow compared with
projective coordinates, but each formula is the textbook one.

References: SEC 1 v2.0 ("Elliptic Curve Cryptography", 2009); NIST SP 800-186
(curve parameters); FIPS 186-5, Appendix A.2.1 (key pairs); NIST SP 800-56A
Rev. 3, §5.6.2.3.4 (public-key validation).
-/

namespace MLKEM.EC

/-- A short Weierstrass curve `y² = x³ − 3x + b` over `GF(p)`, with base point
`G = (Gx, Gy)` of prime order `n`. Field elements and scalars are encoded in
`len` bytes. -/
structure Curve where
  name : String
  p    : Nat
  b    : Nat
  Gx   : Nat
  Gy   : Nat
  n    : Nat
  len  : Nat
  p_pos : p > 0 := by decide

instance (c : Curve) : NeZero c.p := ⟨Nat.pos_iff_ne_zero.mp c.p_pos⟩

/-- NIST P-256 (secp256r1). -/
def p256 : Curve where
  name := "P-256"
  p    := 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
  b    := 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
  Gx   := 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
  Gy   := 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
  n    := 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
  len  := 32

/-- NIST P-384 (secp384r1). -/
def p384 : Curve where
  name := "P-384"
  p    := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFFFF0000000000000000FFFFFFFF
  b    := 0xB3312FA7E23EE7E4988E056BE3F82D19181D9C6EFE8141120314088F5013875AC656398D8A2ED19D2A85C8EDD3EC2AEF
  Gx   := 0xAA87CA22BE8B05378EB1C71EF320AD746E1D3B628BA79B9859F741E082542A385502F25DBF55296C3A545E3872760AB7
  Gy   := 0x3617DE4A96262C6F5D9E98BF9292DC29F8F41DBD289A147CE9DA3113B5F0B8C00A60B1CE1D7E819D7A431D7C90EA0E5F
  n    := 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFC7634D81F4372DDF581A0DB248B0A77AECEC196ACCC52973
  len  := 48

/-! ## Points and the group law -/

/-- A point of the curve `c`: the point at infinity, or an affine point `(x, y)`. -/
inductive Point (c : Curve) where
  | infinity
  | affine (x y : Fin c.p)
  deriving BEq, Inhabited

namespace Point

variable {c : Curve}

/-- The curve coefficient `a = −3`. -/
def a : Fin c.p := -3

/-- `z⁻¹ = z^(p−2)` (Fermat's little theorem; `p` is prime). -/
def inv (z : Fin c.p) : Fin c.p := z ^ (c.p - 2)

/-- The base point `G`. -/
def G (c : Curve) : Point c := .affine (Fin.ofNat c.p c.Gx) (Fin.ofNat c.p c.Gy)

/-- Whether `P` satisfies the curve equation `y² = x³ + a·x + b`. -/
def onCurve : Point c → Bool
  | .infinity   => true
  | .affine x y => y ^ 2 == x ^ 3 + a * x + Fin.ofNat c.p c.b

/-- `−P`: reflect in the x-axis. -/
def neg : Point c → Point c
  | .infinity   => .infinity
  | .affine x y => .affine x (-y)

/-- `2P`: the tangent at `P` has slope `s = (3x² + a) / 2y`. -/
def double : Point c → Point c
  | .infinity   => .infinity
  | .affine x y =>
    if y == 0 then .infinity                  -- vertical tangent
    else
      let s  := (3 * x ^ 2 + a) * inv (2 * y)
      let x₃ := s ^ 2 - 2 * x
      let y₃ := s * (x - x₃) - y
      .affine x₃ y₃

/-- `P + Q`: the chord through `P` and `Q` has slope `s = (y₂ − y₁) / (x₂ − x₁)`. -/
def add : Point c → Point c → Point c
  | .infinity, Q => Q
  | P, .infinity => P
  | P@(.affine x₁ y₁), .affine x₂ y₂ =>
    if x₁ == x₂ then
      if y₁ == y₂ then double P else .infinity  -- P = Q, or P = −Q
    else
      let s  := (y₂ - y₁) * inv (x₂ - x₁)
      let x₃ := s ^ 2 - x₁ - x₂
      let y₃ := s * (x₁ - x₃) - y₁
      .affine x₃ y₃

/-- `k · P`, by double-and-add from the most significant bit of `k`. -/
def smul (k : Nat) (P : Point c) : Point c := Id.run do
  let mut R : Point c := .infinity
  for i in (List.range (Nat.log2 k + 1)).reverse do
    R := double R
    if k.testBit i then R := add R P
  return R

end Point

/-! ## Encodings (SEC 1, §2.3) -/

/-- Integer-to-Octet-String (SEC 1, §2.3.7): `x` as `len` big-endian bytes. -/
def toOctets (x len : Nat) : ByteArray :=
  ByteArray.mk ((Array.range len).map fun i => (x / 2 ^ (8 * (len - 1 - i)) % 256).toUInt8)

/-- Octet-String-to-Integer (SEC 1, §2.3.8): big-endian bytes as an integer. -/
def ofOctets (b : ByteArray) : Nat :=
  b.foldl (fun acc byte => acc * 256 + byte.toNat) 0

/-- Elliptic-Curve-Point-to-Octet-String (SEC 1, §2.3.3), uncompressed form:
`04 ‖ x ‖ y` for an affine point, and the single byte `00` for `O`. -/
def encodePoint {c : Curve} : Point c → ByteArray
  | .infinity   => ByteArray.mk #[0]
  | .affine x y => ByteArray.mk #[4] ++ toOctets x.val c.len ++ toOctets y.val c.len

/-- Decode an uncompressed point and validate it as a public key, as TLS 1.3
requires (RFC 9846, §4.3.8.2; NIST SP 800-56A, §5.6.2.3.4): it must not be the
point at infinity, both coordinates must lie in `[0, p − 1]`, and the point must
be on the curve. (Both curves have prime order, so no subgroup check is needed.) -/
def decodePoint (c : Curve) (b : ByteArray) : Except String (Point c) := do
  if b.size != 1 + 2 * c.len || b[0]! != 4 then
    throw s!"{c.name}: not an uncompressed point (04 ‖ x ‖ y, {1 + 2 * c.len} bytes)"
  let x := ofOctets (b.extract 1 (1 + c.len))
  let y := ofOctets (b.extract (1 + c.len) b.size)
  if x ≥ c.p || y ≥ c.p then
    throw s!"{c.name}: point coordinate out of range"
  let P : Point c := .affine (Fin.ofNat c.p x) (Fin.ofNat c.p y)
  if !P.onCurve then
    throw s!"{c.name}: point is not on the curve"
  return P

/-! ## Keys and ECDH -/

/-- Bytes of randomness for one key pair: `len + 8` (64 extra bits). -/
def Curve.seedLen (c : Curve) : Nat := c.len + 8

/-- Key-pair generation using extra random bits (FIPS 186-5, Appendix A.2.1):
read the `len + 8` random bytes as an integer `c`, then `d = (c mod (n − 1)) + 1`
and `Q = d · G`. The extra 64 bits make `d` almost uniform in `[1, n − 1]`.
Returns the private key `d` (`len` bytes) and the encoded public key `Q`. -/
def keyPairFromSeed (c : Curve) (seed : ByteArray) : ByteArray × ByteArray :=
  let d := ofOctets seed % (c.n - 1) + 1
  (toOctets d c.len, encodePoint (Point.smul d (Point.G c)))

/-- The private scalar `d` of an encoded private key; it must lie in `[1, n − 1]`. -/
def privateScalar (c : Curve) (sk : ByteArray) : Except String Nat := do
  if sk.size != c.len then
    throw s!"{c.name}: private key has length {sk.size}, expected {c.len}"
  let d := ofOctets sk
  if d == 0 || d ≥ c.n then
    throw s!"{c.name}: private key is not in [1, n − 1]"
  return d

/-- The encoded public key `Q = d · G` of a private key `d`. -/
def publicKey (c : Curve) (sk : ByteArray) : Except String ByteArray := do
  return encodePoint (Point.smul (← privateScalar c sk) (Point.G c))

/-- The ECDH primitive (SEC 1, §3.3.1): validate the peer's public key `Q`,
compute `P = d · Q`, fail if `P = O`, and return the x-coordinate of `P` as `len`
bytes (the form TLS uses, RFC 9846 §7.4.2). -/
def sharedSecret (c : Curve) (sk peer : ByteArray) : Except String ByteArray := do
  let d ← privateScalar c sk
  let Q ← decodePoint c peer
  match Point.smul d Q with
  | .infinity   => throw s!"{c.name}: shared point is the point at infinity"
  | .affine x _ => return toOctets x.val c.len

end MLKEM.EC
