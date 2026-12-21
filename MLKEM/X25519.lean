/-!
# X25519 (RFC 7748, §5)

Diffie–Hellman on Curve25519, the Montgomery curve `v² = u³ + 486662·u² + u` over
`GF(p)` with `p = 2^255 − 19`. Only `u`-coordinates are used: the scalar
multiplication `k · u` is computed with the Montgomery ladder, exactly as in the
pseudocode of RFC 7748, §5.

Elements of `GF(p)` are Lean's `Fin p`, whose `+`, `−`, `*` and `^` are already
reduced modulo `p` (as for `Z_q` in `MLKEM.Field`).
-/

namespace MLKEM.X25519

/-- The field prime `p = 2^255 − 19`. -/
def p : Nat := 2 ^ 255 - 19

instance : NeZero p := ⟨by decide⟩

/-- The field `GF(p)`. -/
abbrev F := Fin p

/-- Scalars and `u`-coordinates have `bits = 255` bits. -/
def bits : Nat := 255

/-- `a24 = (486662 − 2) / 4 = 121665`, the ladder's curve constant. -/
def a24 : F := 121665

/-- `decodeLittleEndian`: the byte string `b` read as a little-endian integer. -/
def decodeLittleEndian (b : ByteArray) : Nat :=
  (List.range b.size).foldl (fun acc i => acc + b[i]!.toNat * 2 ^ (8 * i)) 0

/-- `decodeUCoordinate(u, 255)`: the most significant bit of the last byte is
ignored. A non-canonical value (`≥ p`) is accepted and reduced modulo `p`. -/
def decodeUCoordinate (u : ByteArray) : F :=
  Fin.ofNat p (decodeLittleEndian u % 2 ^ bits)

/-- `encodeUCoordinate(u, 255)`: 32 bytes, little-endian. -/
def encodeUCoordinate (u : F) : ByteArray :=
  ByteArray.mk ((Array.range 32).map fun i => (u.val / 2 ^ (8 * i) % 256).toUInt8)

/-- `decodeScalar25519(k)`: clear the three lowest bits (a multiple of the cofactor
8), clear bit 255 and set bit 254. -/
def decodeScalar25519 (k : ByteArray) : Nat :=
  let k := k.set! 0 (k[0]! &&& 248)
  let k := k.set! 31 ((k[31]! &&& 127) ||| 64)
  decodeLittleEndian k

/-- `cswap(swap, a, b)`: exchange `a` and `b` if `swap` is set. (Real
implementations do this in constant time; this one does not.) -/
def cswap (swap : Bool) (a b : F) : F × F :=
  if swap then (b, a) else (a, b)

/-- The Montgomery ladder of RFC 7748, §5: the `u`-coordinate of `k · u`. -/
def ladder (k : Nat) (u : F) : F := Id.run do
  let x₁ := u
  let mut x₂ : F := 1
  let mut z₂ : F := 0
  let mut x₃ : F := u
  let mut z₃ : F := 1
  let mut swap := false
  for i in [0:bits] do
    let t := bits - 1 - i                     -- t = bits−1 down to 0
    let kₜ := k.testBit t                     -- k_t = (k >> t) & 1
    swap := swap != kₜ                        -- swap ^= k_t
    (x₂, x₃) := cswap swap x₂ x₃
    (z₂, z₃) := cswap swap z₂ z₃
    swap := kₜ
    let A  := x₂ + z₂
    let AA := A ^ 2
    let B  := x₂ - z₂
    let BB := B ^ 2
    let E  := AA - BB
    let C  := x₃ + z₃
    let D  := x₃ - z₃
    let DA := D * A
    let CB := C * B
    x₃ := (DA + CB) ^ 2
    z₃ := x₁ * (DA - CB) ^ 2
    x₂ := AA * BB
    z₂ := E * (AA + a24 * E)
  (x₂, x₃) := cswap swap x₂ x₃
  (z₂, z₃) := cswap swap z₂ z₃
  return x₂ * z₂ ^ (p - 2)                    -- x₂ / z₂, inverting by Fermat's little theorem

/-- `X25519(k, u)`: scalar multiplication on 32-byte strings. -/
def x25519 (k u : ByteArray) : ByteArray :=
  encodeUCoordinate (ladder (decodeScalar25519 k) (decodeUCoordinate u))

/-- The base point `u = 9`, as 32 bytes. -/
def basePoint : ByteArray := ByteArray.mk (#[9] ++ Array.replicate 31 0)

/-- The public key `X25519(k, 9)` of the private key `k` (RFC 7748, §6.1). -/
def publicKey (k : ByteArray) : ByteArray := x25519 k basePoint

/-- Whether a shared secret is all zero, which happens exactly when the peer's
point has small order (RFC 7748, §6.1). Protocols such as TLS must reject it. -/
def isAllZero (b : ByteArray) : Bool := b.data.all (· == 0)

end MLKEM.X25519
