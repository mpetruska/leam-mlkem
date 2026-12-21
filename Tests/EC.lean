import Tests.Harness
import Tests.ECVectors

/-! # Tests for P-256 and P-384 (SEC 1, RFC 5903) -/

namespace Tests

open MLKEM MLKEM.EC

def ecTests : TestM Unit := suite "NIST P-256 and P-384 (SEC 1, RFC 5903)" do
  for (c, v) in [(EC.p256, ECVectors.p256), (EC.p384, ECVectors.p384)] do
    let G := Point.G c
    -- The group: G is on the curve and has order n.
    check s!"G is on the curve  [{c.name}]" G.onCurve
    check s!"n · G = O  [{c.name}]" (Point.smul c.n G == .infinity)
    check s!"(n + 1) · G = G  [{c.name}]" (Point.smul (c.n + 1) G == G)
    check s!"(n − 1) · G = −G  [{c.name}]" (Point.smul (c.n - 1) G == G.neg)
    let (a, b) := (ofOctets (testBytes s!"a {c.name}" c.len), ofOctets (testBytes s!"b {c.name}" c.len))
    check s!"a·G + b·G = (a + b)·G  [{c.name}]"
      (Point.add (Point.smul a G) (Point.smul b G) == Point.smul (a + b) G)
    check s!"2·(a·G) = (a·G) + (a·G)  [{c.name}]"
      (Point.double (Point.smul a G) == Point.add (Point.smul a G) (Point.smul a G))

    -- RFC 5903: public keys and the shared secret, computed from both ends.
    let (i, r) := (Hex.decode! v.i, Hex.decode! v.r)
    let gi := Hex.decode! ("04" ++ v.gix ++ v.giy)
    let gr := Hex.decode! ("04" ++ v.grx ++ v.gry)
    check s!"RFC 5903: g^i  [{c.name}]" (okWith (publicKey c i) (· == gi))
    check s!"RFC 5903: g^r  [{c.name}]" (okWith (publicKey c r) (· == gr))
    check s!"RFC 5903: initiator's shared secret = girx  [{c.name}]"
      (okWith (sharedSecret c i gr) (· == Hex.decode! v.girx))
    check s!"RFC 5903: responder's shared secret = girx  [{c.name}]"
      (okWith (sharedSecret c r gi) (· == Hex.decode! v.girx))
    check s!"RFC 5903: the full shared point is (girx, giry)  [{c.name}]"
      (okWith (decodePoint c gr) fun R =>
        encodePoint (Point.smul (ofOctets i) R) == Hex.decode! ("04" ++ v.girx ++ v.giry))

    -- Public-key validation rejects everything but valid uncompressed points.
    let isError : Except String (Point c) → Bool := fun r => r matches .error _
    check s!"decodes a valid point  [{c.name}]" (!isError (decodePoint c gi))
    check s!"rejects the compressed form (02 ‖ x)  [{c.name}]"
      (isError (decodePoint c (ByteArray.mk #[2] ++ gi.extract 1 (1 + c.len))))
    check s!"rejects a wrong prefix byte  [{c.name}]" (isError (decodePoint c (gi.set! 0 3)))
    check s!"rejects the point at infinity (00)  [{c.name}]" (isError (decodePoint c (ByteArray.mk #[0])))
    check s!"rejects a point of the wrong length  [{c.name}]" (isError (decodePoint c (gi.push 0)))
    check s!"rejects a point off the curve  [{c.name}]" (isError (decodePoint c (gi.set! (gi.size - 1) (gi[gi.size - 1]! ^^^ 1))))
    -- Coordinates must be canonical (less than p). For a point with a small x, the
    -- value x + p still fits in `len` bytes and stands for the same field element:
    -- the point must be accepted with x and rejected with x + p. (p ≡ 3 mod 4 for
    -- both curves, so a square r has the square root r^((p+1)/4).)
    let enc (x y : Nat) := ByteArray.mk #[4] ++ toOctets x c.len ++ toOctets y c.len
    let smallX := (List.range 100).findSome? fun x =>
      let X : Fin c.p := Fin.ofNat c.p x
      let Y := (X ^ 3 + Point.a * X + Fin.ofNat c.p c.b) ^ ((c.p + 1) / 4)
      if (Point.affine X Y).onCurve then some (x, Y.val) else none
    match smallX with
    | none => check s!"a point with x < 100 exists  [{c.name}]" false
    | some (x, y) =>
      check s!"accepts the point with x = {x}  [{c.name}]" (!isError (decodePoint c (enc x y)))
      check s!"rejects the same point with x + p in place of x  [{c.name}]" (isError (decodePoint c (enc (x + c.p) y)))
    -- No point is at hand whose y + p fits in `len` bytes (y would need to be tiny),
    -- so check instead that y = p is refused by the range check itself.
    check s!"rejects y = p as out of range  [{c.name}]"
      (match decodePoint c (enc (ofOctets (gi.extract 1 (1 + c.len))) c.p) with
       | .error e => e.endsWith "out of range"
       | .ok _ => false)

    -- Private keys must lie in [1, n − 1].
    check s!"private key 0 is rejected  [{c.name}]" (privateScalar c (toOctets 0 c.len) matches .error _)
    check s!"private key n is rejected  [{c.name}]" (privateScalar c (toOctets c.n c.len) matches .error _)
    check s!"private key n − 1 is accepted  [{c.name}]" (privateScalar c (toOctets (c.n - 1) c.len) matches .ok _)
    check s!"a private key of the wrong length is rejected  [{c.name}]"
      (privateScalar c (ByteArray.mk #[1]) matches .error _)

    -- FIPS 186-5 A.2.1 key generation: d = (c mod (n − 1)) + 1.
    let (sk0, pk0) := keyPairFromSeed c (ByteArray.mk (Array.replicate c.seedLen 0))
    check s!"an all-zero seed gives d = 1 and Q = G  [{c.name}]" (ofOctets sk0 == 1 && pk0 == encodePoint G)
    let (skF, pkF) := keyPairFromSeed c (ByteArray.mk (Array.replicate c.seedLen 0xff))
    check s!"an all-ones seed gives a valid key pair  [{c.name}]"
      (privateScalar c skF matches .ok _ && okWith (publicKey c skF) (· == pkF))
    let (skA, pkA) := keyPairFromSeed c (testBytes s!"A {c.name}" c.seedLen)
    let (skB, pkB) := keyPairFromSeed c (testBytes s!"B {c.name}" c.seedLen)
    check s!"ECDH agrees from both ends with generated keys  [{c.name}]"
      (match sharedSecret c skA pkB, sharedSecret c skB pkA with
       | .ok s₁, .ok s₂ => s₁ == s₂ && s₁.size == c.len
       | _, _ => false)

end Tests
