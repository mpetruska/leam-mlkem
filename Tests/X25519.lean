import Tests.Harness
import Tests.ECVectors

/-! # Tests for X25519 (RFC 7748) -/

namespace Tests

open MLKEM Tests.ECVectors

def x25519Tests : TestM Unit := suite "X25519 (RFC 7748)" do
  for (k, u, out) in x25519Vectors do
    checkBytes s!"§5.2: X25519({k.take 8}…, {u.take 8}…)" (X25519.x25519 (Hex.decode! k) (Hex.decode! u))
      (Hex.decode! out)

  -- §5.2, iterated: k, u ← X25519(k, u), k, starting from k = u = 9.
  let mut k := X25519.basePoint
  let mut u := X25519.basePoint
  for i in [1:1001] do
    (k, u) := (X25519.x25519 k u, k)
    if i == 1 then checkBytes "§5.2: after one iteration" k (Hex.decode! x25519Iterated1)
  checkBytes "§5.2: after 1,000 iterations" k (Hex.decode! x25519Iterated1000)

  -- §6.1: Diffie–Hellman.
  let (a, b) := (Hex.decode! alicePrivate, Hex.decode! bobPrivate)
  checkBytes "§6.1: Alice's public key X25519(a, 9)" (X25519.publicKey a) (Hex.decode! alicePublic)
  checkBytes "§6.1: Bob's public key X25519(b, 9)" (X25519.publicKey b) (Hex.decode! bobPublic)
  checkBytes "§6.1: Alice computes K = X25519(a, X25519(b, 9))" (X25519.x25519 a (Hex.decode! bobPublic))
    (Hex.decode! sharedSecret)
  checkBytes "§6.1: Bob computes K = X25519(b, X25519(a, 9))" (X25519.x25519 b (Hex.decode! alicePublic))
    (Hex.decode! sharedSecret)

  -- Decoding rules of §5.
  let enc (n : Nat) := ByteArray.mk ((Array.range 32).map fun i => (n / 2 ^ (8 * i) % 256).toUInt8)
  checkBytes "a non-canonical u (p + 9) is reduced: same result as u = 9"
    (X25519.x25519 a (enc (X25519.p + 9))) (X25519.publicKey a)
  checkBytes "the top bit of u is ignored"
    (X25519.x25519 a (X25519.basePoint.set! 31 0x80)) (X25519.publicKey a)
  checkBytes "the scalar is clamped: its low 3 bits and top bit do not matter"
    (X25519.publicKey ((a.set! 0 (a[0]! ^^^ 7)).set! 31 (a[31]! ^^^ 0x80))) (X25519.publicKey a)

  -- Points of small order give the all-zero output, which TLS must reject (§6.1).
  for (name, low) in [("u = 0", enc 0), ("u = 1", enc 1)] do
    check s!"small-order point {name} gives the all-zero secret" (X25519.isAllZero (X25519.x25519 a low))
    check s!"small-order point {name} is rejected for TLS"
      (Hybrid.ECDHE.x25519.sharedSecret a low matches .error _)
  check "a private key of the wrong length is rejected for TLS"
    (Hybrid.ECDHE.x25519.sharedSecret (a.push 0) (Hex.decode! bobPublic) matches .error _)

end Tests
