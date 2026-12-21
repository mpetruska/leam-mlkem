import Tests.Harness
import Tests.ECVectors

/-!
# Tests for the TLS 1.3 hybrid groups (RFC 10024 and the obsolete Kyber drafts)

There are no official test vectors for these groups: each share and secret is the
concatenation of its components, and those are tested elsewhere (ML-KEM and
Kyber against NIST, X25519 and the NIST curves against RFCs). These tests check
the framing: sizes, which part comes first, and that each part equals what its
component computes on its own. Each RFC 10024 group is also run once around the
ECDH keys of RFC 7748 or RFC 5903, so that the ECDHE half of its secret must equal
the secret published there.
-/

namespace Tests

open MLKEM MLKEM.Hybrid

def hybridTests : TestM Unit := suite "TLS hybrid groups (RFC 10024, X25519Kyber768Draft00, ...)" do
  -- What RFC 10024 §4 and the drafts state: whether the KEM part comes first,
  -- and the sizes of the client share, the server share and the secret.
  let stated : List (Group × Bool × Nat × Nat × Nat) := [
    (x25519MLKEM768,           true,  1216, 1120, 64),
    (secP256r1MLKEM768,        false, 1249, 1153, 64),
    (secP384r1MLKEM1024,       false, 1665, 1665, 80),
    (x25519Kyber768Draft00,    false, 1216, 1120, 64),
    (secP256r1Kyber768Draft00, false, 1249, 1153, 64)]
  check "every group is covered" (stated.map (·.1.name) == allGroups.map (·.name))
  for (g, kemFirst, client, server, secret) in stated do
    check s!"sizes {client} / {server} / {secret}  [{g.name}]"
      (g.clientShareLen == client && g.serverShareLen == server && g.sharedSecretLen == secret)
    -- `ordered a b` puts the KEM part `a` and the ECDHE part `b` in the stated order.
    let ordered (a b : ByteArray) := if kemFirst then a ++ b else b ++ a
    let p := g.pq.params
    let keySeed := testBytes s!"key seed {g.name}" g.keySeedLen
    let encSeed := testBytes s!"encaps seed {g.name}" g.encapsSeedLen
    let (clientShare, dk) := g.keyGen keySeed
    check s!"client share and private key have the stated lengths  [{g.name}]"
      (clientShare.size == g.clientShareLen && dk.size == g.privateKeyLen)

    -- The client share is the two component public keys, in the group's order.
    let (pqSeed, ecSeed) := g.split keySeed 64
    let (ek, _) := g.pq.keyGen pqSeed
    let (_, ecPk) := g.ecdhe.keyGen ecSeed
    checkBytes s!"client share = {if kemFirst then "ek ‖ ECDHE key" else "ECDHE key ‖ ek"}  [{g.name}]"
      clientShare (ordered ek ecPk)

    match g.encaps clientShare encSeed with
    | .error e => check s!"server accepts a valid client share  [{g.name}]" false e
    | .ok (ss, serverShare) =>
      check s!"server share and secret have the stated lengths  [{g.name}]"
        (serverShare.size == g.serverShareLen && ss.size == g.sharedSecretLen)
      check s!"client and server derive the same secret  [{g.name}]" (okWith (g.decaps dk serverShare) (· == ss))
      -- The server share and the secret are the component values, in the same order.
      let (m, ecEph)      := g.split encSeed 32
      let (ecSk, ecPkEph) := g.ecdhe.keyGen ecEph
      check s!"server share = {if kemFirst then "c ‖ ECDHE key" else "ECDHE key ‖ c"}, \
          secret = {if kemFirst then "K ‖ ECDHE secret" else "ECDHE secret ‖ K"}  [{g.name}]"
        (okWith (g.pq.encaps ek m) fun (K, c) =>
          okWith (g.ecdhe.sharedSecret ecSk ecPk) fun ssEC =>
            serverShare == ordered c ecPkEph && ss == ordered K ssEC)

      -- Tampering with the KEM ciphertext changes the secret's KEM part only
      -- (implicit rejection), not the ECDHE part.
      let (c, eph) := g.split serverShare p.ctLen
      let tampered := g.concat (c.set! 0 (c[0]! ^^^ 1)) eph
      check s!"a tampered KEM ciphertext changes only the KEM half of the secret  [{g.name}]"
        (okWith (g.decaps dk tampered) fun ss' => (g.split ss' 32).1 != (g.split ss 32).1 && (g.split ss' 32).2 == (g.split ss 32).2)

      -- Malformed or invalid shares are rejected (RFC 10024 §4.2).
      check s!"client rejects a server share of the wrong length  [{g.name}]"
        (g.decaps dk (serverShare.push 0) matches .error _)
      check s!"server rejects a client share of the wrong length  [{g.name}]"
        (g.encaps (clientShare.extract 0 (clientShare.size - 1)) encSeed matches .error _)
      let badPeer := match g.ecdhe with
        | .x25519 => ByteArray.mk (Array.replicate 32 0)                          -- small order: all-zero secret
        | _ => let pk := ecPk; pk.set! (pk.size - 1) (pk[pk.size - 1]! ^^^ 1)     -- off the curve
      check s!"server rejects an invalid ECDHE share  [{g.name}]"
        (g.encaps (g.concat ek badPeer) encSeed matches .error _)
      check s!"client rejects an invalid ECDHE share  [{g.name}]"
        (g.decaps dk (g.concat c badPeer) matches .error _)
      -- A coefficient ≥ q in ek: ML-KEM groups must reject it (FIPS 203 §7.2);
      -- round-3 Kyber has no such check.
      let badEk := (ek.set! 0 0xFF).set! 1 (ek[1]! ||| 0x0F)
      let rejected := g.encaps (g.concat badEk ecPk) encSeed matches .error _
      match g.pq with
      | .mlkem _ => check s!"server rejects an ek that fails the modulus check  [{g.name}]" rejected
      | .kyber _ => check s!"server accepts any ek (round-3 Kyber has no check)  [{g.name}]" (!rejected)

  -- Each RFC 10024 group once more, around the keys of a published ECDH test vector,
  -- so that the ECDHE half of the secret is a known answer: the client holds the
  -- first party's private key, and the server's ephemeral key is the second party's
  -- public key. The KEM half is an ordinary encapsulation.
  let (p256, p384) := (ECVectors.p256, ECVectors.p384)
  let known : List (Group × Bool × String × String × String × String) := [
    (x25519MLKEM768,     true,  "RFC 7748 §6.1", ECVectors.alicePrivate, ECVectors.bobPublic, ECVectors.sharedSecret),
    (secP256r1MLKEM768,  false, "RFC 5903 §8.1", p256.i, "04" ++ p256.grx ++ p256.gry, p256.girx),
    (secP384r1MLKEM1024, false, "RFC 5903 §8.2", p384.i, "04" ++ p384.grx ++ p384.gry, p384.girx)]
  for (g, kemFirst, source, ecSk, ecPeer, ecSecret) in known do
    let ordered (a b : ByteArray) := if kemFirst then a ++ b else b ++ a
    let p := g.pq.params
    let (ek, dkKEM) := keyGenInternal p (testBytes s!"d {g.name}" 32) (testBytes s!"z {g.name}" 32)
    let (K, c) := encapsInternal p ek (testBytes s!"m {g.name}" 32)
    checkBytes s!"{g.name} with the ECDH keys of {source}: \
        secret = {if kemFirst then "K ‖ ECDH secret" else "ECDH secret ‖ K"}"
      (match g.decaps (ordered dkKEM (Hex.decode! ecSk)) (ordered c (Hex.decode! ecPeer)) with
       | .ok ss => ss
       | .error _ => ByteArray.empty)
      (ordered K (Hex.decode! ecSecret))

end Tests
