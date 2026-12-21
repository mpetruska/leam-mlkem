import MLKEM.Kyber
import MLKEM.X25519
import MLKEM.EC

/-!
# Hybrid ECDHE + ML-KEM key agreement for TLS 1.3 (RFC 10024)

A hybrid "group" runs an elliptic-curve Diffie–Hellman exchange (ECDHE) and a
post-quantum KEM side by side, so the result stays secure if either one is
broken. In TLS 1.3 the two halves are simply concatenated; TLS's key schedule
does the combining.

* The client's key share is the KEM encapsulation key and an ephemeral ECDHE
  public key.
* The server's key share is the KEM ciphertext and its own ephemeral ECDHE
  public key.
* The shared secret is the KEM shared secret and the ECDHE shared secret.

Seen as a KEM (client = key generation and decapsulation, server =
encapsulation), every group here has the same shape and differs only in its two
components and in their order:

| Group | Code point | Order of the parts | Client / server share, secret |
|---|---|---|---|
| X25519MLKEM768 | 0x11EC | ML-KEM-768, X25519 | 1216 / 1120 / 64 bytes |
| SecP256r1MLKEM768 | 0x11EB | P-256, ML-KEM-768 | 1249 / 1153 / 64 bytes |
| SecP384r1MLKEM1024 | 0x11ED | P-384, ML-KEM-1024 | 1665 / 1665 / 80 bytes |
| X25519Kyber768Draft00 | 0x6399 | X25519, Kyber768 | 1216 / 1120 / 64 bytes |
| SecP256r1Kyber768Draft00 | 0x639A | P-256, Kyber768 | 1249 / 1153 / 64 bytes |

The last two are the pre-standard groups built on round-3 Kyber
(draft-tls-westerbaan-xyber768d00-03 and draft-kwiatkowski-tls-ecdhe-kyber-01),
which RFC 10024 marks as obsolete. They are included because they were widely
deployed before ML-KEM was final.

RFC 10024 fixes the wire format but not how private keys are stored or derived
from randomness. Here a group's private key is the two component private keys,
concatenated in the group's order. Key generation consumes the randomness of the
two components in the same order: `d ‖ z` for the KEM, and an ECDHE seed (see
`ECDHE.seedLen`).
-/

namespace MLKEM.Hybrid

/-! ## The traditional half: ECDHE -/

/-- The elliptic-curve Diffie–Hellman half of a hybrid group. -/
inductive ECDHE where
  | x25519
  | secp256r1
  | secp384r1
  deriving BEq, Repr, Inhabited

namespace ECDHE

/-- Length of a public key (key share): a 32-byte `u`-coordinate for X25519, an
uncompressed point `04 ‖ x ‖ y` for the NIST curves. -/
def publicLen : ECDHE → Nat
  | .x25519    => 32
  | .secp256r1 => 65
  | .secp384r1 => 97

/-- Length of a private key. -/
def privateLen : ECDHE → Nat
  | .x25519    => 32
  | .secp256r1 => 32
  | .secp384r1 => 48

/-- Length of the shared secret. -/
def secretLen : ECDHE → Nat
  | .x25519    => 32
  | .secp256r1 => 32
  | .secp384r1 => 48

/-- Bytes of randomness for one key pair: 32 for X25519 (any 32 bytes are a
private key), and 8 more than the scalar length for the NIST curves (FIPS 186-5,
Appendix A.2.1). -/
def seedLen : ECDHE → Nat
  | .x25519    => 32
  | .secp256r1 => EC.p256.seedLen
  | .secp384r1 => EC.p384.seedLen

/-- The curve's name as TLS 1.3 calls it. -/
def name : ECDHE → String
  | .x25519    => "x25519"
  | .secp256r1 => "secp256r1"
  | .secp384r1 => "secp384r1"

/-- Look a curve up by its TLS, NIST or OpenSSL name, ignoring case. -/
def ofString? (s : String) : Option ECDHE :=
  match s.toLower with
  | "x25519" => some .x25519
  | "p-256" | "secp256r1" | "prime256v1" => some .secp256r1
  | "p-384" | "secp384r1" => some .secp384r1
  | _ => none

/-- The public key of a private key. -/
def publicKey : ECDHE → ByteArray → Except String ByteArray
  | .x25519, sk => do
    if sk.size != 32 then throw s!"X25519 private key has length {sk.size}, expected 32"
    return X25519.publicKey sk
  | .secp256r1, sk => EC.publicKey EC.p256 sk
  | .secp384r1, sk => EC.publicKey EC.p384 sk

/-- An ephemeral key pair `(private key, public key)` from `seedLen` random bytes. -/
def keyGen : ECDHE → ByteArray → ByteArray × ByteArray
  | .x25519,    seed => (seed, X25519.publicKey seed)
  | .secp256r1, seed => EC.keyPairFromSeed EC.p256 seed
  | .secp384r1, seed => EC.keyPairFromSeed EC.p384 seed

/-- The ECDHE shared secret as TLS 1.3 computes it (RFC 9846, §7.4.2), with the
checks TLS requires: for X25519 the result must not be all zero; for the NIST
curves the peer's point must be valid (`EC.decodePoint`). -/
def sharedSecret : ECDHE → ByteArray → ByteArray → Except String ByteArray
  | .x25519, sk, peer => do
    if sk.size != 32 then throw s!"X25519 private key has length {sk.size}, expected 32"
    if peer.size != 32 then throw s!"X25519 public key has length {peer.size}, expected 32"
    let ss := X25519.x25519 sk peer
    if X25519.isAllZero ss then throw "X25519 shared secret is all zero"
    return ss
  | .secp256r1, sk, peer => EC.sharedSecret EC.p256 sk peer
  | .secp384r1, sk, peer => EC.sharedSecret EC.p384 sk peer

end ECDHE

/-! ## The post-quantum half: ML-KEM or round-3 Kyber -/

/-- The post-quantum KEM half of a hybrid group. -/
inductive PQ where
  /-- ML-KEM (FIPS 203). -/
  | mlkem (p : ParamSet)
  /-- Round-3 CRYSTALS-Kyber, for the obsolete pre-standard groups. -/
  | kyber (p : ParamSet)
  deriving BEq, Repr, Inhabited

namespace PQ

def params : PQ → ParamSet
  | .mlkem p => p | .kyber p => p

/-- Key generation from `d ‖ z` (64 bytes): `(ek, dk)`. -/
def keyGen (kem : PQ) (seed : ByteArray) : ByteArray × ByteArray :=
  let (d, z) := (seed.extract 0 32, seed.extract 32 64)
  match kem with
  | .mlkem p => keyGenInternal p d z
  | .kyber p => Kyber.keyGenInternal p d z

/-- Encapsulation with the 32 random bytes `m`: `(K, c)`. For ML-KEM, the
encapsulation key is checked first (FIPS 203, §7.2), as RFC 10024 §4.2 requires;
round-3 Kyber has no such check. -/
def encaps (kem : PQ) (ek m : ByteArray) : Except String (ByteArray × ByteArray) := do
  match kem with
  | .mlkem p =>
    checkEncapsKey p ek
    return encapsInternal p ek m
  | .kyber p => return Kyber.encapsInternal p ek m

/-- Decapsulation, with the input checks of each scheme: `K`. -/
def decaps (kem : PQ) (dk c : ByteArray) : Except String ByteArray :=
  match kem with
  | .mlkem p => MLKEM.decaps p dk c
  | .kyber p => Kyber.decaps p dk c

end PQ

/-! ## Hybrid groups -/

/-- A hybrid group: its TLS name and code point, its two components, and whether
the post-quantum part comes first in shares, keys and secrets. -/
structure Group where
  name      : String
  codepoint : Nat
  pq        : PQ
  ecdhe     : ECDHE
  pqFirst   : Bool
  deriving Repr, Inhabited

/-- X25519MLKEM768 (RFC 10024): ML-KEM-768 first, "for historical reasons". -/
def x25519MLKEM768 : Group :=
  { name := "X25519MLKEM768", codepoint := 0x11EC, pq := .mlkem mlkem768, ecdhe := .x25519, pqFirst := true }

/-- SecP256r1MLKEM768 (RFC 10024): the P-256 part first. -/
def secP256r1MLKEM768 : Group :=
  { name := "SecP256r1MLKEM768", codepoint := 0x11EB, pq := .mlkem mlkem768, ecdhe := .secp256r1, pqFirst := false }

/-- SecP384r1MLKEM1024 (RFC 10024): the P-384 part first. -/
def secP384r1MLKEM1024 : Group :=
  { name := "SecP384r1MLKEM1024", codepoint := 0x11ED, pq := .mlkem mlkem1024, ecdhe := .secp384r1, pqFirst := false }

/-- X25519Kyber768Draft00 (draft-tls-westerbaan-xyber768d00-03, obsolete): the
X25519 part first, then round-3 Kyber768. -/
def x25519Kyber768Draft00 : Group :=
  { name := "X25519Kyber768Draft00", codepoint := 0x6399, pq := .kyber Kyber.kyber768, ecdhe := .x25519, pqFirst := false }

/-- SecP256r1Kyber768Draft00 (draft-kwiatkowski-tls-ecdhe-kyber-01, obsolete): the
P-256 part first, then round-3 Kyber768. (The draft states share sizes of 1248 and
1152 bytes, one less than its own description gives: a 65-byte uncompressed point
plus a 1184-byte key or 1088-byte ciphertext.) -/
def secP256r1Kyber768Draft00 : Group :=
  { name := "SecP256r1Kyber768Draft00", codepoint := 0x639A, pq := .kyber Kyber.kyber768, ecdhe := .secp256r1, pqFirst := false }

/-- All groups: the three of RFC 10024, then the two obsolete Kyber groups. -/
def allGroups : List Group :=
  [x25519MLKEM768, secP256r1MLKEM768, secP384r1MLKEM1024, x25519Kyber768Draft00, secP256r1Kyber768Draft00]

namespace Group

/-- Concatenate a post-quantum part and an ECDHE part in the group's order. -/
def concat (g : Group) (pqPart ecdhePart : ByteArray) : ByteArray :=
  if g.pqFirst then pqPart ++ ecdhePart else ecdhePart ++ pqPart

/-- Split a concatenation into its (post-quantum part, ECDHE part), given the
length of the post-quantum part. -/
def split (g : Group) (b : ByteArray) (pqLen : Nat) : ByteArray × ByteArray :=
  if g.pqFirst
    then (b.extract 0 pqLen, b.extract pqLen b.size)
    else
      let ecdheLen := b.size - pqLen
      (b.extract ecdheLen b.size, b.extract 0 ecdheLen)

/-- Length of the client's key share (RFC 10024, §4.1). -/
def clientShareLen (g : Group) : Nat := g.pq.params.ekLen + g.ecdhe.publicLen

/-- Length of the server's key share (RFC 10024, §4.2). -/
def serverShareLen (g : Group) : Nat := g.pq.params.ctLen + g.ecdhe.publicLen

/-- Length of the shared secret (RFC 10024, §4.3). -/
def sharedSecretLen (g : Group) : Nat := 32 + g.ecdhe.secretLen

/-- Length of the client's private key (this library's format, see above). -/
def privateKeyLen (g : Group) : Nat := g.pq.params.dkLen + g.ecdhe.privateLen

/-- Bytes of randomness for key generation: `d ‖ z` and an ECDHE seed. -/
def keySeedLen (g : Group) : Nat := 64 + g.ecdhe.seedLen

/-- Bytes of randomness for encapsulation: `m` and an ECDHE seed. -/
def encapsSeedLen (g : Group) : Nat := 32 + g.ecdhe.seedLen

/-- **Client, first flight**: from `keySeedLen` random bytes, make the client's key
share and the private key kept for `decaps`. Returns `(clientShare, privateKey)`. -/
def keyGen (g : Group) (seed : ByteArray) : ByteArray × ByteArray :=
  let (pqSeed, ecdheSeed) := g.split seed 64
  let (ek, dk)  := g.pq.keyGen pqSeed
  let (sk, pk)  := g.ecdhe.keyGen ecdheSeed
  (g.concat ek pk, g.concat dk sk)

/-- **Server**: from the client's key share and `encapsSeedLen` random bytes,
make the server's key share and the shared secret. Performs the checks of RFC
10024 §4.2: the share's length, FIPS 203's encapsulation-key check (ML-KEM
groups), and the validity checks of the client's ECDHE share. Returns
`(sharedSecret, serverShare)`. -/
def encaps (g : Group) (clientShare seed : ByteArray) : Except String (ByteArray × ByteArray) := do
  if clientShare.size != g.clientShareLen then
    throw s!"{g.name}: client share has length {clientShare.size}, expected {g.clientShareLen}"
  let (ek, peer)     := g.split clientShare g.pq.params.ekLen
  let (m, ecdheSeed) := g.split seed 32
  let (K, c)         ← g.pq.encaps ek m
  let (sk, pk)       := g.ecdhe.keyGen ecdheSeed
  let ss             ← g.ecdhe.sharedSecret sk peer
  return (g.concat K ss, g.concat c pk)

/-- **Client, on receiving the server's share**: the shared secret. Checks the
share's length first (RFC 10024 §4.2), then decapsulates and finishes ECDHE,
each with its own checks. -/
def decaps (g : Group) (privateKey serverShare : ByteArray) : Except String ByteArray := do
  if serverShare.size != g.serverShareLen then
    throw s!"{g.name}: server share has length {serverShare.size}, expected {g.serverShareLen}"
  if privateKey.size != g.privateKeyLen then
    throw s!"{g.name}: private key has length {privateKey.size}, expected {g.privateKeyLen}"
  let (c, peer) := g.split serverShare g.pq.params.ctLen
  let (dk, sk)  := g.split privateKey g.pq.params.dkLen
  let K         ← g.pq.decaps dk c
  let ss        ← g.ecdhe.sharedSecret sk peer
  return g.concat K ss

end Group

end MLKEM.Hybrid
