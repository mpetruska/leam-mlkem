/-!
# Elliptic-curve test vectors

Copied from the RFC texts:

* X25519: RFC 7748, §5.2 (scalar multiplication, and the iterated test) and §6.1
  (a Diffie–Hellman exchange).
* P-256 and P-384: RFC 5903, §8.1 and §8.2. The initiator has private key `i` and
  public key `(gix, giy)`, the responder `r` and `(grx, gry)`; both compute the
  shared point `(girx, giry)`, whose x-coordinate `girx` is the shared secret.
-/

namespace Tests.ECVectors

/-- RFC 7748 §5.2: `(scalar, u-coordinate, X25519(scalar, u))`. -/
def x25519Vectors : List (String × String × String) := [
  ("a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
   "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
   "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"),
  ("4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
   "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
   "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957")]

/-- RFC 7748 §5.2: `k` after one and after 1,000 iterations of `k, u ← X25519(k, u), k`. -/
def x25519Iterated1 : String := "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"
def x25519Iterated1000 : String := "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"

/-- RFC 7748 §6.1: Alice's and Bob's keys and their shared secret. -/
def alicePrivate : String := "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
def alicePublic : String := "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a"
def bobPrivate : String := "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"
def bobPublic : String := "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f"
def sharedSecret : String := "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742"

structure ECDHVector where
  i    : String
  gix  : String
  giy  : String
  r    : String
  grx  : String
  gry  : String
  girx : String
  giry : String

/-- RFC 5903 §8.1 (P-256). -/
def p256 : ECDHVector where
  i    := "c88f01f510d9ac3f70a292daa2316de544e9aab8afe84049c62a9c57862d1433"
  gix  := "dad0b65394221cf9b051e1feca5787d098dfe637fc90b9ef945d0c3772581180"
  giy  := "5271a0461cdb8252d61f1c456fa3e59ab1f45b33accf5f58389e0577b8990bb3"
  r    := "c6ef9c5d78ae012a011164acb397ce2088685d8f06bf9be0b283ab46476bee53"
  grx  := "d12dfb5289c8d4f81208b70270398c342296970a0bccb74c736fc7554494bf63"
  gry  := "56fbf3ca366cc23e8157854c13c58d6aac23f046ada30f8353e74f33039872ab"
  girx := "d6840f6b42f6edafd13116e0e12565202fef8e9ece7dce03812464d04b9442de"
  giry := "522bde0af0d8585b8def9c183b5ae38f50235206a8674ecb5d98edb20eb153a2"

/-- RFC 5903 §8.2 (P-384). -/
def p384 : ECDHVector where
  i    := "099f3c7034d4a2c699884d73a375a67f7624ef7c6b3c0f160647b67414dce655e35b538041e649ee3faef896783ab194"
  gix  := "667842d7d180ac2cde6f74f37551f55755c7645c20ef73e31634fe72b4c55ee6de3ac808acb4bdb4c88732aee95f41aa"
  giy  := "9482ed1fc0eeb9cafc4984625ccfc23f65032149e0e144ada024181535a0f38eeb9fcff3c2c947dae69b4c634573a81c"
  r    := "41cb0779b4bdb85d47846725fbec3c9430fab46cc8dc5060855cc9bda0aa2942e0308312916b8ed2960e4bd55a7448fc"
  grx  := "e558dbef53eecde3d3fccfc1aea08a89a987475d12fd950d83cfa41732bc509d0d1ac43a0336def96fda41d0774a3571"
  gry  := "dcfbec7aacf3196472169e838430367f66eebe3c6e70c416dd5f0c68759dd1fff83fa40142209dff5eaad96db9e6386c"
  girx := "11187331c279962d93d604243fd592cb9d0a926f422e47187521287e7156c5c4d603135569b9e9d09cf5d4a270f59746"
  giry := "a2a9f38ef5cafbe2347cf7ec24bdd5e624bc93bfa82771f40d1b65d06256a852c983135d4669f8792f2c1d55718afbb4"

end Tests.ECVectors
