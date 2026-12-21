import MLKEM.KEM
import MLKEM.X25519

/-!
# X-Wing: a general-purpose hybrid KEM (draft-connolly-cfrg-xwing-kem-11)

X-Wing combines ML-KEM-768 and X25519 into a single KEM that is secure if either
component is, without relying on the protocol around it (unlike the TLS groups
of `MLKEM.Hybrid`, which lean on TLS's transcript hashing). The two shared secrets
are combined with SHA3-256, together with the X25519 ciphertext and public key and
a 6-byte label.

| | Bytes |
|---|---|
| decapsulation key (a seed) | 32 |
| encapsulation key `pk_M ‖ pk_X` | 1216 |
| ciphertext `ct_M ‖ ct_X` | 1120 |
| shared secret | 32 |

Function names follow the draft's pseudocode (§5). The subscripts `M` and `X`
mark the ML-KEM-768 and X25519 parts.
-/

namespace MLKEM.XWing

/-- `XWingLabel`, the 6 ASCII characters `\./` `/^\` (hex `5c2e2f2f5e5c`). -/
def label : ByteArray := "\\./".toUTF8 ++ "/^\\".toUTF8

def dkLen : Nat := 32
def ekLen : Nat := 1216
def ctLen : Nat := 1120

/-- `expandDecapsulationKey(sk)`: derive both component key pairs from the
32-byte seed. Returns `(sk_M, sk_X, pk_M, pk_X)`. -/
def expandDecapsulationKey (sk : ByteArray) : ByteArray × ByteArray × ByteArray × ByteArray :=
  let expanded   := Keccak.shake256 sk 96          -- expanded = SHAKE256(sk, 96·8)
  let (pkM, skM) := keyGenInternal mlkem768 (expanded.extract 0 32) (expanded.extract 32 64)
                                                    -- (pk_M, sk_M) = ML-KEM-768.KeyGen_internal(expanded[0:32], expanded[32:64])
  let skX        := expanded.extract 64 96          -- sk_X = expanded[64:96]
  let pkX        := X25519.x25519 skX X25519.basePoint
                                                    -- pk_X = X25519(sk_X, X25519_BASE)
  (skM, skX, pkM, pkX)

/-- `GenerateKeyPairDerand(sk)` (§5.2.1): returns `(sk, pk)` with
`pk = pk_M ‖ pk_X`. `GenerateKeyPair()` is this with a random `sk`. -/
def generateKeyPairDerand (sk : ByteArray) : ByteArray × ByteArray :=
  let (_, _, pkM, pkX) := expandDecapsulationKey sk
  (sk, pkM ++ pkX)

/-- `Combiner(ss_M, ss_X, ct_X, pk_X)` (§5.3):
`SHA3-256(ss_M ‖ ss_X ‖ ct_X ‖ pk_X ‖ XWingLabel)`. -/
def combiner (ssM ssX ctX pkX : ByteArray) : ByteArray :=
  Keccak.sha3_256 (ssM ++ ssX ++ ctX ++ pkX ++ label)

/-- `EncapsulateDerand(pk, eseed)` (§5.4.1), with 64 bytes `eseed` of randomness.
ML-KEM-768 encapsulation performs the encapsulation-key check of FIPS 203 §7.2,
and fails if it does not pass. Returns `(ss, ct)`. -/
def encapsulateDerand (pk eseed : ByteArray) : Except String (ByteArray × ByteArray) := do
  if pk.size != ekLen then throw s!"X-Wing: encapsulation key has length {pk.size}, expected {ekLen}"
  if eseed.size != 64 then throw s!"X-Wing: eseed has length {eseed.size}, expected 64"
  let pkM := pk.extract 0 1184                      -- pk_M = pk[0:1184]
  let pkX := pk.extract 1184 1216                   -- pk_X = pk[1184:1216]
  let ekX := eseed.extract 32 64                    -- ek_X = eseed[32:64]
  let ctX := X25519.x25519 ekX X25519.basePoint     -- ct_X = X25519(ek_X, X25519_BASE)
  let ssX := X25519.x25519 ekX pkX                  -- ss_X = X25519(ek_X, pk_X)
  checkEncapsKey mlkem768 pkM
  let (ssM, ctM) := encapsInternal mlkem768 pkM (eseed.extract 0 32)
                                                    -- (ss_M, ct_M) = ML-KEM-768.EncapsDerand(pk_M, eseed[0:32])
  let ss := combiner ssM ssX ctX pkX                -- ss = Combiner(ss_M, ss_X, ct_X, pk_X)
  let ct := ctM ++ ctX                              -- ct = concat(ct_M, ct_X)
  return (ss, ct)

/-- `Decapsulate(ct, sk)` (§5.5): the 32-byte shared secret. -/
def decapsulate (ct sk : ByteArray) : Except String ByteArray := do
  if ct.size != ctLen then throw s!"X-Wing: ciphertext has length {ct.size}, expected {ctLen}"
  if sk.size != dkLen then throw s!"X-Wing: decapsulation key has length {sk.size}, expected {dkLen}"
  let (skM, skX, _, pkX) := expandDecapsulationKey sk
                                                    -- (sk_M, sk_X, pk_M, pk_X) = expandDecapsulationKey(sk)
  let ctM := ct.extract 0 1088                      -- ct_M = ct[0:1088]
  let ctX := ct.extract 1088 1120                   -- ct_X = ct[1088:1120]
  let ssM := decapsInternal mlkem768 skM ctM        -- ss_M = ML-KEM-768.Decapsulate(ct_M, sk_M)
  let ssX := X25519.x25519 skX ctX                  -- ss_X = X25519(sk_X, ct_X)
  return combiner ssM ssX ctX pkX                   -- return Combiner(ss_M, ss_X, ct_X, pk_X)

end MLKEM.XWing
