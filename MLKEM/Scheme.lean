import MLKEM.Kyber
import MLKEM.Hybrid
import MLKEM.XWing

/-!
# Every KEM behind one interface

Each scheme of the library (ML-KEM, round-3 Kyber, the TLS hybrid groups and
X-Wing) as a `Scheme`: a record holding its sizes and its three deterministic
algorithms, which take their randomness as an explicit seed. The command-line
tool and the tests use this to treat all schemes alike; `Scheme.keyGen` and
`Scheme.encaps` supply fresh randomness.

The deterministic algorithms check the lengths of their inputs, so a wrong-sized
seed or key gives an error rather than a wrong result.
-/

namespace MLKEM

/-- A key-encapsulation mechanism. All byte lengths are fixed. -/
structure Scheme where
  /-- The scheme's name (for the hybrid groups, the TLS name). -/
  name          : String
  /-- Other names accepted by `Scheme.find?`. -/
  aliases       : List String := []
  /-- Where the scheme is specified. -/
  standard      : String
  ekLen         : Nat
  dkLen         : Nat
  ctLen         : Nat
  ssLen         : Nat
  /-- Bytes of randomness consumed by key generation. -/
  keySeedLen    : Nat
  /-- Bytes of randomness consumed by encapsulation. -/
  encapsSeedLen : Nat
  /-- Key generation from `keySeedLen` random bytes: `(ek, dk)`. -/
  keyGenDerand  : ByteArray → Except String (ByteArray × ByteArray)
  /-- Encapsulation to `ek` with `encapsSeedLen` random bytes: `(K, c)`. -/
  encapsDerand  : ByteArray → ByteArray → Except String (ByteArray × ByteArray)
  /-- Decapsulation of `c` with `dk`: `K`. -/
  decaps        : ByteArray → ByteArray → Except String ByteArray

namespace Scheme

/-- Fail unless `b` has length `len`. -/
def checkLength (what : String) (b : ByteArray) (len : Nat) : Except String Unit :=
  if b.size == len then pure () else throw s!"{what} has length {b.size}, expected {len}"

/-- Key generation with fresh randomness. -/
def keyGen (s : Scheme) : IO (ByteArray × ByteArray) := do
  IO.ofExcept (s.keyGenDerand (← randomBytes s.keySeedLen))

/-- Encapsulation with fresh randomness: `(K, c)`. -/
def encaps (s : Scheme) (ek : ByteArray) : IO (ByteArray × ByteArray) := do
  IO.ofExcept (s.encapsDerand ek (← randomBytes s.encapsSeedLen))

/-- ML-KEM (FIPS 203). The seeds are `d ‖ z` and `m`. -/
def ofMLKEM (p : ParamSet) : Scheme where
  name          := p.name
  aliases       := [p.name.drop 7 |>.toString]               -- "512", "768", "1024"
  standard      := "FIPS 203"
  ekLen         := p.ekLen
  dkLen         := p.dkLen
  ctLen         := p.ctLen
  ssLen         := 32
  keySeedLen    := 64
  encapsSeedLen := 32
  keyGenDerand seed := do
    checkLength "seed (d ‖ z)" seed 64
    return keyGenInternal p (seed.extract 0 32) (seed.extract 32 64)
  encapsDerand ek m := do
    checkLength "m" m 32
    checkEncapsKey p ek
    return encapsInternal p ek m
  decaps dk c   := MLKEM.decaps p dk c

/-- Round-3 CRYSTALS-Kyber. The seeds are `d ‖ z` and the `m` that is hashed. -/
def ofKyber (p : ParamSet) : Scheme where
  name          := p.name
  standard      := "CRYSTALS-Kyber, round 3 (v3.02)"
  ekLen         := p.ekLen
  dkLen         := p.dkLen
  ctLen         := p.ctLen
  ssLen         := 32
  keySeedLen    := 64
  encapsSeedLen := 32
  keyGenDerand seed := do
    checkLength "seed (d ‖ z)" seed 64
    return Kyber.keyGenInternal p (seed.extract 0 32) (seed.extract 32 64)
  encapsDerand pk m := do
    checkLength "m" m 32
    checkLength "public key" pk p.ekLen
    return Kyber.encapsInternal p pk m
  decaps sk c   := Kyber.decaps p sk c

/-- A TLS hybrid group, viewed as a KEM (the client's private key is `dk`). -/
def ofGroup (g : Hybrid.Group) : Scheme where
  name          := g.name
  standard      := if g.pq matches .mlkem _ then "RFC 10024" else "pre-standard TLS draft (obsolete)"
  ekLen         := g.clientShareLen
  dkLen         := g.privateKeyLen
  ctLen         := g.serverShareLen
  ssLen         := g.sharedSecretLen
  keySeedLen    := g.keySeedLen
  encapsSeedLen := g.encapsSeedLen
  keyGenDerand seed := do
    checkLength "seed" seed g.keySeedLen
    return g.keyGen seed
  encapsDerand ek seed := do
    checkLength "seed" seed g.encapsSeedLen
    g.encaps ek seed
  decaps dk c   := g.decaps dk c

/-- X-Wing. The key seed is the decapsulation key itself; `eseed` is 64 bytes. -/
def xwing : Scheme where
  name          := "X-Wing"
  aliases       := ["XWing"]
  standard      := "draft-connolly-cfrg-xwing-kem-11"
  ekLen         := XWing.ekLen
  dkLen         := XWing.dkLen
  ctLen         := XWing.ctLen
  ssLen         := 32
  keySeedLen    := 32
  encapsSeedLen := 64
  keyGenDerand seed := do
    checkLength "seed" seed 32
    let (sk, pk) := XWing.generateKeyPairDerand seed
    return (pk, sk)
  encapsDerand pk eseed := XWing.encapsulateDerand pk eseed
  decaps sk ct  := XWing.decapsulate ct sk

end Scheme

/-- Every scheme in the library. -/
def allSchemes : List Scheme :=
  allParamSets.map Scheme.ofMLKEM ++
  Kyber.allParamSets.map Scheme.ofKyber ++
  Hybrid.allGroups.map Scheme.ofGroup ++
  [Scheme.xwing]

/-- Look a scheme up by name or alias, ignoring case. -/
def Scheme.find? (name : String) : Option Scheme :=
  let key := name.toLower
  allSchemes.find? fun s => (s.name :: s.aliases).any (·.toLower == key)

end MLKEM
