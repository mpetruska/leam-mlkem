import MLKEM.Keccak

/-!
# Cryptographic functions used by ML-KEM (FIPS 203, §4.1)

ML-KEM uses the following functions, all instantiated with SHA-3 / SHAKE:

| FIPS 203 | Definition |
|----------|------------|
| `PRF_η(s, b)` | `SHAKE256(s ‖ b, 8·64·η)` (64·η bytes) |
| `H(s)` | `SHA3-256(s)` |
| `J(s)` | `SHAKE256(s, 8·32)` (32 bytes) |
| `G(c)` | `SHA3-512(c)`, split into two 32-byte halves |
| `XOF`  | `SHAKE128` with incremental `Init` / `Absorb` / `Squeeze` |
-/

namespace MLKEM

open Keccak

/-- `PRF_η(s, b) = SHAKE256(s ‖ b, 8·64·η)`, with `s` a 32-byte seed and `b` a single byte. -/
def PRF (η : Nat) (s : ByteArray) (b : UInt8) : ByteArray := shake256 (s.push b) (64 * η)

/-- `H(s) = SHA3-256(s)`. -/
def H (s : ByteArray) : ByteArray := sha3_256 s

/-- `J(s) = SHAKE256(s, 8·32)`. -/
def J (s : ByteArray) : ByteArray := shake256 s 32

/-- `G(c) = SHA3-512(c)`, returning the two 32-byte halves `(a, b)`. -/
def G (c : ByteArray) : ByteArray × ByteArray :=
  let out := sha3_512 c
  (out.extract 0 32, out.extract 32 64)

/-- The XOF context: an incremental SHAKE128 sponge. -/
abbrev XOF := Sponge

namespace XOF

/-- `XOF.Init()`. -/
def init : XOF := Sponge.init 168 0x1F

/-- `XOF.Absorb(ctx, str)`. -/
def absorb (ctx : XOF) (str : ByteArray) : XOF := Sponge.absorb ctx str

/-- `XOF.Squeeze(ctx, ℓ)`: returns the updated context and `ℓ` output bytes. -/
def squeeze (ctx : XOF) (ℓ : Nat) : XOF × ByteArray := Sponge.squeeze ctx ℓ

end XOF

end MLKEM
