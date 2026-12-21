import MLKEM

/-!
# `mlkem` command-line tool

```
mlkem list
mlkem demo
mlkem keygen <scheme> [<seed hex>]
mlkem encaps <scheme> <ek hex> [<randomness hex>]
mlkem decaps <scheme> <dk hex> <c hex>
mlkem ecdh <X25519|P-256|P-384> <private key hex> [<peer public key hex>]
```

`<scheme>` is any name printed by `mlkem list` (case is ignored); `512`, `768`
and `1024` are short for ML-KEM. Any hex argument may also be given as `@path`
to read the hex from a file. Without the optional seed / randomness argument,
fresh randomness is used; its length for each scheme is shown by `mlkem list`.

`ecdh` prints the public key of a private key, and with a peer's public key also
the shared secret, as TLS 1.3 computes them. It exists to cross-check the curve
arithmetic against other implementations.
-/

open MLKEM

def usage : String := "\n".intercalate [
  "usage:",
  "  mlkem list",
  "  mlkem demo",
  "  mlkem keygen <scheme> [<seed hex>]",
  "  mlkem encaps <scheme> <ek hex> [<randomness hex>]",
  "  mlkem decaps <scheme> <dk hex> <c hex>",
  "  mlkem ecdh <X25519|P-256|P-384> <private key hex> [<peer public key hex>]",
  "(<scheme> is a name from `mlkem list`, or 512, 768 or 1024 for ML-KEM;",
  " a hex argument may be written @path to read it from a file)"]

/-- Parse a hex argument, reading it from a file if it starts with `@`. -/
def hexArg (what : String) (arg : String) : IO ByteArray := do
  let text ← if arg.startsWith "@" then IO.FS.readFile (arg.drop 1).toString else pure arg
  match Hex.decode? text with
  | some b => return b
  | none => throw (IO.userError s!"{what}: not a valid hex string")

def schemeArg (arg : String) : IO Scheme :=
  match Scheme.find? arg with
  | some s => return s
  | none => throw (IO.userError s!"unknown scheme '{arg}' (see `mlkem list`)")

def curveArg (arg : String) : IO Hybrid.ECDHE :=
  match Hybrid.ECDHE.ofString? arg with
  | some c => return c
  | none => throw (IO.userError s!"unknown curve '{arg}' (use X25519, P-256 or P-384)")

/-- `s` padded with spaces to `width` characters. -/
def pad (s : String) (width : Nat) : String := s.pushn ' ' (width - s.length)

/-- Print every scheme with its sizes in bytes. -/
def list : IO Unit := do
  IO.println s!"{pad "scheme" 26}{pad "|ek|" 6}{pad "|dk|" 6}{pad "|c|" 6}{pad "|K|" 5}\
    {pad "keygen seed" 13}{pad "encaps seed" 13}standard"
  for s in allSchemes do
    IO.println s!"{pad s.name 26}{pad (toString s.ekLen) 6}{pad (toString s.dkLen) 6}\
      {pad (toString s.ctLen) 6}{pad (toString s.ssLen) 5}{pad (toString s.keySeedLen) 13}\
      {pad (toString s.encapsSeedLen) 13}{s.standard}"

/-- Generate a key pair, encapsulate and decapsulate with every scheme. -/
def demo : IO Unit := do
  for s in allSchemes do
    let (ek, dk) ← s.keyGen
    let (K, c) ← s.encaps ek
    let K' ← IO.ofExcept (s.decaps dk c)
    IO.println s!"{s.name}: |ek| = {ek.size}, |dk| = {dk.size}, |c| = {c.size}"
    IO.println s!"  sender   K  = {Hex.encode K}"
    IO.println s!"  receiver K' = {Hex.encode K'}"
    IO.println s!"  shared secrets {if K == K' then "match" else "DO NOT MATCH"}"
    if K != K' then throw (IO.userError "decapsulation failed")

def run : List String → IO Unit
  | ["list"] => list
  | ["demo"] => demo
  | ["keygen", name] => do
    let (ek, dk) ← (← schemeArg name).keyGen
    IO.println s!"ek {Hex.encode ek}\ndk {Hex.encode dk}"
  | ["keygen", name, seed] => do
    let s ← schemeArg name
    let (ek, dk) ← IO.ofExcept (s.keyGenDerand (← hexArg "seed" seed))
    IO.println s!"ek {Hex.encode ek}\ndk {Hex.encode dk}"
  | ["encaps", name, ek] => do
    let (K, c) ← (← schemeArg name).encaps (← hexArg "ek" ek)
    IO.println s!"c {Hex.encode c}\nK {Hex.encode K}"
  | ["encaps", name, ek, seed] => do
    let s ← schemeArg name
    let (K, c) ← IO.ofExcept (s.encapsDerand (← hexArg "ek" ek) (← hexArg "randomness" seed))
    IO.println s!"c {Hex.encode c}\nK {Hex.encode K}"
  | ["decaps", name, dk, c] => do
    let s ← schemeArg name
    let K ← IO.ofExcept (s.decaps (← hexArg "dk" dk) (← hexArg "c" c))
    IO.println s!"K {Hex.encode K}"
  | ["ecdh", curve, sk] => do
    let pk ← IO.ofExcept ((← curveArg curve).publicKey (← hexArg "private key" sk))
    IO.println s!"pk {Hex.encode pk}"
  | ["ecdh", curve, sk, peer] => do
    let c ← curveArg curve
    let sk ← hexArg "private key" sk
    let pk ← IO.ofExcept (c.publicKey sk)
    let ss ← IO.ofExcept (c.sharedSecret sk (← hexArg "peer public key" peer))
    IO.println s!"pk {Hex.encode pk}\nss {Hex.encode ss}"
  | _ => throw (IO.userError usage)

def main (args : List String) : IO UInt32 := do
  try
    run args
    return 0
  catch e =>
    IO.eprintln e
    return 1
