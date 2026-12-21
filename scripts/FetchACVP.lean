import Lean.Data.Json

/-!
# Fetch the NIST ACVP ML-KEM test vectors

Downloads the NIST ACVP ML-KEM test vectors and writes a subset to `test/vectors/`.

The vectors come from https://github.com/usnistgov/ACVP-Server (the
`internalProjection.json` files, which hold both inputs and expected outputs),
pinned to a fixed commit so the result is reproducible.

JSON is parsed with `Lean.Data.Json`, which ships with the Lean toolchain. Lean has
no HTTPS client, so the download goes through `curl`, as Lake's own downloads do.

Output: one line per test case, fields separated by single spaces:

    keygen  <tcId> <paramSet> <d> <z> <ek> <dk>
    encaps  <tcId> <paramSet> <ek> <m> <c> <k>
    decaps  <tcId> <paramSet> <dk> <c> <k>
    ekcheck <tcId> <paramSet> <ek> <1|0>      (1 = key must be accepted)
    dkcheck <tcId> <paramSet> <dk> <1|0>

Usage:  lake exe fetch_acvp [--per-group N] [--out DIR]
-/

open Lean (Json)

namespace FetchACVP

def commit := "c719d09ba78c58c8a2083f0967c23fafb2e088bc"
def base := s!"https://raw.githubusercontent.com/usnistgov/ACVP-Server/{commit}/gen-val/json-files"

/-- The ACVP files to read: a name for error messages, and the URL. -/
def sources : List (String × String) := [
  ("keyGen",     s!"{base}/ML-KEM-keyGen-FIPS203/internalProjection.json"),
  ("encapDecap", s!"{base}/ML-KEM-encapDecap-FIPS203/internalProjection.json")]

/-- The environment for `curl`. `lake exe` puts the Lean toolchain's library
directories (under `LEAN_SYSROOT`) first on `LD_LIBRARY_PATH`, and the system
`curl` fails to load the toolchain's own `libz.so.1`; so those entries are dropped. -/
def curlEnv : IO (Array (String × Option String)) := do
  let some sysroot ← IO.getEnv "LEAN_SYSROOT" | return #[]
  let some path ← IO.getEnv "LD_LIBRARY_PATH" | return #[]
  let kept := path.splitOn ":" |>.filter (!·.startsWith sysroot)
  return #[("LD_LIBRARY_PATH", if kept.isEmpty then none else some (":".intercalate kept))]

/-- Download `url` with `curl` and parse it as JSON. Like a socket timeout, the
transfer is abandoned if it connects or progresses for none of 60 seconds. -/
def fetch (url : String) : IO Json := do
  let out ← try
      IO.Process.output { cmd := "curl", env := ← curlEnv, args := #["--fail", "--silent",
        "--show-error", "--location", "--connect-timeout", "60", "--speed-time", "60", url] }
    catch e => throw <| IO.userError s!"cannot run curl: {e}"
  if out.exitCode != 0 then
    throw <| IO.userError s!"curl failed for {url}: {out.stderr.trimAscii.toString}"
  match Json.parse out.stdout with
  | .ok j => pure j
  | .error e => throw <| IO.userError s!"{url} is not valid JSON: {e}"

/-- The output record for test case `t` of a group with ACVP function `fn`: its
name, and the fields that follow `<tcId> <paramSet>` (hex in lower case). -/
def record (fn : String) (t : Json) : Except String (String × List String) := do
  let hex (keys : List String) : Except String (List String) :=
    keys.mapM fun k => return (← t.getObjValAs? String k).toLower
  let verdict : Except String String := do
    return if (← t.getObjValAs? Bool "testPassed") then "1" else "0"
  match fn with
  | "keyGen"                => return ("keygen",  ← hex ["d", "z", "ek", "dk"])
  | "encapsulation"         => return ("encaps",  ← hex ["ek", "m", "c", "k"])
  | "decapsulation"         => return ("decaps",  ← hex ["dk", "c", "k"])
  | "encapsulationKeyCheck" => return ("ekcheck", (← hex ["ek"]) ++ [← verdict])
  | "decapsulationKeyCheck" => return ("dkcheck", (← hex ["dk"]) ++ [← verdict])
  | _ => throw s!"unknown ACVP function {fn}"

/-- The output lines for one ACVP file, keeping at most `perGroup` test cases of
each test group, collected by record name in order of first appearance. -/
def linesFor (data : Json) (perGroup : Nat) : Except String (Array (String × Array String)) := do
  let mut out : Array (String × Array String) := #[]
  for group in ← data.getObjValAs? (Array Json) "testGroups" do
    let ps ← group.getObjValAs? String "parameterSet"
    let fn := (group.getObjValAs? String "function").toOption.getD "keyGen"
    let tests ← group.getObjValAs? (Array Json) "tests"
    for t in tests.extract 0 perGroup do
      let tc ← t.getObjValAs? Nat "tcId"
      let (name, fields) ← record fn t
      let line := " ".intercalate (name :: toString tc :: ps :: fields)
      out := match out.findIdx? (·.1 == name) with
        | some i => out.modify i fun (n, ls) => (n, ls.push line)
        | none   => out.push (name, #[line])
  return out

structure Options where
  /-- Maximum number of test cases kept from each ACVP test group. -/
  perGroup : Nat := 10
  /-- Directory the `acvp-*.txt` files are written to. -/
  out : System.FilePath := "test" / "vectors"

def usage : String := "usage: lake exe fetch_acvp [--per-group N] [--out DIR]"

def parseArgs (opts : Options) : List String → Except String Options
  | [] => .ok opts
  | "--per-group" :: n :: rest =>
    match n.toNat? with
    | some k => parseArgs { opts with perGroup := k } rest
    | none   => .error s!"--per-group expects a number, not {n}"
  | "--out" :: dir :: rest => parseArgs { opts with out := dir } rest
  | arg :: _ => .error s!"unexpected argument {arg}"

/-- `n` right-aligned in three columns. -/
def pad3 (n : Nat) : String :=
  let s := toString n
  "".pushn ' ' (3 - s.length) ++ s

end FetchACVP

open FetchACVP in
def main (args : List String) : IO UInt32 := do
  if args.contains "-h" || args.contains "--help" then
    IO.println usage
    return 0
  let opts ← match parseArgs {} args with
    | .ok opts => pure opts
    | .error e =>
      IO.eprintln s!"fetch_acvp: {e}\n{usage}"
      return 2
  try
    IO.FS.createDirAll opts.out
    for (kind, url) in sources do
      let groups ← IO.ofExcept <| (linesFor (← fetch url) opts.perGroup).mapError (s!"{kind}: " ++ ·)
      for (name, lines) in groups do
        let path := opts.out / s!"acvp-{name}.txt"
        let header := s!"# NIST ACVP ML-KEM ({name}), from {url}\n"
        IO.FS.writeFile path (header ++ "\n".intercalate lines.toList ++ "\n")
        IO.println s!"wrote {pad3 lines.size} test cases to {path}"
    return 0
  catch e =>
    IO.eprintln s!"fetch_acvp: {e}"
    return 1
