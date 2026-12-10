import Lean.Data.Json

/-!
# `lake exe verify`

A small helper that works the same on Linux, macOS and Windows. It runs the tools
that ship with every Lean release toolchain (≥ v4.35):

* `leanexport`  — serialize declarations from compiled `.olean` files into NDJSON,
* `lake check --from-export FILE [--paranoid]` — replay an export through Lean's
  kernel and, with `--paranoid`, through `leanchecker-paranoid`, `lean4lean`, `nanoda`,
  `con-leche` and `con-ron` as well,
* `lake comparator --challenge-from-export … --solution-from-export …` — judge a
  solution against a challenge.

`lake check` and `lake comparator` can also build and export a project themselves,
inside a sandbox (`bwrap`), but that sandbox is Linux-only. Exporting first, then
checking the export, works everywhere — at the price of trusting your own machine to
do the export honestly.

Usage (from the project root):

    lake exe verify export  <Module> [<decl> …]               -- writes <Module>.ndjson
    lake exe verify check   <Module> [<decl> …] [--paranoid]
    lake exe verify compare [<config.json>]      [--paranoid]  -- default: comparator.json

With `<decl> …`, only those declarations and everything they depend on are exported;
otherwise the whole module *including everything it imports* (hundreds of MB, since
that includes Lean's prelude).
-/

open System

/-- A tool from the toolchain's `bin` directory. `lake exe` sets `LEAN_SYSROOT`. -/
def toolPath (name : String) : IO FilePath := do
  let some root ← IO.getEnv "LEAN_SYSROOT"
    | throw <| IO.userError "LEAN_SYSROOT is not set: run this as `lake exe verify …`"
  let exe := if Platform.isWindows then name ++ ".exe" else name
  return (root : FilePath) / "bin" / exe

def lakePath : IO FilePath := do
  match ← IO.getEnv "LAKE" with
  | some p => return p
  | none => toolPath "lake"

/-- Run a command, sharing our terminal, and return its exit code. -/
def run (cmd : FilePath) (args : Array String) : IO UInt32 := do
  IO.println s!"$ {cmd.fileName.getD cmd.toString} {" ".intercalate args.toList}"
  (← IO.getStdout).flush
  let child ← IO.Process.spawn { cmd := cmd.toString, args, stdin := .null }
  child.wait

def build (mods : Array String) : IO Unit := do
  let rc ← run (← lakePath) (#["build"] ++ mods)
  if rc != 0 then throw <| IO.userError "build failed"

/-- `leanexport mod [-- decls]`, with standard output streamed into `out`. -/
def exportModule (mod : String) (decls : Array String) (out : FilePath) : IO Unit := do
  let args := #[mod] ++ (if decls.isEmpty then #[] else #["--"] ++ decls)
  IO.println s!"$ leanexport {" ".intercalate args.toList} > {out}"
  (← IO.getStdout).flush
  if let some dir := out.parent then
    if dir.toString != "" then IO.FS.createDirAll dir
  let child ← IO.Process.spawn
    { cmd := (← toolPath "leanexport").toString, args, stdin := .null, stdout := .piped }
  let lines ← IO.FS.withFile out .write fun h => do
    let mut lines := 0
    repeat
      let chunk ← child.stdout.read 1048576
      if chunk.isEmpty then break
      h.write chunk
      lines := lines + chunk.foldl (fun n b => if b == 10 then n + 1 else n) 0
    return lines
  let rc ← child.wait
  -- `leanexport` can fail (e.g. on an unknown declaration name) and still exit with 0,
  -- leaving only the header line. An empty export is accepted by every kernel:
  -- vacuously true, and useless. So we refuse to continue.
  if rc != 0 || lines ≤ 1 then
    throw <| IO.userError s!"leanexport produced no declarations (exit code {rc}). \
      Declaration names must be given in full, e.g. `InternalsOfLean.sumOdds_eq`."
  IO.println s!"  wrote {out} ({lines} lines, {(← out.metadata).byteSize / 1000} kB)"

def usage : String := "usage:
  lake exe verify export  <Module> [<decl> ...]
  lake exe verify check   <Module> [<decl> ...] [--paranoid]
  lake exe verify compare [<config.json>]      [--paranoid]"

def main (args : List String) : IO UInt32 := do
  let paranoid := if args.contains "--paranoid" then #["--paranoid"] else #[]
  let args := args.filter (· != "--paranoid")
  let workDir : FilePath := ".lake" / "verify"
  match args with
  | "export" :: mod :: decls =>
    build #[mod]
    exportModule mod decls.toArray (mod ++ ".ndjson")
    return 0
  | "check" :: mod :: decls =>
    build #[mod]
    let file := workDir / (mod ++ ".ndjson")
    exportModule mod decls.toArray file
    run (← lakePath) (#["check", "--from-export", file.toString] ++ paranoid)
  | "compare" :: rest =>
    let config : FilePath := rest.headD "comparator.json"
    let json ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile config)
    let challenge ← IO.ofExcept <| json.getObjValAs? String "challenge_module"
    let solution ← IO.ofExcept <| json.getObjValAs? String "solution_module"
    build #[challenge, solution]
    let cFile := workDir / (challenge ++ ".ndjson")
    let sFile := workDir / (solution ++ ".ndjson")
    exportModule challenge #[] cFile
    exportModule solution #[] sFile
    run (← lakePath) (#["comparator", "--config", config.toString,
      "--challenge-from-export", cFile.toString, "--solution-from-export", sFile.toString]
      ++ paranoid)
  | _ =>
    IO.eprintln usage
    return 1
