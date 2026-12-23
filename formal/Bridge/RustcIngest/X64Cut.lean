module

public meta import Bridge.RustcIngest.X64

/-!
# A prefix of a function of the `x86v3clmul` prover pin

`std`'s `thread_local::destructors::linux_like::register` tail-calls `__cxa_thread_atexit_impl` when its
global offset table slot is not null, and otherwise falls to a list of destructors whose code (the
`@TLSLD` and `@PLT` forms) Kraken's parser does not read. A proof that stays on the first path needs
only the function's lines up to the label where the second begins: `ingest_x64_prover_cut` ingests those,
the label included, and drops the debug-line directives (`.loc`, `.file`) that the standard library's
code carries, so that the code ends at the branch or call before it and names the address where the
dropped tail begins.
-/

open Ingest Lean Elab Command

/-- As `Ingest.elaborateFnFrom` for the prover pin, only the function's lines up to the label `cut`,
included. -/
public meta def Ingest.elaborateProverFnCut (dir fnSym short cut : String) : CommandElabM Unit := do
  let assembly ← IO.FS.readFile (← packageFile "rustc_prover/shim/asm/prover-x86v3clmul.s")
  let zeros ← IO.FS.readFile (← packageFile "rustc_prover/ingest/prover-x86_64.aligns")
  let zeroAligns := some (← IO.ofExcept (parseZeroAligns zeros))
  -- The standard library's code carries debug-line directives, which assemble to no bytes.
  let bodyDirective l :=
    if l.startsWith ".loc " || l.startsWith ".file " then pure none else x64.bodyDirective l
  let arch := { x64 with ns := "ProverX64V3Clmul", labels := true, zeroAligns, bodyDirective }
  let fns ← IO.ofExcept (functions (assembly.splitOn "\n").toArray)
  let some rawFn := fns.find? (fun f => f.name == fnSym)
    | throwError "the prover pin's assembly: missing function {fnSym}"
  let head := rawFn.lines.takeWhile fun line => trimStr line != s!"{cut}:"
  let names : Std.HashMap String String := ({} : Std.HashMap String String).insert fnSym short
  let fn ← ingestFunction arch (← getEnv) names { rawFn with lines := head.push s!"{cut}:" }
  let (files, _) := fnModules arch dir fn
  for (p, src) in files do
    elaborateSource p src

/-- One function of the `x86v3clmul` prover pin up to the label `cut`, in `ProverX64V3Clmul.<dir>.<short>`. -/
elab "ingest_x64_prover_cut " dir:str fnSym:str short:str cut:str : command =>
  Ingest.elaborateProverFnCut dir.getString fnSym.getString short.getString cut.getString
