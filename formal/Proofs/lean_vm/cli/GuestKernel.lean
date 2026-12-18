import LeanVM.Cli.GuestKernelT

/-!
# `guest-kernel`: the kernel's checks of the guest through the checked back end

Places the guest (the back end's input as `guest-traced` makes it, `GuestInput.input`) natively,
runs the pipeline's own check (`GuestKernelT.check`: `compileTraced` against the statement's data)
and writes the modules of `Guest/Compiled/K/` in which the kernel decides what the checked back end
and the pipeline check of every entry beyond the per-function completeness test:
`GuestKernelM.files` (the `M*`, `H*` and `MB*` modules and `MAll.lean`: modedness, the loop shape,
the jump tables' slots) and `GuestKernelT.files` (the `T*` modules: hoisting, streams, advice,
offsets, constants). A file of that directory no longer written is removed.

`lake exe guest-kernel --check` writes nothing and fails when a file differs or is stale. Every
state written out is computed here natively; the kernel checks each step.
-/

open LeanVM.Compiler LeanVM.Guest.Compiled.GuestInput

def kernelDir : System.FilePath := "LeanVM/Guest/Compiled/K"

def main (args : List String) : IO UInt32 := do
  let check := args.contains "--check"
  let P ← input
  let .ok (pls, _) := placeProgram P | IO.eprintln "guest-kernel: the guest's placement fails"; return 1
  let fsizes ← match GuestKernelT.check P with
    | .ok s => pure s
    | .error e => IO.eprintln s!"guest-kernel: {e}"; return 1
  let advice ← GuestKernelT.dataParts "AdviceHints"
  let bytecode ← GuestKernelT.dataParts "Bytecode"
  let files ← match GuestKernelM.files P pls, GuestKernelT.files P pls fsizes advice bytecode with
    | .ok fm, .ok ft => pure (fm ++ ft)
    | .error e, _ | _, .error e => IO.eprintln s!"guest-kernel: {e}"; return 1
  if !check then IO.FS.createDirAll kernelDir
  let existing ← if ← kernelDir.pathExists then
      (System.FilePath.readDir kernelDir).map fun es => es.toList.filterMap fun e =>
        let s := e.fileName
        if s.endsWith ".lean" then some (String.ofList (s.toList.take (s.length - 5))) else none
    else pure []
  let mut bad : Array String := #[]
  let mut written := 0
  for (m, t) in files do
    let p := kernelDir / s!"{m}.lean"
    let same ← do
      if ← p.pathExists then
        let s ← IO.FS.readFile p
        pure (s == t)
      else pure false
    if check then
      if !same then bad := bad.push m
    else if !same then
      IO.FS.writeFile p t
      written := written + 1
  for m in existing.filter fun m => !files.any (·.1 == m) do
    if check then bad := bad.push m else IO.FS.removeFile (kernelDir / s!"{m}.lean")
  if !bad.isEmpty then
    IO.eprintln s!"stale: {bad.toList}: run `lake exe guest-kernel`"
    return 1
  IO.println s!"{files.length} modules{if check then "" else s!", {written} written"}"
  return 0
