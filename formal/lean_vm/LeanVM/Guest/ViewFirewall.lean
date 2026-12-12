import LeanVM.Guest.CheckView
import LeanVM.Guest.Emit.EmitK2
import LeanVM.Guest.Emit.CplK
import LeanVM.Guest.Emit.ShareK
import LeanVM.Guest.Emit.PackOk
import LeanVM.Guest.Emit.Win
import LeanVM.Guest.B2C.ChainCheck
import LeanVM.Guest.Emit.Fast
import LeanVM.Guest.Emit.WinS
import LeanVM.Guest.CheckStatic

/-! **A function's checks over its view import no other function's data.** A function's emitter
checks (`Pack/*/Emit*`) import its own code, core IR and certificate, its callees' signatures, the
jump table and the powers of `g` (`Data.Pows`), and the checks' definitions (`CheckView`,
`Emit.EmitK2`, `Emit.CplK`, `Emit.ShareK`, `Emit.PackOk`, `Emit.Win`, `Emit.WinC`, `Emit.WinS`,
`Emit.Fast`, `CheckStatic`, `ChainCheck`). Through these bases, an edit of another function's data
rebuilds none of them: this module fails to build if what an importer of those definitions sees (by
Lake's rule: the module and its public imports, transitively) reaches the guest's data. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let forbidden := [`LeanVM.Guest.Data, `Statement.Data, `LeanVM.Guest.Pack, `LeanVM.Guest.Glob,
    `LeanVM.Guest.CoreData, `LeanVM.Guest.FunctionTable, `LeanVM.Guest.Bytecode]
  let data : Std.HashMap Name ModuleData :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (fun m (n, d) ↦ m.insert n d) {}
  for root in [`LeanVM.Guest.CheckView, `LeanVM.Guest.Emit.EmitK2, `LeanVM.Guest.Emit.CplK,
      `LeanVM.Guest.Emit.ShareK, `LeanVM.Guest.Emit.PackOk, `LeanVM.Guest.Emit.Win,
      `LeanVM.Guest.Emit.WinC, `LeanVM.Guest.Emit.WinS, `LeanVM.Guest.Emit.Fast,
      `LeanVM.Guest.CheckStatic, `LeanVM.Guest.B2C.ChainCheck] do
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let m := todo.back!
      todo := todo.pop
      if seen.contains m then continue
      seen := seen.insert m
      if let some d := data[m]? then
        for i in d.imports do
          if i.isExported || i.isMeta then todo := todo.push i.module
    let reached := seen.toList.filter fun m ↦ forbidden.any (·.isPrefixOf m)
    unless reached.isEmpty do
      throwError m!"`{root}` shows the guest's data {reached}: keep it out (see \
        `LeanVM/Guest/ViewFirewall.lean`)"
