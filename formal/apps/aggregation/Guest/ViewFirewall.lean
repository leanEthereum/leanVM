import Guest.CheckView
import Guest.Emit.EmitK2
import Guest.Emit.CplK
import Guest.Emit.ShareK
import Guest.Emit.PackOk
import Guest.Emit.Win
import Guest.BytecodeLevel.ChainCheck

/-! **A function's checks over its view import no other function's data.** A function's emitter checks
(`Pack/*/Emit*`) import its own code, core IR and certificate, its callees' signatures, the jump table and the powers
of `g` (`Data.Pows`), and the checks' definitions (`CheckView`, `Emit.EmitK2`, `Emit.CplK`, `Emit.ShareK`,
`Emit.PackOk`, `Emit.Win`, `ChainCheck`). Through these bases, an edit of another function's data rebuilds none of
them: this module fails to build if what an importer of those definitions sees (by Lake's rule: the module and its
public imports, transitively) reaches the guest's data.

The emitter checks also import `Emit.Fast`, `Emit.WinC`, `Emit.WinS` and `CheckStatic`, which this module does not
guard: they see the program's data, through `Emit.Complete.Plumbs`' `BytecodeLevel.Defs` (`Glob`, `Frames`) and `CheckSound`'s
`Exec` (`Bytecode`, `Guest.Statement.LeanVmGuest`), so an edit of one function's data can rebuild every pack. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let forbidden := [`Guest.Data, `Guest.Statement.Data, `Guest.Pack, `Guest.Glob,
    `Guest.CoreData, `Guest.FunctionTable, `Guest.Bytecode]
  let data : Std.HashMap Name ModuleData :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (fun m (n, d) ↦ m.insert n d) {}
  for root in [`Guest.CheckView, `Guest.Emit.EmitK2, `Guest.Emit.CplK,
      `Guest.Emit.ShareK, `Guest.Emit.PackOk, `Guest.Emit.Win,
      `Guest.BytecodeLevel.ChainCheck] do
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
        `Guest/ViewFirewall.lean`)"
