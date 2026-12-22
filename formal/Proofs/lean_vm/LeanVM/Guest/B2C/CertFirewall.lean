import LeanVM.Guest.Emit.EmitK2
import LeanVM.Guest.Emit.CplK
import LeanVM.Guest.Emit.PackOk
import LeanVM.Guest.Emit.ShareK
import LeanVM.Guest.CheckView
import LeanVM.Guest.CheckWinC
import LeanVM.Guest.B2C.Defs
import LeanVM.Guest.Pow
import LeanVM.Guest.Bridge.Idx
import LeanVM.Guest.Frames
import LeanVM.Guest.Memory.Family
import LeanVM.Guest.Memory.FamilySound
import LeanVM.Guest.Emit.Fast
import LeanVM.Guest.Emit.WinS
import LeanVM.Guest.CheckStatic
import LeanVM.Guest.B2C.ArmBound

/-! **The kernel-checked certificates of the guest program read its code and the checks alone.** The
generated certificates (`Pack/*/Emit*`, `Checked`, `Memory/GuestCnt`) are most of `lean_vm`'s kernel
evaluation, and a module is rebuilt whenever what a module it imports exports changes. The bases
imported here (`Emit.EmitK2`, `Emit.CplK`, `Emit.PackOk`, `Emit.ShareK`, `Emit.Fast`, `Emit.WinS`
(with `Emit.WinC` and `Emit.Win`), `CheckView`, `CheckWinC`, `CheckStatic`, `B2C.Defs`,
`B2C.ArmBound`, `Pow`, `Bridge.Idx` (the program's lists by index), `Frames`, `Memory.Family`,
`Memory.FamilySound`) import the guest program's code, its compiled form and the functions the
checks evaluate (of the statement: the ISA, the field and the bytecode), not the guest's
statement, the program logic, B1's proofs, the protocol's, the verifier's facts, the schemes, LeanDA
or `common` beyond the fields' laws (`Common.KBits`, `Common.FieldLaws`, `Common.FieldBridgeK`,
`Common.FieldModulus`) and the generator `g`'s certificate (`Common.Generator.*`): an edit there rebuilds no module importing only them. Only `Emit.Fast` and
`Emit.WinS` also reach the executor `Spec.Prover.Execute`, through `Emit.Win`'s bridge slices,
which read its `Hint`. This module checks each base's imports and fails to build if they reach any
of those. The checks' soundness proofs (`CheckStaticSound`, `Emit.Cpl.Seg`, `B2C.CntWeight`) import
the guest's statement; the certificates do not import them. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let fieldBridge := [`Common.KBits, `Common.FieldLaws, `Common.FieldBridgeK, `Common.FieldModulus,
    `Common.Generator.MulNBits, `Common.Generator.MulNPoly, `Common.Generator.MulN,
    `Common.Generator.PowN, `Common.Generator.PohligHellman, `Common.Generator.Generator]
  let forbidden := [`LeanVM.Guest.B1, `LeanVM.Protocol, `LeanVM.Facts.Verifier, `LeanVM.Guest.Logic,
    `LeanVM.Guest.Bytecode, `Common, `Spec.LeanVm, `Security.LeanVmSoundness, `Spec.Guest.Node,
    `Security.GuestSoundness, `Spec.Prover, `Spec.Schemes.LeanXmss, `Spec.Schemes.LeanSphincs, `Spec.Schemes.LeanDa,
    `Security.CostMachine, `Security.Theorems, `Security.Corollaries]
  let viaWin := [`LeanVM.Guest.Emit.Fast, `LeanVM.Guest.Emit.WinS]
  let data : Std.HashMap Name ModuleData :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (fun m (n, d) ↦ m.insert n d) {}
  for base in env.header.imports.map (·.module) do
    let mut seen : NameSet := {}
    let mut todo := #[base]
    while !todo.isEmpty do
      let m := todo.back!
      todo := todo.pop
      if seen.contains m then continue
      seen := seen.insert m
      if let some d := data[m]? then
        todo := todo ++ d.imports.map (·.module)
    let allowed m := fieldBridge.contains m ||
      (viaWin.contains base && m == `Spec.Prover.Execute)
    let reached := seen.toList.filter fun m ↦ forbidden.any (·.isPrefixOf m) && !allowed m
    unless reached.isEmpty do
      throwError m!"`{base}` imports {reached}: keep the functions the certificates evaluate in \
        modules that do not (see `LeanVM/Guest/B2C/CertFirewall.lean`)"
