import Guest.Emit.EmitK2
import Guest.Emit.CplK
import Guest.Emit.PackOk
import Guest.Emit.ShareK
import Guest.CheckView
import Guest.CheckWinC
import Guest.BytecodeLevel.Defs
import Guest.Pow
import Guest.Bridge.Idx
import Guest.Frames
import Guest.Memory.Family
import Guest.Memory.FamilySound
import Guest.Emit.Fast
import Guest.Emit.WinS
import Guest.CheckStatic
import Guest.BytecodeLevel.ArmBound

/-! **The kernel-checked certificates of the guest program read its code and the checks alone.** The
generated certificates (`Pack/*/Emit*`, `Checked`, `Memory/GuestCnt`) are most of `guest`'s kernel
evaluation, and a module is rebuilt whenever what a module it imports exports changes. The bases
imported here (`Emit.EmitK2`, `Emit.CplK`, `Emit.PackOk`, `Emit.ShareK`, `Emit.Fast`, `Emit.WinS`
(with `Emit.WinC` and `Emit.Win`), `CheckView`, `CheckWinC`, `CheckStatic`, `BytecodeLevel.Defs`,
`BytecodeLevel.ArmBound`, `Pow`, `Bridge.Idx` (the program's lists by index), `Frames`, `Memory.Family`,
`Memory.FamilySound`) import the guest program's code, its compiled form and the functions the
checks evaluate (of the statement: the ISA, the field and the bytecode), not the guest's
statement, the program logic, the function level's proofs, the protocol's, the verifier's facts, the
schemes, LeanDA or `common` beyond the fields' laws (`Common.KBits`, `Common.FieldLaws`,
`Common.FieldBridgeK`, `Common.FieldModulus`, and the field lemmas the checks read): an edit there
rebuilds no module importing only them. This module checks each base's imports and fails to build
if they reach any of those. The checks' soundness proofs (`CheckStaticSound`, `Emit.Complete.Seg`,
`BytecodeLevel.CntWeight`) import the guest's statement; the certificates do not import them. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let fieldBridge := [`Common.KBits, `Common.FieldLaws, `Common.FieldBridgeK, `Common.FieldModulus,
    `Common.Field, `Common.FieldBits, `Common.MulN, `Common.MulNBits, `Common.MulNPoly, `Common.PowN,
    `Common.GetElemDecide, `Common.KeccakLanes]
  let forbidden := [`Guest.Functions, `Snark.Piop, `Zkvm.Piop, `Snark.M3, `Zkvm.PcsBridge, `Pcs, `Snark.Rom, `Snark.Rpm, `Snark.Sponge,
    `Zkvm.FiatShamir, `Zkvm.EndToEnd, `Snark.Gadgets,
    `Snark.Extraction, `Zkvm.Extraction, `Zkvm.Verifier, `Snark.Bridges, `Zkvm.Bridges, `Zkvm.Facts.Verifier, `Guest.Logic,
    `Guest.Bytecode, `LeanXmss, `Sphincs, `LeanDa, `Common, `Iop, `Security.LeanVm, `Spec.Zkvm.LeanVm,
    `Guest.Statement.LeanVmGuest, `Spec.Snark.Prover, `Spec.Pcs.Prover,
    `Spec.Iop.Prover, `Spec.Iop.Verifier.Script,
    `Sphincs.Statement.LeanSphincs, `LeanDa.Statement.LeanDa, `Security.Snark, `Security.CostMachine, `Cost,
    `Guest.Statement.Theorems, `Guest.Statement.Corollaries,
    `Theory.Snark.Theorems, `Theory.Zkvm.Corollaries, `Theory.Pcs.Theorems]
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
    let reached := seen.toList.filter fun m ↦ forbidden.any (·.isPrefixOf m) && !fieldBridge.contains m
    unless reached.isEmpty do
      throwError m!"`{base}` imports {reached}: keep the functions the certificates evaluate in \
        modules that do not (see `Guest/BytecodeLevel/CertFirewall.lean`)"
