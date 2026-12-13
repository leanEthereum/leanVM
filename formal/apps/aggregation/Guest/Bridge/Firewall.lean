import Guest.Bridge.Defs
import Guest.Bridge.AlignDefs

/-! **The hint bridge's certificates read the bridge's definitions, the guest's code and their own data
alone.** Each `Bridge/Align/*` module imports the definitions (`Bridge.Defs`, `Bridge.AlignDefs`, which adds the executor's power table and tries), the powers of `g` and the jump table (`Data.Pows`), the advice by function
(`Statement.Data.AdviceHints`), its pack's code and certificates (`Bundle`) and its functions' core IR (`Core`). This
module fails to build if the definitions reach the bridge's proofs, the function level's, the protocol's, the schemes' or
the honest prover beyond its executor (`Spec.Isa.Execute`, whose `Hint` the bridge reads), as
`BytecodeLevel/CertFirewall.lean` does for the other certificates, or if what an importer of the definitions sees
reaches the guest's data, as `Guest/ViewFirewall.lean` does. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let fieldBridge := [`Common.KBits, `Common.FieldLaws, `Common.FieldBridgeK, `Common.FieldModulus,
    `Common.Field, `Common.FieldBits, `Common.MulN, `Common.MulNBits, `Common.MulNPoly, `Common.PowN,
    `Common.GetElemDecide, `Common.KeccakLanes]
  let forbidden := [`Guest.Bridge.Prefix, `Guest.Bridge.Cells, `Guest.Bridge.Track,
    `Guest.Bridge.RefTrace,
    `Guest.Bridge.RefHonest, `Guest.Bridge.TrackHonest, `Guest.Mode,
    `Guest.Functions, `Snark.Piop, `Zkvm.Piop, `Snark.M3, `Zkvm.PcsBridge, `Pcs, `Spec.Pcs.Prover, `Spec.Iop.Prover,
    `Spec.Iop.Verifier.Script, `Snark.Rom, `Snark.Rpm, `Snark.Sponge, `Zkvm.FiatShamir, `Zkvm.EndToEnd, `Snark.Gadgets,
    `Snark.Extraction, `Zkvm.Extraction, `Zkvm.Verifier, `Snark.Bridges, `Zkvm.Bridges, `Zkvm.Facts.Verifier, `Guest.Logic,
    `Guest.Bytecode, `Snark.Prover, `Zkvm.Prover, `Isa.Execute, `LeanXmss, `Sphincs, `LeanDa, `Common, `Iop,
    `Security.LeanVm, `Spec.Zkvm.LeanVm,
    `Guest.Statement.LeanVmGuest, `Sphincs.Statement.LeanSphincs, `LeanDa.Statement.LeanDa,
    `Security.Snark, `Security.CostMachine, `Cost, `Guest.Statement.Theorems, `Guest.Statement.Corollaries,
    `Theory.Snark.Theorems, `Theory.Zkvm.Corollaries, `Theory.Pcs.Theorems]
  let reached := env.header.moduleNames.filter fun m ↦
    (forbidden.any (·.isPrefixOf m) && !fieldBridge.contains m) ||
      ((`Spec.Snark.Prover).isPrefixOf m && m != `Spec.Isa.Execute)
  unless reached.isEmpty do
    throwError m!"the hint bridge's certificates import {reached.toList}: keep the definitions in \
      modules that do not (see `Guest/Bridge/Firewall.lean`)"
  let data : Std.HashMap Name ModuleData :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (fun m (n, d) ↦ m.insert n d) {}
  let guestData := [`Guest.Data, `Guest.Statement.Data, `Guest.Pack, `Guest.Glob,
    `Guest.CoreData, `Guest.FunctionTable]
  let mut seen : NameSet := {}
  let mut todo := #[`Guest.Bridge.Defs, `Guest.Bridge.AlignDefs]
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some d := data[m]? then
      for i in d.imports do
        if i.isExported || i.isMeta then todo := todo.push i.module
  let shown := seen.toList.filter fun m ↦ guestData.any (·.isPrefixOf m)
  unless shown.isEmpty do
    throwError m!"`Guest.Bridge.Defs` or `AlignDefs` shows the guest's data {shown}: keep it out (see \
      `Guest/Bridge/Firewall.lean`)"
