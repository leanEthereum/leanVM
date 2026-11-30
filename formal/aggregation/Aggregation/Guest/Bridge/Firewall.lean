import Aggregation.Guest.Bridge.Defs
import Aggregation.Guest.Bridge.AlignDefs

/-! **The hint bridge's certificates read the bridge's definitions, the guest's code and their own data
alone.** Each `Bridge/Align/*` module imports the definitions (`Bridge.Defs`, `Bridge.AlignDefs`, which adds the executor's power table and tries), the powers of `g` and the jump table (`Data.Pows`), the advice by function
(`Statement.Data.AdviceHints`), its pack's code and certificates (`Bundle`) and its functions' core IR (`Core`). This
module fails to build if the definitions reach the bridge's proofs, B1's, the protocol's, the schemes' or
the honest prover beyond its executor (`Isa.Statement.Execute`, whose `Hint` the bridge reads), as
`B2C/CertFirewall.lean` does for the other certificates, or if what an importer of the definitions sees
reaches the guest's data, as `ViewFirewall.lean` does. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let forbidden := [`Aggregation.Guest.Bridge.Prefix, `Aggregation.Guest.Bridge.Cells, `Aggregation.Guest.Bridge.Track,
    `Aggregation.Guest.Bridge.RefTrace,
    `Aggregation.Guest.Bridge.RefHonest, `Aggregation.Guest.Bridge.TrackHonest, `Aggregation.Guest.Mode,
    `Aggregation.Guest.B1, `Snark.Piop, `Snark.PcsBridge, `Pcs, `Pcs.Statement.Prover, `Snark.FiatShamir, `Snark.EndToEnd,
    `Snark.Extraction, `Snark.Verifier, `Snark.Bridges, `Snark.Facts.Verifier, `Aggregation.Guest.Logic,
    `Aggregation.Guest.Bytecode, `Snark.Prover, `Isa.Execute, `Aggregation.Prover, `LeanXmss, `Sphincs, `LeanDa, `Common, `Snark.Statement.LeanVm,
    `Aggregation.Statement.LeanVmGuest, `Sphincs.Statement.LeanSphincs, `LeanDa.Statement.LeanDa,
    `Snark.Statement.CostMachine, `Cost, `Aggregation.Statement.Theorems, `Aggregation.Statement.Corollaries,
    `Snark.Statement.Theorems, `Pcs.Statement.Theorems]
  let reached := env.header.moduleNames.filter fun m ↦
    forbidden.any (fun f ↦ f.isPrefixOf m && !(f == `Common && ((`Common.Statement).isPrefixOf m ||
      m == `Common.Field || m == `Common.FieldBits || m == `Common.GetElemDecide)) &&
      !(f == `Pcs && (`Pcs.Statement).isPrefixOf m)) ||
      ((`Snark.Statement.Prover).isPrefixOf m && m != `Isa.Statement.Execute)
  unless reached.isEmpty do
    throwError m!"the hint bridge's certificates import {reached.toList}: keep the definitions in \
      modules that do not (see `Aggregation/Guest/Bridge/Firewall.lean`)"
  let data : Std.HashMap Name ModuleData :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (fun m (n, d) ↦ m.insert n d) {}
  let guestData := [`Aggregation.Guest.Data, `Aggregation.Statement.Data, `Aggregation.Guest.Pack, `Aggregation.Guest.Glob,
    `Aggregation.Guest.CoreData, `Aggregation.Guest.FunctionTable]
  let mut seen : NameSet := {}
  let mut todo := #[`Aggregation.Guest.Bridge.Defs, `Aggregation.Guest.Bridge.AlignDefs]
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
    throwError m!"`Aggregation.Guest.Bridge.Defs` or `AlignDefs` shows the guest's data {shown}: keep it out (see \
      `Aggregation/Guest/Bridge/Firewall.lean`)"
