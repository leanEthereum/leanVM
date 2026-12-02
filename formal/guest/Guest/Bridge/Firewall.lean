import Guest.Bridge.Defs
import Guest.Bridge.AlignDefs

/-! **The hint bridge's certificates read the bridge's definitions, the guest's code and their own data
alone.** Each `Bridge/Align/*` module imports the definitions (`Bridge.Defs`, `Bridge.AlignDefs`, which adds the executor's power table and tries), the powers of `g` and the jump table (`Data.Pows`), the advice by function
(`Statement.Data.AdviceHints`), its pack's code and certificates (`Bundle`) and its functions' core IR (`Core`). This
module fails to build if the definitions reach the bridge's proofs, B1's, the protocol's, the schemes' or
the honest prover beyond its executor (`Isa.Statement.Execute`, whose `Hint` the bridge reads), as
`Guest/BytecodeLevel/CertFirewall.lean` does for the other certificates, or if what an importer of the definitions sees
reaches the guest's data, as `ViewFirewall.lean` does. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let forbidden := [`Guest.Bridge.Prefix, `Guest.Bridge.Cells, `Guest.Bridge.Track,
    `Guest.Bridge.RefTrace, `Guest.Bridge.RefHonest, `Guest.Bridge.TrackHonest, `Guest.Mode,
    `Guest.Functions, `Iop.Bridges, `Iop.Field, `Iop.Proximity, `Iop.RoundByRound, `Iop.Stack,
    `Iop.StackClaims, `Iop.Statement.Verifier, `Iop.Verifier, `Pcs.Bridges, `Pcs.Extraction,
    `Pcs.Proximity, `Pcs.RingFields, `Pcs.RingMap, `Pcs.RingVerifier, `Pcs.Rom, `Pcs.Verifier,
    `Pcs.Whir, `Zkvm.Bridges, `Zkvm.EndToEnd, `Zkvm.Extraction, `Zkvm.FiatShamir, `Zkvm.PcsBridge,
    `Zkvm.Piop.Bus, `Zkvm.Piop.BusSecurity, `Zkvm.Piop.Fingerprint, `Zkvm.Piop.FixedColumns,
    `Zkvm.Piop.Keccak, `Zkvm.Piop.LeanIsa, `Zkvm.Piop.PublicInput, `Zkvm.Piop.Spine,
    `Zkvm.Piop.TableSumcheck, `Zkvm.Verifier, `Zkvm.Facts.Verifier, `Guest.Logic, `Guest.Bytecode,
    `Guest.Prover, `Isa.Execute, `Pcs.Prover, `Zkvm.Prover, `LeanXmss, `Sphincs, `LeanDa, `Common,
    `Zkvm.Statement.LeanVm, `Guest.Statement.LeanVmGuest, `LeanXmss.Statement.LeanXmss,
    `Sphincs.Statement.LeanSphincs, `LeanDa.Statement.LeanDa, `Zkvm.Statement.CostMachine,
    `Guest.Statement.Theorems, `Guest.Statement.Corollaries]
  let reached := env.header.moduleNames.filter fun m ↦
    forbidden.any (fun f ↦ f.isPrefixOf m && !(f == `Common && ((`Common.Statement).isPrefixOf m ||
      m == `Common.FieldBits || m == `Common.GetElemDecide))) ||
      ([`Iop.Statement.Prover, `Pcs.Statement.Prover, `Zkvm.Statement.Prover].any (·.isPrefixOf m))
  unless reached.isEmpty do
    throwError m!"the hint bridge's certificates import {reached.toList}: keep the definitions in \
      modules that do not (see `LeanVM/Guest/Bridge/Firewall.lean`)"
  let data : Std.HashMap Name ModuleData :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (fun m (n, d) ↦ m.insert n d) {}
  let guestData := [`Guest.Data, `Guest.Statement.Data, `Guest.Pack, `Guest.Glob, `Guest.CoreData,
    `Guest.FunctionTable]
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
      `LeanVM/Guest/Bridge/Firewall.lean`)"
