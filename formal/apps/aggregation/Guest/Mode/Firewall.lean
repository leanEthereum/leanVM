import Guest.Mode.Abs
import Guest.Data.Pows

/-! **The walk's domain reads the guest's code and its view alone.** `Mode.Abs` (the domain and the step
rules, which the core route's frame walk `CoreMode/Frame.lean` imports, and through it the generated frame
walks) imports `Guest.ExecCore`, `Mode.Bucket` and `Spec.Isa.Execute` (whose `Op` and `Hint` the walk
reads), and no proof. This module imports `Mode.Abs` and, separately, `Data.Pows` (the powers of `g` and the
jump table), and fails to build if either reaches the rest of `Mode/` (the step rules' soundness proofs),
the honest prover's proofs (`LeanVM.Prover`), the function level's, the protocol's, the schemes' or the honest prover beyond
its executor, as `BytecodeLevel/CertFirewall.lean` does for its certificates, or if what an importer of `Mode.Abs`
sees reaches the guest's data, as `Guest/ViewFirewall.lean` does. It checks what these two modules import, not
each generated frame walk, whose imports (its pack's data among them) are its own. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let fieldBridge := [`Common.KBits, `Common.FieldLaws, `Common.FieldBridgeK, `Common.FieldModulus,
    `Common.Field, `Common.FieldBits, `Common.MulN, `Common.MulNBits, `Common.MulNPoly, `Common.PowN,
    `Common.GetElemDecide, `Common.KeccakLanes]
  let forbidden := [`Snark.Prover, `Zkvm.Prover, `Isa.Execute, `Guest.Functions, `Snark.Piop, `Zkvm.Piop,
    `Snark.M3, `Zkvm.PcsBridge, `Pcs, `Spec.Pcs.Prover, `Spec.Iop.Prover, `Spec.Iop.Verifier.Script,
    `Snark.Rom, `Snark.Rpm, `Snark.Sponge, `Zkvm.FiatShamir, `Zkvm.EndToEnd, `Snark.Gadgets, `Snark.Extraction, `Zkvm.Extraction, `Zkvm.Verifier,
    `Snark.Bridges, `Zkvm.Bridges, `Zkvm.Facts.Verifier, `Guest.Logic, `Guest.Bytecode, `LeanXmss, `Sphincs, `LeanDa,
    `Common, `Iop, `Security.LeanVm, `Spec.Zkvm.LeanVm, `Guest.Statement.LeanVmGuest, `Sphincs.Statement.LeanSphincs,
    `LeanDa.Statement.LeanDa, `Security.Snark, `Security.CostMachine, `Cost, `Guest.Statement.Theorems,
    `Guest.Statement.Corollaries,
    `Theory.Snark.Theorems, `Theory.Zkvm.Corollaries, `Theory.Pcs.Theorems]
  let reached := env.header.moduleNames.filter fun m ↦
    (forbidden.any (·.isPrefixOf m) && !fieldBridge.contains m) ||
      ((`Guest.Mode).isPrefixOf m && m != `Guest.Mode.Abs && m != `Guest.Mode.Bucket) ||
      ((`Spec.Snark.Prover).isPrefixOf m && m != `Spec.Isa.Execute)
  unless reached.isEmpty do
    throwError m!"the walk's domain imports {reached.toList}: keep the walk in modules \
      that do not (see `Guest/Mode/Firewall.lean`)"
  let data : Std.HashMap Name ModuleData :=
    (env.header.moduleNames.zip env.header.moduleData).foldl (fun m (n, d) ↦ m.insert n d) {}
  let guestData := [`Guest.Data, `Guest.Statement.Data, `Guest.Pack, `Guest.Glob,
    `Guest.CoreData, `Guest.FunctionTable]
  let mut seen : NameSet := {}
  let mut todo := #[`Guest.Mode.Abs]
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
    throwError m!"`Guest.Mode.Abs` shows the guest's data {shown}: keep it out (see \
      `Guest/Mode/Firewall.lean`)"
