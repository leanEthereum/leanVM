import Guest.BytecodeLevel.CompletenessCerts.Skel
import Guest.BytecodeLevel.CompletenessCerts.Seg
import Guest.BytecodeLevel.ShareLSeg
import Guest.BytecodeLevel.ShareChecked
import Guest.CheckWinC
import Guest.Bridge.Idx
import Guest.Memory.Family

/-! **The kernel-checked certificates of the guest program read its code and the checks alone.**
The generated certificates (`Pack/*/Cplc*`, `BytecodeLevel/Shared`, `Checked`, `Memory/GuestCnt`) are most of
`guest`'s kernel evaluation, and a module is rebuilt whenever what a module it
imports exports changes. Each imports its family's bases (`BytecodeLevel.CompletenessCerts.Skel`, `BytecodeLevel.CompletenessCerts.Seg`, `BytecodeLevel.ShareLSeg` and `BytecodeLevel.ShareChecked`,
`CheckWinC`, `Memory.Family`, and `Bridge.Idx`, the program's lists by index), and those import the guest program's code, its compiled form
and the functions the checks evaluate (of the statement: the ISA, the field, the verifier's
definitions and the bytecode), not the guest's statement, the program logic, the function level's proofs, the
protocol's, the verifier's facts, the schemes, LeanDA or `common`: an edit there rebuilds no
certificate. This module, which imports the bases, fails to build if their imports reach any of
those. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let forbidden := [`Guest.Functions, `Snark.Piop, `Zkvm.Piop, `Snark.M3, `Zkvm.PcsBridge, `Pcs, `Snark.Rom, `Snark.Rpm, `Snark.Sponge,
    `Zkvm.FiatShamir, `Zkvm.EndToEnd, `Snark.Gadgets,
    `Snark.Extraction, `Zkvm.Extraction, `Zkvm.Verifier, `Snark.Bridges, `Zkvm.Bridges, `Zkvm.Facts.Verifier, `Guest.Logic,
    `Guest.Bytecode, `LeanXmss, `Sphincs, `LeanDa, `Common, `Iop, `Zkvm.Statement.LeanVm,
    `Guest.Statement.LeanVmGuest, `Snark.Statement.Prover, `Zkvm.Statement.Prover, `Pcs.Statement.Prover,
    `Iop.Statement.Prover, `Iop.Statement.Verifier.Script,
    `Sphincs.Statement.LeanSphincs, `LeanDa.Statement.LeanDa, `Zkvm.Statement.CostMachine, `Cost,
    `Guest.Statement.Theorems, `Guest.Statement.Corollaries,
    `Snark.Statement.Theorems, `Zkvm.Statement.Theorems, `Pcs.Statement.Theorems]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    forbidden.any (fun f ↦ f.isPrefixOf m && !(f == `Common && ((`Common.Statement).isPrefixOf m ||
      m == `Common.Field || m == `Common.FieldBits || m == `Common.GetElemDecide || m == `Common.KeccakLanes)) &&
      !(f == `Pcs && (`Pcs.Statement).isPrefixOf m) && !(f == `Iop && (`Iop.Statement).isPrefixOf m))
  unless reached.isEmpty do
    throwError m!"the guest's certificates import {reached.toList}: keep the functions they \
      evaluate in modules that do not (see `Guest/BytecodeLevel/CertFirewall.lean`)"
