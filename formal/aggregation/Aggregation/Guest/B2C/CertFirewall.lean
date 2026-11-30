import Aggregation.Guest.B2C.Cplc.Skel
import Aggregation.Guest.B2C.Cplc.Seg
import Aggregation.Guest.B2C.ShareLSeg
import Aggregation.Guest.B2C.ShareChecked
import Aggregation.Guest.CheckWinC
import Aggregation.Guest.Bridge.Idx
import Aggregation.Guest.Memory.Family

/-! **The kernel-checked certificates of the guest program read its code and the checks alone.**
The generated certificates (`Pack/*/Cplc*`, `B2C/Shared`, `Checked`, `Memory/GuestCnt`) are most of
`aggregation`'s kernel evaluation, and a module is rebuilt whenever what a module it
imports exports changes. Each imports its family's bases (`B2C.Cplc.Skel`, `B2C.Cplc.Seg`, `B2C.ShareLSeg` and `B2C.ShareChecked`,
`CheckWinC`, `Memory.Family`, and `Bridge.Idx`, the program's lists by index), and those import the guest program's code, its compiled form
and the functions the checks evaluate (of the statement: the ISA, the field, the verifier's
definitions and the bytecode), not the guest's statement, the program logic, B1's proofs, the
protocol's, the verifier's facts, the schemes, LeanDA or `common`: an edit there rebuilds no
certificate. This module, which imports the bases, fails to build if their imports reach any of
those. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let forbidden := [`Aggregation.Guest.B1, `Snark.Piop, `Snark.PcsBridge, `Pcs, `Snark.FiatShamir, `Snark.EndToEnd,
    `Snark.Extraction, `Snark.Verifier, `Snark.Bridges, `Snark.Facts.Verifier, `Aggregation.Guest.Logic,
    `Aggregation.Guest.Bytecode, `LeanXmss, `Sphincs, `LeanDa, `Common, `Snark.Statement.LeanVm,
    `Aggregation.Statement.LeanVmGuest, `Snark.Statement.Prover, `Pcs.Statement.Prover,
    `Sphincs.Statement.LeanSphincs, `LeanDa.Statement.LeanDa, `Snark.Statement.CostMachine, `Cost,
    `Aggregation.Statement.Theorems, `Aggregation.Statement.Corollaries,
    `Snark.Statement.Theorems, `Pcs.Statement.Theorems]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    forbidden.any (fun f ↦ f.isPrefixOf m && !(f == `Common && ((`Common.Statement).isPrefixOf m ||
      m == `Common.Field || m == `Common.FieldBits || m == `Common.GetElemDecide)) &&
      !(f == `Pcs && (`Pcs.Statement).isPrefixOf m))
  unless reached.isEmpty do
    throwError m!"the guest's certificates import {reached.toList}: keep the functions they \
      evaluate in modules that do not (see `Aggregation/Guest/B2C/CertFirewall.lean`)"
