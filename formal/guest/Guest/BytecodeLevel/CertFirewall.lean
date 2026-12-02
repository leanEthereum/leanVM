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

/-! **The kernel-checked certificates of the guest program read its code and the checks alone.**
The generated certificates (`Pack/*/Emit*`, `Checked`, `Memory/GuestCnt`) are most of
`lean_vm`'s kernel evaluation, and a module is rebuilt whenever what a module it
imports exports changes. The bases imported here (`Emit.EmitK2`, `Emit.CplK`, `Emit.PackOk`, `Emit.ShareK`,
`CheckView`, `CheckWinC`, `B2C.Defs`, `Pow`, `Bridge.Idx` (the program's lists by index), `Frames`, `Memory.Family`,
`Memory.FamilySound`) import the guest program's code, its compiled form and the functions the checks evaluate (of
the statement: the ISA, the field, the verifier's definitions and the bytecode), not the guest's statement, the
program logic, B1's proofs, the protocol's, the verifier's facts, the schemes, LeanDA or `common`: an edit there
rebuilds no module importing only them. This module, which imports them, fails to build if their imports reach any
of those.

The certificates also import bases this module does not guard, because their imports reach the guest's statement:
`Emit.Fast`, `Emit.WinC` and `Emit.WinS` (through `Emit.Cpl.Instr`) and `CheckStatic`, the packs', and
`B2C.ArmBound` (through `B2C.Cells`), `Memory/GuestCnt`'s, import `CheckSound`, whose `Exec` imports `Bytecode`,
`Logic` and `Guest.Statement.LeanVmGuest`, and through it `Zkvm.Statement.LeanVm`, the prover's and the verifier's statements and
the schemes'; `Emit.Win`, which `Emit.WinC` imports, reaches `Isa.Statement.Execute` through
`Bridge.ProgAlSlice`. Neither reaches B1's proofs, the protocol's, the verifier's facts, the schemes' proofs or
`common`. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let forbidden := [`Guest.Functions, `Iop.Bridges, `Iop.Field, `Iop.Proximity, `Iop.RoundByRound,
    `Iop.Stack, `Iop.StackClaims, `Iop.Statement.Verifier, `Iop.Verifier, `Pcs.Bridges,
    `Pcs.Extraction, `Pcs.Proximity, `Pcs.RingFields, `Pcs.RingMap, `Pcs.RingVerifier, `Pcs.Rom,
    `Pcs.Verifier, `Pcs.Whir, `Zkvm.Bridges, `Zkvm.EndToEnd, `Zkvm.Extraction, `Zkvm.FiatShamir,
    `Zkvm.PcsBridge, `Zkvm.Piop.Bus, `Zkvm.Piop.BusSecurity, `Zkvm.Piop.Fingerprint,
    `Zkvm.Piop.FixedColumns, `Zkvm.Piop.Keccak, `Zkvm.Piop.LeanIsa, `Zkvm.Piop.PublicInput,
    `Zkvm.Piop.Spine, `Zkvm.Piop.TableSumcheck, `Zkvm.Verifier, `Zkvm.Facts.Verifier, `Guest.Logic,
    `Guest.Bytecode, `LeanXmss, `Sphincs, `LeanDa, `Common, `Zkvm.Statement.LeanVm,
    `Guest.Statement.LeanVmGuest, `Iop.Statement.Prover, `Isa.Statement.Execute,
    `Pcs.Statement.Prover, `Zkvm.Statement.Prover, `LeanXmss.Statement.LeanXmss,
    `Sphincs.Statement.LeanSphincs, `LeanDa.Statement.LeanDa, `Zkvm.Statement.CostMachine,
    `Guest.Statement.Theorems, `Guest.Statement.Corollaries]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    forbidden.any (fun f ↦ f.isPrefixOf m && !(f == `Common && ((`Common.Statement).isPrefixOf m ||
      m == `Common.FieldBits || m == `Common.GetElemDecide)))
  unless reached.isEmpty do
    throwError m!"the guest's certificates import {reached.toList}: keep the functions they \
      evaluate in modules that do not (see `LeanVM/Guest/B2C/CertFirewall.lean`)"
