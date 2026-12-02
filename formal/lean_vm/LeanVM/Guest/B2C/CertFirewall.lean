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

/-! **The kernel-checked certificates of the guest program read its code and the checks alone.**
The generated certificates (`Pack/*/Emit*`, `Checked`, `Memory/GuestCnt`) are most of
`lean_vm`'s kernel evaluation, and a module is rebuilt whenever what a module it
imports exports changes. The bases imported here (`Emit.EmitK2`, `Emit.CplK`, `Emit.PackOk`, `Emit.ShareK`,
`CheckView`, `CheckWinC`, `B2C.Defs`, `Pow`, `Bridge.Idx` (the program's lists by index), `Frames`, `Memory.Family`,
`Memory.FamilySound`) import the guest program's code, its compiled form and the functions the checks evaluate (of
the statement: the ISA, the field, the verifier's definitions and the bytecode), not the guest's statement, the
program logic, B1's proofs, the protocol's, the verifier's facts, the schemes, LeanDA or `common` beyond the
fields' bridge (`Common.FieldBridge`, `Common.FieldModulus`): an edit there
rebuilds no module importing only them. This module, which imports them, fails to build if their imports reach any
of those.

The certificates also import bases this module does not guard, because their imports reach the guest's statement:
`Emit.Fast`, `Emit.WinC` and `Emit.WinS` (through `Emit.Cpl.Instr`) and `CheckStatic`, the packs', and
`B2C.ArmBound` (through `B2C.Cells`), `Memory/GuestCnt`'s, import `CheckSound`, whose `Exec` imports `Bytecode`,
`Logic` and `Statement.LeanVmGuest`, and through it `Statement.LeanVm`, the prover's and the verifier's statements and
the schemes'; `Emit.Win`, which `Emit.WinC` imports, reaches `Statement.Prover.Execute` through
`Bridge.ProgAlSlice`. Neither reaches B1's proofs, the protocol's, the verifier's facts, the schemes' proofs or
`common` beyond the fields' bridge. -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  -- The fields' bridge is allowed: `K`'s and `E`'s instances.
  let fieldBridge := [`Common.FieldBridge, `Common.FieldModulus]
  let forbidden := [`LeanVM.Guest.B1, `LeanVM.Protocol, `LeanVM.Facts.Verifier, `LeanVM.Guest.Logic,
    `LeanVM.Guest.Bytecode, `LeanXmss, `Sphincs, `LeanDa, `Common, `Statement.LeanVm,
    `Statement.LeanVmGuest, `Statement.Prover, `Statement.LeanXmss,
    `Statement.LeanSphincs, `Statement.LeanDa, `Statement.CostMachine,
    `Statement.Theorems, `Statement.Corollaries]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦
    forbidden.any (·.isPrefixOf m) && !fieldBridge.contains m
  unless reached.isEmpty do
    throwError m!"the guest's certificates import {reached.toList}: keep the functions they \
      evaluate in modules that do not (see `LeanVM/Guest/B2C/CertFirewall.lean`)"
