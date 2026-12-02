import Guest.Emit.EmitK2
import Guest.Emit.CplK
import Guest.Emit.PackOk
import Guest.Emit.ShareK
import Guest.Emit.Win
import Guest.CheckView
import Guest.CheckWinC
import Guest.BytecodeLevel.Defs
import Guest.Pow
import Guest.Bridge.Idx
import Guest.Frames
import Guest.Memory.Family
import Guest.Memory.FamilySound

/-! **The guest's certificates do not read the verifier's statement.** The certificates of
`Pack/*/Emit*`, `Checked` and the memory layer (`Memory/GuestCnt`), most of the
kernel evaluation, read the guest's code, the ISA and the field (`Common.Statement.Field`, with `eOfNat`
and `gen`; the field's bit facts in `Value/FieldBits.lean`), not the verifier
(`Pcs.Statement.Parameters`, `Statement.Verifier`), so that an edit of the verifier's statement rebuilds none of them
(`CertFirewall.lean` guards the rest of their imports). This module, which imports their bases,
fails to build if their imports reach the verifier or `Value.Tower`. It does not guard `Emit.Fast`, `Emit.WinC`,
`Emit.WinS`, `CheckStatic` and `B2C.ArmBound`, whose imports reach the verifier's statement through `CheckSound`
(`CertFirewall.lean` says how). -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let forbidden := [`Pcs.Statement.Parameters, `Common.Statement.Verifier,
    `Iop.Statement.Multilinear, `Iop.Statement.Stack, `Iop.Statement.Sumcheck,
    `Pcs.Statement.RingSwitch, `Pcs.Statement.Whir, `Zkvm.Statement.Verifier, `Guest.Value.Tower]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦ forbidden.any (·.isPrefixOf m)
  unless reached.isEmpty do
    throwError m!"the guest's certificates import {reached.toList}: keep the \
      functions they evaluate in modules that do not (see \
      `LeanVM/Guest/B2C/CertFirewallVerifier.lean`)"
