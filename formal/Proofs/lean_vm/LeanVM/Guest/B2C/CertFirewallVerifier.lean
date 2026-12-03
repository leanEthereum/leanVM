import LeanVM.Guest.Emit.EmitK2
import LeanVM.Guest.Emit.CplK
import LeanVM.Guest.Emit.PackOk
import LeanVM.Guest.Emit.ShareK
import LeanVM.Guest.Emit.Win
import LeanVM.Guest.CheckView
import LeanVM.Guest.CheckWinC
import LeanVM.Guest.B2C.Defs
import LeanVM.Guest.Pow
import LeanVM.Guest.Bridge.Idx
import LeanVM.Guest.Frames
import LeanVM.Guest.Memory.Family
import LeanVM.Guest.Memory.FamilySound

/-! **The guest's certificates do not read the verifier's statement.** The certificates of
`Pack/*/Emit*`, `Checked` and the memory layer (`Memory/GuestCnt`), most of the
kernel evaluation, read the guest's code, the ISA and the field (`Functional.Field`, with `eOfNat`
and `gen`; the field's bit facts in `Value/FieldBits.lean`), not the verifier
(`Functional.LeanVmVerifier`, `Functional.Verifier`), so that an edit of the verifier's statement rebuilds none of them
(`CertFirewall.lean` guards the rest of their imports). This module, which imports their bases,
fails to build if their imports reach the verifier or `Value.Tower`. It does not guard `Emit.Fast`, `Emit.WinC`,
`Emit.WinS`, `CheckStatic` and `B2C.ArmBound`, whose imports reach the verifier's statement through `CheckSound`
(`CertFirewall.lean` says how). -/

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let forbidden := [`Functional.LeanVmVerifier, `Functional.Verifier, `LeanVM.Guest.Value.Tower]
  let reached := (← getEnv).header.moduleNames.filter fun m ↦ forbidden.any (·.isPrefixOf m)
  unless reached.isEmpty do
    throwError m!"the guest's certificates import {reached.toList}: keep the \
      functions they evaluate in modules that do not (see \
      `LeanVM/Guest/B2C/CertFirewallVerifier.lean`)"
