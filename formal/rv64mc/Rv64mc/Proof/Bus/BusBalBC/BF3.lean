/-
  Rv64mc.Proof.Bus.BusBalBC.BF3

  The framework and forms part's stores (instructions 428 to 477) of `verify_bus_balance` with no abort, over a join
  parameter `J` reading only the claims' words (`KeepJ`): `BusBalB.PB.fw3B_ok`'s run with `J` carried. `F2InvB` no
  longer states the claims at the current memory but at a snapshot `M0` (`ClaimsC`), the header's words and the heap
  below `NEXT` at `M0` kept since: the buffer ends below `NEXT` at `M0` (`clLow_snap`), so below `NEXT`. The part's
  31 frame stores keep what is below `NEXT` (`HK`) and the frame from the claims' header up (`KR`), so `J` holds
  after them (`fw3_J`).

  ## Main results

  * `fw3_J`, `fw3G_ok`
-/

import Rv64mc.Proof.Bus.BusBalBC.Defs
import Rv64mc.Proof.Bus.BusBalB.PBF3

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PB
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- `KR` through a chain of stores into the frame outside it. -/
local macro "krs" : tactic => `(tactic|
  ((repeat (refine KR.setT ?_ ht (by decide) (by decide) (by decide))); exact KR.refl))

set_option hygiene false in
/-- `HK` through a chain of stores into the frame. -/
local macro "hks" : tactic => `(tactic|
  ((repeat (refine HK.setT ?_ hlim hnM (by decide))); exact fun _ _ => rfl))

/-- **`J` kept by the part's stores**, the claims' buffer below `NEXT`. -/
theorem fw3_J {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState} {a d : Word}
    {J : MachineState → Prop} (hKJ : KeepJ top J) (hJ : J M) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (hB : BaseM env ret top regs m M) (hl : ClLow top M (env.next M).toNat) : J (FwMem top M m a d) := by
  have ht : 1152 ≤ top.toNat := Nat.le_trans (Nat.le_add_left _ _) hlim
  have hnM := hB.1.1.2.1
  have hK : KR top M (FwMem top M m a d) := by unfold FwMem W23; krs
  have hH : HK env M (FwMem top M m a d) := by unfold FwMem W23; hks
  exact keepJ_low hKJ hJ ht hl hH (frSub hK.2 (Nat.sub_le_sub_left (by decide) _) (Nat.sub_le_sub_left (by decide) _))

set_option rv_sym.heap true in
/-- **The sides' records with no abort, `J` carried**: from `F2InvB ∧ J` (instruction 428) to `LInvB0 ∧ J` (477). -/
theorem fw3G_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) (hst : inWindow L.d_c16_4cbbd8ca.addr 16 = true ∧ L.d_c16_4cbbd8ca.addr.toNat % 8 = 0)
    {need : Nat} (hn : 1152 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState}
    {J : MachineState → Prop} (hKJ : KeepJ top J)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m)
    (hnext : ∀ R M, LInvB0 env ret top regs m R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, F2InvB env ret top regs m R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, h18, h19, h22, hRest⟩, hExt⟩, hJ0⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hwL : InWin env (regs .x11) 192 := hC.lay.1
  have haL : (regs .x11).toNat % 8 = 0 := hC.lay.2.1
  have hc0 := hRest.1.1.2.1
  have hlow : ClLow top M (env.next M).toNat := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, M0, -, ⟨hS1, -⟩, hCl0, hFR0, -⟩ := hRest
    exact (clLow_snap hCl0.1 (Nat.le_trans (Nat.le_add_left _ _) hlim) hFR0).mono hS1
  have hJX := PLift.up (And.intro hJ0 hlow)
  have hX := PLift.up (And.intro hRest hExt)
  have hCX := PLift.up hC
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x9 = top + 18446744073709551192#64 ∧
    R .x23 = regs .x11 ∧ R .x24 = m.getMem (regs .x11 + 32#64) ∧ R .x26 = m.getMem (regs .x11 + 40#64) ∧
    R .x27 = m.getMem (regs .x11 + 56#64) ∧ R .x20 = m.getMem (regs .x11 + 64#64) ∧
    R .x21 = m.getMem (regs .x11 + 80#64) ∧ R .x25 = m.getMem (regs .x11 + 88#64) ∧
    R .x18 = M.getMem (top + 18446744073709550928#64) ∧ R .x19 = M.getMem (top + 18446744073709550936#64) ∧
    R .x22 = 8#64 := ⟨h2, h8, h9, h23, h24, h26, h27, h20, h21, h25, h18, h19, h22⟩
  clear hJ0 hlow hRest hExt hC h2 h8 h9 h23 h24 h26 h27 h20 h21 h25 h18 h19 h22
  rv_introT hR
  rv_symT hp stop [954] with [hL, hlim, hwL, haL]
  obtain ⟨⟨hB, hCm, hV, hV0, hV1, hb0, ha8, t0, t8, t16, hc0', hF, hFl, M0, hm0, ⟨hS1, hS2⟩, hCl0, hFR0, hFo⟩,
    hXB, hFI, hFL, W, hLW, hFoW⟩ := hX.down
  exact hnext _ (FwMem top M m (regs .x11) (L.d_c16_4cbbd8ca.hi + L.d_c16_4cbbd8ca.lo))
    ⟨fw3_invB hCX.down hlim h16 hW (by rw [hL.d_c16_4cbbd8ca]; exact hst) rfl rfl rfl rfl rfl hB hCm hV hV0 hV1 hb0
      ha8 t0 t8 t16 hc0' hF hFl hm0 ⟨hS1, hS2⟩ hCl0 hFR0 hFo hXB hFI hFL hLW hFoW,
      fw3_J hKJ hJX.down.1 hlim hB hJX.down.2⟩

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.fw3G_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.fw3G_ok
