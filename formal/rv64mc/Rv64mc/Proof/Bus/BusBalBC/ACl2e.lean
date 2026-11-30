/-
  Rv64mc.Proof.Bus.BusBalBC.ACl2e

  Part A of `verify_bus_balance`'s fourth no-abort proof, the two `index_mle`s (instructions 253 to 266):
  `BusBalB.PA.pe_okB` with the four claims `JCl` carried (`keepJ_JCl`): both calls and the stores after them keep the
  heap below `NEXT` and the claims' header's frame words.

  ## Main results

  * `pe_okC`
-/

import Rv64mc.Proof.Bus.BusBalBC.ACl2d
import Rv64mc.Proof.Bus.BusBalB.PACl2e

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Bus.GkrT (HKeep VecOk)
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PA
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option rv_sym.heap true in
/-- **The two `index_mle`s with no abort, with the claims**, from `C2InvM` and `JCl` at instruction 253 to `C2InvB`
    and `JCl` at 266. -/
theorem pe_okC (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needI : Nat} (hnI : 1152 + needI ≤ need)
    (hix : ImW env p L.indexMle.idx needI)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {l : Model.LayoutRust} {bc : Model.BytecodeRust}
    (hl : Spec.Bus.LayoutAt env m (regs .x11) l bc) (hok : Layout.LayoutOkB.LayoutOkI l) (hrows : RowsOk l)
    (hnext : ∀ R M, C2InvB env ret top regs m R M ∧ JCl m (regs .x11) top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, C2InvM env ret top regs m l R M ∧ JCl m (regs .x11) top M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 506, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl⟩,
    W, hXC⟩, hJ⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hix' := im_sealedB hix
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x19 = m.getMem (regs .x11 + 152#64) ∧ R .x18 = m.getMem (regs .x11 + 160#64) :=
    ⟨h2, h8, h22, h23, h19, h18⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro (show CMem env top m M (regs .x11) from
    ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩) hCl))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  have hZ := PLift.up hXC
  have hJX := PLift.up hJ
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 hL3 hWv hWl hPt hVa hMe hCl hXC hJ
  rv_introT hR
  rv_symT hp stop [532] with [hL, hlim] using [hix']
  · obtain ⟨-, ⟨-, -, -, ⟨⟨hb, hl, -⟩, h19', -⟩, -⟩, -⟩ := hX.down
    exact Multilinear.OwnSliceT.OwnSlice.of_bufT hb (by omega) hnM
  · obtain ⟨-, ⟨-, -, -, ⟨⟨hb, hl, -⟩, -, h18'⟩, -⟩, -⟩ := hX.down
    have hn1 : (env.next M).toNat ≤ (env.next ((MachineState.setMem m1 (top + 18446744073709550992#64)
        (r1 Reg.x10)).setMem (top + 18446744073709551000#64) (r1 Reg.x11))).toNat := by
      simp (disch := decide) only [next_slot hlim]; exact hret1_14.1
    exact Multilinear.OwnSliceT.OwnSlice.of_bufT (hb.mono hn1) (by omega) (by
      simp (disch := decide) only [next_slot hlim]; exact hret1_14.2.1)
  · obtain ⟨hB, hCm, hCl⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    have hlay := env.layout
    have hO := hCX.down.tO
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    have nh2 := hret2_14.2.1
    simp (disch := decide) only [next_slot hlim] at n2 nh2
    have hB1 := (base_none hO hB hlim hret1_14 hret1_17 hret1_15 keep1_1).1
    have hB1' := bs_slot hO hlim (c := 18446744073709551000#64) (v := r1 Reg.x11) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709550992#64) (v := r1 Reg.x10) (by decide) (by decide) hB1)
    have hB2 := (base_none hO hB1' hlim hret2_14 hret2_17 hret2_15 keep2_1).1
    have hB2' := bs_slot hO hlim (c := 18446744073709551016#64) (v := r2 Reg.x11) (by decide) (by decide)
      (bs_slot hO hlim (c := 18446744073709551008#64) (v := r2 Reg.x10) (by decide) (by decide) hB2)
    have e1 : (top + 18446744073709550992#64).toNat = top.toNat - 624 := by tn
    have e2 : (top + 18446744073709551000#64).toNat = top.toNat - 616 := by tn
    have e3 : (top + 18446744073709551008#64).toNat = top.toNat - 608 := by tn
    have e4 : (top + 18446744073709551016#64).toNat = top.toNat - 600 := by tn
    have es : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have K : ∀ x : Word, (x.toNat < (env.next M).toNat ∨
        (top.toNat - 1152 ≤ x.toNat ∧ (x.toNat < top.toNat - 624 ∨ top.toNat - 592 ≤ x.toNat))) →
        ((MachineState.setMem m2 (top + 18446744073709551008#64) (r2 Reg.x10)).setMem
          (top + 18446744073709551016#64) (r2 Reg.x11)).getMem x = M.getMem x := fun x hx => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3]; omega)),
        keep2_2 x (by rw [es]; simp (disch := decide) only [next_slot hlim]; omega),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega)),
        keep1_2 x (by rw [es]; omega)]
    have nF : (env.next M).toNat ≤ (env.next ((MachineState.setMem m2 (top + 18446744073709551008#64)
        (r2 Reg.x10)).setMem (top + 18446744073709551016#64) (r2 Reg.x11))).toNat := by
      simp (disch := decide) only [next_slot hlim]; omega
    have kF : ∀ a b, top.toNat - 1152 ≤ a → (b ≤ top.toNat - 624 ∨ top.toNat - 592 ≤ a) → FR a b M _ :=
      fun a b ha hb x h1 h2 => K x (.inr ⟨by omega, by omega⟩)
    have hJ' := keepJ_low (keepJ_JCl (by omega)) hJX.down (by omega) (clLow_of_claimsT hCl.1)
      (fun a ha => K a (.inl ha))
      (fun b h1 h2 => K b (.inr ⟨Nat.le_trans (Nat.sub_le_sub_left (by decide : 648 ≤ 1152) _) h1, .inl h2⟩))
    obtain ⟨hL3', hWv', hWl', hPt', hVa', hMe'⟩ := cmem_keep hCm hlim (kF _ _ (by omega) (.inl (by omega)))
      (kF _ _ (by omega) (.inl (by omega))) (kF _ _ (by omega) (.inl (by omega))) nF
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have hT := hCX.down.hT
    have nF2 : (env.next ((MachineState.setMem m2 (top + 18446744073709551008#64)
        (r2 Reg.x10)).setMem (top + 18446744073709551016#64) (r2 Reg.x11))).toNat ≤ (env.next m).toNat + cC2 := by
      have h1 := hret1_16
      have h2 := hret2_16
      simp (disch := decide) only [next_slot hlim] at h2 ⊢
      have := hZ.down.1.2
      omega
    have hXC := hZ.down.keep hlim hW.top_le
      (xc_fx (kF (top.toNat - 1152) (top.toNat - 648) (Nat.le_refl _) (.inl (by omega))) (Nat.le_add_right _ _)
        (by omega)) ⟨nF, fun a ha => K a (.inl ha)⟩ nF2 (K _ (.inr ⟨by omega, by omega⟩))
    obtain ⟨hTX, hBK, -, hV, hP, hML⟩ := hXC
    exact hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, hB2', hL3', hWv', hWl', hPt', hVa',
      hMe', claimsC_keep hCl nF (fun b h3 h4 => K b (.inr ⟨by omega, by omega⟩)) fun b hb => K b (.inl hb)⟩,
      ⟨hTX.1, Nat.le_trans hTX.2 (Nat.add_le_add_left cC2_le _)⟩, hV, depthW_ofW hBK hok, hP,
      ⟨l, bc, hl, hok, hrows, hBK.blm⟩, by unfold MemLen; rw [hML]; decide⟩, hJ'⟩


end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.pe_okC' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.pe_okC
