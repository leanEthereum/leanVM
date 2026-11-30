/-
  Rv64mc.Proof.Bus.BusBalW.Side.V6

  The side loop's head with values, its end (template labels 649 to 674, or to 794 with no block):
  `BusBalT.sd_ok` with `dot`'s functional total contract (`DotLenT.specT`) over the first table's values `xs` and the
  third's `ys`: on return the two have one length and `dot`'s value `v` is the mirror's (`DotLenT.dotRust_some`),
  stored at `sp + 0x10`, `sp + 0x18` for the block loop, or kept in `x22`, `x21` for the tail. The first two tables'
  values, `Hi` and the words below `NEXT` at the side's start are kept (`SdX`).

  ## Main definitions

  * `SdX`

  ## Main results

  * `pre_tab`, `SdX.call`, `SdX.st5`, `sdV`
-/

import Rv64mc.Proof.Bus.BusBalT.SideD
import Rv64mc.Proof.Multilinear.DotLenT
import Rv64mc.Proof.Bus.BusBalW.Side.V0

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
open Rv64mc.Proof.Bus.BusBalT
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option hygiene false in
/-- Reads at `top + c` through stores at `top + d` (`d ≠ c` by `decide`), the address kept as written. -/
local macro "rds" : tactic => `(tactic|
  simp (disch := decide) only [MachineState.getMem_setMem_eq, Transcript.getMem_setMem_off])

variable {env : Env}

/-- **A table as `dot`'s slice**: its elements, owned, in the heap's window and aligned unless empty. -/
theorem pre_tab {M1 M : MachineState} {top' t w : Word} {xs : List E} (hT : TabV env M t (xs.map Model.limbs))
    (hO : TabOk env M1 M t xs.length) (hw : w.toNat = xs.length) (hge : 0x10000000 ≤ (env.next M1).toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat) :
    SliceArgs EListAt M t w (xs.map Model.limbs) ∧ env.Owned M top' t (Layouts.E.byteSize * xs.length) ∧
      (xs.length = 0 ∨ (InWin env t (16 * xs.length) ∧ t.toNat % 8 = 0)) := by
  obtain ⟨he, hb⟩ := hT
  simp only [List.length_map] at hb
  have hl := env.layout
  have hs := env.stackLimit.isLt
  refine ⟨⟨BitVec.eq_of_toNat_eq (by rw [hw, BitVec.toNat_ofNat, List.length_map]; omega), he⟩, ?_,
    hO.imp_right fun ⟨h1, h2, h3⟩ => ⟨.inl ⟨by omega, by omega⟩, h3⟩⟩
  unfold Env.Owned
  simp only [Layouts.E.byteSize]
  omega

/-- **What `sdV` carries besides `BusBalT`'s invariants**, at `M`: the first two tables' values, `Hi`, the words
    below `NEXT` at the side's start `M1` and the totals' header (`sp + 0x280`) as there. -/
def SdX (env : Env) (top : Word) (M1 : MachineState) (t1 t2 : Word) (l1 l2 : List (Word × Word)) (M : MachineState) :
    Prop :=
  TabV env M t1 l1 ∧ TabV env M t2 l2 ∧ Hi top M1 M ∧
    (∀ c : Word, c.toNat < (env.next M1).toNat → M.getMem c = M1.getMem c) ∧
    FR (top.toNat - 512) (top.toNat - 488) M1 M

variable {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- `FR` on the totals' header across a store into a frame slot below it. -/
theorem fr_slot {M X : MachineState} {c v : Word} (h : FR (top.toNat - 512) (top.toNat - 488) M X)
    (ht : 1152 ≤ top.toNat) (hc : 18446744073709550464 ≤ c.toNat) (hd : c.toNat ≤ 18446744073709551096) :
    FR (top.toNat - 512) (top.toNat - 488) M (X.setMem (top + c) v) := by
  have e : (top + c).toNat = top.toNat - (2 ^ 64 - c.toNat) := by
    have := c.isLt; rw [BitVec.toNat_add]; omega
  exact h.set (by rw [e]; omega)

/-- **`SdX` across a call** keeping what is below `NEXT` and from its frame up. -/
theorem SdX.call {M1 M X : MachineState} {t1 t2 : Word} {l1 l2 : List (Word × Word)}
    (h : SdX env top M1 t1 t2 l1 l2 M) (hn : (env.next M).toNat ≤ (env.next X).toNat)
    (hn1 : (env.next M1).toNat ≤ (env.next M).toNat)
    (kk : ∀ a : Word, (a.toNat < (env.next M).toNat ∨ top.toNat - 1152 ≤ a.toNat) → X.getMem a = M.getMem a) :
    SdX env top M1 t1 t2 l1 l2 X :=
  ⟨h.1.call hn kk, h.2.1.call hn kk, h.2.2.1.call kk,
    fun c hc => (kk c (.inl (Nat.lt_of_lt_of_le hc hn1))).trans (h.2.2.2.1 c hc),
    h.2.2.2.2.trans fun x h1 _ => kk x (.inr (Nat.le_trans (Nat.sub_le_sub_left (by decide) _) h1))⟩

/-- **`SdX` across the block loop's setup stores.** -/
theorem SdX.st5 {M1 X : MachineState} {t1 t2 u v w1 w2 c : Word} {l1 l2 : List (Word × Word)}
    (h : SdX env top M1 t1 t2 l1 l2 X) (hnX : (env.next X).toNat ≤ env.heapEnd.toNat)
    (hn1 : (env.next M1).toNat ≤ (env.next X).toNat) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) :
    SdX env top M1 t1 t2 l1 l2 (St5 top X u v w1 w2 c) := by
  have hn : env.next (St5 top X u v w1 w2 c) = env.next X := by simp (disch := decide) only [next_slot hlim]
  have hlo : ∀ c' : Word, c'.toNat < env.heapEnd.toNat → (St5 top X u v w1 w2 c).getMem c' = X.getMem c' :=
    fun c' hc => by simp (disch := decide) only [lowS hlim hc]
  refine ⟨h.1.frame hnX hn hlo, h.2.1.frame hnX hn hlo,
    h.2.2.1.keep fun c' hc => by simp (disch := decide) only [hiS (by omega) hc],
    fun c' hc => (hlo c' (by omega)).trans (h.2.2.2.1 c' hc), ?_⟩
  have h1 : 1152 ≤ top.toNat := by omega
  exact fr_slot (fr_slot (fr_slot (fr_slot (fr_slot h.2.2.2.2 h1 (by decide) (by decide)) h1 (by decide) (by decide))
    h1 (by decide) (by decide)) h1 (by decide) (by decide)) h1 (by decide) (by decide)

-- The executor's run with `dot`'s functional post, its precondition's ten goals and the values exceeds the default.
set_option maxHeartbeats 420000 in
set_option rv_sym.heap true in
/-- **`dot` and the block loop's setup with values** (labels 649 to 674, or to 794 with no block). -/
theorem sdV (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nD : Nat} (hnD : 1152 + nD ≤ need)
    (hdot : Multilinear.DotLenT.specT env p L.dot.idx nD)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 : Word) (xs ys : List E)
    (l2 : List (Word × Word)) (hxl : (vecLen M1 (BLA top k)).toNat = xs.length)
    (hyl : (RW top k 16 M1).toNat = ys.length)
    (hloop : ∀ t3 cnt R M, BLInv env ret top regs m k M1 t1 t2 t3 cnt 0 R M ∧
      SdX env top M1 t1 t2 (xs.map Model.limbs) l2 M ∧ xs.length = ys.length ∧
      (∃ v, Model.dotRust xs ys = some v ∧ M.getMem (top + 18446744073709550480#64) = (Model.limbs v).1 ∧
        M.getMem (top + 18446744073709550488#64) = (Model.limbs v).2) ∧
      R .x19 = 0#64 ∧ R .x18 = 0#64 ∧
      cnt.toNat = min (M1.getMem (BLA top k + 40#64)).toNat (RW top k 32 M1).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1348, ret, top⟩ :: rest, R, M⟩)
    (htail : ∀ t3 R M, TlInv env ret top regs m k M1 t1 t2 t3 R M ∧
      SdX env top M1 t1 t2 (xs.map Model.limbs) l2 M ∧ xs.length = ys.length ∧
      (∃ v, Model.dotRust xs ys = some v ∧ R .x22 = (Model.limbs v).1 ∧ R .x21 = (Model.limbs v).2) ∧
      ((M1.getMem (BLA top k + 40#64)).toNat = 0 ∨ (RW top k 32 M1).toNat = 0) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, T3Inv env ret top regs m k M1 t1 t2 R M ∧ TabV env M (R .x12) (ys.map Model.limbs) ∧
      TabV env M t1 (xs.map Model.limbs) ∧ TabV env M t2 l2 ∧ Hi top M1 M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1298, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h13, hT, hT3⟩, hV3, hV1, hV2, hH⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have htop := hW.top_le
  have hlo : ∀ c : Word, c.toNat < (env.next M1).toNat → M.getMem c = M1.getMem c := fun c hc =>
    bodyK_low hC hlim hT.1 hc
  have h512 := hT.1.2.2.2.1
  obtain ⟨hD, hS⟩ := dmem_of hC hlim hT hT3
  obtain ⟨hK, ⟨⟨-, sA, sB, sC⟩, ⟨-, s100, s78⟩, -, -⟩, ⟨s90, -⟩, hT1, -⟩ := hT
  have hge : 268435456 ≤ (env.next M1).toNat := by have := hW.next_ge; have := hK.lt; omega
  have hnx := hK.1.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 k ∧
      R .x13 = RW top k 16 M1 := ⟨h2, h8, h23, h13⟩
  have hB := hD.1
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have e58 : M.getMem (top + 18446744073709550552#64) = t1 := hS.1
  have e50 : M.getMem (top + 18446744073709550544#64) = vecLen M1 (BLA top k) := hS.2.1
  have p1 := pre_tab (top' := top + 18446744073709550464#64) hV1 (by rw [← hxl]; exact hT1) hxl hge hnx
  have p3 := pre_tab (top' := top + 18446744073709550464#64) hV3 (by rw [← hyl]; exact hT3) hyl hge hnx
  have hdot' := hdot xs ys
  have hX := PLift.up (And.intro hD (And.intro hS (And.intro hV1 (And.intro hV2 (And.intro hH (And.intro hlo
    h512))))))
  have hY := PLift.up (And.intro p1 p3)
  clear hB h2 h8 h23 h13 hK hT1 hT3 hD hS hV1 hV2 hV3 hH hlo h512 p1 p3
  rv_introT hR
  rv_symT hp stop [1348, 1588] with [hL, hlim] using [hdot']
  · simp only [Lprog.updReg_apply, Tactic.rf]; rw [e50]; exact hY.down.1.1.1
  · simp only [Lprog.updReg_apply, Tactic.rf]; rw [e58]; exact hY.down.1.1.2
  · exact hY.down.2.1.1
  · exact hY.down.2.1.2
  · rw [e58]; exact hY.down.1.2.1.1
  · rw [e58]; exact hY.down.1.2.1.2
  · exact hY.down.2.2.1.1
  · exact hY.down.2.2.1.2
  · rw [e58]; exact hY.down.1.2.2
  · exact hY.down.2.2.2
  all_goals
    obtain ⟨hD, hS, hV1, hV2, hH, hlo, h512⟩ := hX.down
    obtain ⟨d1, kk1⟩ := dmem_none hC.tO hlim hD hret1_14 hret1_18 hret1_15 keep1_1
    have fr1 : FRD top M m1 := frd_call keep1_1 (by omega)
    have g40 := hS.2.2.2.1
    have g30 := hS.2.2.1
    have gA0 := hD.2.2.1.1 (top + 18446744073709550624#64) (by tn) (by tn)
    rw [g40] at hc_1
    have x1 : SdX env top M1 t1 t2 (xs.map Model.limbs) l2 m1 :=
      SdX.call ⟨hV1, hV2, hH, hlo, h512⟩ hret1_14.1 hD.2.2.2.1 kk1
    obtain ⟨v, hv, hv0, hv1⟩ := Multilinear.DotLenT.dotRust_some (regs := R) (m := M) (m' := m1)
      ⟨hret1_16, hret1_17⟩
  · rw [g40, e50, g30, gA0]
    exact htail _ _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, d1, slT_keep (by omega) fr1 hS⟩, x1, hret1_17,
      ⟨v, hv, hv0, hv1⟩, .inl (by rw [← g40, hc]; rfl)⟩
  · rw [s100] at hc_1
    rw [g40] at hc ⊢
    rw [s90]
    obtain ⟨q1, q2, q3⟩ := sd_mem (u := r1 .x10) (v := r1 .x11)
      (w1 := M.getMem (top + 18446744073709550584#64) + 8#64)
      (w2 := M.getMem (top + 18446744073709550592#64) + 1#64) (c := M1.getMem (BLA top k + 40#64)) hC.tO hlim d1
      (slT_keep (by omega) fr1 hS) fr1 s90 sA sC sB (by rw [s78]) (by rw [sB])
    refine hloop _ _ _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, ?_, le_refl _, le_of_lt (BitVec.lt_def.mp hc_1), q1, q2,
      q3⟩, x1.st5 d1.1.1.1.2.1 d1.2.2.2.1 hlim, hret1_17, ⟨v, hv, by rds; exact hv0, by rds; exact hv1⟩, rfl, rfl,
      (Nat.min_eq_left (le_of_lt (BitVec.lt_def.mp hc_1))).symm⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))
  · rw [g40, e50, g30, gA0]
    exact htail _ _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, rfl, rfl, d1, slT_keep (by omega) fr1 hS⟩, x1, hret1_17,
      ⟨v, hv, hv0, hv1⟩, .inr (by rw [← s100, hc]; rfl)⟩
  · rw [s100] at hc_1 hc ⊢
    rw [s90]
    obtain ⟨q1, q2, q3⟩ := sd_mem (u := r1 .x10) (v := r1 .x11)
      (w1 := M.getMem (top + 18446744073709550584#64) + 8#64)
      (w2 := M.getMem (top + 18446744073709550592#64) + 1#64) (c := RW top k 32 M1) hC.tO hlim d1
      (slT_keep (by omega) fr1 hS) fr1 s90 sA sC sB (by rw [s78]) (by rw [sB])
    refine hloop _ _ _ _ ⟨⟨rfl, rfl, rfl, hk3, rfl, rfl, ?_, BitVec.le_def.mp hc_1, le_refl _, q1, q2, q3⟩,
      x1.st5 d1.1.1.1.2.1 d1.2.2.2.1 hlim, hret1_17, ⟨v, hv, by rds; exact hv0, by rds; exact hv1⟩, rfl, rfl,
      (Nat.min_eq_right (BitVec.le_def.mp hc_1)).symm⟩
    exact Nat.pos_of_ne_zero fun h => hc (BitVec.eq_of_toNat_eq (by rw [h]; rfl))

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.sdV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.sdV
