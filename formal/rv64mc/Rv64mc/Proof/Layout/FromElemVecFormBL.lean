/-
  Rv64mc.Proof.Layout.FromElemVecFormBL

  `<Vec<Form> as SpecFromElem>::from_elem` (`vec![v; n]`, function 160) never aborts where the heap at entry holds
  `FromElemVecFormB.fevBudget`, with the copies' lengths: `FromElemVecFormB.total` and `within` with the postcondition
  `PostL` (`FromElemVecFormFreshT.PostT` and `CopyLen`, every element as long as the argument). The proof is
  `FromElemVecFormB`'s with the loop's head carrying the lengths of the clones stored so far (`LInvBL`); each clone's
  length is its source's (`CloneT.ClonePostT`), the last slot the moved element's.

  ## Main definitions

  * `SpecBL`, `LInvBL`

  ## Main results

  * `afterBL`, `loopBL`, `total`, `within`
-/

import Rv64mc.Proof.Layout.FromElemVecFormBL.Parts

namespace Rv64mc.Proof.Layout.FromElemVecFormBL

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.DropT (DropSpecT)
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.FormSizeB
open Rv64mc.Proof.Layout.StateDerivedB (AllocW)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (PreT VecFormT EmptyFormsT MemOk Blk DoneV JRegs Kept LInv buf_word
  step_mem call_ok)
open Rv64mc.Proof.Layout.FromElemVecFormB (fevBudget PreB PreBS FitsS preBS_eq init_room LInvB next_store3
  clone_charge room_next room_one preB_lower)
open Rv64mc.Proof.Layout.ExtendTrustedB (CloneFormsW)
open Rv64mc.Proof.Layout.ExtendTrustedBParts (srcB)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

/-- **`<Vec<Form> as SpecFromElem>::from_elem` with no abort**, with the copies' lengths. -/
def SpecBL (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (PostL env) SretVecOut

variable {env : Env}

set_option rv_sym.heap true in
/-- **After the clone with no abort** (`FromElemVecFormB.afterB` with the copies' lengths). -/
theorem afterBL {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {D : Word} {k j N : Nat}
    (h60 : 0 < k → ∀ R M, LInv env m top ret regs D (k - 1) R M → (env.next M).toNat ≤ N →
      LenV M D (j + 1) (vecLen m (regs .x11)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩)
    (h86 : ∀ D H R M, JRegs top D regs R → (R .x23).toNat = D.toNat + 24 * ((regs .x12).toNat - 1) →
      0 < (regs .x12).toNat → MemOk env m top ret regs Tactic.F M → Blk env m D (regs .x12).toNat M →
      DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat ((regs .x12).toNat - 1) H →
      LenV M D ((regs .x12).toNat - 1) (vecLen m (regs .x11)) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M M1 : MachineState) {out : Word → Prop} (hR : JRegs top D regs R)
    (r20 : R .x20 = m.getMem (regs .x11 + 8#64)) (r21 : R .x21 = m.getMem (regs .x11 + 16#64))
    (h22 : (R .x22).toNat = D.toNat + 24 * ((regs .x12).toNat - 1)) (hjk : j + k + 1 = (regs .x12).toNat - 1)
    (h23 : (R .x23).toNat = D.toNat + 24 * j) (hM : MemOk env m top ret regs Tactic.F M)
    (hB : Blk env m D (regs .x12).toNat M)
    (hdone : DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat j (env.next M).toNat)
    (hlen : LenV M D j (vecLen m (regs .x11)))
    (hF1 : env.Frame (top + 18446744073709551520#64) out M M1) (hS1 : env.Static M1) (hc1 : M1.code = M.code)
    (hout : ∀ b, out b → top.toNat - 96 ≤ b.toNat ∧ b.toNat < top.toNat - 72)
    (hV : VecT env M1 (top + 18446744073709551520#64) 24)
    (hfr : (vecLen M1 (top + 18446744073709551520#64)).toNat = 0 ∨
      env.Fresh M M1 (vecPtr M1 (top + 18446744073709551520#64))
        ((vecLen M1 (top + 18446744073709551520#64)).toNat * 24))
    (hFs : FormsT env M1 (vecPtr M1 (top + 18446744073709551520#64))
      (vecLen M1 (top + 18446744073709551520#64)).toNat)
    (hFt : CloneFormsFreshT.FreshTermsT env M M1 (vecPtr M1 (top + 18446744073709551520#64))
      (vecLen M1 (top + 18446744073709551520#64)).toNat)
    (hEc : EmptyFormsT m (regs .x11) → EmptyFormsT M1 (top + 18446744073709551520#64))
    (hcl : vecLen M1 (top + 18446744073709551520#64) = vecLen m (regs .x11))
    (hN : (env.next M1).toNat ≤ N) :
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 70, ret, top⟩ :: rest, R, M1⟩ := by
  have hlay := env.layout
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  obtain ⟨b1, b2, b3⟩ := id hB
  have hnM := hM.2.1.2.1
  have hn1 := hF1.1
  have hnM1 := hF1.2.1
  have hcM : M1.code = m.code := hc1.trans hM.2.2.2
  have hL2 := step_len hlim hM hB (j := j) (by omega) h23 hlen hF1 hout hcl
  obtain ⟨hM2, hB2, hD2⟩ := step_mem hlim hge hM hB (j := j) (by omega) h23 hdone hF1 hS1 hc1 hout hV hfr hFs hFt
    hEc
  have hN2 := next_store3 (env := env) (M1 := M1) (A := R .x23) (v0 := M1.getMem (top + 18446744073709551520#64))
    (v8 := M1.getMem (top + 18446744073709551528#64)) (v16 := M1.getMem (top + 18446744073709551536#64))
    (by omega)
  rw [← hN2] at hN
  have hw23 : ∀ c : Nat, c ≤ 16 → c % 8 = 0 → inWindow (R .x23 + BitVec.ofNat 64 c) 8 = true ∧
      (R .x23 + BitVec.ofNat 64 c).toNat % 8 = 0 := fun c hc hc8 => by
    rw [inWindow_iff, toNat_add_ofNat (by omega)]; exact ⟨by omega, by omega⟩
  have w8 := hw23 8 (by omega) rfl
  have w16 := hw23 16 (by omega) rfl
  have a80 : (top + 18446744073709551536#64).toNat % 8 = 0 := by
    rw [CloneFormsT.es (k := 80) rfl (by omega)]; omega
  have a88 : (top + 18446744073709551528#64).toNat % 8 = 0 := by
    rw [CloneFormsT.es (k := 88) rfl (by omega)]; omega
  have e23 : (R .x23 + 24#64).toNat = D.toNat + 24 * (j + 1) := by rw [toNat_add_ofNat (by omega)]; omega
  obtain ⟨r2, r8, r9, r18, r19, hK⟩ := hR
  have hR' := And.intro r2 (And.intro r8 (And.intro r9 (And.intro r18 (And.intro r19 (And.intro r20 r21)))))
  have hN' : True → _ := fun _ => hN
  have hL2' : True → _ := fun _ => hL2
  clear hdone hFs hFt hfr hV hF1 hM hEc hN hN2 hL2 hlen hcl
  rv_introT hR'
  rv_symT hp stop [60, 86] with [_hL]
  · -- another clone
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e23, h22]; omega))
    clear hc
    exact h60 (by omega) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, hK⟩, rfl, rfl, h22, j + 1, by omega, e23, hM2, hB2, hD2⟩
      (hN' trivial) (hL2' trivial)
  · -- the last clone stored: the move
    have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e23, h22] at this; omega
    clear hc
    have hj : j + 1 = (regs .x12).toNat - 1 := by omega
    rw [hj] at hD2
    have hL3 := hL2' trivial
    rw [hj] at hL3
    exact h86 D _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, hK⟩ (by simp only [Tactic.rf]; rw [e23, hj]) (by omega) hM2 hB2 hD2
      hL3

/-- **The loop's head with the copies' lengths**: `FromElemVecFormB.LInvB` with `k + 1` clones left, the
    `n - 2 - k` stored so far each the argument's length. -/
def LInvBL (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : Word) (k : Nat)
    (R : Reg → Word) (M : MachineState) : Prop :=
  LInvB env m top ret regs D k R M ∧ LenV M D ((regs .x12).toNat - 2 - k) (vecLen m (regs .x11))

set_option rv_sym.heap true in
/-- **The loop with no abort** (`FromElemVecFormB.loopB` with the copies' lengths). -/
theorem loopBL {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 96 + needC ≤ need) (hcl : CloneFormsW env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (PostL env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) {D : Word} :
    ∀ k R M, LInvBL env m top ret regs D k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hmove := moveL hp hL hk hlim hW h16 hpre h2
  refine Total.loop (I := rvIsa) (LInvBL env m top ret regs D) fun k R M hI ih => ?_
  obtain ⟨⟨⟨⟨r2, r8, r9, r18, r19, hK⟩, r20, r21, h22, j, hjk, h23, hM, hB, hdone⟩, hroom⟩, hlen⟩ := hI
  rw [show (regs .x12).toNat - 2 - k = j by omega] at hlen
  have haft := afterBL hp hL hlim hW h16 (D := D) (k := k) (j := j)
    (N := (env.next M).toNat + srcB m (regs .x11))
    (fun hk0 R' M' h hN hl => ih (k - 1) R' M' (by omega)
      ⟨⟨h, by rw [Nat.sub_add_cancel hk0]; exact room_next hN hroom⟩,
        by rw [show (regs .x12).toNat - 2 - (k - 1) = j + 1 by omega]; exact hl⟩) hmove
  have hr1 := room_one hroom
  have hlay := env.layout
  have hge := hW.next_ge
  have hW1 := hW.heapEnd_le
  have hnm := hM.2.1.1
  have hnM := hM.2.1.2.1
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := by omega
  obtain ⟨-, -, -, -, hown1, hV, hn24⟩ := id hpre
  rw [h2] at hown1
  have hcc := clone_charge hV hM hnx
  rw [← hcc] at hr1
  have hcM : M.code = m.code := hM.2.2.2
  have hSM : env.Static M := hM.2.2.1
  have hBt : BufT env M (m.getMem (regs .x11 + 16#64)) (m.getMem (regs .x11 + 8#64)) 24 :=
    (vecT_buf hV.1).1.mono hnm
  have hFt : FormsT env M (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 16#64)).toNat := by
    refine FormsT.keep_below hV.2 ?_ hnm fun b hb => hM.2.1.getMem_below_next hnx hb id
    rcases (vecT_buf hV.1).1 with h0 | ⟨-, h3, -⟩
    · exact .inl h0
    · unfold Env.Live at h3; exact .inr (by rw [Nat.mul_comm]; exact h3)
  have e96 := CloneFormsT.es (top := top) (c := 18446744073709551520#64) (k := 96) rfl (by omega)
  have hEsrc : EmptyFormsT m (regs .x11) → ∀ k, k < (vecLen m (regs .x11)).toNat →
      vecLen M (vecPtr m (regs .x11) + BitVec.ofNat 64 (24 * k)) = 0#64 := fun hE k hk => by
    have hw := buf_word hV.1 hk
    have hF := hV.2 k hk
    have hle := (vecT_buf hF.1).2.1
    rw [hE k hk] at hle
    rw [vecLen_eq, hM.2.1.getMem_below_next hnx (by rw [toNat_add_ofNat (by omega)]; omega) id, ← vecLen_eq]
    exact BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat] at hle ⊢; omega)
  have hdone' : True → DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat j (env.next M).toNat :=
    fun _ => hdone
  have hM' : True → MemOk env m top ret regs Tactic.F M := fun _ => hM
  have hB' : True → Blk env m D (regs .x12).toNat M := fun _ => hB
  have hcc' : True → _ := fun _ => hcc
  have hlen' : True → LenV M D j (vecLen m (regs .x11)) := fun _ => hlen
  have hR := And.intro r2 (And.intro r8 (And.intro r9 (And.intro r18 (And.intro r19 (And.intro r20 r21)))))
  clear hdone hV hM hB hroom ih hcc hlen
  rv_introT hR
  rv_symT hp stop [70] with [hL] using [hcl]
  all_goals try exact hFt
  have hb1 := hret1_27
  simp only [cloneFormsBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb1
  exact haft _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, hK⟩ rfl rfl h22 hjk h23 (hM' trivial) (hB' trivial) (hdone' trivial)
    (hlen' trivial) hret1_14 hret1_15 hret1_28 (fun b hb => by
      have h' : InRange (top + 18446744073709551520#64) 24 b := hb
      unfold InRange at h'; rw [e96] at h'; omega)
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ (by rw [hret1_22]; exact hret1_23)
    (by rw [hret1_22]; exact hret1_24) (by rw [hret1_22]; exact hret1_25)
    (fun hE k hk => by rw [hret1_22] at hk; rw [(hret1_26 k hk).1]; exact hEsrc hE k hk)
    (by rw [hret1_22]; rfl) (by rw [← hcc' trivial]; omega)

set_option rv_sym.heap true in
/-- **`<Vec<Form> as SpecFromElem>::from_elem` never aborts** where the heap holds `fevBudget`, every copy the
    argument's length, with 96 bytes of stack beyond its callees'. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needA needC needD needH : Nat} (hnA : 96 + needA ≤ need) (hnC : 96 + needC ≤ need)
    (hnD : 96 + needD ≤ need) (hnH : 96 + needH ≤ need)
    (hal : AllocW env p L.alloc.idx needA) (hcl : CloneFormsW env p L.clone.idx needC)
    (hdr : DropSpecT env p L.dropGlueVecForm.idx needD) (hhe : Aborts env p L.handleError.idx needH) :
    SpecBL env p i need := by
  suffices h : HoldsT env p i need (PreBS env) (PostL env) SretVecOut by rwa [preBS_eq] at h
  rv_autoT hp stop [60, 86, 114] with [hL] using [hal, hdr, hhe]
  all_goals
    have hlay := env.layout
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have hpre : PreT env regs m := ⟨⟨hpre_6, hpre_7⟩, hpre_8, hpre_9, hpre_10, ⟨hpre_11, hpre_12⟩,
      ⟨⟨hpre_13, ⟨hpre_14, hpre_15, hpre_16, hpre_17⟩, hpre_18⟩, hpre_19⟩, hpre_20⟩
    have s24 : (regs .x12 <<< 4 + regs .x12 <<< 3).toNat = 24 * (regs .x12).toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
    have hF := hpre_21
    unfold FitsS Fits fevBudget at hF
  · -- no elements: the element dropped, the empty vector
    have hM1 := call_ok hlim hpre_5 hret1_14 hret1_15 hret1_16 keep1_1
    have hn0 : (regs .x12).toNat = 0 := by rw [hc]; rfl
    exact finL hp hL hk hlim hpre_23 hpre_22 hpre hpre_2 0#64 8#64 _ _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hM1 (.inl ⟨by rw [hc]; rfl, rfl, rfl⟩)
      (fun i hi => by omega) fun i hi => by omega
  · rw [s24]; omega
  · simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte]
    rw [s24]
    omega
  · -- one element: the move
    have hM2 := call_ok hlim hpre_5 hret2_14 hret2_15 hret2_20 keep2_1
    have hn1 : (regs .x12).toNat = 1 := by rw [hc]; rfl
    rw [s24] at hret2_18
    exact moveL hp hL hk hlim hpre_23 hpre_22 hpre hpre_2 (r2 .x10) 0 _ m2
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp only [Tactic.rf]; omega) (by omega) hM2
      ⟨hret2_16, by omega, hret2_17⟩
      ⟨fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩
      fun _ h => absurd h (by omega)
  · -- into the loop
    have hM2 := call_ok hlim hpre_5 hret2_14 hret2_15 hret2_20 keep2_1
    have hn0 : (regs .x12).toNat ≠ 0 := fun h => hc_1 (BitVec.eq_of_toNat_eq h)
    have hn1 : (regs .x12).toNat ≠ 1 := fun h => hc (BitVec.eq_of_toNat_eq h)
    rw [s24] at hret2_18
    have hb := hret2_19
    simp only [Runtime.AllocB.allocBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb
    rw [s24] at hb
    refine loopBL hp hL hnC hcl hk hpre_3 hpre_23 hpre_22 hpre hpre_2 (D := r2 .x10) ((regs .x12).toNat - 2) _ _
      ⟨⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, 0, by omega,
        by simp only [Tactic.rf]; omega, hM2, ⟨hret2_16, by omega, hret2_17⟩,
        ⟨fun _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega), fun _ _ h => absurd h (by omega)⟩⟩,
        init_room hb hF (by omega)⟩, fun _ h => absurd h (by omega)⟩
    simp only [Tactic.rf]
    rw [BitVec.toNat_add, BitVec.toNat_add, s24]
    simp only [BitVec.toNat_ofNat]
    omega

/-- **`from_elem`'s heap use with the copies' lengths**: `NEXT` at most `fevBudget` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : SpecBL env p i need)
    (hl : ∀ hE, SpecBL (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m r' m' => PostL env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + fevBudget regs m)
      SretVecOut :=
  HoldsT.within (Pre := PreB) h hl fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Layout.FromElemVecFormBL

/-- info: 'Rv64mc.Proof.Layout.FromElemVecFormBL.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FromElemVecFormBL.total

/-- info: 'Rv64mc.Proof.Layout.FromElemVecFormBL.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.FromElemVecFormBL.within
