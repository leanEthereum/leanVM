/-
  Rv64mc.Proof.Layout.FromElemVecFormB.Parts

  The loop of `<Vec<Form> as SpecFromElem>::from_elem` (160) with no abort, for `FromElemVecFormB`. Each clone is
  `<Vec<Form> as Clone>::clone` by its no-abort contract with its heap use (`ExtendTrustedB.CloneFormsW`). Its charge
  at the call, `cloneFormsBudget` of the element's buffer and length, is the entry's
  `ExtendTrustedBParts.srcB m a1` (`clone_charge`): the element lies below `NEXT` at entry and the frame keeps it, and
  the budget reads only its footprint (`ExtendTrustedBParts.formsBudget_congr`). The loop's head carries the room for
  the clones left (`LInvB`: `k + 1` clones, each `srcB m a1`); `afterB` is `FromElemVecFormT.after` with a bound on
  `NEXT` after the clone passed on to the next head (the three stores into the result's block keep `NEXT`).

  ## Main definitions

  * `LInvB`

  ## Main results

  * `next_store3`, `afterB`, `clone_charge`, `room_next`, `loopB`
-/

import Rv64mc.Proof.Layout.FromElemVecFormFreshT
import Rv64mc.Proof.Layout.ExtendTrustedB

namespace Rv64mc.Proof.Layout.FromElemVecFormB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.VecReprT (BufT VecT)
open Rv64mc.Proof.Layout.FormReprT
open Rv64mc.Proof.Layout.FormSizeB
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Layout.FromElemVecFormT (PreT VecFormT EmptyFormsT MemOk Blk DoneV JRegs Kept LInv buf_word
  step_mem)
open Rv64mc.Proof.Layout.ExtendTrustedB (CloneFormsW)
open Rv64mc.Proof.Layout.ExtendTrustedBParts (srcB formsBudget_congr)
open Rv64mc.Gen.Alloc.Vec.SpecFromElem.VecForm.AsSpecFromElem.FromElemGlobal (Link tmpl)

variable {env : Env}

/-- **Three stores below the heap's end keep `NEXT`.** -/
theorem next_store3 {M1 : MachineState} {A v0 v8 v16 : Word} (hA : A.toNat + 24 ≤ env.heapEnd.toNat) :
    env.next (((M1.setMem A v0).setMem (A + 8#64) v8).setMem (A + 16#64) v16) = env.next M1 := by
  have hlay := env.layout
  have e8 : (A + 8#64).toNat = A.toNat + 8 := toNat_add_ofNat (by omega)
  have e16 : (A + 16#64).toNat = A.toNat + 16 := toNat_add_ofNat (by omega)
  rw [Tactic.next_setMem (fun e => by rw [e] at e16; omega), Tactic.next_setMem (fun e => by rw [e] at e8; omega),
    Tactic.next_setMem (fun e => by rw [e] at hA; omega)]

set_option rv_sym.heap true in
/-- **After the clone with no abort** (instruction 70, `FromElemVecFormT.after`): its header stored at `D + 24 j`,
    then the next clone (60), `NEXT` still at most `N`, or the move (86). -/
theorem afterB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (hW : Windows env top m)
    (h16 : top.toNat % 16 = 0) {D : Word} {k j N : Nat}
    (h60 : 0 < k → ∀ R M, LInv env m top ret regs D (k - 1) R M → (env.next M).toNat ≤ N →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩)
    (h86 : ∀ D H R M, JRegs top D regs R → (R .x23).toNat = D.toNat + 24 * ((regs .x12).toNat - 1) →
      0 < (regs .x12).toNat → MemOk env m top ret regs Tactic.F M → Blk env m D (regs .x12).toNat M →
      DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat ((regs .x12).toNat - 1) H →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 86, ret, top⟩ :: rest, R, M⟩)
    (R : Reg → Word) (M M1 : MachineState) {out : Word → Prop} (hR : JRegs top D regs R)
    (r20 : R .x20 = m.getMem (regs .x11 + 8#64)) (r21 : R .x21 = m.getMem (regs .x11 + 16#64))
    (h22 : (R .x22).toNat = D.toNat + 24 * ((regs .x12).toNat - 1)) (hjk : j + k + 1 = (regs .x12).toNat - 1)
    (h23 : (R .x23).toNat = D.toNat + 24 * j) (hM : MemOk env m top ret regs Tactic.F M)
    (hB : Blk env m D (regs .x12).toNat M)
    (hdone : DoneV env (EmptyFormsT m (regs .x11)) M D (regs .x12).toNat j (env.next M).toNat)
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
  clear hdone hFs hFt hfr hV hF1 hM hEc hN hN2
  rv_introT hR'
  rv_symT hp stop [60, 86] with [_hL]
  · -- another clone
    have hk0 : k ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by rw [e23, h22]; omega))
    clear hc
    exact h60 (by omega) _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, hK⟩, rfl, rfl, h22, j + 1, by omega, e23, hM2, hB2, hD2⟩
      (hN' trivial)
  · -- the last clone stored: the move
    have hk0 : k = 0 := by have := congrArg BitVec.toNat hc; rw [e23, h22] at this; omega
    clear hc
    have hj : j + 1 = (regs .x12).toNat - 1 := by omega
    rw [hj] at hD2
    exact h86 D _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, hK⟩ (by simp only [Tactic.rf]; rw [e23, hj]) (by omega) hM2 hB2 hD2

/-- **The loop's head with no abort**: `LInv` with `k + 1` clones left, the heap holding them, each the entry's
    `srcB` of the element. -/
def LInvB (env : Env) (m : MachineState) (top ret : Word) (regs : Reg → Word) (D : Word) (k : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  LInv env m top ret regs D k R M ∧ (env.next M).toNat + (k + 1) * srcB m (regs .x11) ≤ env.heapEnd.toNat

/-- **The clone's charge is the entry's**: the element's `Form`s read in a memory the frame keeps below `NEXT`. -/
theorem clone_charge {m M : MachineState} {top ret : Word} {regs : Reg → Word} (hV : VecFormT env m (regs .x11))
    (hM : MemOk env m top ret regs Tactic.F M) (hnx : (env.next m).toNat ≤ env.heapEnd.toNat) :
    24 * (m.getMem (regs .x11 + 16#64)).toNat + 7 +
        formsBudget M (m.getMem (regs .x11 + 8#64)) (m.getMem (regs .x11 + 16#64)).toNat =
      srcB m (regs .x11) := by
  have h := formsBudget_congr (M := M) hV fun x hx =>
    hM.2.1.getMem_below_next hnx (ExtendTrustedT.VecFormT.foot_lt hV hx) id
  unfold srcB
  rw [vecPtr_eq, vecLen_eq] at h
  rw [h, vecPtr_eq, vecLen_eq]

/-- The room for the clones left after one, from the room before it. -/
theorem room_next {a b S k H : Nat} (hb : b ≤ a + S) (h : a + (k + 1) * S ≤ H) : b + k * S ≤ H := by
  rw [Nat.succ_mul] at h
  omega

theorem room_one {a S k H : Nat} (h : a + (k + 1) * S ≤ H) : a + S ≤ H := by
  rw [Nat.succ_mul] at h
  omega

set_option rv_sym.heap true in
/-- **The loop with no abort** (`FromElemVecFormFreshT.loop`): each clone by `CloneFormsW` within the room `LInvB`
    carries. -/
theorem loopB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 96 + needC ≤ need) (hcl : CloneFormsW env p L.clone.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (FromElemVecFormFreshT.PostT env) SretVecOut ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) (h2 : regs .x2 = top) {D : Word} :
    ∀ k R M, LInvB env m top ret regs D k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 60, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
  have hmove := FromElemVecFormFreshT.move hp hL hk hlim hW h16 hpre h2
  refine Total.loop (I := rvIsa) (LInvB env m top ret regs D) fun k R M hI ih => ?_
  obtain ⟨⟨⟨r2, r8, r9, r18, r19, hK⟩, r20, r21, h22, j, hjk, h23, hM, hB, hdone⟩, hroom⟩ := hI
  have haft := afterB hp hL hlim hW h16 (D := D) (k := k) (j := j)
    (N := (env.next M).toNat + srcB m (regs .x11))
    (fun hk0 R' M' h hN => ih (k - 1) R' M' (by omega)
      ⟨h, by rw [Nat.sub_add_cancel hk0]; exact room_next hN hroom⟩) hmove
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
  have hR := And.intro r2 (And.intro r8 (And.intro r9 (And.intro r18 (And.intro r19 (And.intro r20 r21)))))
  clear hdone hV hM hB hroom ih hcc
  rv_introT hR
  rv_symT hp stop [70] with [hL] using [hcl]
  all_goals try exact hFt
  have hb1 := hret1_27
  simp only [cloneFormsBudget, Tactic.rf, Lprog.updReg_apply, reduceCtorEq, ↓reduceIte] at hb1
  exact haft _ _ _ ⟨rfl, rfl, rfl, rfl, rfl, hK⟩ rfl rfl h22 hjk h23 (hM' trivial) (hB' trivial) (hdone' trivial)
    hret1_14 hret1_15 hret1_28 (fun b hb => by
      have h' : InRange (top + 18446744073709551520#64) 24 b := hb
      unfold InRange at h'; rw [e96] at h'; omega)
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩ (by rw [hret1_22]; exact hret1_23)
    (by rw [hret1_22]; exact hret1_24) (by rw [hret1_22]; exact hret1_25)
    (fun hE k hk => by rw [hret1_22] at hk; rw [(hret1_26 k hk).1]; exact hEsrc hE k hk) (by rw [← hcc' trivial]; omega)

end Rv64mc.Proof.Layout.FromElemVecFormB
