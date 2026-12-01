/-
  Rv64mc.Proof.Multilinear.StackPointW

  `Placement::stack_point` returns `Model.PlacementRust.stackPoint`'s point (`FnT`): from `StackPointT.PreT`, the
  point's elements (`SliceArgs` of `pt`) and `variables ≤ stack_log`, it ends with `StackPointT.PostT` and
  `StackPoint.Post` (a fresh `Vec` of `pt ++ selector_point(index >> variables, stack_log - variables)`), or the run
  ends with `a0 = 2`; and so its windowed partial contract (`specW`, by `holds_abort_code`).

  `variables ≤ stack_log` is needed: the code computes `stack_log - variables` as a word, the Model as a `Nat`. Where
  `variables` exceeds `stack_log` by more than `2^63`, the word is small, `selector_point` returns that many
  coordinates, and `StackPoint.Post` (the Model's truncated difference) is false of the result; so the first
  contract `StackPoint.spec`, which does not bound `variables`, is too strong.

  The steps are `StackPointT.total`'s (`total_raw`), `concat` taken through its functional total contract
  (`ConcatSliceEW.FnT`) at the slices `[pt, selector point]`, `selector_point` through `SelectorPointT`, whose
  postcondition already states its values; the return (`finW`) carries the values (`ExtraQ`), stated with the word
  difference and the shift by `variables & 63`, which `post_of` turns into `StackPoint.Post`.

  ## Main definitions

  * `PreF`, `PostF`, `FnT`, `specW`, `selOf`, `ExtraQ`, `ExtraP`, `CatPreF`, `CatQ`

  ## Main results

  * `finW`, `total_raw`, `post_of`, `total`, `ofT`
-/

import Rv64mc.Proof.Multilinear.StackPointT
import Rv64mc.Proof.Runtime.ConcatSliceEW
import Rv64mc.Proof.Runtime.EBufW
import Rv64mc.Spec.Multilinear.StackPoint

namespace Rv64mc.Proof.Multilinear.StackPointW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.ConcatSliceET (SliceT lenSum)
open Rv64mc.Proof.Runtime.VecHdrT (vecLen_eq vecPtr_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.StackPointT
open Rv64mc.Gen.Verifier.Multilinear.Placement.StackPoint (Link tmpl)

/-- The selector point the code computes from its registers: the word difference `stack_log - variables`. -/
def selOf (regs : Reg → Word) : List E :=
  Model.selectorPointRust (regs .x12 >>> (regs .x11 &&& 63#64).toNat) (regs .x15 - regs .x11).toNat

/-- The precondition: `PreT`, the point's elements, and `variables ≤ stack_log`. -/
def PreF (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ SliceArgs EListAt m (regs .x13) (regs .x14) (pt.map Model.limbs) ∧
    (regs .x11).toNat ≤ (regs .x15).toNat

/-- The postcondition: `PostT` and `StackPoint.Post`. -/
def PostF (env : Env) (pt : List E) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word) (m' : MachineState) :
    Prop :=
  PostT env regs m r' m' ∧ Spec.Multilinear.StackPoint.Post env pt regs m r' m'

/-- **`stack_point`'s functional total contract.** -/
def FnT (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, HoldsT env p i need (PreF env pt) (PostF env pt) (Spec.Whir.SretOut Layouts.Vec.byteSize) AbortStop

/-- **`stack_point`'s windowed partial contract.** -/
def specW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ pt, HoldsW env p i need (PreF env pt) (PostF env pt) (Spec.Whir.SretOut Layouts.Vec.byteSize)

theorem ofT {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : FnT env p i need) : specW env p i need :=
  fun pt => (h pt).holds_abort_code

/-- The values the steps give, sealed for the executor: a fresh `Vec` of the point and the code's selector point. -/
@[irreducible] def ExtraQ (env : Env) (pt : List E) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  Spec.Multilinear.FreshVecE env m m' (regs .x10) (pt ++ selOf regs)

/-- The point's elements, sealed for the executor. -/
@[irreducible] def ExtraP (pt : List E) (regs : Reg → Word) (m : MachineState) : Prop :=
  SliceArgs EListAt m (regs .x13) (regs .x14) (pt.map Model.limbs)

/-- `concat`'s precondition at the slices `xss`, sealed. -/
@[irreducible] def CatPreF (env : Env) (xss : List (List E)) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.ConcatSliceEW.PreF env xss regs m

/-- `concat`'s values, sealed. -/
@[irreducible] def CatQ (env : Env) (xss : List (List E)) (regs : Reg → Word) (m m' : MachineState) : Prop :=
  Spec.Multilinear.FreshVecE env m m' (regs .x10) xss.flatten

set_option rv_sym.heap true in
/-- **The return with values**, from instruction 52 (after `concat`): the saved registers restored. -/
theorem finW {env : Env} {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L))
    (_hL : L.WF p) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {pt : List E}
    (hk : ∀ r' m', HoldsT.post env (fun regs m r' m' => PostT env regs m r' m' ∧ ExtraQ env pt regs m m')
      (Spec.Whir.SretOut Layouts.Vec.byteSize) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hW : Windows env top m) (hlim : env.stackLimit.toNat + 96 ≤ top.toNat) (h16 : top.toNat % 16 = 0) :
    ∀ R M, (R .x2 = top + 18446744073709551520#64 ∧ Runtime.ConcatSliceET.Saved regs R ∧ R .x19 = regs .x19 ∧
        R .x20 = regs .x20) → Slots M top ret regs →
      env.Frame top (Spec.Whir.SretOut Layouts.Vec.byteSize regs m) m M → env.Static M → M.code = m.code →
      PostT env regs m R M → ExtraQ env pt regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 52, ret, top⟩ :: rest, R, M⟩ := by
  intro R M hR hsl hF hS hcd hPost hQ
  obtain ⟨t1, t2, t3, t4⟩ := hsl
  have hlay := env.layout
  rv_introT hR
  rv_symT hp with [_hL]
  · have h := hPost.1.2.2
    rwa [vecLen_eq, Runtime.VecHdrT.vecCap_eq] at h
  · exact hPost.2.1
  · exact hPost.2.2

set_option rv_sym.heap true in
/-- The steps, `StackPointT.total`'s, `concat` at the slices `[pt, selOf regs]`. -/
theorem total_raw (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needC : Nat} (hnS : 96 + needS ≤ need) (hnC : 96 + needC ≤ need)
    (hsp : SelectorPointT.SpecT env p L.selectorPoint.idx needS)
    (hcat : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC) (pt : List E) (r0 : Reg → Word) :
    HoldsT env p i need (fun regs m => PreT env regs m ∧ ExtraP pt regs m ∧ regs = r0)
      (fun regs m r' m' => PostT env regs m r' m' ∧ ExtraQ env pt regs m m')
      (Spec.Whir.SretOut Layouts.Vec.byteSize) AbortStop := by
  have hcat' : HoldsT env p L.concat.idx needC (CatPreF env [pt, selOf r0])
      (fun regs m r' m' => Runtime.ConcatSliceET.PostT env regs m r' m' ∧ CatQ env [pt, selOf r0] regs m m')
      SretVecOut AbortStop := by
    unfold CatPreF CatQ; exact hcat _
  rv_autoT hp stop [52] with [hL] using [hsp, hcat']
  all_goals
    have hlay := env.layout
    have hA := hpre_14.nextAddr_ge
    have hE := hpre_14.heapEnd_le
    have hlim : env.stackLimit.toNat + 96 ≤ top.toNat := by omega
    have g : ∀ c : Word, ∀ k, c.toNat + k = 2 ^ 64 → k ≤ 96 → (top + c).toNat = top.toNat - k :=
      fun c k hc hk => Runtime.CloneT.toNat_add_neg hc (by omega)
    have e8 := g 18446744073709551608#64 8 rfl (by omega)
    have e16 := g 18446744073709551600#64 16 rfl (by omega)
    have e24 := g 18446744073709551592#64 24 rfl (by omega)
    have e32 := g 18446744073709551584#64 32 rfl (by omega)
    have e40 := g 18446744073709551576#64 40 rfl (by omega)
    have e48 := g 18446744073709551568#64 48 rfl (by omega)
    have e56 := g 18446744073709551560#64 56 rfl (by omega)
    have e64 := g 18446744073709551552#64 64 rfl (by omega)
    have e72 := g 18446744073709551544#64 72 rfl (by omega)
    have e80 := g 18446744073709551536#64 80 rfl (by omega)
    have e88 := g 18446744073709551528#64 88 rfl (by omega)
    have e96 := g 18446744073709551520#64 96 rfl (by omega)
    have F1 := Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot
      (Env.Frame.refl (top := top) (out := Tactic.F) hpre_5) (a := top + 18446744073709551608#64) (v := ret)
      (by omega) (by omega)) (a := top + 18446744073709551600#64) (v := regs .x8) (by omega) (by omega))
      (a := top + 18446744073709551592#64) (v := regs .x9) (by omega) (by omega))
      (a := top + 18446744073709551584#64) (v := regs .x18) (by omega) (by omega)
    have F3 : env.Frame top Tactic.F m m1 := F1.trans hret1_14 (by omega) fun b hb => .inl (by
      unfold Spec.Whir.SretOut InRange at hb
      simp only [updReg, Tactic.rf_get_x10, Layouts.Vec.byteSize, reduceCtorEq, ite_false] at hb
      omega)
    have F4 := Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot (Tactic.frame_slot F3
      (a := top + 18446744073709551552#64) (v := regs .x13) (by omega) (by omega))
      (a := top + 18446744073709551560#64) (v := regs .x14) (by omega) (by omega))
      (a := top + 18446744073709551568#64) (v := m1.getMem (top + 18446744073709551536#64)) (by omega) (by omega))
      (a := top + 18446744073709551576#64) (v := m1.getMem (top + 18446744073709551544#64)) (by omega) (by omega)
    have hown : env.Owned m top (regs .x10) 24 := hpre_2 ▸ ⟨hpre_6, hpre_7⟩
    have ne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun a b hab e => hab (by rw [e])
  · unfold CatPreF Runtime.ConcatSliceEW.PreF
    have a0 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551552#64 := by
      simp
    have a8 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551560#64 := by
      rw [BitVec.add_assoc]; rfl
    have a16 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551568#64 := by
      rw [BitVec.add_assoc]; rfl
    have a24 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551576#64 := by
      rw [BitVec.add_assoc]; rfl
    refine ⟨?_, ?_⟩
    · unfold Runtime.ConcatSliceET.PreT
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false, show (2#64).toNat = 2 from rfl]
      have hn1 : (env.next m1).toNat ≤ (env.next ((((m1.setMem (top + 18446744073709551552#64) (regs .x13)).setMem
          (top + 18446744073709551560#64) (regs .x14)).setMem (top + 18446744073709551568#64)
          (m1.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551576#64)
          (m1.getMem (top + 18446744073709551544#64)))).toNat := by
        rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
          Env.next_setMem_stack (by omega)]
      refine ⟨hown.frame (top' := top + 18446744073709551520#64) F4 (by omega), hpre_8, hpre_9, by decide,
        ⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by have := hpre_14.top_le; omega⟩, by omega,
        fun k hk => ?_⟩
      have a0 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551552#64 := by
        simp
      have a8 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551560#64 := by
        rw [BitVec.add_assoc]; rfl
      have a16 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551568#64 := by
        rw [BitVec.add_assoc]; rfl
      have a24 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551576#64 := by
        rw [BitVec.add_assoc]; rfl
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a0, a8]
        rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq,
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_eq]
        exact sliceT_of_own (hpre_2 ▸ hpre_10) hA hE hpre_5 (by omega) (by omega) F4.1
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, a16, a24]
        rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq,
          MachineState.getMem_setMem_eq]
        have hpa : rvPtrAt (top + 18446744073709551528#64) = top + 18446744073709551536#64 := by
          unfold rvPtrAt; rw [BitVec.add_assoc]; rfl
        have hca : rvCapAt (top + 18446744073709551528#64) = top + 18446744073709551528#64 := by
          unfold rvCapAt; rw [show BitVec.ofNat 64 Layouts.RawVecInner.cap = 0#64 from rfl, BitVec.add_zero]
        have s2 : top + 18446744073709551528#64 + 16#64 = top + 18446744073709551544#64 := by
          rw [BitVec.add_assoc]; rfl
        have hb := hret1_20
        rw [hpa] at hb
        have hle := hret1_22
        rw [vecLen_eq, s2, Runtime.VecHdrT.vecCap_eq] at hle
        rw [hca] at hb
        exact sliceT_of_own (top := top) (OwnSlice.of_bufT hb hle hret1_14.2.1) hA hE hret1_14.2.1 (by omega)
          (by omega) hn1
    · have hP := hpre_11
      unfold ExtraP at hP
      obtain ⟨hn14, hel⟩ := hP
      have hpl : (regs .x14).toNat = pt.length := by
        have := hel.1
        simp only [List.length_map, Layouts.E.byteSize] at this
        rw [hn14, List.length_map, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      subst hpre_12
      unfold Spec.Runtime.ConcatSlice.Pre
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq, ite_false,
        show (2#64).toNat = 2 from rfl, List.length_cons, List.length_nil]
      refine ⟨trivial, fun k hk => ?_⟩
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · simp only [List.getElem_cons_zero]
        unfold Spec.Runtime.ConcatSlice.Slice
        rw [a0, a8, MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq,
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_eq]
        rcases hpre_10 with h0 | ⟨ho, -, hal⟩
        · have hz : pt = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hz
          exact ⟨⟨hn14, Runtime.EBufW.nil (BitVec.isLt _)⟩, .inl rfl⟩
        · rw [hpre_2] at ho
          refine ⟨⟨hn14, Runtime.EBufW.frame hel F4 hpre_5 (by omega) ?_ fun _ _ h => h⟩, .inr ⟨hal, ?_⟩⟩
          · rw [List.length_map, ← hpl]; exact ho
          · rw [← hpl]; exact ho.frame F4 (by omega)
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        unfold Spec.Runtime.ConcatSlice.Slice
        rw [a16, a24, MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq,
          MachineState.getMem_setMem_eq]
        obtain ⟨q, cap, hv, hcf⟩ := hret1_16
        replace hv : VecAt EListAt m1 (top + 18446744073709551528#64) q cap
            (List.map Model.limbs (selOf regs)) := hv
        have hq : m1.getMem (top + 18446744073709551536#64) = q := by
          rw [← hv.ptr_eq]; simp only [vecPtr, Layouts.Vec.ptr]; rw [BitVec.add_assoc]; rfl
        have hlw : m1.getMem (top + 18446744073709551544#64) =
            BitVec.ofNat 64 (List.map Model.limbs (selOf regs)).length := by
          rw [← hv.len_eq]; simp only [vecLen, Layouts.Vec.len]; rw [BitVec.add_assoc]; rfl
        rw [hq, hlw]
        have hcl := hv.len_le
        simp only [List.length_map] at hcl
        rcases hcf with h0 | hf
        · have hz : selOf regs = [] := List.eq_nil_of_length_eq_zero (by omega)
          rw [hz]
          exact ⟨⟨by simp, Runtime.EBufW.nil (BitVec.isLt _)⟩, .inl rfl⟩
        · have hfr := hf
          unfold Env.Fresh at hfr
          have hn1' := hret1_14.2.1
          simp only [Layouts.E.byteSize] at hfr
          refine ⟨⟨rfl, hv.elems.keep ?_⟩, ?_⟩
          · simp only [List.length_map, Layouts.E.byteSize]
            refine (((Keeps.setMem ?_).trans (Keeps.setMem ?_)).trans (Keeps.setMem ?_)).trans (Keeps.setMem ?_) <;>
              (unfold InRange; omega)
          · rcases Nat.eq_zero_or_pos (selOf regs).length with hz | hz
            · exact .inl (List.eq_nil_of_length_eq_zero hz)
            have hb := hret1_20
            have hpa : rvPtrAt (top + 18446744073709551528#64) = top + 18446744073709551536#64 := by
              unfold rvPtrAt; rw [BitVec.add_assoc]; rfl
            have hca : m1.getMem (rvCapAt (top + 18446744073709551528#64)) = BitVec.ofNat 64 cap := by
              rw [← hv.cap_eq]; simp only [vecCap, rvCapAt, Layouts.Vec.cap, Layouts.RawVecInner.cap]
            rw [hpa, hq, hca, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hv.cap_lt; omega)] at hb
            have hnM : env.next ((((m1.setMem (top + 18446744073709551552#64) (regs .x13)).setMem
                (top + 18446744073709551560#64) (regs .x14)).setMem (top + 18446744073709551568#64)
                (m1.getMem (top + 18446744073709551536#64))).setMem (top + 18446744073709551576#64)
                (m1.getMem (top + 18446744073709551544#64))) = env.next m1 := by
              rw [Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega), Env.next_setMem_stack (by omega),
                Env.next_setMem_stack (by omega)]
            rcases hb with hb | ⟨-, -, hal⟩
            · omega
            refine .inr ⟨hal, .inl ?_, ?_⟩
            · rw [hq, hlw] at hnM; rw [hnM]; omega
            · have := (env.next m1).isLt; omega
  · have F5 : env.Frame top (Spec.Whir.SretOut Layouts.Vec.byteSize regs m) m m2 :=
      (Tactic.frame_weaken F4).trans hret2_14 (by omega) fun b hb => .inr (.inr (.inr (by
        unfold SretVecOut at hb
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hb
        exact hb)))
    have k2 : ∀ a : Word, top.toNat - 32 ≤ a.toNat → a.toNat < top.toNat → m2.getMem a = m1.getMem a := by
      intro a h1 h2
      rw [hret2_14.2.2 a ?_]
      · rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega))]
      · intro hw
        rcases hw with hw | hw | hw | hw
        · omega
        · have := hret2_14.2.1; omega
        · rw [hw] at h1; omega
        · unfold SretVecOut InRange at hw
          simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hw
          rcases hown.1 with h | h <;> omega
    have k1 : ∀ a : Word, top.toNat - 32 ≤ a.toNat → a.toNat < top.toNat →
        m1.getMem a = ((((m.setMem (top + 18446744073709551608#64) ret).setMem (top + 18446744073709551600#64)
          (regs .x8)).setMem (top + 18446744073709551592#64) (regs .x9)).setMem (top + 18446744073709551584#64)
          (regs .x18)).getMem a := by
      intro a h1 h2
      refine hret1_14.2.2 a fun hw => ?_
      rcases hw with hw | hw | hw | hw
      · omega
      · have := hret1_14.2.1; omega
      · rw [hw] at h1; omega
      · unfold Spec.Whir.SretOut InRange at hw
        simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hw
        omega
    have hsl : Slots m2 top ret regs := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [k2 _ (by omega) (by omega), k1 _ (by omega) (by omega),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
      · rw [k2 _ (by omega) (by omega), k1 _ (by omega) (by omega),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
          MachineState.getMem_setMem_eq]
      · rw [k2 _ (by omega) (by omega), k1 _ (by omega) (by omega),
          MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_eq]
      · rw [k2 _ (by omega) (by omega), k1 _ (by omega) (by omega), MachineState.getMem_setMem_eq]
    have s0 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551560#64 := by
      rw [BitVec.add_assoc]; rfl
    have s1 : top + 18446744073709551552#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551576#64 := by
      rw [BitVec.add_assoc]; rfl
    have s2 : top + 18446744073709551528#64 + 16#64 = top + 18446744073709551544#64 := by
      rw [BitVec.add_assoc]; rfl
    have hlen := hret2_22
    simp only [lenSum, Runtime.ConcatSliceET.slen, s0, s1, show (2#64).toNat = 2 from rfl, Nat.zero_add] at hlen
    rw [MachineState.getMem_setMem_ne (ne _ _ (by omega)), MachineState.getMem_setMem_ne (ne _ _ (by omega)),
      MachineState.getMem_setMem_eq, MachineState.getMem_setMem_eq] at hlen
    have hsel := hret1_23
    rw [vecLen_eq, s2] at hsel
    rw [hsel] at hlen
    refine finW hp hL hk hpre_14 hlim hpre_13 _ _ ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ hsl F5
      hret2_15
      (by rw [hret2_25]; simp only [MachineState.code_setMem]; rw [hret1_25]; simp only [MachineState.code_setMem])
      ⟨⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩, hlen,
        hret2_23.imp_right fun h => ⟨le_trans F4.1 h.1, h.2⟩⟩ ?_
    unfold CatQ at hret2_24
    unfold ExtraQ
    obtain ⟨ptr, cap, hv, hc⟩ := hret2_24
    subst hpre_12
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, updReg, Tactic.rf_get_x10, reduceCtorEq,
      ite_false] at hv
    exact ⟨ptr, cap, hv, hc.imp_right fun h => ⟨le_trans F4.1 h.1, h.2⟩⟩

/-- **`StackPoint.Post` from the steps' values**, where `variables ≤ stack_log`. -/
theorem post_of {env : Env} {pt : List E} {regs : Reg → Word} {m m' : MachineState}
    (hle : (regs .x11).toNat ≤ (regs .x15).toNat) (h : ExtraQ env pt regs m m') :
    Spec.Multilinear.StackPoint.Post env pt regs m (fun _ => 0#64) m' := by
  unfold ExtraQ at h
  unfold Spec.Multilinear.StackPoint.Post
  have hs : (regs .x11 &&& 63#64).toNat = (regs .x11).toNat % 64 := by
    rw [BitVec.toNat_and, show (63#64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hd : (regs .x15 - regs .x11).toNat = (regs .x15).toNat - (regs .x11).toNat :=
    BitVec.toNat_sub_of_le (BitVec.le_def.2 hle)
  simpa only [selOf, hs, hd, Model.PlacementRust.stackPoint, Spec.Multilinear.StackPoint.placement] using h

/-- **`stack_point` returns `Model.PlacementRust.stackPoint`'s point**, from `total_raw` and `post_of`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needS needC : Nat} (hnS : 96 + needS ≤ need) (hnC : 96 + needC ≤ need)
    (hsp : SelectorPointT.SpecT env p L.selectorPoint.idx needS)
    (hcat : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC) : FnT env p i need := fun pt Q ret top rest regs m
    ⟨⟨h1, h2, h3, h4, hP, h5⟩, hw⟩ hs hk =>
  total_raw env p i L hp hL hnS hnC hsp hcat pt regs Q ret top rest regs m
    ⟨⟨h1, h2, h3, h4, ⟨hP.1, by unfold ExtraP; exact hP.2.1, rfl⟩, h5⟩, hw⟩ hs
    fun r' m' ⟨⟨ha, hf, hs', hq⟩, hc⟩ => hk r' m' ⟨⟨ha, hf, hs', hq.1, post_of hP.2.2 hq.2⟩, hc⟩

end Rv64mc.Proof.Multilinear.StackPointW

/-- info: 'Rv64mc.Proof.Multilinear.StackPointW.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Multilinear.StackPointW.total
