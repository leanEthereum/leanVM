/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinN

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7c3, the final level after its first `concat` (template
  steps 794 to 810, program counters 1588 to 1620): `lane_folds = folds[0]`, the bound `lane_folds <= point.len()`
  (else `slice_index_fail`), the slices array `[point[lane_folds..], point[..lane_folds]]` at `sp + 0x1e8`, and the
  second `concat` into `sp + 0x1c8`.

  ## Main definitions

  * `Fc2Inv`

  ## Main results

  * `sliceT_drop_vecT`, `f13_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinL

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Runtime.ConcatSliceET (SliceT lenSum)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **A vector of `E`s past its first `k` elements is a slice `concat` takes**, `k` at most its length, from any stack
    pointer, after `NEXT` grew. -/
theorem sliceT_drop_vecT {env : Env} {top : Word} {m M X : MachineState} {a sp k : Word} (h : VecT env M a 16)
    (hk : k.toNat ≤ (vecLen M a).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hX : (env.next M).toNat ≤ (env.next X).toNat) (hW : Windows env top m) :
    SliceT env X sp (vecPtr M a + k <<< 4) (vecLen M a - k) := by
  have e : (vecLen M a - k).toNat = (vecLen M a).toNat - k.toNat := BitVec.toNat_sub_of_le (BitVec.le_def.2 hk)
  by_cases h0 : (vecLen M a).toNat - k.toNat = 0
  · exact .inl (by rw [e]; exact h0)
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  have e1 : vecCap M a = M.getMem (rvCapAt a) := rfl
  have e2 : vecPtr M a = M.getMem (rvPtrAt a) := rfl
  rw [← e1, ← e2] at hb
  have hw := Runtime.VecReprT.BufT.inWin hb hnx
  rcases hb with hb | ⟨-, b2, -⟩
  · omega
  have hlay := env.layout
  unfold Env.Live at b2
  have h16 := Nat.mul_le_mul_right 16 hl
  have hs : (vecPtr M a + k <<< 4).toNat = (vecPtr M a).toNat + 16 * k.toNat := by
    rw [shl_w, show 2 ^ 4 = 16 from rfl]; exact toNat_add_ofNat (by omega)
  unfold SliceT
  rw [e, hs]
  refine .inr ⟨?_, .inl (by omega), .inl (by omega)⟩
  rcases hw with h0' | hw
  · omega
  · exact (Runtime.MemsetT.InWin.sub hw (x := vecPtr M a + k <<< 4) (by omega) (by omega)).inWindow hW

/-- **After the second `concat`** (step 811): the stack pointer; the challenges `SliceE` (`x23`, `sp + 0x58`); the
    point (`x9`, `x19`) `OwnSlice` at `sp`; the folded scalars `SliceE`; `FinM`; the reordered point at `sp + 0x1c8`
    a vector of `E`s. -/
def Fc2Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ SliceE env (R .x23) (M.getMem (top + 18446744073709551000#64)) ∧
    OwnSlice env M (top + 18446744073709550912#64) (R .x9) (R .x19).toNat ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    FinM env ret top regs m lv M ∧ VecT env M (top + 18446744073709551368#64) 16

set_option rv_sym.heap true in
/-- **The reordered point** (steps 794 to 810): `folds[0]`, its bound's `slice_index_fail`, the second `concat`, to
    `Fc2Inv`. -/
theorem f13_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC needF : Nat} (hnC : 704 + needC ≤ need) (hnF : 704 + needF ≤ need)
    (hcat : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC)
    (hsif : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hok : ∀ R M, Fc2Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1622, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, Fc1Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩ := by
  have hcat' : HoldsT env p L.concat.idx needC (CatPre env) (Runtime.ConcatSliceET.PostT env) SretVecOut
      AbortStop := by unfold CatPre; exact hcat
  intro R M ⟨h2, hC, hS, hF, hV⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  obtain ⟨-, hcnt, -, hfw, hfa, -⟩ := hF.1.w
  have hf0 := idx8 (j := 0) hfw hfa (Nat.lt_of_le_of_lt (Nat.zero_le _) hcnt) hW
  simp only [show (BitVec.ofNat 64 0 <<< 3 : Word) = 0#64 from rfl, BitVec.add_zero] at hf0
  have hP := PLift.up hpre
  clear hpre
  rv_introT h2
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro hC hV)))
  clear hF hS hC hV hB
  rv_symT hp stop [1622] with [hL, hlim] using [hcat', hsif]
  all_goals
    obtain ⟨hF, hS, hC, hV⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
    obtain ⟨-, -, -, pP, lP⟩ := Runtime.SavedT.hdr_at top 18446744073709551464#64 M
    rw [show (18446744073709551464#64 : Word) + 8#64 = 18446744073709551472#64 by decide] at pP
    rw [show (18446744073709551464#64 : Word) + 16#64 = 18446744073709551480#64 by decide] at lP
    have hk : (M.getMem (M.getMem (top + 18446744073709551040#64))).toNat ≤
        (vecLen M (top + 18446744073709551464#64)).toNat := by
      rw [lP]; exact BitVec.le_def.1 hc
    obtain ⟨hs1, n1⟩ := fin_slot (a := top + 18446744073709551400#64)
      (v := M.getMem (top + 18446744073709551472#64) + M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)
      hF hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs2, n2⟩ := fin_slot (a := top + 18446744073709551408#64)
      (v := M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))
      hs1 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs3, n3⟩ := fin_slot (a := top + 18446744073709551416#64)
      (v := M.getMem (top + 18446744073709551472#64)) hs2 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs4, n4⟩ := fin_slot (a := top + 18446744073709551424#64)
      (v := M.getMem (M.getMem (top + 18446744073709551040#64))) hs3 hO0 hlim (by tn) (by tn)
      (.inr (.inr (.inr (by tn))))
  · unfold CatPre Runtime.ConcatSliceET.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false, show (2#64).toNat = 2 from rfl, SretPre, Layouts.Vec.byteSize]
    have htl := hW.top_le
    have a368 : (top + 18446744073709551368#64).toNat + 248 = top.toNat := by tn
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    refine ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, by decide,
      ⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, fun k hk' => ?_⟩
    have hX4 : (env.next M).toNat ≤ (env.next ((((M.setMem (top + 18446744073709551400#64)
        (M.getMem (top + 18446744073709551472#64) + M.getMem (M.getMem (top + 18446744073709551040#64)) <<< 4)).setMem
        (top + 18446744073709551408#64)
        (M.getMem (top + 18446744073709551480#64) - M.getMem (M.getMem (top + 18446744073709551040#64)))).setMem
        (top + 18446744073709551416#64) (M.getMem (top + 18446744073709551472#64))).setMem
        (top + 18446744073709551424#64) (M.getMem (M.getMem (top + 18446744073709551040#64))))).toNat := by
      rw [n4, n3, n2, n1]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
        show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551400#64 by simp,
        show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551408#64 by
          rw [BitVec.add_assoc]; rfl]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      have hA := sliceT_drop_vecT (sp := top + 18446744073709550912#64) hV hk hnM hX4 hW
      rw [pP, lP] at hA
      exact hA
    · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
        show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551416#64 by
          rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551424#64 by
          rw [BitVec.add_assoc]; rfl]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      have hA := sliceT_of_vecT (sp := top + 18446744073709550912#64) hV hk hnM hX4 hW
      rw [pP] at hA
      exact hA
  have V2 : VecT env m2 (top + 18446744073709551368#64) 16 :=
    ⟨hret2_16, ⟨hret2_17, hret2_18, hret2_19, hret2_20⟩, hret2_21⟩
  have hout := fun a (ha : InRange (top + 18446744073709551368#64) Layouts.Vec.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hs4.1.base hO0 (by tn) (by omega) hret2_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hs4 hO0 hlim htr hro hret2_14 hret2_24 hret2_15 (fun a ha => .inl (hout a ha))
    keep2_1 hT.1 hT.2
  have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  simp (disch := decide) only [getMem_setMem_off] at k1000 k1184 k1192
  have hO := OwnSlice.of_bufT (top := top + 18446744073709550912#64)
    (n := (vecLen M (top + 18446744073709551464#64)).toNat) hV.2.1.2.2.1 hV.2.2 hnM
  rw [show M.getMem (rvPtrAt (top + 18446744073709551464#64)) = vecPtr M (top + 18446744073709551464#64) from rfl,
    pP, lP] at hO
  have hn2 : (env.next M).toNat ≤ (env.next m2).toNat := by
    have := hret2_14.1; rw [n4, n3, n2, n1] at this; exact this
  apply hok
  exact ⟨rfl, by rw [k1000]; exact hC, ownSlice_mono hO hn2, by rw [k1184, k1192]; exact hS, hF1, V2⟩
