/-
  Rv64mc.Proof.Whir.VerifyWhirT.FinL

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 7c2, the final level after its `sumcheck` (template
  steps 773 to 793, program counters 1546 to 1586): `sumcheck`'s `Err` and the transcript's `checked` byte to the
  exit, the slices array `[alphas, challenges]` at `sp + 0x1e8`, the challenges' length spilled at `sp + 0x58`, and
  the first `concat` into `sp + 0x228` (the point).

  ## Main definitions

  * `CatPre`, `Fc1Inv`

  ## Main results

  * `sliceT_of_vecT`, `f12_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.FinK
import Rv64mc.Proof.Runtime.ConcatSliceET

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT RawVecT)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.MultilinearEvalET (SliceE)
open Rv64mc.Proof.Runtime.ConcatSliceET (SliceT lenSum)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- `concat`'s precondition, sealed so that the executor leaves it as one goal. -/
@[irreducible] def CatPre (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  Runtime.ConcatSliceET.PreT env regs m

/-- **The first `n` elements of a vector of `E`s are a slice `concat` takes**, from any stack pointer, after `NEXT`
    grew. -/
theorem sliceT_of_vecT {env : Env} {top : Word} {m M X : MachineState} {a sp n : Word} (h : VecT env M a 16)
    (hn : n.toNat ≤ (vecLen M a).toNat) (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hX : (env.next M).toNat ≤ (env.next X).toNat) (hW : Windows env top m) :
    SliceT env X sp (vecPtr M a) n := by
  obtain ⟨-, ⟨-, -, hb, -⟩, hl⟩ := h
  have e1 : vecCap M a = M.getMem (rvCapAt a) := rfl
  have e2 : vecPtr M a = M.getMem (rvPtrAt a) := rfl
  rw [← e1, ← e2] at hb
  by_cases h0 : n.toNat = 0
  · exact .inl h0
  have hw := Runtime.VecReprT.BufT.inWin hb hnx
  rcases hb with hb | ⟨-, b2, -⟩
  · omega
  have hlay := env.layout
  unfold Env.Live at b2
  have h16 := Nat.mul_le_mul_right 16 (hn.trans hl)
  refine .inr ⟨?_, .inl (by omega), .inl (by omega)⟩
  rcases hw with h0' | hw
  · omega
  · exact (inWin_mono hw (by omega)).inWindow hW

/-- **After the first `concat`** (step 794): the stack pointer; the challenges' pointer `x23` and length (`sp + 0x58`)
    a `SliceE`; the folded scalars `SliceE`; `FinM`; the point at `sp + 0x228` a vector of `E`s. -/
def Fc1Inv (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (M : MachineState) : Prop :=
  R .x2 = top + 18446744073709550912#64 ∧ SliceE env (R .x23) (M.getMem (top + 18446744073709551000#64)) ∧
    SliceE env (M.getMem (top + 18446744073709551184#64)) (M.getMem (top + 18446744073709551192#64)) ∧
    FinM env ret top regs m lv M ∧ VecT env M (top + 18446744073709551464#64) 16

set_option rv_sym.heap true in
/-- **The point** (steps 773 to 793): `sumcheck`'s `Err` and the unchecked transcript to the exit, else the slices
    `alphas` and the challenges concatenated into `sp + 0x228`, to `Fc1Inv`. -/
theorem f12_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 704 + needC ≤ need)
    (hcat : Runtime.ConcatSliceET.SpecT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R M, Fc1Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K2Inv env ret top regs m lv R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1546, ret, top⟩ :: rest, R, M⟩ := by
  have hcat' : HoldsT env p L.concat.idx needC (CatPre env) (Runtime.ConcatSliceET.PostT env) SretVecOut
      AbortStop := by unfold CatPre; exact hcat
  intro R M ⟨h2, h8, hS, h130, hF, hV⟩
  have hB := hF.1.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hT5 := hB.2.1.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 h8
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hF (And.intro hS (And.intro h130 hV)))
  clear hF hS h130 hV hB
  rv_symT hp stop [1250, 1588] with [hL, hlim] using [hcat']
  all_goals
    obtain ⟨hF, hS, h130, hV⟩ := hX.down
    have hB := hF.1.base
    have hlay := env.layout
  all_goals try (apply hexit; exact ⟨rfl, hB⟩)
  all_goals
    have hV' := hV hc_1
    obtain ⟨hs1, n1⟩ := fin_slot (a := top + 18446744073709551400#64)
      (v := M.getMem (top + 18446744073709551304#64)) hF hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs2, n2⟩ := fin_slot (a := top + 18446744073709551408#64)
      (v := M.getMem (top + 18446744073709551216#64)) hs1 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs3, n3⟩ := fin_slot (a := top + 18446744073709551416#64)
      (v := M.getMem (top + 18446744073709551408#64)) hs2 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨hs4, n4⟩ := fin_slot (a := top + 18446744073709551000#64)
      (v := M.getMem (top + 18446744073709551416#64)) hs3 hO0 hlim (by tn) (by tn) (.inl (by tn))
    obtain ⟨hs5, n5⟩ := fin_slot (a := top + 18446744073709551424#64)
      (v := M.getMem (top + 18446744073709551416#64)) hs4 hO0 hlim (by tn) (by tn) (.inr (.inr (.inr (by tn))))
    obtain ⟨-, -, -, pA, lA⟩ := Runtime.SavedT.hdr_at top 18446744073709551296#64 M
    obtain ⟨-, -, -, pC, lC⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    rw [show (18446744073709551296#64 : Word) + 8#64 = 18446744073709551304#64 by decide] at pA
    rw [show (18446744073709551400#64 : Word) + 8#64 = 18446744073709551408#64 by decide] at pC
    rw [show (18446744073709551400#64 : Word) + 16#64 = 18446744073709551416#64 by decide] at lC
  · unfold CatPre Runtime.ConcatSliceET.PreT
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
      ite_false, show (2#64).toNat = 2 from rfl, SretPre, Layouts.Vec.byteSize]
    have htl := hW.top_le
    have a464 : (top + 18446744073709551464#64).toNat + 152 = top.toNat := by tn
    have a400 : (top + 18446744073709551400#64).toNat + 216 = top.toNat := by tn
    have a912 : (top + 18446744073709550912#64).toNat + 704 = top.toNat := by tn
    refine ⟨⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, by decide,
      ⟨.inr (by omega), by omega⟩, .inr ⟨by omega, by omega⟩, by omega, fun k hk => ?_⟩
    have hX5 : (env.next M).toNat ≤ (env.next (((((M.setMem (top + 18446744073709551400#64)
        (M.getMem (top + 18446744073709551304#64))).setMem (top + 18446744073709551408#64)
        (M.getMem (top + 18446744073709551216#64))).setMem (top + 18446744073709551416#64)
        (M.getMem (top + 18446744073709551408#64))).setMem (top + 18446744073709551000#64)
        (M.getMem (top + 18446744073709551416#64))).setMem (top + 18446744073709551424#64)
        (M.getMem (top + 18446744073709551416#64)))).toNat := by rw [n5, n4, n3, n2, n1]
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
        show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0) = top + 18446744073709551400#64 by simp,
        show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 0 + 8) = top + 18446744073709551408#64 by
          rw [BitVec.add_assoc]; rfl]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      have hA := sliceT_of_vecT (sp := top + 18446744073709550912#64) hF.1.aV (Nat.le_refl _) hnM hX5 hW
      rw [pA, ← h130] at hA
      exact hA
    · rw [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen,
        show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1) = top + 18446744073709551416#64 by
          rw [BitVec.add_assoc]; rfl,
        show top + 18446744073709551400#64 + BitVec.ofNat 64 (16 * 1 + 8) = top + 18446744073709551424#64 by
          rw [BitVec.add_assoc]; rfl]
      simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq]
      have hA := sliceT_of_vecT (sp := top + 18446744073709550912#64) hV' (Nat.le_refl _) hnM hX5 hW
      rw [pC, lC] at hA
      exact hA
  have V1 : VecT env m1 (top + 18446744073709551464#64) 16 :=
    ⟨hret1_16, ⟨hret1_17, hret1_18, hret1_19, hret1_20⟩, hret1_21⟩
  have hout := fun a (ha : InRange (top + 18446744073709551464#64) Layouts.Vec.byteSize a) =>
    fr_out (top := top) (by omega) (by decide) (by decide) ha
  have hT := tr_frame hs5.1.base hO0 (by tn) (by omega) hret1_14 fun a ha => by have := hout a ha; omega
  obtain ⟨hF1, -, rd⟩ := fin_call hs5 hO0 hlim htr hro hret1_14 hret1_24 hret1_15 (fun a ha => .inl (hout a ha))
    keep1_1 hT.1 hT.2
  have e1000 : (top + 18446744073709551000#64).toNat + 616 = top.toNat := by tn
  have e1184 : (top + 18446744073709551184#64).toNat + 432 = top.toNat := by tn
  have e1192 : (top + 18446744073709551192#64).toNat + 424 = top.toNat := by tn
  have k1000 := rd (top + 18446744073709551000#64) (by omega) (by omega)
  have k1184 := rd (top + 18446744073709551184#64) (by omega) (by omega)
  have k1192 := rd (top + 18446744073709551192#64) (by omega) (by omega)
  simp (disch := decide) only [getMem_setMem_off, MachineState.getMem_setMem_eq] at k1000 k1184 k1192
  have hSC := sliceE_of_vecT hV' hnM
  rw [pC, lC] at hSC
  apply hok
  exact ⟨rfl, by rw [k1000]; exact hSC, by rw [k1184, k1192]; exact hS, hF1, V1⟩

end Rv64mc.Proof.Whir.VerifyWhirT
