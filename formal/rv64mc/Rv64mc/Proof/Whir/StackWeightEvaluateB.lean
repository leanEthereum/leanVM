/-
  Rv64mc.Proof.Whir.StackWeightEvaluateB

  `StackWeight::evaluate(self, x)` never aborts where the weight fits the point (`StackClaimsOkB.WeightOk (x.len)
  self`) and the heap at entry holds `wBudget (x.len)` (`specB`): `StackWeightEvaluateT`'s contract with no stopping
  set under `PreB`. `Eq`: `eq_eval` on slices of one length (`EqEvalB.safeB`). `Ring`: `RingWeight::evaluate`'s tail
  call, the weight's point as long as `x` (`RingWeightEvaluateB`). `PlacedRing`: `eq_above` on a window within the
  point under `Fits` (`EqAboveSafeB`, from `EqAboveB` at the point's bytes), the prefix check `variables ≤ x.len`
  (so `slice_index_fail` is not reached), then `RingWeight::evaluate` on the prefix, the weight's point `variables`
  long, under what `eq_above` left of the budget.

  ## Main definitions

  * `EqAboveSafeB`, `PreB`, `specB`, `JOk`

  ## Main results

  * `eqAboveSafeB`, `j14B`, `total`, `preB_lower`, `within`
-/

import Rv64mc.Proof.Whir.StackWeightEvaluateT
import Rv64mc.Proof.Whir.RingWeightEvaluateB
import Rv64mc.Proof.Whir.StackClaimsOkB
import Rv64mc.Proof.Multilinear.EqAboveB

namespace Rv64mc.Proof.Whir.StackWeightEvaluateB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Multilinear.DotSafeT (elemsAt elemsAt_length sliceArgs_elemsAt)
open Rv64mc.Proof.Whir.StackClaimsOkB (WeightOk wBudget)
open Rv64mc.Proof.Whir.StackWeightEvaluateT
open Rv64mc.Gen.Verifier.StackWeight.Evaluate (Link tmpl)

/-- `eq_above`'s safety with no abort and its heap use: the point (`a2`, `a3`) `OwnSlice`, the window (`a0`) within
    it, `Fits`. -/
def EqAboveSafeB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧
      (regs .x10).toNat ≤ (regs .x13).toNat ∧ Fits env Multilinear.EqAboveB.eqAboveBudget regs m)
    (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + Multilinear.EqAboveB.eqAboveBudget regs m)

/-- **`eq_above`'s safety with no abort**, `EqAboveB.specB` at the point its slice's bytes hold. -/
theorem eqAboveSafeB {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : Multilinear.EqAboveB.specB env p i need) :
    HoldsT env p i need (fun regs m => OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧
      (regs .x10).toNat ≤ (regs .x13).toNat ∧ Fits env Multilinear.EqAboveB.eqAboveBudget regs m)
      (fun _ _ _ _ => True) :=
  fun Q ret top rest regs m ⟨⟨he, hs, hst, hn, ⟨hP, hv, hf⟩, hal⟩, hW⟩ hstop hk =>
    h (elemsAt m (regs .x12) (regs .x13).toNat) Q ret top rest regs m
      ⟨⟨he, hs, hst, hn, ⟨⟨sliceArgs_elemsAt (Multilinear.EqEvalSafeT.lt_of_ownSlice hP), by
        rw [elemsAt_length]; exact hP⟩, by rw [elemsAt_length]; exact hv, hf⟩, hal⟩, hW⟩ hstop
      fun r' m' ⟨⟨ha', hf', hs', _⟩, hc⟩ => hk r' m' ⟨⟨ha', hf', hs', trivial⟩, hc⟩

/-- The precondition with no abort: `PreT`, the weight fits `x`, `Fits` of `wBudget (x.len)`. -/
def PreB (env : Env) (regs : Reg → Word) (m : MachineState) : Prop :=
  PreT env regs m ∧ WeightOk (regs .x12).toNat (regs .x10) m ∧ Fits env (fun regs _ => wBudget (regs .x12).toNat) regs m

/-- **`StackWeight::evaluate` with no abort.** -/
def specB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (PreB env) (fun _ _ _ _ => True)

/-- `WeightOk` at the join, by the variant word `a1` (`1` for `Ring`). -/
def JOk (regs R : Reg → Word) (M : MachineState) : Prop :=
  (R .x11 = 1#64 → (M.getMem (regs .x10 + 24#64)).toNat = (regs .x12).toNat) ∧
    (R .x11 ≠ 1#64 → (M.getMem (regs .x10 + 48#64)).toNat ≤ (regs .x12).toNat ∧
      M.getMem (regs .x10 + 16#64) = M.getMem (regs .x10 + 48#64))

set_option rv_sym.heap true in
/-- From the variant test's join (instruction 14): a `Ring` weight's `RingWeight::evaluate` tail call, or a `Placed`
    weight's `eq_above`, the prefix check (`slice_index_fail`), `RingWeight::evaluate` of the prefix, and the
    product's tail call. -/
theorem j14B (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needA needM needF : Nat} (hnA : 64 + needA ≤ need) (hnR' : 64 + needR ≤ need)
    (hnM : needM ≤ need) (hnF : 64 + needF ≤ need)
    (hrw : RingWeightEvaluateB.specB env p L.evaluate.idx needR)
    (hea : EqAboveSafeB env p L.eqAbove.idx needA)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hk : ∀ r' m', HoldsT.post env (fun _ _ _ _ => True) (fun _ _ _ => False) ret top regs m r' m' →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hfit : (env.next m).toNat + wBudget (regs .x12).toNat ≤ env.heapEnd.toNat) :
    ∀ R M, JInv env ret top regs m R M → JOk regs R M → (env.next M).toNat ≤ (env.next m).toNat →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨hR, hM, hx, hal, ho, hw, hring, hplaced⟩ hJ hNM
  have hc0 := hM.2.1
  have hn0 := hM.1.1
  have hs0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hX := PLift.up (And.intro hring hplaced)
  clear hring hplaced
  rv_introT hR
  rv_introT hM
  have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
  rv_symT hp with [hL, hlim] using [hrw, hea, hmul, hsf]
  all_goals
    have hsp : (top + 18446744073709551552#64).toNat = top.toNat - 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hwl := hw.lt
    have hf : (env.next m).toNat + (80 * (regs .x12).toNat + 167) ≤ env.heapEnd.toNat := hfit
    have hnM' := hNM
  -- `PlacedRing`: the window within `x`, `eq_above`'s `Fits`, the prefix check
  · exact (hJ.2 hc).1
  · unfold Multilinear.EqAboveB.eqAboveBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    omega
  · intro _ _ _ _ _ _
    exfalso
    have := (hJ.2 hc_1).1
    exact absurd hc (BitVec.not_lt.2 (BitVec.le_def.2 this))
  -- `Placed`: `RingWeight::evaluate`'s vectors read through `eq_above`'s frame
  iterate 6
    first
    | have vk : ∀ c : Nat, c ≤ 40 → VecT env M (regs .x10 + BitVec.ofNat 64 c) 16 →
          VecT env m1 (regs .x10 + BitVec.ofNat 64 c) 16 := fun c hc hv =>
        Rv64mc.Proof.Layout.FormReprT.vecT_keep hv hret1_14.1 fun b h1 h2 => keep1_2 b (by
          rw [toNat_add_ofNat (by omega)] at h1 h2; rw [hsp]; omega)
      have hz : regs .x10 + BitVec.ofNat 64 0 = regs .x10 := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      have hv0 := vk 0 (by omega) (by rw [hz]; exact (hX.down.2 hc_1).1)
      have hv24 := vk 24 (by omega) (hX.down.2 hc_1).2
      rw [hz] at hv0
      first
      | exact hv0.2.1.2.2.1 | exact hv0.2.1.2.2.2 | exact hv24.2.1.2.2.1 | exact hv24.2.1.2.2.2
      | simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap] using (hX.down.2 hc_1).1.2.2
      | simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hX.down.2 hc_1).2.2.2
  -- `RingWeight::evaluate` of the prefix: the weight's point `variables` long, under what `eq_above` left
  · have r16 : m1.getMem (regs .x10 + 16#64) = M.getMem (regs .x10 + 16#64) :=
      keep1_2 _ (by rw [toNat_add_ofNat (by omega), hsp]; omega)
    have h16 := (hJ.2 hc_1).2
    have hv := (hJ.2 hc_1).1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [r16, h16]
  · have r16 : m1.getMem (regs .x10 + 16#64) = M.getMem (regs .x10 + 16#64) :=
      keep1_2 _ (by rw [toNat_add_ofNat (by omega), hsp]; omega)
    have h16 := (hJ.2 hc_1).2
    have hv := (hJ.2 hc_1).1
    have h1 := hret1_16
    unfold Multilinear.EqAboveB.eqAboveBudget at h1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at h1
    unfold RingWeightEvaluateB.rweBudget
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
    rw [r16, h16]
    omega
  · refine ⟨⟨rfl, hM_5, hM_6, hM_7, hM_8, hM_9, hM_10, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, hret4_15, trivial⟩
    exact ((hM_1.trans hret1_14 (by rw [hsp]; omega) fun _ h => h.elim).trans hret3_14 (by rw [hsp]; omega)
      fun _ h => h.elim).trans hret4_14 (Nat.le_refl _) fun _ h => h.elim
  -- `Ring`: its vectors at `self + 8` and `self + 32`
  all_goals try (have e : regs .x10 + 8#64 + 24#64 = regs .x10 + 32#64 := by rw [BitVec.add_assoc]; rfl
                 rw [e])
  · exact (hX.down.1 hc).1.2.1.2.2.1
  · exact (hX.down.1 hc).1.2.1.2.2.2
  · simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hX.down.1 hc).1.2.2
  · exact (hX.down.1 hc).2.2.1.2.1
  · exact (hX.down.1 hc).2.2.1.2.2.1
  · exact (hX.down.1 hc).2.2.1.2.2.2
  · simpa [vecLen, vecCap, Layouts.Vec.len, Layouts.Vec.cap, BitVec.add_assoc] using (hX.down.1 hc).2.2.2
  · have e : regs .x10 + 8#64 + 16#64 = regs .x10 + 24#64 := by rw [BitVec.add_assoc]; rfl
    simp only [Tactic.rf]
    rw [e]
    exact BitVec.eq_of_toNat_eq (hJ.1 hc)
  · have e : regs .x10 + 8#64 + 16#64 = regs .x10 + 24#64 := by rw [BitVec.add_assoc]; rfl
    unfold RingWeightEvaluateB.rweBudget
    simp only [Tactic.rf]
    rw [e, hJ.1 hc]
    omega
  · exact hM_1.trans hret5_14 (Nat.le_refl _) fun _ h => h.elim

set_option rv_sym.heap true in
/-- **`StackWeight::evaluate` never aborts** where the weight fits `x` and the heap holds `wBudget (x.len)`. -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needR needE needA needM needF : Nat} (hnE : needE ≤ need) (hnA : 64 + needA ≤ need)
    (hnR' : 64 + needR ≤ need) (hnM : needM ≤ need) (hnF : 64 + needF ≤ need)
    (hrw : RingWeightEvaluateB.specB env p L.evaluate.idx needR)
    (heq : HoldsT env p L.eqEval.idx needE (fun regs m => OwnSlice env m (regs .x2) (regs .x10) (regs .x11).toNat ∧
      OwnSlice env m (regs .x2) (regs .x12) (regs .x13).toNat ∧ regs .x13 = regs .x11) (fun _ _ _ _ => True))
    (hea : EqAboveSafeB env p L.eqAbove.idx needA)
    (hmul : Field.EMulT.specT env p L.mul.idx needM) (hsf : Aborts env p L.sliceIndexFail.idx needF) :
    specB env p i need := by
  rv_autoT hp with [hL] using [hrw, heq, hea, hmul, hsf]

  all_goals have hlim : env.stackLimit.toNat + 64 ≤ top.toNat := by omega
  all_goals rw [hpre_2] at hpre_8 hpre_10 hpre_11
  all_goals
    have hkp : ∀ (c : Word) (v1 v2 v3 v4 v5 v6 v7 : Word), c.toNat < 64 →
        (Pro m top v1 v2 v3 v4 v5 v6 v7).getMem (regs .x10 + c) = m.getMem (regs .x10 + c) :=
      fun c _ _ _ _ _ _ _ hc => (pro_keep hlim).2 _ (by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]; omega)
  · refine j14B env p i L hp hL hnA hnR' hnM hnF hrw hea hmul hsf hk hpre_3 hpre_18 hpre_19 hpre_17 _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, pro_own hlim hpre_10, hpre_7,
        by rw [(pro_keep hlim).1]; exact hpre_8, hpre_6, fun h => ?_, fun h => ?_⟩
      ⟨fun h => ?_, fun h => ?_⟩ (Nat.le_of_eq (by rw [(pro_keep hlim).1]))
    iterate 3 · rv_closeT
    · simp only [Rv64mc.Proof.Runtime.SavedT.Saved]
      simp (disch := decide) only [Rv64mc.Proof.Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · have ht := tag_eq h
      rw [show (1#64 ^^^ 0x8000000000000000#64 : Word) = 0x8000000000000001#64 from by decide] at ht
      exact ⟨pro_vec (c := 8) hlim hpre_5 hpre_8 hpre_9 (by omega) (hpre_12 ht).1,
        pro_vec (c := 32) hlim hpre_5 hpre_8 hpre_9 (by omega) (hpre_12 ht).2⟩
    · obtain ⟨hv0, hv24⟩ := hpre_13 (fun ht => hc (by rw [ht]; decide)) (fun ht => h (by
        rw [ht]; exact (by decide : (0x8000000000000001#64 ^^^ 0x8000000000000000#64 : Word) = 1#64)))
      have hz : regs .x10 + BitVec.ofNat 64 0 = regs .x10 := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine ⟨?_, pro_vec (c := 24) hlim hpre_5 hpre_8 hpre_9 (by omega) hv24⟩
      rw [← hz]
      exact pro_vec (c := 0) hlim hpre_5 hpre_8 hpre_9 (by omega) (by rw [hz]; exact hv0)
    · have ht := tag_eq h
      rw [show (1#64 ^^^ 0x8000000000000000#64 : Word) = 0x8000000000000001#64 from by decide] at ht
      rw [hkp _ _ _ _ _ _ _ _ (by decide)]
      exact hpre_15 ht
    · have hP := hpre_16 (fun ht => hc (by rw [ht]; decide)) (fun ht => h (by
        rw [ht]; exact (by decide : (0x8000000000000001#64 ^^^ 0x8000000000000000#64 : Word) = 1#64)))
      rw [hkp _ _ _ _ _ _ _ _ (by decide), hkp _ _ _ _ _ _ _ _ (by decide)]
      exact hP
  · have ht := tag_eq hc
    rw [show (0#64 ^^^ 0x8000000000000000#64 : Word) = 0x8000000000000000#64 from by decide] at ht
    exact pro_own hlim (hpre_11 ht)
  · have ht := tag_eq hc
    rw [show (0#64 ^^^ 0x8000000000000000#64 : Word) = 0x8000000000000000#64 from by decide] at ht
    exact (BitVec.eq_of_toNat_eq (hpre_14 ht)).symm
  · refine j14B env p i L hp hL hnA hnR' hnM hnF hrw hea hmul hsf hk hpre_3 hpre_18 hpre_19 hpre_17 _ _
      ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_, ?_⟩, pro_own hlim hpre_10, hpre_7,
        by rw [(pro_keep hlim).1]; exact hpre_8, hpre_6,
        fun h => absurd (h : (2#64 : Word) = 1#64) (by decide : ¬ (2#64 : Word) = 1#64), fun _ => ?_⟩
      ⟨fun h => absurd (h : (2#64 : Word) = 1#64) (by decide : ¬ (2#64 : Word) = 1#64), fun _ => ?_⟩
      (Nat.le_of_eq (by rw [(pro_keep hlim).1]))
    iterate 3 · rv_closeT
    · simp only [Rv64mc.Proof.Runtime.SavedT.Saved]
      simp (disch := decide) only [Rv64mc.Proof.Transcript.getMem_setMem_off, MachineState.getMem_setMem_eq, and_true]
    · obtain ⟨hv0, hv24⟩ := hpre_13 (fun ht => by rw [ht] at hc_1; exact absurd hc_1 (by decide))
        (fun ht => by rw [ht] at hc_1; exact absurd hc_1 (by decide))
      have hz : regs .x10 + BitVec.ofNat 64 0 = regs .x10 := by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      refine ⟨?_, pro_vec (c := 24) hlim hpre_5 hpre_8 hpre_9 (by omega) hv24⟩
      rw [← hz]
      exact pro_vec (c := 0) hlim hpre_5 hpre_8 hpre_9 (by omega) (by rw [hz]; exact hv0)
    · have hP := hpre_16 (fun ht => by rw [ht] at hc_1; exact absurd hc_1 (by decide))
        (fun ht => by rw [ht] at hc_1; exact absurd hc_1 (by decide))
      rw [hkp _ _ _ _ _ _ _ _ (by decide), hkp _ _ _ _ _ _ _ _ (by decide)]
      exact hP

variable {env : Env}

/-- `PreB` at the heap end `hE = NEXT + wBudget (x.len)`: the weight `Owned`, so `Placed`, and each of its vectors
    lowers; the slices `OwnSlice`. -/
theorem preB_lower {need : Nat} {ret top : Word} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : HoldsT.pre env need (PreB env) ret top regs m)
    (hle : (env.next m).toNat + wBudget (regs .x12).toNat = hE.toNat) : PreB (env.lowerHeap hE) regs m := by
  obtain ⟨⟨⟨-, ht⟩, hs, -, hn, ⟨⟨hw, ha, ho, hx, he, hr, hpl⟩, hok, hf⟩, -⟩, -⟩ := h
  have hhE : hE.toNat ≤ env.heapEnd.toNat := by
    have : (env.next m).toNat + wBudget (regs .x12).toNat ≤ env.heapEnd.toNat := hf
    omega
  have hge : (env.next m).toNat ≤ hE.toNat := by omega
  have hlim : env.stackLimit.toNat ≤ (regs .x2).toNat := by rw [ht]; omega
  have hpw : Placed env m (regs .x10) 64 := Multilinear.OwnSliceB.placed_of_owned ho hlim
  have hlt := hw.lt
  have pv : ∀ c : Nat, c ≤ 40 → VecT env m (regs .x10 + BitVec.ofNat 64 c) 16 →
      VecT (env.lowerHeap hE) m (regs .x10 + BitVec.ofNat 64 c) 16 := fun c hc hv =>
    Runtime.WinB.VecT.lower hv (by
      unfold Placed at hpw ⊢; simp only [Layouts.Vec.byteSize]; rw [toNat_add_ofNat (by omega)]; omega) hn hge
  have hz : regs .x10 + BitVec.ofNat 64 0 = regs .x10 := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  refine ⟨⟨Runtime.WinB.InWin.lower hw hpw hn hge, ha, ho, Multilinear.OwnSliceB.lower hx hlim hn hge,
    fun h => Multilinear.OwnSliceB.lower (he h) hlim hn hge,
    fun h => ⟨pv 8 (by omega) (hr h).1, pv 32 (by omega) (hr h).2⟩, fun h1 h2 => ⟨?_, pv 24 (by omega) (hpl h1 h2).2⟩⟩,
    hok, ?_⟩
  · rw [← hz]; exact pv 0 (by omega) (by rw [hz]; exact (hpl h1 h2).1)
  · show (env.next m).toNat + _ ≤ (env.lowerHeap hE).heapEnd.toNat
    rw [Env.lowerHeap_heapEnd hhE]
    exact Nat.le_of_eq hle

/-- **`StackWeight::evaluate`'s heap use**: `NEXT` at most `wBudget (x.len)` higher (`HoldsT.within`). -/
theorem within {p : Lprog (Op Reg) Reg} {i need : Nat} (h : specB env p i need)
    (hl : ∀ hE, specB (env.lowerHeap hE) p i need) :
    HoldsT env p i need (PreB env)
      (fun regs m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + wBudget (regs .x12).toNat) :=
  HoldsT.within (Pre := PreB) (B := fun regs _ => wBudget (regs .x12).toNat) h hl
    fun _ _ _ _ _ h hE => preB_lower h hE

end Rv64mc.Proof.Whir.StackWeightEvaluateB

/-- info: 'Rv64mc.Proof.Whir.StackWeightEvaluateB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Whir.StackWeightEvaluateB.total
