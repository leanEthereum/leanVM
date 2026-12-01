/-
  Rv64mc.Proof.Field.ScaledMulB

  `Scaled::mul` never aborts on a table of `1408` entries (`mulSpecB`): `ScaledMulT`'s total contract with no
  stopping set, under `MulPreB`, `MulPreT` and the table's length `1408`. Every index the code checks is a window of
  six bits above a multiple of `64` below `1408` (`ScaledMul.idx_lt`), so no bounds check fails. The proof is
  `ScaledMulT.total`'s, the bounds checks' failing paths closed by `idx_lt`. It does not allocate.

  ## Main definitions

  * `MulPreB`, `mulSpecB`

  ## Main results

  * `mulPreB_lower`, `total`
-/

import Rv64mc.Proof.Field.ScaledMulT
import Rv64mc.Proof.Runtime.WinB

namespace Rv64mc.Proof.Field.ScaledMulB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Field.Scaled Rv64mc.Spec.Field
open Rv64mc.Proof.Field.ScaledMul
open Rv64mc.Proof.Field.ScaledMulT (MulPreT LoopInv tab_ok len_lt60)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Gen.Verifier.Field.Scaled.Mul (Link tmpl)

/-- The precondition with no abort: `MulPreT` and a table of `1408` entries. -/
def MulPreB (env : Env) (tabs : List Model.Limbs) (regs : Reg → Word) (m : MachineState) : Prop :=
  MulPreT env tabs regs m ∧ tabs.length = 1408

/-- **`Scaled::mul` with no abort**: on a table of `1408` entries it returns `Scaled.MulPost`'s product. -/
def mulSpecB (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tabs, HoldsT env p i need (MulPreB env tabs) (MulPost tabs)

/-- `MulPreB` at a heap end no lower than `NEXT`: the table is live, so below `NEXT`. -/
theorem mulPreB_lower {env : Env} {tabs : List Model.Limbs} {regs : Reg → Word} {m : MachineState} {hE : Word}
    (h : MulPreB env tabs regs m) (hn : (env.next m).toNat ≤ env.heapEnd.toNat)
    (hle : (env.next m).toNat ≤ hE.toNat) : MulPreB (env.lowerHeap hE) tabs regs m := by
  obtain ⟨⟨⟨he, hl⟩, hw⟩, hlen⟩ := h
  refine ⟨⟨⟨he, hl⟩, ?_⟩, hlen⟩
  rcases hw with h0 | ⟨hw, ha⟩
  · exact .inl h0
  · exact .inr ⟨Runtime.WinB.InWin.lower hw (.inl (by unfold Env.Live at hl; simpa using hl)) hn hle, ha⟩

/-- An index the code computes is below `1408`, as a word below the table's length `1408`. -/
theorem idx_lt_len {tabs : List Model.Limbs} (hl : tabs.length = 1408) (t w : Nat) (c : Word) (ht : t < 2)
    (hw : w < 11) : BitVec.ofNat 64 (idx t w c) < BitVec.ofNat 64 tabs.length := by
  have := idx_lt t w c ht hw
  rw [hl, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact this

set_option hygiene false in
/-- A table entry's window and alignment goal after its bounds check (`tab_ok`), from `rv_autoT`'s names. -/
local macro "tab_goal" : tactic => `(tactic| first
    | (with_reducible refine (tab_ok hpre_9 hpre_12 ?_ hl60).1.1); with_reducible assumption
    | (with_reducible refine (tab_ok hpre_9 hpre_12 ?_ hl60).1.2); with_reducible assumption
    | (with_reducible refine (tab_ok hpre_9 hpre_12 ?_ hl60).2.1); with_reducible assumption
    | (with_reducible refine (tab_ok hpre_9 hpre_12 ?_ hl60).2.2); with_reducible assumption)

/-- **`Scaled::mul` never aborts on a table of `1408` entries.** -/
theorem total (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP : Nat} (hnP : 80 + needP ≤ need) (hpanic : Aborts env p L.panicBoundsCheck.idx needP) :
    mulSpecB env p i need := by
  intro tabs
  rv_autoT hp with [hL] using [hpanic]
  all_goals have hl60 := len_lt60 hpre_8 hpre_5
  any_goals tab_goal
  all_goals
    have w1 := win (regs .x12) 1 52 64 (by decide) rfl rfl
    have w2 := win (regs .x12) 2 46 128 (by decide) rfl rfl
    have w3 := win (regs .x12) 3 40 192 (by decide) rfl rfl
    have w4 := win (regs .x12) 4 34 256 (by decide) rfl rfl
    have w5 := win (regs .x12) 5 28 320 (by decide) rfl rfl
    have w6 := win (regs .x12) 6 22 384 (by decide) rfl rfl
    have w7 := win (regs .x12) 7 16 448 (by decide) rfl rfl
    have w8 := win (regs .x12) 8 10 512 (by decide) rfl rfl
    have w9 := win (regs .x12) 9 4 576 (by decide) rfl rfl
  -- the bounds checks' failures: every index is below `1408`
  any_goals
    guard_target = False
    first
      | rw [win0] at hc | rw [w1] at hc | rw [w2] at hc | rw [w3] at hc | rw [w4] at hc | rw [w5] at hc
      | rw [w6] at hc | rw [w7] at hc | rw [w8] at hc | rw [w9] at hc | rw [win10] at hc
    exact absurd hc (BitVec.not_le.2 (idx_lt_len hpre_10 0 _ _ (by decide) (by decide)))
  have hlen := len_lt hpre_8 hpre_5
  have b : ∀ w, w < 11 → BitVec.ofNat 64 (idx 0 w (regs .x12)) < BitVec.ofNat 64 tabs.length →
      idx 0 w (regs .x12) < tabs.length := fun w hw h =>
    lt_of_ofNat (by have := idx_lt 0 w (regs .x12) (by decide) hw; omega) hlen h
  rw [win0] at hc_1
  rw [w1] at hc_2; rw [w2] at hc_3; rw [w3] at hc_4; rw [w4] at hc_5; rw [w5] at hc_6; rw [w6] at hc_7
  rw [w7] at hc_8; rw [w8] at hc_9; rw [w9] at hc_10; rw [win10] at hc
  have hb0 : ∀ w < 11, idx 0 w (regs .x12) < tabs.length := by
    intro w hw
    interval_cases w <;> exact b _ (by decide) ‹_›
  clear hc_1 hc_2 hc_3 hc_4 hc_5 hc_6 hc_7 hc_8 hc_9 hc_10 hc
  refine Total.loop (LoopInv env tabs ret top regs m) ?_ 10 _ _ ?_
  · intro k R M hI ih
    obtain ⟨hk11, hb1, hinv, hcode⟩ := hI
    obtain ⟨j, hj⟩ : ∃ j, j + k = 10 := ⟨10 - k, by omega⟩
    rw [show 10 - k = j by omega] at hb1 hinv
    rv_introT hinv
    rv_symT hp with [hL] using [hpanic]
    any_goals tab_goal
    -- the bounds check's failure: the index is below `1408`
    on_goal 1 =>
      rw [winLoop _ j (by omega)] at hc
      exact absurd hc (BitVec.not_le.2 (idx_lt_len hpre_10 1 _ _ (by decide) (by omega)))
    all_goals have hbj := bound_j hlen (by omega) hc_1
    all_goals have hb : ∀ w < j + 1, idx 1 w (regs .x13) < tabs.length := fun w hw =>
      if h : w < j then hb1 w h else (show w = j by omega) ▸ hbj
    · cases k with
      | zero => exact absurd ((end17 (by omega)).2 (by omega)) hc
      | succ k =>
        refine ih k _ _ (by omega) ⟨by omega, by rw [show 10 - k = j + 1 by omega]; exact hb, ?_, hcode⟩
        rw [show 10 - k = j + 1 by omega]
        rv_closeT
        · exact step16 j
        · exact step17 j
        · rw [← body_val M _ _ _ j (by omega)]
        · rw [← body_val M _ _ _ j (by omega)]
    all_goals have hj10 : j = 10 := (end17 (by omega)).1 hc
    all_goals subst hj10
    all_goals rw [sum_eq hinv_13 hpre_5 hpre_7 hpre_8 hb0 hb, ← body_val M _ _ _ 10 (by decide)]
  · refine ⟨by omega, fun w hw => absurd hw (by omega), ?_, by rv_closeT⟩
    rv_closeT
    all_goals simp only [win0, w1, w2, w3, w4, w5, w6, w7, w8, w9, win10, shl_idx, part_succ, part_zero, rd,
      Model.eAdd, Model.eZero, BitVec.zero_xor, Nat.reduceLT]
    all_goals exact xor11 _ _ _ _ _ _ _ _ _ _ _

end Rv64mc.Proof.Field.ScaledMulB

/-- info: 'Rv64mc.Proof.Field.ScaledMulB.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Field.ScaledMulB.total
