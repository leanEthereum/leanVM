/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInModel

  **The Model's facts part B33 of `verify_bus_balance` uses** (wave B2, labels 2930 to 3013): a block's form built
  coordinate by coordinate against `blockBuildP`'s chain, and the block's panics as the contract's.

  `blockBuildP` charges the form's 40-byte allocation, then each coordinate's `add_scaled` at the capacity the chain
  of weight `0` has reached. The code's form after `n` coordinates (`partialForm`) holds that chain's monomials
  (`mn_partialForm`), so `add_scaled`'s charge on it is the chain's (it reads the terms' count and the monomials only,
  `addScaledP_congr`) and its capacity follows the same `capTo` steps (`partialCap`).

  ## Main definitions

  * `bbStep`, `bbP`: `blockBuildP`'s chain after the first `n` coordinates
  * `restP`: what the chain charges from coordinate `n` on

  ## Main results

  * `bbP_succ`, `blockBuildP_eq`, `bbP_proj`: the chain
  * `partialForm_succ`, `partialForm_all`, `partialCap_succ`, `partialCap_zero`, `partialForm_zero`: the code's form
  * `charge_succ`, `restP_succ`, `restP_zero`, `restP_all`: the charges coordinate by coordinate (the grow site of
    `add_scaled` at 3003)
  * `in_blk_fail`: a block's panic as the contract's
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfShareM
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.FailSplit

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn

open LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts
open Rv64mc.ProofF.Bus.VerifyBusBalance Rv64mc.ProofF.Bus.VerifyBusBalance.Blk Rv64mc.ProofF.Bus.VerifyBusBalance.Bf

/-! ## `blockBuildP`'s chain -/

/-- One coordinate of `blockBuildP`'s chain: the charge, the form of weight `0`, its capacity. -/
def bbStep (acc : Nat × Form × Nat) (c : Form) : Nat × Form × Nat :=
  (acc.1 + addScaledP acc.2.1 c acc.2.2, Model.addScaledRust acc.2.1 c 0,
    capTo acc.2.2 (Model.addScaledRust acc.2.1 c 0).terms.length)

/-- **`blockBuildP`'s chain after the first `n` coordinates.** -/
def bbP (b : BusBlock) (n : Nat) : Nat × Form × Nat :=
  (b.coordinates.take n).foldl bbStep (alignSize GenF.Layouts.VecUsizeE.byteSize, Model.constantRust 0, 1)

theorem blockBuildP_eq (b : BusBlock) : blockBuildP b = bbP b b.coordinates.length := by
  rw [bbP, List.take_length]; rfl

theorem bbP_succ {b : BusBlock} {n : Nat} {c : Form} (h : b.coordinates[n]? = some c) :
    bbP b (n + 1) = bbStep (bbP b n) c := by
  rw [bbP, take_succ_of h, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

theorem bbP_zero (b : BusBlock) :
    bbP b 0 = (alignSize GenF.Layouts.VecUsizeE.byteSize, Model.constantRust 0, 1) := by
  simp [bbP]

theorem fold_proj (cs : List Form) : ∀ acc : Nat × Form × Nat,
    cs.foldl (fun acc c => (Model.addScaledRust acc.1 c 0, capTo acc.2 (Model.addScaledRust acc.1 c 0).terms.length))
      (acc.2.1, acc.2.2) = ((cs.foldl bbStep acc).2.1, (cs.foldl bbStep acc).2.2) := by
  induction cs with
  | nil => intro _; rfl
  | cons c cs ih => intro acc; rw [List.foldl_cons, List.foldl_cons, ← ih]; rfl

/-- **The chain's form and capacity** are `zchain`'s and `partialCap`'s. -/
theorem bbP_proj (b : BusBlock) (n : Nat) :
    (bbP b n).2.1 = zchain (b.coordinates.take n) (Model.constantRust 0) ∧ (bbP b n).2.2 = partialCap b n := by
  have e := fold_proj (b.coordinates.take n) (alignSize GenF.Layouts.VecUsizeE.byteSize, Model.constantRust 0, 1)
  refine ⟨?_, ?_⟩
  · have := congrArg Prod.fst e
    simp only at this
    rw [bbP, ← this]
    exact fold_zchain _ _ _
  · have := congrArg Prod.snd e
    simp only at this
    rw [bbP, ← this]; rfl
where
  fold_zchain (cs : List Form) : ∀ (F : Form) (c0 : Nat), (cs.foldl (fun acc c =>
      (Model.addScaledRust acc.1 c 0, capTo acc.2 (Model.addScaledRust acc.1 c 0).terms.length)) (F, c0)).1 =
        zchain cs F := by
    induction cs with
    | nil => intro _ _; rfl
    | cons c cs ih => intro F c0; rw [List.foldl_cons, ih]; rfl

/-! ## The code's form -/

theorem zipIdx_get {b : BusBlock} {n : Nat} {c : Form} (h : b.coordinates[n]? = some c) :
    b.coordinates.zipIdx[n]? = some (c, n) := by
  rw [List.getElem?_zipIdx, h]; simp

theorem partialForm_succ {b : BusBlock} {n : Nat} {c : Form} (h : b.coordinates[n]? = some c) (sw : List E)
    (sb : E) : partialForm b sw sb (n + 1) = Model.addScaledRust (partialForm b sw sb n) c (sw.getD n 0) := by
  rw [partialForm, take_succ_of (zipIdx_get h), List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

theorem partialForm_zero (b : BusBlock) (sw : List E) (sb : E) : partialForm b sw sb 0 = Model.constantRust sb := by
  simp [partialForm]

theorem partialForm_all (b : BusBlock) (sw : List E) (sb : E) :
    partialForm b sw sb b.coordinates.length = Model.blockFormRust b sw sb := by
  rw [partialForm, List.take_of_length_le (by rw [List.length_zipIdx])]; rfl

theorem partialCap_zero (b : BusBlock) : partialCap b 0 = 1 := by simp [partialCap]

/-- The code's form holds the chain's monomials. -/
theorem mn_pf (b : BusBlock) (sw : List E) (sb : E) (n : Nat) : Mn (partialForm b sw sb n) = Mn (bbP b n).2.1 := by
  rw [mn_partialForm, (bbP_proj b n).1]

/-- **The capacity after coordinate `n`** is `capTo` of the one before at the code's sum's length. -/
theorem partialCap_succ {b : BusBlock} {n : Nat} {c : Form} (h : b.coordinates[n]? = some c) (sw : List E) (sb : E)
    (w : E) : capTo (partialCap b n) (Model.addScaledRust (partialForm b sw sb n) c w).terms.length =
      partialCap b (n + 1) := by
  rw [← (bbP_proj b (n + 1)).2, bbP_succ h, ← (bbP_proj b n).2]
  simp only [bbStep]
  rw [len_addScaled (mn_pf b sw sb n) rfl w 0]

/-- **Coordinate `n`'s charge**: `add_scaled` on the code's form at the chain's capacity. -/
theorem charge_succ {b : BusBlock} {n : Nat} {c : Form} (h : b.coordinates[n]? = some c) (sw : List E) (sb : E) :
    (bbP b (n + 1)).1 = (bbP b n).1 + addScaledP (partialForm b sw sb n) c (partialCap b n) := by
  rw [bbP_succ h]
  simp only [bbStep]
  rw [(bbP_proj b n).2, addScaledP_congr (mn_pf b sw sb n) rfl]

theorem fold_ge (cs : List Form) : ∀ acc : Nat × Form × Nat, acc.1 ≤ (cs.foldl bbStep acc).1 := by
  induction cs with
  | nil => intro _; exact Nat.le_refl _
  | cons c cs ih =>
    intro acc; rw [List.foldl_cons]; exact Nat.le_trans (Nat.le_add_right acc.1 _) (ih (bbStep acc c))

theorem bbP_le (b : BusBlock) (n : Nat) : (bbP b n).1 ≤ (blockBuildP b).1 := by
  rw [blockBuildP_eq, bbP, bbP, List.take_length, ← List.take_append_drop n b.coordinates, List.foldl_append,
    List.take_append_drop]
  exact fold_ge _ _

/-- **What the chain charges from coordinate `n` on.** -/
def restP (b : BusBlock) (n : Nat) : Nat := (blockBuildP b).1 - (bbP b n).1

theorem restP_succ {b : BusBlock} {n : Nat} {c : Form} (h : b.coordinates[n]? = some c) (sw : List E) (sb : E) :
    restP b n = addScaledP (partialForm b sw sb n) c (partialCap b n) + restP b (n + 1) := by
  have h1 := bbP_le b (n + 1)
  have h2 := charge_succ h sw sb
  unfold restP; omega

theorem restP_zero (b : BusBlock) : (blockBuildP b).1 = alignSize GenF.Layouts.VecUsizeE.byteSize + restP b 0 := by
  have h1 := bbP_le b 0
  rw [bbP_zero] at h1
  unfold restP; rw [bbP_zero]; simp only; omega

theorem restP_all (b : BusBlock) : restP b b.coordinates.length = 0 := by
  unfold restP; rw [← blockBuildP_eq]; omega

/-! ## A block's panic -/

/-- **A block's panic is the contract's**: side `k`'s block `j` failing, the sides before done. -/
theorem in_blk_fail {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {V : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat}
    {fj : List (List Form)} {pr : E} {b : BusBlock}
    (hm : BlocksModel l bc t V tb fp0 fp1 k fs ts S j fj pr) (hb : (sideBlocks l k)[j]? = some b)
    (hf : BlockFail l.tables V.mid.pt fs k (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l V.mid.w V.mid.b fp0 fp1 k).2.2.2.2 b) : VerifyBusBalanceFail l bc t := by
  obtain ⟨⟨hc, h0, h1, hs⟩, hk, -, -⟩ := hm
  refine (vbbFail_split hc h0 h1).2
    (.inr ⟨k, List.mem_range.2 hk, fs, ts, hs, sideFail_iff.2 (.inr (.inl ⟨b, ?_, hf⟩))⟩)
  rw [sideArgs_layout, busLayout_tables_len, sideArgs_blocks, List.take_length]
  exact List.mem_of_getElem? hb

end Rv64mc.ProofF.Bus.VerifyBusBalance.BfIn
