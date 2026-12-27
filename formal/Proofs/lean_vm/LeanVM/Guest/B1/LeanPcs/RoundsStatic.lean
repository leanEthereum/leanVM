/-
  LeanVM.Guest.B1.LeanPcs.RoundsStatic

  What every valid tree of `lean_pcs_fold_rounds`, `lean_pcs_closing` and `lean_pcs_power` has, whatever the
  memory: no witness pop, and exact computed hints where no window hint is read.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FoldRounds
public import LeanVM.Guest.B1.LeanPcs.Closing
public import LeanVM.Guest.B1.LeanPcs.Power
public import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.B1.Common.NoWitMute
import LeanVM.Core.Value.FieldBits
import Mathlib.Tactic.IntervalCases

/-!
# The rounds' trees, statically

A valid tree of a function pops no witness stream when neither it nor a callee has a witness hint
(`NoWitG`), and is exact at every node when its computed hints are pinned by its own atoms
(`ExactOk`). Both are checks of the bodies, decided by the kernel through a caller's callee table.

* `foldRounds_noWit`, `closing_noWit`, `lean_pcs_power_noWit`: none of the functions pops.
* `closing_exactOk`, `closingMsg_exactOk`, `foldRounds0_exactOk`: `lean_pcs_closing`, the evaluation it
  calls and the fold rounds without a grind hint only the limbs `plain_round` pins.
* `lean_pcs_power_exactOk`: its hinted bits are Boolean and rebuild `n_g`, so they are its exponent's.

The fold rounds that grind hint the windows of a lane, which the window table pins on a memory
holding it. Their exactness is their honest valuation's, with their placement.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-! ## No witness pop -/

/-- **`lean_pcs_fold_rounds` pops nothing**, at every specialization. -/
theorem foldRounds_noWit : ∀ e ∈ foldRoundsTable, NoWitG e.2.1 := by
  have h : (foldRoundsTable.all fun e ↦ noWitCallee (idx% «lean_pcs_final») e.2.1) = true := by
    decide +kernel
  exact fun e he ↦ noWitG_of_callee (List.all_eq_true.mp h e he)

/-- **`lean_pcs_closing` pops nothing**, at every specialization. -/
theorem closing_noWit : ∀ e ∈ closingTable, NoWitG e.2 := by
  have h : (closingTable.all fun e ↦ noWitCallee (idx% «lean_pcs_final») e.2) = true := by
    decide +kernel
  exact fun e he ↦ noWitG_of_callee (List.all_eq_true.mp h e he)

/-- **`lean_pcs_power` pops nothing.** -/
theorem lean_pcs_power_noWit : NoWitG fn_idx% «lean_pcs_power» :=
  noWitG_of_callee (j := idx% «lean_pcs_level__L1_L6») (by decide +kernel)

/-! ## Exact hints -/

/-- **`lean_pcs_closing` is exact on every valid tree.** -/
theorem closing_exactOk : ∀ e ∈ closingTable, ExactOk e.2 := by
  have h : (closingTable.all fun e ↦ exactCallee (idx% «lean_pcs_final») e.2) = true := by
    decide +kernel
  exact fun e he ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h e he))

/-- **The evaluation `lean_pcs_closing` calls is exact on every valid tree**, at every
specialization. -/
theorem closingMsg_exactOk : ∀ e ∈ closingTable, ExactOk (closingMsgFn e.1) := by
  have h : (closingTable.all fun e ↦ exactCallee (e.2 - 1) (closingMsgFn e.1)) = true := by
    decide +kernel
  exact fun e he ↦ .free (exactFreeG_of_callee (List.all_eq_true.mp h e he))

/-- **The fold rounds without a grind are exact on every valid tree.** -/
theorem foldRounds0_exactOk : ExactOk fn_idx% «lean_pcs_fold_rounds__L0» :=
  .free (exactFreeG_of_callee (j := idx% «lean_pcs_final») (by decide +kernel))

/-- `lean_pcs_power`'s computed hint: the nine bits of the exponent of `n_g`. -/
def powerHint : Atom :=
  .hint (.bitsExp (.n 1) 9 (.stack ((List.range 9).map fun j ↦ .n (2 + j))))

theorem power_sites : Stmt.blockNextOk (fun a ↦ isComputed a && !decide (a ∈ [powerHint]))
    pinsInverse (fn% «lean_pcs_power»).body = true := by
  decide +kernel

/-- **Every path of `lean_pcs_power` that holds is exact**: the bits are Boolean and their product of
factors is `n_g`. -/
theorem power_pathExact : PathExactFn fn% «lean_pcs_power» := by
  refine pathExact_of_sites power_sites fun rd σ es vs hw hes a ha _ ↦ ?_
  rw [List.mem_singleton.mp ha]
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, w8⟩ := power_consts
  have h : Stmt.HoldsList (fun _ _ _ ↦ True) rd σ (fn% «lean_pcs_power»).body False (fun _ ↦ True) :=
    holdsList_of_walk _ (by rw [hw]; exact ⟨fun e he ↦ ⟨hes e he, fun _ _ _ _ ↦ trivial⟩, trivial⟩)
  rw [show (fn% «lean_pcs_power»).body = Fn.«lean_pcs_power».core.body from rfl,
    Fn.«lean_pcs_power».core.body] at h
  -- a pattern a round: `obtain` slows with its pattern's length
  obtain ⟨-, b0, o0, c0, t0, f0, -, -, -, -, -, -, h⟩ := h
  obtain ⟨b1, o1, c1, t1, f1, r1, -, -, -, -, -, -, -, h⟩ := h
  obtain ⟨b2, o2, c2, t2, f2, r2, -, -, -, -, -, -, -, h⟩ := h
  obtain ⟨b3, o3, c3, t3, f3, r3, -, -, -, -, -, -, -, h⟩ := h
  obtain ⟨b4, o4, c4, t4, f4, r4, -, -, -, -, -, -, -, h⟩ := h
  obtain ⟨b5, o5, c5, t5, f5, r5, -, -, -, -, -, -, -, h⟩ := h
  obtain ⟨b6, o6, c6, t6, f6, r6, -, -, -, -, -, -, -, h⟩ := h
  obtain ⟨b7, o7, c7, t7, f7, r7, -, -, -, -, -, -, -, h⟩ := h
  obtain ⟨b8, o8, c8, t8, f8, r8, -, -, -, -, -, -, -, ha, -⟩ := h
  simp only [Atom.Holds] at b0 b1 b2 b3 b4 b5 b6 b7 b8 o0 o1 o2 o3 o4 o5 o6 o7 o8 c0 c1 c2 c3 c4 c5
  simp only [Atom.Holds] at c6 c7 c8 t0 t1 t2 t3 t4 t5 t6 t7 t8 f0 f1 f2 f3 f4 f5 f6 f7 f8 r1 r2 r3
  simp only [Atom.Holds] at r4 r5 r6 r7 r8 ha
  refine bitsExp_exact_of_prod (fun j ↦ σ (.n (2 + j))) (by simp [List.map_map]) (fun j hj ↦ ?_) ?_
  · interval_cases j
    exacts [b0.symm, b1.symm, b2.symm, b3.symm, b4.symm, b5.symm, b6.symm, b7.symm, b8.symm]
  · rw [← e_add_eq_zero_iff.mp ha, r8, r7, r6, r5, r4, r3, r2, r1, f8, f7, f6, f5, f4, f3, f2, f1,
      f0, t8, t7, t6, t5, t4, t3, t2, t1, t0, o8, o7, o6, o5, o4, o3, o2, o1, o0, c8, c7, c6, c5,
      c4, c3, c2, c1, c0, word_one, w0, w1, w2, w3, w4, w5, w6, w7, w8]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul]

/-- **`lean_pcs_power` is exact on every valid tree.** -/
theorem lean_pcs_power_exactOk : ExactOk fn_idx% «lean_pcs_power» :=
  .node (find% «lean_pcs_power») power_pathExact fun g hg ↦ absurd hg (by
    rw [show Stmt.blockCallees (fn% «lean_pcs_power»).body = [] by decide +kernel]
    exact List.not_mem_nil)

end
end LeanVM.Guest.B1.LeanPcs
