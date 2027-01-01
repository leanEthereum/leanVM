/-
  LeanVM.Guest.Exact.ClaimStates

  The digests of a claim list and of a child's, exact on every valid tree: each function that continues a state from
  memory does so from one its caller wrote.
-/

module

public import LeanVM.Guest.Exact.State
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.ListK
public meta import LeanVM.Guest.KernelCopy
import LeanVM.Core.Value.Bits
import LeanVM.Guest.B1.Common.Find

/-!
# The claim digests, exact

`claim_list_chain`, `child_claim_list_mono` and `child_claim_list_any` write thirteen zeros at `S`, then run two loops
over states and a last block, each continuing where the one before stopped:

* `__loop0` from `S` over `n₀` iterations, `__loop1` from `S·n₀^K` over `n₁`, the last block from `S·n₀^K·n₁^K`
  (`K` is `keccakState`, or `monoRec` in `child_claim_list_mono`, which keeps the pointer of the last claim read beside
  each state);
* each iteration's state is the last `KECCAK`'s of the one before (`stateLoopOk`), so the word `8` a block loads holds
  `8` bytes (`loop_state`), or it is one of the zeros, when the loops before ran no iteration.

So `claim_list_digest` and `child_claim_list_digest` are `ExactWhen` any arguments. The checks take the number of the
loops' parameter that holds `S`: `3` in `claim_list_chain`, `2` in `child_claim_list_mono`, `5` in
`child_claim_list_any`.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Core LeanVM.Parameters
open LeanVM.Guest.B1.Digest (claimGroup keccakState monoRec)

@[expose] public section

/-! ## The last blocks -/

/-- The last block's specializations, one for each number of claims it reads, below `claimGroup`, from the function `j`. -/
def lastIds (j : ℕ) : List FnId := (List.range claimGroup).map (j + · + 1)

/-- Each `claim_list_last` is exact where its first argument points to a state. -/
theorem claim_list_last_exact : ∀ g ∈ lastIds idx% «claim_list_last__L0», ExactWhen g (StateArg 0) :=
  exactWhen_leaves (by decide +kernel)

/-- Each `child_claim_list_last` is exact where its first argument points to a state. -/
theorem child_claim_list_last_exact : ∀ g ∈ lastIds idx% «child_claim_list_last__L0», ExactWhen g (StateArg 0) :=
  exactWhen_leaves (by decide +kernel)

/-- Each `child_claim_list_mono_last` is exact where its first argument points to a state. -/
theorem child_claim_list_mono_last_exact :
    ∀ g ∈ lastIds idx% «child_claim_list_mono_last__L0», ExactWhen g (StateArg 0) :=
  exactWhen_leaves (by decide +kernel)

/-! ## The loops -/

-- The check of a loop's body, which the kernel runs over thousands of atoms for each cell it splits.
kernel_copy stateLoopOk within LeanVM.Guest.Memory.stateLoopOk LeanVM.Core.Stmt.blockPinOk LeanVM.Core.Stmt.pinOk
  LeanVM.Core.Stmt.armsPinOk LeanVM.Core.Stmt.preAfter LeanVM.Core.Stmt.runAtoms LeanVM.Core.pinsWith
  LeanVM.Core.pinsInverse LeanVM.Core.pinsTop LeanVM.Core.pinsLane LeanVM.Core.pinsConj LeanVM.Core.pinsPairTop
  LeanVM.Core.pinsPairLow LeanVM.Core.pinsSplit LeanVM.Core.isSplit LeanVM.Core.holds8 LeanVM.Core.hasConst
  LeanVM.Core.readsHalf LeanVM.Core.outHalf
  replace LeanVM.Guest.ListK.anyK_eq

theorem chain_loop0_ok : stateLoopOk 3 keccakState idx% «claim_list_chain_loop0» = true := by
  rw [← stateLoopOk.kc_eq]; decide +kernel

theorem chain_loop1_ok : stateLoopOk 3 keccakState idx% «claim_list_chain_loop1» = true := by
  rw [← stateLoopOk.kc_eq]; decide +kernel

theorem mono_loop0_ok : stateLoopOk 2 monoRec idx% «child_claim_list_mono_loop0» = true := by
  rw [← stateLoopOk.kc_eq]; decide +kernel

theorem mono_loop1_ok : stateLoopOk 2 monoRec idx% «child_claim_list_mono_loop1» = true := by
  rw [← stateLoopOk.kc_eq]; decide +kernel

theorem any_loop0_ok : stateLoopOk 5 keccakState idx% «child_claim_list_any_loop0» = true := by
  rw [← stateLoopOk.kc_eq]; decide +kernel

theorem any_loop1_ok : stateLoopOk 5 keccakState idx% «child_claim_list_any_loop1» = true := by
  rw [← stateLoopOk.kc_eq]; decide +kernel

/-! ## The chains -/

/-- A body's statements before its return. -/
noncomputable def beforeRet (fn : Fn) : List Stmt := fn.body.dropLast

/-- A body's returned values. -/
noncomputable def retVals (fn : Fn) : List V := match fn.body.getLast? with
  | some (.ret vs) => vs
  | _ => []

/-- `claim_list_tail` passes its first argument, a state, to a last block. -/
theorem claim_list_tail_exact : ∀ g ∈ [fn_idx% «claim_list_tail»], ExactWhen g (StateArg 0) := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact exactWhen_pass (fn := fn% «claim_list_tail») (ss := beforeRet fn% «claim_list_tail»)
    (vs := retVals fn% «claim_list_tail») (S := .n 0) (find% «claim_list_tail») (by kernel_rfl) (by kernel_rfl)
    (last := lastIds idx% «claim_list_last__L0») (by decide +kernel) (by decide +kernel) claim_list_last_exact

/-- Every valid tree of `claim_list_chain` is exact. -/
theorem claim_list_chain_exact {A : Reader → List E → Prop} : ExactWhen fn_idx% «claim_list_chain» A :=
  exactWhen_chain (fn := fn% «claim_list_chain») (ss := beforeRet fn% «claim_list_chain»)
    (vs := retVals fn% «claim_list_chain») (s := 3) (K := keccakState) (f0 := fn_idx% «claim_list_chain_loop0»)
    (f1 := fn_idx% «claim_list_chain_loop1») (find% «claim_list_chain») (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) chain_loop0_ok (by decide +kernel) chain_loop1_ok claim_list_tail_exact

/-- Every valid tree of `child_claim_list_mono` is exact. -/
theorem child_claim_list_mono_exact {A : Reader → List E → Prop} : ExactWhen fn_idx% «child_claim_list_mono» A :=
  exactWhen_chain (fn := fn% «child_claim_list_mono») (ss := beforeRet fn% «child_claim_list_mono»)
    (vs := retVals fn% «child_claim_list_mono») (s := 2) (K := monoRec) (f0 := fn_idx% «child_claim_list_mono_loop0»)
    (f1 := fn_idx% «child_claim_list_mono_loop1») (find% «child_claim_list_mono») (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) mono_loop0_ok (by decide +kernel) mono_loop1_ok
    child_claim_list_mono_last_exact

/-- Every valid tree of `child_claim_list_any` is exact. -/
theorem child_claim_list_any_exact {A : Reader → List E → Prop} : ExactWhen fn_idx% «child_claim_list_any» A :=
  exactWhen_chain (fn := fn% «child_claim_list_any») (ss := beforeRet fn% «child_claim_list_any»)
    (vs := retVals fn% «child_claim_list_any») (s := 5) (K := keccakState) (f0 := fn_idx% «child_claim_list_any_loop0»)
    (f1 := fn_idx% «child_claim_list_any_loop1») (find% «child_claim_list_any») (by kernel_rfl) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) any_loop0_ok (by decide +kernel) any_loop1_ok child_claim_list_last_exact

/-! ## The digests -/

theorem list_split_exactFree : ExactFreeG fn_idx% «list_split» :=
  exactFreeG_of (j := idx% «list_split») (by decide +kernel)

/-- **Every valid tree of `claim_list_digest` is exact.** -/
theorem claim_list_digest_exact : ExactWhen fn_idx% «claim_list_digest» fun _ _ ↦ True := by
  refine exactWhen_calls (find% «claim_list_digest») (by decide +kernel) fun g hg ↦ ?_
  have : g ∈ [fn_idx% «list_split», fn_idx% «claim_list_chain»] :=
    List.elem_iff.mp (List.all_eq_true.mp (show (Stmt.blockCallees (fn% «claim_list_digest»).body).all
      ([fn_idx% «list_split», fn_idx% «claim_list_chain»].elem ·) = true by decide +kernel) g hg)
  rcases List.mem_cons.mp this with rfl | this
  · exact exactWhen_of_free list_split_exactFree
  · exact List.mem_singleton.mp this ▸ claim_list_chain_exact

/-- **Every valid tree of `child_claim_list_digest` is exact.** -/
theorem child_claim_list_digest_exact : ExactWhen fn_idx% «child_claim_list_digest» fun _ _ ↦ True := by
  refine exactWhen_calls (find% «child_claim_list_digest») (by decide +kernel) fun g hg ↦ ?_
  have : g ∈ [fn_idx% «list_split», fn_idx% «child_claim_list_mono», fn_idx% «child_claim_list_any»] :=
    List.elem_iff.mp (List.all_eq_true.mp (show (Stmt.blockCallees (fn% «child_claim_list_digest»).body).all
      ([fn_idx% «list_split», fn_idx% «child_claim_list_mono», fn_idx% «child_claim_list_any»].elem ·) = true by
        decide +kernel) g hg)
  rcases List.mem_cons.mp this with rfl | this
  · exact exactWhen_of_free list_split_exactFree
  rcases List.mem_cons.mp this with rfl | this
  · exact child_claim_list_mono_exact
  · exact List.mem_singleton.mp this ▸ child_claim_list_any_exact

end
end LeanVM.Guest.Memory
