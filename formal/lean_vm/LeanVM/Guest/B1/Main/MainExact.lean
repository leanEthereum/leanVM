/-
  LeanVM.Guest.B1.Main.MainExact

  `main`'s node is exact on every valid tree: its one computed hint, the direct DA check's `top_limb(z)`, is pinned by
  the digest's `KECCAK` cells.
-/

module

public import LeanVM.Guest.B1.Main.MainWalkChk
public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Main.Interface

/-!
# `main`'s node, exact

`main`'s computed hints are pinned by the next atom but `mTop` (`main_sites`), the direct DA check's `top_limb(z)`. On a
path holding it, the branch is the direct DA check's (no other block holds `mTop`, `mTop_blocks`), so that block's atoms
hold and the digest's `KECCAK` cells make the hint `z`'s top limb (`mDa_digest`): `main_exactAt`.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1.Digest

@[expose] public section

theorem main_sites : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ [mTop])) pinsInverse
    (fn% «main»).body = true := by
  decide +kernel

theorem mTop_blocks : mTop ∉ atomsIn mPre ∧ mTop ∉ atomsIn mDaZ ∧ mTop ∉ atomsIn mMid ∧ mTop ∉ atomsIn mLeaf ∧
    mTop ∉ atomsIn mAgg ∧ mTop ∉ atomsIn mPost := by
  decide +kernel

/-- An atom event of a block's path is an atom of the block. -/
theorem atomsIn_of_ev {σ : Val} {P : List Stmt} {a : Atom} (h : Ev.atom a ∈ P.flatMap (Main.slEvs σ)) :
    a ∈ atomsIn P := by
  obtain ⟨s, hs, he⟩ := List.mem_flatMap.mp h
  refine List.mem_filterMap.mpr ⟨s, hs, ?_⟩
  cases s with
  | atom b => simp only [Main.slEvs, List.mem_singleton, Ev.atom.injEq] at he; rw [he]
  | callIf c f args => simp only [Main.slEvs, List.mem_cons, List.not_mem_nil, or_false] at he; split at he <;> simp at he
  | _ => simp [Main.slEvs] at he

/-- An atom of a block is an event of its path. -/
theorem ev_of_atomsIn {σ : Val} {P : List Stmt} {a : Atom} (h : a ∈ atomsIn P) :
    Ev.atom a ∈ P.flatMap (Main.slEvs σ) := by
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp h
  cases s <;> simp only [Option.some.injEq, reduceCtorEq] at he
  subst he
  exact atom_mem_slEvs hs

/-- **`main`'s node is exact** on the memory of a valid tree. -/
theorem main_exactAt {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hval : (Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd args rets) :
    ExactAt coreProgram rd fn_idx% «main» σ := by
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := hval
  rw [find_main] at hf
  cases hf
  refine exactAt_of_walk find_main hw (exact_of_sites main_sites hw hes fun a ha he => ?_)
  rw [List.mem_singleton.mp ha] at he ⊢
  rw [walk_main] at hw
  cases hw
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := mTop_blocks
  have hc : σ (.n (val% «main» "s47#1")) = 0 := by
    by_contra hc
    simp only [mEvs, hc, ↓reduceIte, List.mem_append, List.mem_cons, reduceCtorEq, false_or] at he
    rcases he with h | h | h | h | h
    · exact n1 (atomsIn_of_ev h)
    · exact n2 (atomsIn_of_ev h)
    · exact n3 (atomsIn_of_ev h)
    · split at h
      · exact n4 (atomsIn_of_ev h)
      · exact n5 (atomsIn_of_ev h)
    · exact n6 (atomsIn_of_ev h)
  have hat : ∀ b ∈ atomsIn mDa, b.Holds rd σ := fun b hb => hes (.atom b) (by
    simp only [mEvs, hc, ↓reduceIte, List.mem_append, List.mem_cons]
    exact .inr (.inl (.inr (ev_of_atomsIn hb))))
  show [σ (.n (val% «main» "top[0]"))] = [ofK ((σ (.n (val% «main» "s47.t.s1.i0:top_limb.s1#1"))).limb 0)]
  rw [(mDa_digest hat).1]

end
end LeanVM.Guest.B1.Main
