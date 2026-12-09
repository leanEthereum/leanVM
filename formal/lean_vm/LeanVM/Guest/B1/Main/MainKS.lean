/-
  LeanVM.Guest.B1.Main.MainKS

  `main`'s tree decorated by spec states, from its callees' on disjoint token-access addresses.
-/

module

public import LeanVM.Guest.B1.Common.KSpecOn
public import LeanVM.Guest.B1.Main.MainKNode
public import LeanVM.Guest.CoreMode.Fam.RefKindsDefs

/-!
# `main`'s decoration

`main` has no token value: its node is `KNode` with zero states (`main_knode`, from `MVals`' pair hash), so its tree
has spec states on the union of its callees' token-access addresses when theirs are pairwise disjoint
(`Tree.KSpecOn.node`).
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.EndExec

@[expose] public section

/-- A subtree's token-access addresses. -/
def accOwn (tk : FnId → V → Bool) (t : Memory.Tree) : K → Prop := fun A => ∃ b, (b, A) ∈ t.accs coreProgram tk

/-- **`main`'s tree has spec states** on any cells holding its callees' token-access addresses, those pairwise
disjoint and each callee's spec states on its own. -/
theorem main_kspecOn {tk : FnId → V → Bool} (htk : ∀ v, tk fn_idx% «main» v = false)
    (hk : ∀ v ∈ mainKeep, tk fn_idx% «main» v = false ∧ v ∉ coreProgram.temps fn_idx% «main»)
    {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree} {rd : Reader} {m : MainIn}
    (hv : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] []) (hM : MVals rd σ m)
    (hks : ∀ k ∈ ks, k.KSpecOn coreProgram tk (accOwn tk k)) (hdis : OwnDisj (ks.map (accOwn tk)))
    {own : K → Prop} (hsub : ∀ k ∈ ks, ∀ A, accOwn tk k A → own A) :
    (Memory.Tree.node fn_idx% «main» σ bufs ks).KSpecOn coreProgram tk own := by
  refine Tree.KSpecOn.node hv htk (main_knode hk hM.pair) (ks.map (accOwn tk)) ?_ hdis ?_
  · refine List.forall₂_iff_get.mpr ⟨by simp, fun i h1 h2 => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact hks _ (List.getElem_mem h1)
  · intro o ho A hA
    obtain ⟨k, hk', rfl⟩ := List.mem_map.mp ho
    exact hsub k hk' A hA

/-! ## The guest's kinds -/

theorem main_tokBits : tokBits fn_idx% «main» = 0 := by decide +kernel

/-- `main` has no token value. -/
theorem main_noTok : ∀ v, guestTk fn_idx% «main» v = false := fun v => by
  simp only [guestTk, tkOf, tb, main_tokBits, Nat.zero_testBit]

/-- `main`'s pair hash's values are no temporaries. -/
theorem main_keep_kinds : ∀ v ∈ mainKeep, guestTk fn_idx% «main» v = false ∧ v ∉ coreProgram.temps fn_idx% «main» :=
  fun v hv => ⟨main_noTok v, by revert v; decide +kernel⟩

/-- **`main`'s tree has spec states** (`main_kspecOn` at the guest's kinds). -/
theorem main_kspecOnG {σ : Val} {bufs : List ℕ} {ks : List Memory.Tree} {rd : Reader} {m : MainIn}
    (hv : (Memory.Tree.node fn_idx% «main» σ bufs ks).Valid coreProgram rd [] []) (hM : MVals rd σ m)
    (hks : ∀ k ∈ ks, k.KSpecOn coreProgram guestTk (accOwn guestTk k))
    (hdis : OwnDisj (ks.map (accOwn guestTk))) {own : K → Prop}
    (hsub : ∀ k ∈ ks, ∀ A, accOwn guestTk k A → own A) :
    (Memory.Tree.node fn_idx% «main» σ bufs ks).KSpecOn coreProgram guestTk own :=
  main_kspecOn main_noTok main_keep_kinds hv hM hks hdis hsub

end
end LeanVM.Guest.B1.Main
