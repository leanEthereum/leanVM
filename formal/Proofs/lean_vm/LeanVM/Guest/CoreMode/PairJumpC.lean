/-
  LeanVM.Guest.CoreMode.PairJumpC

  `PairJump`'s lemmas on what the pairing's normalizations add, over `WrittenC`.
-/

module

import LeanVM.Guest.CoreMode.PairC
public import LeanVM.Guest.CoreMode.HeapCSig
public import LeanVM.Guest.CoreMode.PairDefs
public import LeanVM.Guest.Bridge.AlignSpec
import LeanVM.Guest.CoreMode.PairHeap

/-!
# Normalizations over `WrittenC`

`writtenC_skips`: atoms that are no heap events (`Skips`) add nothing to `WrittenC`; `writtenC_noAtom`: neither
does an event that is no atom or call.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Bridge

@[expose] public section

variable {X : AlignCtx} {H : HCert} {O S : Exec.Trie Unit} {sigOf : FnId → HSig} {rd : Reader} {σ : Val}
  {ws0 : List E}

/-- **Atoms that are no heap events** write nothing: what is written after them was before. -/
theorem writtenC_skips {p p' : List Stmt} (hn : Skips stopL p p') {es : List Ev} {vs : List V}
    (hp : walk σ p = .ret es vs) :
    ∃ evs es', es = evs ++ es' ∧ walk σ p' = .ret es' vs ∧ (∀ e ∈ evs, Quiet e) ∧
      ∀ pre x, WrittenC sigOf H rd σ ws0 (pre ++ evs) x → WrittenC sigOf H rd σ ws0 pre x := by
  obtain ⟨as, has, hpos⟩ := hn
  rw [hpos] at hp
  obtain ⟨es', hes', rfl⟩ := walk_atoms_ret hp
  refine ⟨as.map Ev.atom, es', rfl, hes', quiet_atoms _, fun pre x hx ↦ ?_⟩
  rcases writtenC_append hx with h | ⟨e, he, hw⟩
  · exact h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he
    exact absurd hw (no_atW_of_stopL (has b hb))

/-- An event that is no atom and no call adds nothing to `WrittenC`. -/
theorem writtenC_noAtom {e : Ev} (he : ∀ a, e ≠ .atom a) (hc : ∀ f a r, e ≠ .call f a r) {pre : List Ev} {x : K}
    (h : WrittenC sigOf H rd σ ws0 (pre ++ [e]) x) : WrittenC sigOf H rd σ ws0 pre x := by
  rcases writtenC_append h with h | ⟨e', he', hw⟩
  · exact h
  · rw [List.mem_singleton] at he'
    rw [he'] at hw
    cases e with
    | atom a => exact absurd rfl (he a)
    | call f a r => exact absurd rfl (hc f a r)
    | _ => exact hw.elim

end

end LeanVM.Guest.CoreMode
