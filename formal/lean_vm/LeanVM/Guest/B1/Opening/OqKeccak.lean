/-
  LeanVM.Guest.B1.Opening.OqKeccak

  `opening_queries`' loop helpers' and `opening_first`'s `KECCAK`s are exact.
-/

module

public import LeanVM.Guest.B1.Opening.OqChecks

/-!
# The queries' hashes, exact

`oqBodyOk_keccakExact`: a body passing `oqBodyOk` (`OqChecks.lean`) is exact when its walks climb
(`OqWalkSpec`: its windows' words are the query's bits, its run's node cells the Spec's climb, what
`oqPath_nodes` gives) and its leaf hashes are. The node lemmas: a deeper loop helper
(`opening_queries_loop0_keccakExact`, its leaf hash's tokens naming the states of the row's cells
`oq0Cells` and its digest their Keccak-256), a level-0 loop helper (`opening_queries_loop1_keccakExact`, two
walks) and `opening_first` (`opening_first_keccakExact`, one walk).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **A body passing `oqBodyOk` is exact**, its walks climbing, its leaf hashes exact. -/
theorem oqBodyOk_keccakExact {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {s : Oq}
    (hpd : s.pd = 6 * oqNpw s) {W : List (ℕ × ℕ × ℕ)} {L : List Stmt} (hok : oqBodyOk s W L fn.body = true)
    {rdm rd : Reader} {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hleaf : (∀ a, Stmt.atom a ∈ L → a.Holds rdm σ) → ∀ a, Stmt.atom a ∈ L → KeccakExact rd σ a)
    (hW : ∀ w ∈ W, OqWalkSpec σ s w) : KeccakExactAt coreProgram rd f σ := by
  simp only [oqBodyOk, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨hctx, hpad⟩, hL⟩ := hok
  have hsp : ∀ a, (Bridge.spine fn.body).any (atomEqb · a) = true → a.Holds rdm σ := fun a h ↦ by
    obtain ⟨b, hb, he⟩ := List.any_eq_true.mp h
    rw [← atomEqb_sound he]
    exact hes _ (Bridge.spine_on_path fn.body hw b hb)
  refine oqBody_keccakExact hf hpd hctx (fun w hw' a ha ↦ ?_) hw hes
    (hleaf fun a ha ↦ hsp a (hL a (mem_stmtAtoms' ha))) hW
  obtain ⟨b, hb, he⟩ := List.any_eq_true.mp (hpad w hw' a ha)
  rw [← atomEqb_sound he]
  exact hb

/-- A deeper row's leaf cells: the hinted words from `oqB0`. -/
def oq0Cells (s : Oq) (σ : Val) : List E := (List.range s.ncells).map fun j ↦ σ (.n (oqB0 + j))

/-- An entry's path depth is whole windows. -/
theorem oq_pd {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops) :
    p.2.2.2.oq.pd = 6 * oqNpw p.2.2.2.oq :=
  (oqSide_all p hp).2.2.1

/-- **A deeper loop helper's `KECCAK`s are exact** (`base ≠ 1`): its leaf hash's tokens naming the states
of the row's cells, its digest their Keccak-256, its walk climbing. -/
theorem opening_queries_loop0_keccakExact {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops)
    (hb : p.2.2.2.base ≠ 1) {fn : Fn} (hf : coreProgram.find? p.2.1 = some fn) {rdm rd : Reader} {σ : Val}
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (htok : ∀ k, k + 1 < p.2.2.2.oq.B → rd.TokenOf (σ (.n (oqK1 p.2.2.2.oq oqB0 + k + 2)))
      (leafState p.2.2.2.oq.ncells (oq0Cells p.2.2.2.oq σ) (k + 1)))
    (hdig : (σ (.n (oqDig p.2.2.2.oq oqB0)), σ (.n (oqDig p.2.2.2.oq oqB0 + 1))) =
      digestHalves (keccak256 (cellsBytes (oq0Cells p.2.2.2.oq σ))))
    (hW : OqWalkSpec σ p.2.2.2.oq (oq0Walk p.2.2.2.oq)) : KeccakExactAt coreProgram rd p.2.1 σ := by
  obtain ⟨-, fl, -, -, -, hfl, -, htail⟩ := oqFns_all p hp
  rw [hf] at hfl
  obtain rfl := Option.some.inj hfl
  have hbody : fn.body = oqLoop0T p.2.2.2.oq p.2.1 := by
    unfold OqTail at htail
    split at htail
    · rename_i h; exact absurd h hb
    · exact htail
  have hok := oq_checks p hp
  simp only [oqEntryOk, hb, ↓reduceIte] at hok
  rw [← hbody] at hok
  refine oqBodyOk_keccakExact hf (oq_pd hp) hok hw hes (fun hA ↦ ?_) (by simpa using hW)
  exact oqLeaf_keccakExact (oqSide_all p hp).1 hA (by simp [oq0Cells])
    (fun j hj ↦ by simp [oq0Cells, List.getD_eq_getElem?_getD, hj]) htok hdig

/-- **A level-0 loop helper's `KECCAK`s are exact** (`base = 1`): its two walks climbing. -/
theorem opening_queries_loop1_keccakExact {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops)
    (hb : p.2.2.2.base = 1) {fn : Fn} (hf : coreProgram.find? p.2.1 = some fn) {rdm rd : Reader} {σ : Val}
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hW : ∀ w ∈ oq1Walks p.2.2.2.oq, OqWalkSpec σ p.2.2.2.oq w) : KeccakExactAt coreProgram rd p.2.1 σ := by
  obtain ⟨-, fl, -, -, -, hfl, -, htail⟩ := oqFns_all p hp
  rw [hf] at hfl
  obtain rfl := Option.some.inj hfl
  have hbody : fn.body = oqLoop1T p.2.2.2.oq level0RowsFns p.2.1 := by
    unfold OqTail at htail
    rw [hb] at htail
    exact htail.1
  have hok := oq_checks p hp
  simp only [oqEntryOk, hb, ↓reduceIte, Bool.and_eq_true] at hok
  rw [← hbody] at hok
  exact oqBodyOk_keccakExact hf (oq_pd hp) hok.1 hw hes (fun _ a ha ↦ absurd ha (by simp)) hW

/-- **`opening_first`'s `KECCAK`s are exact** (the entry's `first` at `base = 1`): its walk climbing. -/
theorem opening_first_keccakExact {p : FnId × FnId × FnId × OqShape} (hp : p ∈ openingQueriesLoops)
    (hb : p.2.2.2.base = 1) {fn : Fn} (hf : coreProgram.find? p.2.2.1 = some fn) {rdm rd : Reader} {σ : Val}
    {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs) (hes : ∀ e ∈ es, e.Holds rdm σ)
    (hW : OqWalkSpec σ p.2.2.2.oq (oqFWalk p.2.2.2.oq)) : KeccakExactAt coreProgram rd p.2.2.1 σ := by
  obtain ⟨-, fl, -, -, -, -, -, htail⟩ := oqFns_all p hp
  unfold OqTail at htail
  rw [hb] at htail
  obtain ⟨ff, hff, -, hbody⟩ := htail.2
  rw [hf] at hff
  obtain rfl := Option.some.inj hff
  have hok := oq_checks p hp
  simp only [oqEntryOk, hb, ↓reduceIte, Bool.and_eq_true] at hok
  rw [← hbody] at hok
  exact oqBodyOk_keccakExact hf (oq_pd hp) hok.2 hw hes (fun _ a ha ↦ absurd ha (by simp)) (by simpa using hW)

end
end LeanVM.Guest.B1
