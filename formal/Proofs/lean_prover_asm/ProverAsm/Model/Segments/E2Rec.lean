module

public import ProverAsm.Model.Segments.E3

/-!
# The replay's result as E3 takes it

E2b's `mergeReplay_recRel` in the form of E3's `RecRel`: on the cells `X` the merge's replay may
change, the replay's result is the merge's record's, and off them it is `m`.
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Prover Relation
open ProverAsm.Model.Execute (Mem Cell CellState)
open Reorder

@[expose] public section

variable {T : Type}

/-- **The merge's replay against its record** (E3's `hE2`), under E2b's hypotheses. -/
theorem replay_recRel {m : Mem T} {seg : Segment} {skip : Nat → Bool} {E : List Event}
    {X : Nat → Prop} (H : MergeHyps m seg skip E X)
    (hcomp : ∀ k j, seg.ownIn k = true → j ∈ seg.links k → seg.ownIn j = false →
      Event.link k j ∈ E ∨ Event.link j k ∈ E)
    (hlk : ∀ x y, y ∈ (mergeMem0 m seg).links x → (m.cells x).state = .linked)
    (hU0 : ∀ x y, y ∈ (mergeMem0 m seg).links x → y < max m.used seg.used)
    (hUput : ∀ c v, Event.put c v ∈ E → skip c = false → c < max m.used seg.used)
    (hUlink : ∀ a b, Event.link a b ∈ E → skip a = false → skip b = false →
      a < max m.used seg.used ∧ b < max m.used seg.used)
    (hz : ∀ x, X x → (m.cells x).state ≠ .written → (m.cells x).word = 0)
    {m1 : Mem T} (h : E.foldlM (replay skip) (mergeMem0 m seg) = some m1)
    (hm1Linked : ∀ x, X x → (m1.cells x).state = .linked → ∃ z, z ∈ m1.links x) :
    RecRel m1 (mergeRecord m seg E) X ∧ (∀ k, ¬ X k → m1.cells k = m.cells k) ∧
      (∀ x y, y ∈ m1.links x → X x) ∧ m1.used = max m.used seg.used :=
  let ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    mergeReplay_recRel H hcomp hlk hU0 hUput hUlink hz h hm1Linked
  ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩

end

end ProverAsm.Model.Segments
