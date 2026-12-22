/-
  LeanVM.Guest.Pcs.ReadAgrees

  The openings leanPCS's verifier reads of a proof agree, phase by phase.
-/

module

public import LeanVM.Guest.Pcs.Verify
public import LeanVM.Protocol.Pcs.Agree

/-!
# The openings read off a proof agree

A proof holds one pruned opening a commitment: one leaf a distinct position and one digest a node.
So the openings the verifier's run records of a phase (`Read.openings`) agree (`PhaseAgrees`): two
of them at one position have one leaf.

* `agrees_of_run`: a run on the bytes records agreeing phases, where those recorded before it
  agree;
* **`openRead_agrees`**: every phase of what the verifier reads of an opening agrees.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

variable (H : Bytes → Id Digest320) (F : KeccakState → Id KeccakState)

/-- **A run on the bytes records agreeing phases**, where the phases recorded before it agree. -/
theorem agrees_of_run {α : Type} : ∀ (p : VerifierProgram α) (s : PcsState)
    (r : α × PcsState), runWithHash (m := Id) H F p s = some r →
    (∀ ph ∈ s.read.openings, PhaseAgrees H ph) → ∀ ph ∈ r.2.read.openings, PhaseAgrees H ph := by
  intro p
  induction p with
  | ret a =>
    intro s r h hs
    obtain rfl : (a, s) = r := Option.some.inj h
    exact hs
  | fail =>
    intro s r h
    simp [runWithHash, pure] at h
  | read k ih =>
    intro s r h hs
    obtain ⟨x, bytes, -, -, h⟩ := (runWithHash_read_eq_some_iff H F k s r).mp h
    exact ih x _ r h hs
  | sample k ih =>
    intro s r h hs
    exact ih _ _ r h hs
  | grind bits k ih =>
    intro s r h hs
    obtain ⟨n, bytes, -, -, -, h⟩ := (runWithHash_grind_eq_some_iff H F bits k s r).mp h
    exact ih _ r h hs
  | commit height width row k ih =>
    intro s r h hs
    obtain ⟨root, low, high, bytes, -, -, h⟩ :=
      (runWithHash_commit_eq_some_iff H F height width row k s r).mp h
    exact ih _ r h hs
  | query i ps k ih =>
    intro s r h hs
    obtain ⟨root, height, width, row, ops, bytes, -, hop, h⟩ :=
      (runWithHash_query_eq_some_iff H F i ps k s r).mp h
    refine ih _ _ r h fun ph hph ↦ ?_
    rcases List.mem_append.mp hph with hph | hph
    · exact hs ph hph
    · rw [List.mem_singleton.mp hph]
      exact openWithHash_phaseAgrees H hop

/-- **Every phase of what the verifier reads of an opening agrees.** -/
theorem openRead_agrees {shape : Shape} {commitment : Commitment} {claim : PcsClaim shape.n}
    {proof : Proof} {first : Level} {rest : List Level} {read : Read}
    (h : openRead F shape commitment claim proof first rest = some read) :
    ∀ ph ∈ read.openings, PhaseAgrees (shake256_320With (M := Id) F) ph := by
  rw [openRead] at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  exact agrees_of_run _ F _ _ r hr fun ph hph ↦ absurd hph List.not_mem_nil

end LeanPcs

end
