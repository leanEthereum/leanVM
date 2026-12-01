/-
  Snark.Compiler.PaperIop

  WHIR's compiler returning an interactive oracle proof (`Snark/Statement/Compiler/PaperIop.lean`):
  its knowledge soundness from the compiler theorem in WHIR's terms, its completeness from the
  compiled IOP's.
-/

module

public import Snark.Statement.Compiler.PaperIop
public import Snark.Compiler.Paper.Sound
public import Snark.Compiler.Complete
public import Iop.Interface.ClaimReduction.ToReduction
public import Iop.RoundByRound.Returns

/-!
# The compiled IOP

* `LinearPiop.accepts_compile`: the compiled IOP's accepting program is the compiled verifier.
* `compiledIopKnowledgeSound_holds`: a linear Σ-IOP sound as a claim reduction is a sound
  polynomial IOP (`ClaimReduction.Sound.toReduction`), and the compiled verifier is
  round-by-round knowledge sound in WHIR's sense (`paperCompiledKnowledgeSound_holds`).
* `compiledIopComplete_holds`: a complete linear Σ-IOP is a complete polynomial IOP
  (`ClaimReduction.Complete.toReduction`), and the compiled verifier accepts the compiled prover
  (`compiledComplete_holds`); accepting where it returns, the IOP's verifier accepts
  (`interact_bind_ret`).
-/

namespace Snark

open LeanVM.Parameters Iop Iop.EndToEnd
open Iop.Prover (Script)

@[expose] public section

/-- A program that may return `a` returns it along some history. -/
theorem _root_.Iop.VerifierProgram.Returns.exists_after {α : Type} {p : VerifierProgram α} {a : α}
    (h : p.Returns a) : ∃ l, p.after l = some (.ret a) := by
  induction h with
  | ret a => exact ⟨[], rfl⟩
  | read x _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨Ev.read x :: l, hl⟩
  | sample x _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨Ev.sample x :: l, hl⟩
  | grind bits _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨Ev.grind bits :: l, by simpa [VerifierProgram.after] using hl⟩
  | commit ht w _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨Ev.commit ht w (fun _ ↦ []) :: l, by simpa [VerifierProgram.after] using hl⟩
  | query i ps rows _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨Ev.query rows :: l, hl⟩

/-- **Returning a function of the result**: the interactive run of `p` followed by a return of
`g` of its value is `g` of `p`'s run. -/
theorem interact_bind_ret {α β γ : Type} (chal : List Ev → E) (g : α → β) :
    ∀ (p : VerifierProgram α) (S : Script γ) (h : List Ev),
      (p.bind fun a ↦ .ret (g a)).interact chal S h = (p.interact chal S h).map g := by
  intro p
  induction p with
  | ret a => intro S h; cases S <;> rfl
  | fail => intro S h; cases S <;> rfl
  | read k ih =>
    intro S h
    cases S <;> simp only [VerifierProgram.bind, VerifierProgram.interact, Option.map_none]
    exact ih _ _ _
  | sample k ih =>
    intro S h
    cases S <;> simp only [VerifierProgram.bind, VerifierProgram.interact, Option.map_none]
    exact ih _ _ _
  | grind b k ih =>
    intro S h
    cases S <;> simp only [VerifierProgram.bind, VerifierProgram.interact, Option.map_none]
    exact ih _ _
  | commit ht w k ih =>
    intro S h
    cases S <;> simp only [VerifierProgram.bind, VerifierProgram.interact, Option.map_none]
    split_ifs
    · exact ih _ _
    · rfl
  | query i ps k ih =>
    intro S h
    cases S <;> simp only [VerifierProgram.bind, VerifierProgram.interact, Option.map_none]
    split
    · exact ih _ _ _
    · rfl

namespace LinearPiop

variable {X : Type} {W : X → Type} (P : LinearPiop X W) (C : PolyCommitment)

/-- **The compiled IOP's accepting program is the compiled verifier.** -/
theorem accepts_compile (x : X) :
    (P.compile C).accepts x = Snark.compile C (P.lsi x).toReduction (P.stackLog x) (P.rate x) := by
  have hret : (fun _ : Unit ↦ (VerifierProgram.ret true).bind fun b ↦
      VerifierProgram.require (b = true)) = VerifierProgram.ret := by
    funext u
    cases u
    rfl
  simp only [Iop.accepts, compile]
  rw [VerifierProgram.bind_assoc, hret, VerifierProgram.bind_ret]

end LinearPiop

/-- **The compiled IOP is round-by-round knowledge sound**: `CompiledIopKnowledgeSound`. -/
theorem compiledIopKnowledgeSound_holds : CompiledIopKnowledgeSound := by
  intro X W C dec hC P ε L hadm hR hshape hε he hg hdec x
  show RbrKnowledgeSound ((P.compile C).accepts x) [] (P.rel x) _ _
  rw [P.accepts_compile C x]
  exact paperCompiledKnowledgeSound_holds C dec hC (hadm x) _ (P.Valid x) ε L
    (ClaimReduction.Sound.toReduction (hR x) fun cs hcs ↦ by
      obtain ⟨l, hl⟩ := hcs.exists_after
      exact hshape x l cs hl)
    hε (he x) (hg x) (P.rel x) (P.decode x) (hdec x)

/-- **The compiled IOP is complete**: `CompiledIopComplete`. -/
theorem compiledIopComplete_holds : CompiledIopComplete := by
  intro X W C hC P hadm hcomp x w hw chal
  have h := interact_bind_ret chal (fun _ : Unit ↦ true)
    (Snark.compile C (P.lsi x).toReduction (P.stackLog x) (P.rate x))
    ((P.compile C).prover x w) []
  show VerifierProgram.interact chal ((Snark.compile C (P.lsi x).toReduction (P.stackLog x)
    (P.rate x)).bind fun _ ↦ .ret true) ((P.compile C).prover x w) [] = some true
  rw [h]
  exact congrArg (Option.map fun _ : Unit ↦ true) (compiledComplete_holds C hC (hadm x) _
    (P.encode x w) _ (ClaimReduction.Complete.toReduction (hcomp x w hw)) chal)

end

end Snark
