/-
  Snark.Compiler.CompiledIop

  WHIR's compiler returning an interactive oracle proof (`Theory/Snark/Compiler/CompiledIop.lean`):
  its knowledge soundness from the compiler theorem in WHIR's terms, its completeness from the
  compiled IOP's, and its BCS argument's completeness.
-/

module

public import Theory.Snark.Compiler.CompiledIop
public import Snark.Compiler.Whir
public import Snark.Compiler.Complete
public import Snark.Compiler.Bcs.Complete

/-!
# The compiled IOP

* `LinearPiop.accepts_compile`: the compiled IOP's accepting program is the compiled verifier.
* `compiledIopKnowledgeSound_holds`: the compiled verifier is round-by-round knowledge sound in
  WHIR's sense (`whirCompiledKnowledgeSound_holds`) at each statement.
* `compiledIopComplete_holds`: the compiled verifier accepts the compiled prover
  (`compiledComplete_holds`); accepting where it returns, the IOP's verifier accepts
  (`interact_bind_ret`).
* `compiledBcs_complete`: the compiled IOP, complete, commits first (`LinearPiop.compile_firstMove`,
  from the scheme's `commit_eq`), so the BCS transformation's completeness (`bcsComplete_holds`)
  applies to it directly: its prover on a pair of the relation, compiled, is rejected with
  probability at most `fsCompletenessError height n bits fuel`.
-/

namespace Snark

open Common.Parameters Iop
open Iop.Prover (Script)
open OracleComp OracleSpec

@[expose] public section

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
  | commit ht w r k ih =>
    intro S h
    cases S <;> simp only [VerifierProgram.bind, VerifierProgram.interact, Option.map_none]
    split_ifs
    · exact ih _ _
    · rfl
  | query i ps k ih =>
    intro S h
    cases S <;> simp only [VerifierProgram.bind, VerifierProgram.interact, Option.map_none]
    split
    · split_ifs
      · exact ih _ _ _
      · rfl
    · rfl

namespace LinearPiop

variable {X : Type} {W : X → Type} (P : LinearPiop X W) (C : PolyCommitment)

/-- **The compiled IOP's accepting program is the compiled verifier.** -/
theorem accepts_compile (x : X) :
    (P.compile C).accepts x = Snark.compile C (P.lsi x) (P.stackLog x) (P.rate x) (P.lanes x) := by
  have hret : (fun _ : Unit ↦ (VerifierProgram.ret true).bind fun b ↦
      VerifierProgram.require (b = true)) = VerifierProgram.ret := by
    funext u
    cases u
    rfl
  simp only [Iop.accepts, compile]
  rw [VerifierProgram.bind_assoc, hret, VerifierProgram.bind_ret]

/-- **The compiled IOP's verifier commits first** (`PolyCommitment.Complete.commit_eq`), so it
neither accepts nor samples first. -/
theorem compile_firstMove (hC : C.Complete) {x : X}
    (hadm : C.Admissible (P.stackLog x) (P.rate x)) :
    (P.compile C).verifier x ≠ .ret true ∧ ∀ k, (P.compile C).verifier x ≠ .sample k := by
  simp only [compile, Snark.compile, openingClaims, hC.commit_eq hadm (P.lanes x),
    VerifierProgram.readCommitment, VerifierProgram.bind_eq, VerifierProgram.bind]
  exact ⟨nofun, fun _ ↦ nofun⟩

end LinearPiop

/-- **The compiled IOP is round-by-round knowledge sound**: `CompiledIopKnowledgeSound`. -/
theorem compiledIopKnowledgeSound_holds : CompiledIopKnowledgeSound := by
  intro X W C dec hC P ε L hadm hR hshape hε he hg hdec x
  show RbrKnowledgeSound ((P.compile C).accepts x) [] (P.rel x) _ _
  rw [P.accepts_compile C x]
  exact whirCompiledKnowledgeSound_holds C dec hC (hadm x) (P.lanes x) _ (P.Valid x) ε L (hR x)
    (hshape x)
    hε (he x) (hg x) (P.rel x) (P.decode x) (hdec x)

/-- **The compiled IOP is complete**: `CompiledIopComplete`. -/
theorem compiledIopComplete_holds : CompiledIopComplete := by
  intro X W C hC P hadm hfit hcomp x w hw chal
  have h := interact_bind_ret chal (fun _ : Unit ↦ true)
    (Snark.compile C (P.lsi x) (P.stackLog x) (P.rate x) (P.lanes x))
    ((P.compile C).prover x w) []
  show VerifierProgram.interact chal ((Snark.compile C (P.lsi x) (P.stackLog x)
    (P.rate x) (P.lanes x)).bind fun _ ↦ .ret true) ((P.compile C).prover x w) [] = some true
  rw [h]
  exact congrArg (Option.map fun _ : Unit ↦ true) (compiledComplete_holds C hC (hadm x) _
    (P.lanes x) (P.encode x w) (P.script x (P.encode x w)) (hfit x w hw)
    (fun _ q hq chal' h' ↦ by subst hq; exact hcomp x w hw () _ rfl chal' h') chal)

/-- **The BCS argument of a compiled IOP is complete**: with a complete scheme and a linear Σ-IOP
complete as `CompiledIopComplete` asks, the compiled IOP is complete (`compiledIopComplete_holds`)
and commits first (`LinearPiop.compile_firstMove`), so on every pair of the relation its prover,
compiled with at most `2^64` nonces per proof of work, is rejected with probability at most
`fsCompletenessError height n bits fuel` (`bcsComplete_holds`). -/
theorem compiledBcs_complete {X : Type} {W : X → Type} (C : PolyCommitment) (hC : C.Complete)
    (P : LinearPiop X W) (hadm : ∀ x, C.Admissible (P.stackLog x) (P.rate x))
    (hfit : ∀ x w, P.rel x w → C.FitsLanes (P.stackLog x) (P.lanes x) (P.encode x w))
    (hcomp : ∀ x w, P.rel x w → (P.lsi x).Complete (fun _ q ↦ q = P.encode x w)
      (fun cs q ↦ cs.length < C.maxClaims ∧
        ∀ c ∈ cs, IsMultilinearFn (P.stackLog x) c.1 ∧ StackClaim.Holds (P.stackLog x) c q)
      fun _ q ↦ P.script x q)
    (σ : Seeding X) (hσ : σ.Valid) {height n bits : ℕ} (hb : bits ≤ 64) {x : X} {w : W x}
    (hw : P.rel x w) (hres : Resources ((P.compile C).verifier x) height n bits) {fuel : ℕ}
    (hfuel : fuel ≤ 2 ^ 64) :
    Pr{let v ← ((P.compile C).argument σ).completenessExperimentVcv ((P.compile C).prover x w) x
        fuel}[v = false] ≤ fsCompletenessError height n bits fuel :=
  bcsComplete_holds (P.compile C) σ height n bits hb hσ x (P.compile_firstMove C hC (hadm x)) hres
    _ (compiledIopComplete_holds C hC P hadm hfit hcomp x w hw) fuel hfuel

end

end Snark
