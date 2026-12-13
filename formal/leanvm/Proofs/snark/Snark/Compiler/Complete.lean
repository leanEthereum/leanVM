/-
  Snark.Compiler.Complete

  Completeness of the compiled polynomial IOP (`Snark.CompiledComplete`), for any complete
  polynomial commitment scheme: the honest root, the OOD answer, the reduction's script beside the
  reduction, then the scheme's completeness after a history whose only commitment is the honest
  root.
-/

module

public import Iop.Verifier.Tables
public import Iop.RoundByRound.RunBoth
public import Theory.Snark.Compiler.Iop

/-!
# Completeness of the compiled IOP

The compiled verifier runs beside the compiled prover along `Iop.runBoth`
(`Iop/RoundByRound/RunBoth.lean`): the honest root (`runBoth_readCommitment`), the OOD answer, the
reduction's script beside the reduction (`runBoth_alongside`).

* `runBoth_oodSample`: the honest OOD answer (`honestOod`) meets `oodSample`, both returning the
  OOD claim at the point drawn, the stack's extension there, and commits nothing.

`compiledComplete_holds`: the honest word of a stack that fits the lanes fits the root's row
(`PolyCommitment.Complete.word_rowShaped`); after the three, the only commitment is the honest
root, and the
scheme's completeness (`PolyCommitment.Complete`) runs the opening of the reduction's claims,
which hold of the stack, with the OOD claim, which holds of it by definition.

`compiledCheckedComplete_holds`: the same with the check after the opening, which returns on the
honest data (`interact_bind_const_ret`: after an interactive run that returns, a continuation
that returns at once returns).
-/

namespace Snark

open Common.Parameters Iop Common.Parameters
open Iop.Prover

@[expose] public section

variable (chal : List Ev → E)

/-- **The honest OOD answer** meets `oodSample`: both return the OOD claim at the point drawn, the
stack's extension there; no commitment. -/
theorem runBoth_oodSample (bits : ℕ) {μ : ℕ} (q : Column μ) (h : List Ev) : ∃ z h', z.length = μ ∧
    commits h' = commits h ∧
    runBoth chal (oodSample bits μ) (honestOod bits μ q) h =
      some (oodClaim z (stackAt q z), oodClaim z (stackAt q z), h') := by
  obtain ⟨z, h', hl, hc, hr⟩ := runBoth_sampleN chal μ (h ++ Spec.grindEvs bits)
  refine ⟨z, h' ++ [Ev.read (stackAt q z)], hl, by
    rw [commits_append, hc, commits_append]
    unfold Spec.grindEvs
    split_ifs <;> simp [commits], ?_⟩
  have h1 := runBoth_grind chal bits h
  simp only [oodSample, honestOod, VerifierProgram.bind_eq, Script.bind_eq]
  rw [runBoth_bind chal _ _ _ _ _ _ h1, runBoth_bind chal _ _ _ _ _ _ hr]
  rfl

/-- **The compiled IOP is complete**: `Snark.CompiledComplete`. -/
theorem compiledComplete_holds : CompiledComplete := by
  intro C hc μ R hadm P lanes q S hfit hP chal
  have hW := hc.word_rowShaped hadm lanes q hfit
  have hcomp : compile C P μ R lanes = (C.commit μ R lanes).bind fun _ ↦
      (oodSample C.oodGrind μ).bind fun ood ↦
        (P.prog ()).bind fun cs ↦ C.opening μ R (cs ++ [ood]) := by
    simp only [compile, openingClaims, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  have hprov : compiledProver C P μ R q S =
      (Script.commitS (C.word μ R q)).bind fun _ ↦
        (honestOod C.oodGrind μ q).bind fun ood ↦ (Script.alongside (P.prog ()) S).bind fun cs ↦
          C.honestOpening μ R q (cs ++ [ood]) := rfl
  rw [hcomp, hprov, hc.commit_eq hadm lanes,
    interact_bind_of_runBoth chal _ _ _ _ _ _ (runBoth_readCommitment chal hW [])]
  obtain ⟨z, h₂, hz, hc₂, hr₂⟩ := runBoth_oodSample chal C.oodGrind q
    ([] ++ [Ev.commit (C.rootShape μ R).1 (C.rootShape μ R).2 (C.word μ R q)])
  rw [interact_bind_of_runBoth chal _ _ _ _ _ _ hr₂]
  obtain ⟨cs, hcs, hlen, hgood⟩ := hP () q rfl chal h₂
  obtain ⟨h₃, hc₃, hr₃⟩ := runBoth_alongside chal (P.scalarOnly ()) S h₂ cs hcs
  rw [interact_bind_of_runBoth chal _ _ _ _ _ _ hr₃]
  refine hc.opening hadm q (cs ++ [oodClaim z (stackAt q z)]) ?_ ?_ ?_ chal h₃ ?_
  · rw [List.length_append, List.length_singleton]
    omega
  · intro c hc'
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact (hgood c hc').2
    · rw [List.mem_singleton.1 hc']
      rfl
  · intro c hc'
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact (hgood c hc').1
    · rw [List.mem_singleton.1 hc']
      have := Iop.isMultilinearFn_eqEval z
      rw [hz] at this
      exact this
  · rw [hc₃, hc₂]
    rfl

/-- **A continuation that returns at once**: where the interactive run of `p` returns, `p`
followed by a continuation that returns `b` at once returns `b`. -/
theorem interact_bind_const_ret {α β γ : Type} {f : α → VerifierProgram β} {b : β}
    (hf : ∀ a, f a = .ret b) :
    ∀ (p : VerifierProgram α) (H : Script γ) (h : List Ev) (a : α),
      p.interact chal H h = some a → (p.bind f).interact chal H h = some b := by
  intro p
  induction p with
  | ret a₀ =>
    intro H h a _
    simp only [VerifierProgram.bind, hf, VerifierProgram.interact]
  | fail => intro H h a hr; cases H <;> simp [VerifierProgram.interact] at hr
  | read k ih =>
    intro H h a hr
    cases H with
    | send x S =>
      simp only [VerifierProgram.interact] at hr
      simpa only [VerifierProgram.bind, VerifierProgram.interact] using ih x S _ a hr
    | _ => simp [VerifierProgram.interact] at hr
  | sample k ih =>
    intro H h a hr
    cases H with
    | sample S =>
      simp only [VerifierProgram.interact] at hr
      simpa only [VerifierProgram.bind, VerifierProgram.interact] using
        ih (chal h) (S (chal h)) _ a hr
    | _ => simp [VerifierProgram.interact] at hr
  | grind bits k ih =>
    intro H h a hr
    cases H with
    | grind o S =>
      simp only [VerifierProgram.interact] at hr
      simpa only [VerifierProgram.bind, VerifierProgram.interact] using ih S _ a hr
    | _ => simp [VerifierProgram.interact] at hr
  | commit ht w r k ih =>
    intro H h a hr
    cases H with
    | commit W S =>
      simp only [VerifierProgram.interact] at hr
      split_ifs at hr with hW
      simpa only [VerifierProgram.bind, VerifierProgram.interact, hW, ↓reduceIte] using
        ih S _ a hr
    | _ => simp [VerifierProgram.interact] at hr
  | query i ps k ih =>
    intro H h a hr
    cases H with
    | query S =>
      simp only [VerifierProgram.interact] at hr
      split at hr
      · rename_i rows hrows
        split_ifs at hr with hp
        simpa only [VerifierProgram.bind, VerifierProgram.interact, hrows, hp, ↓reduceIte] using
          ih rows (S rows) _ a hr
      · cases hr
    | _ => simp [VerifierProgram.interact] at hr

/-- **The compiled IOP with a check after the opening is complete**:
`Snark.CompiledCheckedComplete`. -/
theorem compiledCheckedComplete_holds : CompiledCheckedComplete := by
  intro C hc μ R hadm D _ P check lanes q S hfit hP chal
  have hW := hc.word_rowShaped hadm lanes q hfit
  have hcomp : compileChecked C P check μ R lanes = (C.commit μ R lanes).bind fun _ ↦
      (oodSample C.oodGrind μ).bind fun ood ↦ (P.prog ()).bind fun r ↦
        (C.opening μ R (r.1 ++ [ood])).bind fun _ ↦ check r.2 := rfl
  have hprov : compiledCheckedProver C P μ R q S =
      (Script.commitS (C.word μ R q)).bind fun _ ↦
        (honestOod C.oodGrind μ q).bind fun ood ↦ (Script.alongside (P.prog ()) S).bind fun r ↦
          C.honestOpening μ R q (r.1 ++ [ood]) := rfl
  rw [hcomp, hprov, hc.commit_eq hadm lanes,
    interact_bind_of_runBoth chal _ _ _ _ _ _ (runBoth_readCommitment chal hW [])]
  obtain ⟨z, h₂, hz, hc₂, hr₂⟩ := runBoth_oodSample chal C.oodGrind q
    ([] ++ [Ev.commit (C.rootShape μ R).1 (C.rootShape μ R).2 (C.word μ R q)])
  rw [interact_bind_of_runBoth chal _ _ _ _ _ _ hr₂]
  obtain ⟨r, hrs, hlen, hgood, hchk⟩ := hP () q rfl chal h₂
  obtain ⟨h₃, hc₃, hr₃⟩ := runBoth_alongside chal (P.scalarOnly ()) S h₂ r hrs
  rw [interact_bind_of_runBoth chal _ _ _ _ _ _ hr₃]
  refine interact_bind_const_ret chal (fun _ ↦ hchk) _ _ _ ()
    (hc.opening hadm q (r.1 ++ [oodClaim z (stackAt q z)]) ?_ ?_ ?_ chal h₃ ?_)
  · rw [List.length_append, List.length_singleton]
    omega
  · intro c hc'
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact (hgood c hc').2
    · rw [List.mem_singleton.1 hc']
      rfl
  · intro c hc'
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact (hgood c hc').1
    · rw [List.mem_singleton.1 hc']
      have := Iop.isMultilinearFn_eqEval z
      rw [hz] at this
      exact this
  · rw [hc₃, hc₂]
    rfl

end
end Snark
