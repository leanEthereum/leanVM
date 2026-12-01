/-
  Snark.Compiler.Complete

  Completeness of the compiled polynomial IOP (`Compiler.CompiledComplete`), for any complete
  polynomial commitment scheme: the honest root, the OOD answer, the reduction's script beside the
  reduction, then the scheme's completeness after a history whose only commitment is the honest
  root.
-/

module

public import Iop.Verifier.Tables
public import Iop.RoundByRound.RunBoth
public import Snark.Statement.Compiler.Iop

/-!
# Completeness of the compiled IOP

The compiled verifier runs beside the compiled prover along `Iop.runBoth`
(`Iop/RoundByRound/RunBoth.lean`): the honest root (`runBoth_readCommitment`), the OOD answer, the
reduction's script beside the reduction (`runBoth_alongside`).

* `runBoth_oodSample`: the honest OOD answer (`honestOod`) meets `oodSample`, both returning the
  OOD claim at the point drawn, the stack's extension there, and commits nothing.

`compiledComplete_holds`: after the three, the only commitment is the honest root, and the
scheme's completeness (`PolyCommitment.Complete`) runs the opening of the reduction's claims,
which hold of the stack, with the OOD claim, which holds of it by definition.
-/

namespace Snark

open LeanVM.Parameters Iop LeanVM.Protocol.Verifier
open Snark.EndToEnd.Front (stackAt oodClaim)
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

/-- **The compiled IOP is complete**: `Compiler.CompiledComplete`. -/
theorem compiledComplete_holds : CompiledComplete := by
  intro C hc μ R hadm P q S hP chal
  have hW := hc.word_wellShaped hadm q
  have hcomp : compile C P μ R = (C.commit μ R).bind fun _ ↦ (oodSample C.oodGrind μ).bind
      fun ood ↦ P.prog.bind fun cs ↦ C.opening μ R (cs ++ [ood]) := by
    simp only [compile, openingClaims, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
      VerifierProgram.bind_assoc, VerifierProgram.ret_bind]
  have hprov : compiledProver C P μ R q S =
      (Script.commitS (C.word μ R q)).bind fun _ ↦
        (honestOod C.oodGrind μ q).bind fun ood ↦ (Script.alongside P.prog S).bind fun cs ↦
          C.honestOpening μ R q (cs ++ [ood]) := rfl
  rw [hcomp, hprov, hc.commit_eq hadm,
    interact_bind_of_runBoth chal _ _ _ _ _ _ (runBoth_readCommitment chal hW [])]
  obtain ⟨z, h₂, hz, hc₂, hr₂⟩ := runBoth_oodSample chal C.oodGrind q
    ([] ++ [Ev.commit (C.rootShape μ R).1 (C.rootShape μ R).2 (C.word μ R q)])
  rw [interact_bind_of_runBoth chal _ _ _ _ _ _ hr₂]
  obtain ⟨cs, hcs, hlen, hgood⟩ := hP chal h₂
  obtain ⟨h₃, hc₃, hr₃⟩ := runBoth_alongside chal P.scalarOnly S h₂ cs hcs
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
      have := Whir.Complete.isMultilinearFn_eqEval z
      rw [hz] at this
      exact this
  · rw [hc₃, hc₂]
    rfl

end
end Snark
