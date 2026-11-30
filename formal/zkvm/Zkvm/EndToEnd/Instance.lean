/-
  Zkvm.EndToEnd.Instance

  leanVM as an instance of the generic Fiat-Shamir SNARK of a polynomial IOP
  (`Snark/Statement/Compiler/Snark.lean`): leanVM's polynomial IOP with stacked WHIR, its program
  the leanVM verifier program, its extractor the agreement-set extractor, and its knowledge
  soundness from the generic theorem.
-/

module

public import Zkvm.EndToEnd.Argument
public import Snark.Compiler.FiatShamir.Transform
public import Zkvm.PcsBridge.StackedWhirCut
public import Zkvm.EndToEnd.LeanVMRpmAS
public import Zkvm.Prover.Complete
public import Zkvm.Extraction.Halting
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# leanVM as a SNARK of a polynomial IOP

`leanVmPiop`: a statement is a program and a public input, a witness an execution of the program
valid on the input within leanVM's limits; the announcement is the verifier's layout and rate
(`readAnnouncedSizes`), the stack's variables the layout's, the reduction leanVM's
(`leanVmReduction`: the front phases and ring switching), the valid stacks those the leanISA
relation holds of at sizes whose layout is the announced one, and a stack decodes to the
execution its halting run gives (`Extraction.candidateExecution`).

With stacked WHIR over the near-tuple decoder `D` (`leanVmPcs D`, its cut `leanVmCut D`):

* `leanVmPiop_sound`: the IOP is SNARK-ready with error `2^-125` (`Sound.good_of_readSizes`,
  `Sound.leanVmReduction_sound`, `Halting.candidateExecution_of_extracted`);
* `leanVmPiop_program`: its program is leanVM's verifier program (`veBody_eq_compile`), so its
  resources are (`resources_leanVmProgram`);
* `leanVmPiop_extractor`: its extractor is the agreement-set extractor on the transcript
  (`transcriptExtractorAS`): the cut then a return of the verdict and data is leanVM's cut verifier
  (`leanVmProgramCut_eq`), whose replay is the cut's (`replayU_bind_ret`);
* `knowledgeSoundness_of_argument`: the argument's experiment is the statement's
  (`knowledgeSoundnessExperiment_eq`), so knowledge soundness of the argument within the
  statement's bound up to `2^128` queries is `KnowledgeSoundness`;
* `fsKnowledgeError_leanVm`: the generic error at leanVM's parameters is the agreement-set
  extractor's random-oracle error and the transfer's.

`knowledgeSoundnessAS_of_generic`: the generic theorem gives `KnowledgeSoundness` of the
agreement-set extractor over every near-tuple decoder.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front LeanVM.Protocol.Whir.Sound LeanVM.Protocol.Whir.Params
open LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.EndToEnd (laneBits)
open LeanVM.Protocol.EndToEnd.Sound (tupleStack)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The polynomial IOP -/

/-- **leanVM's polynomial IOP made a SNARK's**: the announced layout and rate, leanVM's reduction
on the layout's stack, the stacks satisfying the leanISA relation at sizes of the announced
layout, decoded by their halting run. -/
noncomputable abbrev leanVmPiop : Compiler.SnarkPiop where
  Statement := ProgramAndInput
  Witness x := Execution x.1
  Relation x t := ValidExecution x.1 x.2 t ∧ WithinLimits t
  seeding := leanVmSeeding
  Announcement := Verifier.Layout × ℕ
  announce x := readAnnouncedSizes (bytecodeWords x.1)
  stackLog _ a := a.1.stackLog
  rate _ a := a.2
  reduction x a :=
    EndToEnd.Sound.leanVmReduction EndToEnd.Sound.moves_computedBytecodeValue a.1
      (publicInputDigest x.2)
  Valid x a q := ∃ (s : Sizes) (h : a.1.stackLog = leanIsaμ x.1 s),
    a.1 = verifierLayout x.1 s ∧ s.Admissible x.1 ∧
      M3Holds (leanIsaInstance x.1 s) x.2 (castColumn h q)
  decode x a q := Extraction.candidateExecution x.1 x.2 a.1 q.values

/-- **Stacked WHIR with the descent extractor** over the near-tuple decoder `D`, at level 0's
deployed threshold and list bound. -/
noncomputable abbrev leanVmPcs (D : NearDecoder) : Compiler.PolyCommitment :=
  Pcs.stackedWhir thr0Of listMax₀ (descentExt D)

/-- **Stacked WHIR's cut** before its final query, over `D`. -/
noncomputable abbrev leanVmCut (D : NearDecoder) : Compiler.OpeningCut (leanVmPcs D) :=
  Pcs.stackedWhirCut thr0Of listMax₀ D

/-- The scheme is sound. -/
theorem leanVmPcs_sound (D : NearDecoder) : (leanVmPcs D).Sound := (openingIface D).pcs_sound

/-- **leanVM's IOP is SNARK-ready with error `2^-125`**: the announced sizes are admissible and
commit nothing, leanVM's reduction is knowledge sound there, and a valid stack's halting run is
a valid execution within leanVM's limits. -/
theorem leanVmPiop_sound (D : NearDecoder) : leanVmPiop.Sound (leanVmPcs D) εmsg where
  admissible h := by
    obtain ⟨s, hg, -⟩ := EndToEnd.Sound.good_of_readSizes h
    exact hg.2.2
  commits_nil h := by
    obtain ⟨s, -, rfl⟩ := EndToEnd.Sound.good_of_readSizes h
    exact Compile.Rom.commits_map_read _
  reduction {x l a} h := by
    obtain ⟨s, ⟨hlay, hs, hadm⟩, -⟩ := EndToEnd.Sound.good_of_readSizes h
    obtain ⟨layout, ρ⟩ := a
    dsimp only at hlay hadm
    subst hlay
    refine ⟨εmsg, le_rfl, fun S hS h1 hbad T hT ↦
      EndToEnd.Sound.leanVmReduction_sound (openingIface D) (EndToEnd.Sound.frontIface x.1 x.2)
        EndToEnd.Sound.moves_computedBytecodeValue hs hadm S hS h1
        (fun q hq hv ↦ hbad q hq ⟨s, stackLog_verifierLayout x.1 s, rfl, hs, hv⟩) T hT⟩
  decode q _ hv := by
    obtain ⟨s, hμ, hlay, hs, hM⟩ := hv
    obtain ⟨t, ht, hvt⟩ := Halting.candidateExecution_of_extracted hs hM
    rw [EndToEnd.Sound.candidateExecution_cast, ← hlay] at ht
    exact ⟨t, ht, hvt⟩

/-! ## The program -/

/-- **The program is leanVM's verifier program**: after the announced sizes, the compiled IOP is
`verify_execution`'s body (`veBody_eq_compile`). -/
theorem leanVmPiop_program (D : NearDecoder) (x : ProgramAndInput) :
    leanVmPiop.program (leanVmPcs D) x =
      leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2) := by
  rw [Compiler.SnarkPiop.program_eq_bind, leanVmProgram_eq,
    EndToEnd.Sound.verifyExecutionClaims_eq, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.bind _) (funext fun a ↦ ?_)
  obtain ⟨layout, ρ⟩ := a
  dsimp only
  rw [EndToEnd.Sound.veBody_eq_compile EndToEnd.Sound.moves_computedBytecodeValue thr0Of listMax₀
    (descentExt D)]

/-- **The program's resources**: leanVM's verifier program's, its proofs of work of at most `27`
bits. -/
theorem leanVmPiop_resources (D : NearDecoder) (x : ProgramAndInput) :
    Compiler.Resources (leanVmPiop.program (leanVmPcs D) x) costHeight leanVmCost 64 := by
  rw [leanVmPiop_program]
  have h := Prover.resources_leanVmProgram x.1 (publicInputDigest x.2)
  exact ⟨h.cost, h.widths, h.grindThenSample, fun h' b k hg ↦ (h.grindBits h' b k hg).trans
    (by norm_num)⟩

/-! ## The extractor -/

/-- The replay of a program followed by a return of a function of its value is the program's
replay, its value mapped. -/
theorem replayU_bind_ret (F : KeccakState → Option KeccakState) {α β : Type} (f : α → β)
    (p : VerifierProgram α) : ∀ s : VerifierProgramState,
    replayU F (p.bind fun a ↦ .ret (f a)) s = (replayU F p s).map fun r ↦ (f r.1, r.2) := by
  induction p with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih =>
    intro s
    simp only [VerifierProgram.bind, replayU]
    split <;> simp [ih, Option.map_bind]
  | sample k ih =>
    intro s
    simp only [VerifierProgram.bind, replayU]
    simp [ih, Option.map_bind]
  | grind b k ih =>
    intro s
    simp only [VerifierProgram.bind, replayU]
    split
    · simp only [Option.map_bind]
      refine congrArg (Option.bind _) (funext fun r ↦ ?_)
      split_ifs with hp <;> simp [ih, hp]
    · rfl
  | commit ht w k ih =>
    intro s
    simp only [VerifierProgram.bind, replayU]
    split <;> simp [ih, Option.map_bind]
  | query i ps k ih =>
    intro s
    simp only [VerifierProgram.bind, replayU]
    split <;> simp [ih]

/-- `verify_execution`'s body cut at the final polynomial is the compiled run up to the opening,
then the cut opening. -/
theorem veBodyCut_eq (D : NearDecoder) (pd : Digest256) (layout : Verifier.Layout) (ρ : ℕ) :
    EndToEnd.Sound.veBodyCut computedBytecodeValue pd layout ρ =
      (Compiler.openingClaims (leanVmPcs D)
        (EndToEnd.Sound.leanVmReduction EndToEnd.Sound.moves_computedBytecodeValue layout pd)
        layout.stackLog ρ).bind fun claims ↦ verifyStackedOpeningCut layout.stackLog ρ claims := by
  simp only [EndToEnd.Sound.veBodyCut, Compiler.openingClaims, Pcs.stackedWhir,
    ← Pcs.readOod_eq_oodSample, EndToEnd.Sound.leanVmReduction, EndToEnd.Sound.leanVmReduce,
    VerifierProgram.bind_eq, VerifierProgram.pure_eq, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- **leanVM's cut verifier is the cut, then a return of the verdict and the data.** -/
theorem leanVmProgramCut_eq (D : NearDecoder) (x : ProgramAndInput) :
    EndToEnd.Sound.leanVmProgramCut (bytecodeWords x.1) (publicInputDigest x.2) =
      (leanVmPiop.cut (leanVmCut D) x).bind fun r ↦ .ret (true, r.1) := by
  rw [Compiler.SnarkPiop.cut_eq]
  simp only [EndToEnd.Sound.leanVmProgramCut, EndToEnd.Sound.verifyExecutionClaimsCut,
    veBodyCut_eq D, verifyStackedOpeningCut_eq_K, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]
  rfl

/-- The cut's extractor on the cut's data, then the decoder, is the descent of the trace then the
candidate execution of level 0's stack. -/
theorem leanVmCut_extract_bind (D : NearDecoder) (x : ProgramAndInput)
    (a : Verifier.Layout × ℕ) (tr : WhirTrace) (words : List (ℕ × ℕ × Word)) :
    ((leanVmCut D).extract a.1.stackLog a.2 tr words).bind (leanVmPiop.decode x a) =
      if hμ : laneBits ≤ a.1.stackLog then
        if 2 ^ (a.1.stackLog - laneBits) ≤ (codesOf a.1.stackLog a.2 0).n then
          (descendTrace D (codesOf a.1.stackLog a.2) words tr 0).bind fun T ↦
            if hm : T.1 = laneBits then
              Extraction.candidateExecution x.1 x.2 a.1 (tupleStack hμ (hm ▸ T.2)).values
            else none
        else none
      else none := by
  simp only [leanVmCut, Pcs.stackedWhirCut]
  split_ifs with hμ hn
  · rw [Option.bind_assoc]
    refine congrArg (Option.bind _) (funext fun T ↦ ?_)
    split_ifs <;> rfl
  · rfl
  · rfl

/-- **The SNARK's extractor on answers is the agreement-set extractor.** -/
theorem cutExtractOn_eq_extractAS (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (H : Bytes → Option Digest256) (keys : List Bytes) (F : KeccakState → Option KeccakState)
    (proof : Proof) :
    Compiler.cutExtractOn leanVmSeeding (leanVmPiop.cut (leanVmCut D))
        (fun x d words ↦ ((leanVmCut D).extract (leanVmPiop.stackLog x d.1) (leanVmPiop.rate x d.1)
          d.2 words).bind (leanVmPiop.decode x d.1)) (prog, input) H keys F proof =
      EndToEnd.Sound.extractAS D prog input H keys F proof := by
  unfold Compiler.cutExtractOn EndToEnd.Sound.extractAS
  rw [EndToEnd.Sound.leanVmSeed_run_option]
  refine congrArg (Option.bind _) (funext fun seed ↦ ?_)
  have hr : replayU F (EndToEnd.Sound.leanVmProgramCut (bytecodeWords prog)
      (publicInputDigest input)) (EndToEnd.Sound.startState proof seed) =
      (replayU F (leanVmPiop.cut (leanVmCut D) (prog, input))
        (EndToEnd.Sound.startState proof seed)).map fun r ↦ ((true, r.1.1), r.2) := by
    rw [leanVmProgramCut_eq D (prog, input)]
    exact replayU_bind_ret F _ _ _
  rw [hr]
  erw [Option.bind_map]
  refine congrArg (Option.bind _) (funext fun r ↦ ?_)
  exact leanVmCut_extract_bind D (prog, input) r.1.1.1 r.1.1.2 _

/-- **The SNARK's extractor is the agreement-set extractor on the transcript.** -/
theorem leanVmPiop_extractor (D : NearDecoder) (prog : LeanIsaProgram) (input : PublicInput)
    (T : Common.OracleQueryLog) (proof : Proof) :
    leanVmPiop.extractor (leanVmCut D) (prog, input) T proof =
      transcriptExtractorAS D prog input T proof :=
  cutExtractOn_eq_extractAS D prog input _ _ _ proof

/-! ## The experiment -/

/-- The argument's verifier is leanVM's, wherever the program is. -/
theorem leanVmPiop_verifier {C : Compiler.PolyCommitment}
    (hprog : ∀ x, leanVmPiop.program C x =
      leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2))
    {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState) (x : ProgramAndInput)
    (proof : Proof) :
    (leanVmPiop.argument C).verifier π x proof = leanVmVerifier π x.1 x.2 proof := by
  show (do
    let seed ← leanVmSeeding.seedWith π x
    runProof π (leanVmPiop.program C x) seed proof) = _
  rw [hprog]
  rfl

/-- The same, on the argument's statements. -/
theorem argument_verifier {C : Compiler.PolyCommitment}
    (hprog : ∀ x, leanVmPiop.program C x =
      leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2))
    {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (x : (leanVmPiop.argument C).Statement) (proof : Proof) :
    (leanVmPiop.argument C).verifier π x proof = leanVmVerifier π x.1 x.2 proof :=
  leanVmPiop_verifier hprog π x proof

/-- An outcome of the argument's experiment as one of the statement's. -/
def toExperimentOutcome (C : Compiler.PolyCommitment)
    (o : Compiler.Outcome (leanVmPiop.argument C).Statement) : ExperimentOutcome :=
  ⟨o.statement.1, o.statement.2, o.proof, o.accepted, o.transcript⟩

/-- The lazy permutation's run of a mapped game is the mapped run. -/
theorem runWithRandomPermutation_map {α β : Type} (f : α → β)
    (G : OracleComp Common.RandomPermutationOracles α) :
    f <$> Common.runWithRandomPermutation G = Common.runWithRandomPermutation (f <$> G) := by
  simp only [Common.runWithRandomPermutation, simulateQ_map, StateT.run'_eq, StateT.run_map,
    Functor.map_map]

/-- **The statement's experiment is the argument's**, wherever the program is leanVM's. -/
theorem knowledgeSoundnessExperiment_eq {C : Compiler.PolyCommitment}
    (hprog : ∀ x, leanVmPiop.program C x =
      leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2))
    (adversary : RandomPermutationAdversary) :
    knowledgeSoundnessExperiment adversary =
      toExperimentOutcome C <$> (leanVmPiop.argument C).knowledgeExperiment adversary := by
  unfold knowledgeSoundnessExperiment Compiler.Argument.knowledgeExperiment
  rw [runWithRandomPermutation_map]
  refine congrArg _ ?_
  simp only [map_bind, map_pure, argument_verifier hprog, toExperimentOutcome]
  rfl

/-- **Knowledge soundness of the argument gives the statement's**: for an extractor whose
witnesses another returns, and a bound within the statement's up to `2^128` queries (past them
the statement's bound exceeds one). -/
theorem knowledgeSoundness_of_argument {C : Compiler.PolyCommitment}
    (hprog : ∀ x, leanVmPiop.program C x =
      leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2))
    {E : Compiler.StraightLineExtractor ProgramAndInput fun x ↦ Execution x.1}
    {E' : LeanVM.StraightLineExtractor} {bound : ℕ → ℝ≥0∞}
    (h : (leanVmPiop.argument C).KnowledgeSound leanVmPiop.Relation E bound)
    (hE : ∀ x T proof t, E x T proof = some t → E' x.1 x.2 T proof = some t)
    (hb : ∀ Q, Q ≤ 2 ^ 128 → bound Q ≤ (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
      5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256) :
    KnowledgeSoundness E' := by
  intro adversary Q hQ
  rcases le_or_gt Q (2 ^ 128) with hcap | hcap
  · rw [knowledgeSoundnessExperiment_eq hprog, prEvent_map]
    refine (prEvent_mono _ _ _ fun o ho ↦ ?_).trans ((h adversary Q hQ).trans (hb Q hcap))
    obtain ⟨hacc, hno⟩ := ho
    exact ⟨hacc, fun ⟨w, hw, hR⟩ ↦ hno ⟨w, hE _ _ _ _ hw, hR⟩⟩
  · exact (prEvent_le_one _).trans (one_le_knowledgeSoundnessBound hcap)

/-! ## The numbers -/

/-- The verifier's calls at leanVM's cost are its queries. -/
theorem fsVerifierCalls_leanVmCost : Compiler.fsVerifierCalls leanVmCost = verifierQueries := by
  have hc : leanVmCost = 54825 := by decide
  rw [Compiler.fsVerifierCalls, hc]
  rfl

/-- **The generic error at leanVM's parameters** is the agreement-set extractor's random-oracle
error and the transfer's. -/
theorem fsKnowledgeError_leanVm (Q : ℕ) :
    Compiler.fsKnowledgeError εmsg ((2 : ℝ≥0∞)⁻¹ ^ 127) leanVmCost Q =
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  rw [Compiler.fsKnowledgeError, fsVerifierCalls_leanVmCost]
  rfl

/-! ## Knowledge soundness -/

/-- **The generic theorem gives leanVM's knowledge soundness** for the agreement-set extractor over
every near-tuple decoder. -/
theorem knowledgeSoundnessAS_of_generic (h : Compiler.GenericKnowledgeSound) (D : NearDecoder) :
    KnowledgeSoundness (transcriptExtractorAS D) :=
  knowledgeSoundness_of_argument (leanVmPiop_program D)
    (h (leanVmPcs D) (leanVmCut D) leanVmPiop εmsg ((2 : ℝ≥0∞)⁻¹ ^ 127) costHeight leanVmCost
      (leanVmPcs_sound D) Pcs.stackedWhirCut_sound le_rfl (leanVmPiop_sound D)
      (leanVmPiop_resources D))
    (fun x T proof t ht ↦ by rw [← leanVmPiop_extractor]; exact ht)
    fun Q hQ ↦ by rw [fsKnowledgeError_leanVm]; exact soundnessRpmAS_le_statement hQ

end LeanVM

end
