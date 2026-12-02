/-
  Zkvm.EndToEnd.Instance

  leanVM as an instance of the SNARK of a polynomial IOP (`Snark/Statement/Compiler/SnarkIop.lean`):
  leanVM's polynomial IOP with stacked WHIR, its program the leanVM verifier program, its cut
  before the final query leanVM's cut verifier, its extractor the agreement-set extractor; its
  knowledge soundness and completeness from the BCS transformation's.
-/

module

public import Zkvm.EndToEnd.Argument
public import Snark.Compiler.Program
public import Snark.Compiler.Bcs.SnarkIop
public import Snark.Compiler.Bcs.Complete
public import Pcs.Bridge.StackedWhirCut
public import Pcs.Bridge.StackedWhirAgrees
public import Pcs.Whir.Sound.DescentT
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
(`readAnnouncedSizes`), the stack's variables the layout's, the reduction leanVM's linear Σ-IOP
(`leanVmLsi`: the M3 front, the Keccak reduction, ring switching and stacking, composed as claim
reductions), the valid stacks those the leanISA
relation holds of at sizes whose layout is the announced one, and a stack decodes to the
execution its halting run gives (`Extraction.candidateExecution`).

With stacked WHIR over the near-tuple decoder `D` (`leanVmPcs D`), the IOP `leanVmIop D` (`SnarkPiop.toIop`):

* `leanVmPiop_sound`: the IOP is SNARK-ready with error `2^-125` (`Sound.good_of_readSizes`, `Sound.leanVmLsi_sound_batch`, `Sound.retOK_leanVmLsi`, `Halting.candidateExecution_of_extracted`), and the announcement reads only (`readsOnly_readAnnouncedSizes`);
* `leanVmPiop_program`: its program is leanVM's verifier program (`veBody_eq_compile`), so its resources are (`resources_leanVmProgram`) and its completeness experiment is leanVM's (`leanVmIop_completenessExperiment`);
* **the final cut** (`leanVmCutProgram`): the announcement, the compiled IOP up to the opening and the cut opening (`verifyStackedOpeningK`); the program is the cut then the final query it leaves (`leanVmProgram_eq_cut`, `verifyStackedOpening_eq_K`), a final query of error `2^-127` (`leanVmCut_finalQuery`, `finalQuery_of_returns`); and the cut's extractor (`leanVmCutExtract`: the descent from the trace, `stackedCutExtract`, then the decoder) returns a witness where the scheme's extractor does (`leanVmCut_extract_good`, `stackedWhirCut_extract_eq`);
* `leanVmPiop_extractor`: the cut's extractor on the transcript is the agreement-set extractor (`transcriptExtractorAS`): the cut then a return of the verdict and data is leanVM's cut verifier (`leanVmProgramCut_eq`), whose replay is the cut's (`replayU_bind_ret`);
* `knowledgeSoundness_of_argument`: the argument's experiment is leanVM's argument's (`knowledgeExperiment_eq`), so knowledge soundness of the argument within the statement's bound up to `2^128` queries is `KnowledgeSoundness`;
* `fsKnowledgeError_leanVm`: the generic error at leanVM's parameters is the agreement-set extractor's random-oracle error and the transfer's.

`knowledgeSoundnessAS`: the SNARK's argument is knowledge sound for the extractor of its cut (`snarkArgumentKnowledgeSound_holds`, stacked WHIR ready for WHIR's compiler with its extractor by `stackedWhirReady_holds`), which gives `KnowledgeSoundness` of the agreement-set extractor over every near-tuple decoder. `completeness_holds`: every honest prover is complete, by the BCS transformation's completeness for every script that always wins (`bcsComplete_holds`) at leanVM's IOP.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Snark
open LeanVM.Protocol.Compile Iop _root_.Pcs LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
open LeanVM.Protocol.EndToEnd.Front Pcs.Whir.Sound LeanVM.Protocol.Whir.Params Pcs.Whir.Params
open LeanVM.Protocol.KeccakHash
open Pcs (laneBits)
open Pcs.Whir.Sound (tupleStack)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The polynomial IOP -/

/-- **leanVM's polynomial IOP made a SNARK's**: the announced layout and rate, leanVM's reduction
on the layout's stack, the stacks satisfying the leanISA relation at sizes of the announced
layout, decoded by their halting run. -/
noncomputable abbrev leanVmPiop : Snark.SnarkPiop where
  Statement := ProgramAndInput
  Witness x := Execution x.1
  Relation x t := ValidExecution x.1 x.2 t ∧ WithinLimits t
  seeding := leanVmSeeding
  Announcement := Verifier.Layout × ℕ
  announce x := readAnnouncedSizes (bytecodeWords x.1)
  stackLog _ a := a.1.stackLog
  rate _ a := a.2
  reduction x a := EndToEnd.Sound.leanVmLsi a.1 (publicInputDigest x.2)
  Valid x a q := ∃ (s : Sizes) (h : a.1.stackLog = leanIsaμ x.1 s),
    a.1 = verifierLayout x.1 s ∧ s.Admissible x.1 ∧
      (leanIsaInstance x.1 s).toOracle.Holds x.2 (castColumn h q)
  decode x a q := Extraction.candidateExecution x.1 x.2 a.1 q.values

/-- **Stacked WHIR with the descent extractor** over the near-tuple decoder `D`, at level 0's
deployed threshold and list bound. -/
noncomputable abbrev leanVmPcs (D : NearDecoder) : Iop.PolyCommitment :=
  Pcs.stackedWhir thr0Of listMax₀ (descentExt D)

/-- **leanVM's IOP**: the SNARK's IOP with stacked WHIR over `D`. Its prover is never used:
completeness holds for every script that always wins. -/
noncomputable abbrev leanVmIop (D : NearDecoder) : Iop leanVmPiop.Statement leanVmPiop.Witness :=
  leanVmPiop.toIop (leanVmPcs D) fun _ _ ↦ .ret ()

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
    exact Snark.Rom.commits_map_read _
  reduction {x l a} h := by
    obtain ⟨s, ⟨hlay, hs, hadm⟩, -⟩ := EndToEnd.Sound.good_of_readSizes h
    obtain ⟨layout, ρ⟩ := a
    dsimp only at hlay hadm
    subst hlay
    exact ⟨εmsg, le_rfl,
      (EndToEnd.Sound.leanVmLsi_sound_batch x.1 x.2 s (openingIface D) hs hadm).mono
        (fun _ h ↦ h) (fun _ q hv ↦ ⟨s, stackLog_verifierLayout x.1 s, rfl, hs, hv⟩)
        (fun _ _ h ↦ h) le_rfl le_rfl le_rfl⟩
  shape {x l a} _ := EndToEnd.Sound.retOK_leanVmLsi a.1 (publicInputDigest x.2)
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
  rw [Snark.SnarkPiop.program_eq_bind, leanVmProgram_eq,
    EndToEnd.Sound.verifyExecutionClaims_eq, VerifierProgram.bind_eq, VerifierProgram.bind_assoc]
  refine congrArg (VerifierProgram.bind _) (funext fun a ↦ ?_)
  obtain ⟨layout, ρ⟩ := a
  dsimp only
  rw [EndToEnd.Sound.veBody_eq_compile thr0Of listMax₀ (descentExt D)]

/-- **The program's resources**: leanVM's verifier program's, its proofs of work of at most `27`
bits. -/
theorem leanVmPiop_resources (D : NearDecoder) (x : ProgramAndInput) :
    Snark.Resources (leanVmPiop.program (leanVmPcs D) x) costHeight leanVmCost 64 := by
  rw [leanVmPiop_program]
  have h := Prover.resources_leanVmProgram x.1 (publicInputDigest x.2)
  exact ⟨h.cost, h.widths, h.grindThenSample, fun h' b k hg ↦ (h.grindBits h' b k hg).trans
    (by norm_num)⟩

/-- **leanVM's completeness experiment is the BCS transformation's** of leanVM's IOP: the two
arguments have the same seeding and the same programs (`leanVmPiop_program`). -/
theorem leanVmIop_completenessExperiment (D : NearDecoder) (script : Iop.Prover.Script Unit)
    (x : ProgramAndInput) (fuel : ℕ) :
    ((leanVmIop D).argument leanVmSeeding).completenessExperiment script x fuel =
      leanVmArgument.completenessExperiment script x fuel := by
  have hfun : leanVmPiop.program (leanVmPcs D) = leanVmArgument.program :=
    funext (leanVmPiop_program D)
  show (Snark.Argument.mk ProgramAndInput leanVmSeeding
      (leanVmPiop.program (leanVmPcs D))).completenessExperiment script x fuel =
    (Snark.Argument.mk ProgramAndInput leanVmSeeding
      leanVmArgument.program).completenessExperiment script x fuel
  rw [hfun]

/-! ## The announcement -/

/-- Reading scalars reads only. -/
theorem readsOnly_readScalars : ∀ n, Snark.ReadsOnly (VerifierProgram.readScalars n)
  | 0 => .ret _
  | n + 1 => by
    simp only [VerifierProgram.readScalars, VerifierProgram.bind_eq, VerifierProgram.pure_eq]
    exact Snark.ReadsOnly.bind (.read fun _ ↦ .ret _) fun _ ↦
      (readsOnly_readScalars n).bind fun _ ↦ .ret _

/-- A check reads only. -/
theorem readsOnly_require (c : Prop) [Decidable c] : Snark.ReadsOnly (VerifierProgram.require c) := by
  unfold VerifierProgram.require
  split
  exacts [.ret _, .fail]

/-- An option lifted reads only. -/
theorem readsOnly_liftOption {α : Type} : ∀ o : Option α, Snark.ReadsOnly (Iop.liftOption o)
  | none => .fail
  | some _ => .ret _

/-- **The announcement reads only**: it reads the announced sizes and checks them. -/
theorem readsOnly_readAnnouncedSizes (bytecode : List K) :
    Snark.ReadsOnly (readAnnouncedSizes bytecode) := by
  unfold readAnnouncedSizes
  simp only [VerifierProgram.bind_eq, VerifierProgram.pure_eq]
  exact (readsOnly_readScalars _).bind fun _ ↦ (readsOnly_require _).bind fun _ ↦
    (readsOnly_require _).bind fun _ ↦ (readsOnly_liftOption _).bind fun _ ↦
      (readsOnly_require _).bind fun _ ↦ .ret _

/-! ## The final cut -/

/-- **leanVM's program cut before the final query**: the announcement, the compiled IOP up to the
opening, the cut opening; the announcement and the opening's trace, and the final query left. -/
noncomputable def leanVmCutProgram (D : NearDecoder) (x : ProgramAndInput) :
    VerifierProgram (((Verifier.Layout × ℕ) × WhirTrace) × VerifierProgram Unit) := do
  let a ← leanVmPiop.announce x
  let claims ← openingClaims (leanVmPcs D) (leanVmPiop.reduction x a) (leanVmPiop.stackLog x a)
    (leanVmPiop.rate x a)
  let d ← verifyStackedOpeningK (leanVmPiop.stackLog x a) (leanVmPiop.rate x a) claims
  return ((a, d.1), d.2)

/-- The cut as a chain of `bind`s. -/
theorem leanVmCutProgram_eq (D : NearDecoder) (x : ProgramAndInput) :
    leanVmCutProgram D x = (leanVmPiop.announce x).bind fun a ↦
      (openingClaims (leanVmPcs D) (leanVmPiop.reduction x a) (leanVmPiop.stackLog x a)
        (leanVmPiop.rate x a)).bind fun claims ↦
        (verifyStackedOpeningK (leanVmPiop.stackLog x a) (leanVmPiop.rate x a) claims).bind
          fun d ↦ .ret ((a, d.1), d.2) := rfl

/-- **The cut's extractor**: the descent from the opening's trace through the words committed up
to the cut, then the decoder at the announcement. -/
noncomputable def leanVmCutExtract (D : NearDecoder) (x : ProgramAndInput)
    (d : (Verifier.Layout × ℕ) × WhirTrace) (words : List (ℕ × ℕ × Word)) :
    Option (Execution x.1) :=
  (stackedCutExtract D (leanVmPiop.stackLog x d.1) (leanVmPiop.rate x d.1) d.2 words).bind
    (leanVmPiop.decode x d.1)

/-- **The program is the cut, then the final query, then acceptance.** -/
theorem leanVmProgram_eq_cut (D : NearDecoder) (x : ProgramAndInput) :
    leanVmPiop.program (leanVmPcs D) x =
      (leanVmCutProgram D x).bind fun r ↦ r.2.bind fun _ ↦ .ret true := by
  have hop : ∀ μ R claims, (leanVmPcs D).opening μ R claims =
      (verifyStackedOpeningK μ R claims).bind fun d ↦ d.2 := verifyStackedOpening_eq_K
  rw [Snark.SnarkPiop.program_eq_bind, leanVmCutProgram_eq]
  simp only [Snark.compile_eq, hop, VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **The cut leaves a final query** of error `2^-127`: the sizes are admissible at the
announcement. -/
theorem leanVmCut_finalQuery (D : NearDecoder) {x : ProgramAndInput} {l : List Ev}
    {r : ((Verifier.Layout × ℕ) × WhirTrace) × VerifierProgram Unit}
    (hl : (leanVmCutProgram D x).after l = some (.ret r)) :
    FinalQuery ((2 : ℝ≥0∞)⁻¹ ^ 127) r.2 := by
  rw [leanVmCutProgram_eq] at hl
  obtain ⟨a, l₀, m, rfl, ha, hm⟩ := Iop.VerifierProgram.after_bind_ret hl
  obtain ⟨cs, l₁, m', rfl, -, hm'⟩ := Iop.VerifierProgram.after_bind_ret hm
  obtain ⟨d, l₂, l₃, rfl, hd, hr⟩ := Iop.VerifierProgram.after_bind_ret hm'
  obtain ⟨-, rfl⟩ := Iop.VerifierProgram.after_ret_eq hr
  exact Pcs.Whir.Sound.finalQuery_of_returns ((leanVmPiop_sound D).admissible ha)
    (Pcs.Whir.Sound.returns_of_after hd)

/-- **On a run where the scheme's extractor finds a witness, the cut's extractor returns one**:
the run's split is the cut's (`ret_prefix_unique`), and the scheme's extractor there is the cut's
on the opening's trace and the words committed up to the cut (`stackedWhirCut_extract_eq`). -/
theorem leanVmCut_extract_good (D : NearDecoder) {x : ProgramAndInput} {l₁ l₂ : List Ev}
    {r : ((Verifier.Layout × ℕ) × WhirTrace) × VerifierProgram Unit}
    (hl₁ : (leanVmCutProgram D x).after l₁ = some (.ret r))
    (hl₂ : (r.2.bind fun _ ↦ .ret true).after l₂ = some (.ret true))
    (hG : leanVmPiop.SchemeWitness (leanVmPcs D) x (l₁ ++ l₂)) :
    ∃ w, leanVmCutExtract D x r.1 (commits l₁) = some w ∧ leanVmPiop.Relation x w := by
  rw [leanVmCutProgram_eq] at hl₁
  obtain ⟨a, la, m, rfl, ha, hm⟩ := Iop.VerifierProgram.after_bind_ret hl₁
  obtain ⟨cs, lo, m', rfl, hcs, hm'⟩ := Iop.VerifierProgram.after_bind_ret hm
  obtain ⟨d, lk, l₃, rfl, hd, hr⟩ := Iop.VerifierProgram.after_bind_ret hm'
  obtain ⟨rfl, rfl⟩ := Iop.VerifierProgram.after_ret_eq hr
  obtain ⟨⟨⟩, lq, l₄, rfl, hq, hr'⟩ := Iop.VerifierProgram.after_bind_ret hl₂
  obtain ⟨rfl, -⟩ := Iop.VerifierProgram.after_ret_eq hr'
  obtain ⟨a', cs', l₀, l', l, hh, ha', hcs', q, w, hext, hw, hR⟩ := hG
  simp only [List.append_nil, List.append_assoc] at hh
  obtain rfl := Snark.ret_prefix_unique ⟨_, hh⟩ (List.prefix_append _ _) ha ha'
  obtain rfl := VerifierProgram.ret.inj (Option.some.inj (ha.symm.trans ha'))
  have hh' := List.append_cancel_left hh
  obtain rfl := Snark.ret_prefix_unique ⟨_, hh'⟩ (List.prefix_append _ _) hcs hcs'
  obtain rfl := VerifierProgram.ret.inj (Option.some.inj (hcs.symm.trans hcs'))
  obtain rfl := List.append_cancel_left hh'
  have hK' : (leanVmPcs D).ext (leanVmPiop.stackLog x a) (leanVmPiop.rate x a) cs (la ++ lo)
      (lk ++ lq) = stackedCutExtract D (leanVmPiop.stackLog x a) (leanVmPiop.rate x a) d.1
        (commits (la ++ lo ++ lk)) :=
    stackedWhirCut_extract_eq ((leanVmPiop_sound D).admissible ha) hd hq
  rw [hext] at hK'
  refine ⟨w, ?_, hR⟩
  simp only [leanVmCutExtract, List.append_nil, ← List.append_assoc, ← hK', Option.bind_some]
  exact hw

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
      (Snark.openingClaims (leanVmPcs D)
        (EndToEnd.Sound.leanVmLsi layout pd)
        layout.stackLog ρ).bind fun claims ↦ verifyStackedOpeningCut layout.stackLog ρ claims := by
  simp only [EndToEnd.Sound.veBodyCut, Snark.openingClaims, Pcs.stackedWhir,
    ← Pcs.readOod_eq_oodSample, ← EndToEnd.Sound.leanVmReduce_eq,
    EndToEnd.Sound.leanVmReduce, VerifierProgram.bind_eq, VerifierProgram.pure_eq,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind]

/-- **leanVM's cut verifier is the cut, then a return of the verdict and the data**: the final
cut is the trusted transcription's (`EndToEnd.Sound.leanVmProgramCut`). -/
theorem leanVmProgramCut_eq (D : NearDecoder) (x : ProgramAndInput) :
    EndToEnd.Sound.leanVmProgramCut (bytecodeWords x.1) (publicInputDigest x.2) =
      (leanVmCutProgram D x).bind fun r ↦ .ret (true, r.1) := by
  rw [leanVmCutProgram_eq]
  simp only [EndToEnd.Sound.leanVmProgramCut, EndToEnd.Sound.verifyExecutionClaimsCut,
    veBodyCut_eq D, verifyStackedOpeningCut_eq_K, VerifierProgram.bind_assoc,
    VerifierProgram.ret_bind]

/-- The cut's extractor on the cut's data, then the decoder, is the descent of the trace then the
candidate execution of level 0's stack. -/
theorem leanVmCut_extract_bind (D : NearDecoder) (x : ProgramAndInput)
    (a : Verifier.Layout × ℕ) (tr : WhirTrace) (words : List (ℕ × ℕ × Word)) :
    leanVmCutExtract D x (a, tr) words =
      if hμ : laneBits ≤ a.1.stackLog then
        if 2 ^ (a.1.stackLog - laneBits) ≤ (codesOf a.1.stackLog a.2 0).n then
          (descendTrace D (codesOf a.1.stackLog a.2) words tr 0).bind fun T ↦
            if hm : T.1 = laneBits then
              Extraction.candidateExecution x.1 x.2 a.1 (tupleStack hμ (hm ▸ T.2)).values
            else none
        else none
      else none := by
  simp only [leanVmCutExtract, stackedCutExtract]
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
    Snark.cutExtractOn leanVmSeeding (leanVmCutProgram D) (leanVmCutExtract D) (prog, input) H keys
      F proof =
      EndToEnd.Sound.extractAS D prog input H keys F proof := by
  unfold Snark.cutExtractOn EndToEnd.Sound.extractAS
  rw [EndToEnd.Sound.leanVmSeed_run_option]
  refine congrArg (Option.bind _) (funext fun seed ↦ ?_)
  have hr : replayU F (EndToEnd.Sound.leanVmProgramCut (bytecodeWords prog)
      (publicInputDigest input)) (EndToEnd.Sound.startState proof seed) =
      (replayU F (leanVmCutProgram D (prog, input))
        (EndToEnd.Sound.startState proof seed)).map fun r ↦ ((true, r.1.1), r.2) := by
    rw [leanVmProgramCut_eq D (prog, input)]
    exact replayU_bind_ret F _ _ _
  rw [hr]
  erw [Option.bind_map]
  refine congrArg (Option.bind _) (funext fun r ↦ ?_)
  exact leanVmCut_extract_bind D (prog, input) r.1.1.1 r.1.1.2 _

/-- **The cut's extractor is the agreement-set extractor on the transcript.** -/
theorem leanVmPiop_extractor (D : NearDecoder) (x : ProgramAndInput) (T : Common.OracleQueryLog)
    (proof : Proof) :
    cutExtractor leanVmSeeding (leanVmCutProgram D) (leanVmCutExtract D) x T proof =
      transcriptExtractorAS D x T proof :=
  cutExtractOn_eq_extractAS D x.1 x.2 _ _ _ proof

/-! ## The experiment -/

/-- The argument's verifier is leanVM's, wherever the program is. -/
theorem leanVmPiop_verifier {C : Iop.PolyCommitment}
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
theorem argument_verifier {C : Iop.PolyCommitment}
    (hprog : ∀ x, leanVmPiop.program C x =
      leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2))
    {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (x : (leanVmPiop.argument C).Statement) (proof : Proof) :
    (leanVmPiop.argument C).verifier π x proof = leanVmVerifier π x.1 x.2 proof :=
  leanVmPiop_verifier hprog π x proof

/-- **leanVM's argument's experiment is the SNARK's**, wherever the program is leanVM's. -/
theorem knowledgeExperiment_eq {C : Iop.PolyCommitment}
    (hprog : ∀ x, leanVmPiop.program C x =
      leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2))
    (adversary : Snark.Adversary leanVmArgument.Statement) :
    leanVmArgument.knowledgeExperiment adversary =
      (leanVmPiop.argument C).knowledgeExperiment adversary := by
  unfold Snark.Argument.knowledgeExperiment
  simp only [argument_verifier hprog]
  rfl

/-- **Knowledge soundness of the argument gives the statement's**: for an extractor whose
witnesses another returns, and a bound within the statement's up to `2^128` queries (past them
the statement's bound exceeds one). -/
theorem knowledgeSoundness_of_argument {C : Iop.PolyCommitment}
    (hprog : ∀ x, leanVmPiop.program C x =
      leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2))
    {E E' : StraightLineExtractor} {bound : ℕ → ℝ≥0∞}
    (h : (leanVmPiop.argument C).KnowledgeSound leanVmPiop.Relation E bound)
    (hE : ∀ x T proof t, E x T proof = some t → E' x T proof = some t)
    (hb : ∀ Q, Q ≤ 2 ^ 128 → bound Q ≤ (Q + 2 ^ 14 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 125 +
      5 * (Q + 2 ^ 14 : ℝ≥0∞) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ 256) :
    KnowledgeSoundness E' := by
  intro adversary Q hQ
  rcases le_or_gt Q (2 ^ 128) with hcap | hcap
  · rw [knowledgeExperiment_eq hprog]
    refine (prEvent_mono _ _ _ fun o ho ↦ ?_).trans ((h adversary Q hQ).trans (hb Q hcap))
    obtain ⟨hacc, hno⟩ := ho
    exact ⟨hacc, fun ⟨w, hw, hR⟩ ↦ hno ⟨w, hE _ _ _ _ hw, hR⟩⟩
  · exact (prEvent_le_one _).trans (one_le_knowledgeSoundnessBound hcap)

/-! ## The numbers -/

/-- The verifier's calls at leanVM's cost are its queries. -/
theorem fsVerifierCalls_leanVmCost : Snark.fsVerifierCalls leanVmCost = verifierQueries := by
  have hc : leanVmCost = 54825 := by decide
  rw [Snark.fsVerifierCalls, hc]
  rfl

/-- **The generic error at leanVM's parameters** is the agreement-set extractor's random-oracle
error and the transfer's. -/
theorem fsKnowledgeError_leanVm (Q : ℕ) :
    Snark.fsKnowledgeError εmsg ((2 : ℝ≥0∞)⁻¹ ^ 127) leanVmCost Q =
      soundnessErrorAS Q + rpmError (Q + verifierPermCalls) := by
  rw [Snark.fsKnowledgeError, fsVerifierCalls_leanVmCost]
  rfl

/-! ## Knowledge soundness -/

/-- **leanVM's knowledge soundness** for the agreement-set extractor over every near-tuple
decoder: the SNARK's argument is knowledge sound for the extractor of its cut
(`snarkArgumentKnowledgeSound_holds`), within the statement's bound. -/
theorem knowledgeSoundnessAS (D : NearDecoder) : KnowledgeSoundness (transcriptExtractorAS D) :=
  knowledgeSoundness_of_argument (leanVmPiop_program D)
    (Snark.snarkArgumentKnowledgeSound_holds leanVmPiop (leanVmPcs D) (Pcs.stackedDecoder thr0Of)
      (leanVmCutProgram D) (leanVmCutExtract D) εmsg ((2 : ℝ≥0∞)⁻¹ ^ 127) costHeight leanVmCost
      (Pcs.stackedWhirReady_holds _ _ _ (stackedOpeningSoundWith_descent D)) le_rfl
      (leanVmPiop_sound D) (fun x ↦ readsOnly_readAnnouncedSizes (bytecodeWords x.1))
      leanVmSeeding_valid (leanVmPiop_resources D) (leanVmProgram_eq_cut D)
      (leanVmCut_finalQuery D) (leanVmCut_extract_good D))
    (fun x T proof t ht ↦ by rw [← leanVmPiop_extractor]; exact ht)
    fun Q hQ ↦ by rw [fsKnowledgeError_leanVm]; exact soundnessRpmAS_le_statement hQ

/-! ## Completeness -/

open LeanVM.Prover in
/-- **Completeness holds** (in the random-permutation model), for every honest prover: its
experiment is the BCS transformation's of leanVM's IOP (`leanVmIop_completenessExperiment`), whose seeding is
valid (`leanVmSeeding_valid`) and whose program reads first (`leanVmProgram_read`: neither accepting
nor sampling first) and has the resources
`(28, leanVmCost, 27)` (`resources_leanVmProgram`), so the transformation's completeness for every
script that always wins (`bcsComplete_holds`) bounds it by `fsCompletenessError 28 leanVmCost 27`
at `2^35` nonces (`fsCompletenessError_leanVm`), at most `2^-256` (`Rpm.completenessRpm_le`). -/
theorem completeness_holds : Completeness := by
  intro P hP prog input t ρ hv hl hcap hρ
  have hprog : (leanVmIop Pcs.Whir.Sound.newtonNearDecoder).verifier (prog, input) =
      leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input) :=
    leanVmPiop_program Pcs.Whir.Sound.newtonNearDecoder (prog, input)
  have hacc : (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)).AlwaysAccepts
      (P prog input t ρ) := hP prog input t ρ hv hl hcap hρ
  have hfirst : (leanVmIop Pcs.Whir.Sound.newtonNearDecoder).verifier (prog, input) ≠ .ret true ∧
      ∀ k, (leanVmIop Pcs.Whir.Sound.newtonNearDecoder).verifier (prog, input) ≠ .sample k := by
    obtain ⟨k, hk⟩ := leanVmProgram_read (bytecodeWords prog) (publicInputDigest input)
    rw [hprog, hk]
    exact ⟨nofun, fun _ ↦ nofun⟩
  have h := bcsComplete_holds (leanVmIop Pcs.Whir.Sound.newtonNearDecoder) leanVmSeeding
    costHeight leanVmCost 27 (by norm_num) leanVmSeeding_valid (prog, input)
    hfirst (hprog ▸ resources_leanVmProgram prog _) _ (hprog ▸ hacc)
    (2 ^ 35) (by norm_num)
  rw [leanVmIop_completenessExperiment] at h
  refine h.trans ?_
  rw [fsCompletenessError_leanVm]
  exact Rpm.completenessRpm_le

end LeanVM

end
