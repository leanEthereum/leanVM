/-
  Zkvm.EndToEnd.Instance

  leanVM as the SNARK of a polynomial IOP (`Theory/Snark/Compiler/Snark.lean`): leanVM's
  polynomial IOP with stacked WHIR, its program the leanVM verifier program, the bus's bytecode
  claim checked after the opening; its completeness from the BCS transformation's.
-/

module

public import Zkvm.EndToEnd.Argument
public import Snark.Compiler.Program
public import Snark.Compiler.Bcs.SnarkIop
public import Snark.Compiler.Bcs.Complete
public import Pcs.Whir.Sound.DescentT
public import Zkvm.Piop.Compose
public import Zkvm.PcsBridge.OpeningIface
public import Zkvm.Prover.Complete
public import Zkvm.Extraction.Halting
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import Zkvm.ExperimentVcv
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# leanVM as a SNARK of a polynomial IOP

`leanVmPiop`: a statement is a program and a public input, a witness an execution of the program
valid on the input within leanVM's limits; the announcement is the verifier's layout and rate
(`readAnnouncedSizes`), the stack's variables the layout's, the reduction leanVM's linear Σ-IOP
with the bus's bytecode claim deferred (`leanVmLsiD`: the M3 front, the Keccak reduction, ring
switching and stacking, composed as claim reductions, returning the bus's bytecode point and
claimed value), checked after the opening (`computedBytecodeValue`), the valid stacks those the
leanISA relation holds of at sizes whose layout is the announced one, and a stack decodes to the
execution its halting run gives (`Extraction.candidateExecution`).

With stacked WHIR over the near-tuple decoder `D` (`leanVmPcs D`), the IOP `leanVmIop D`
(`SnarkPiop.toIop`):

* `leanVmPiop_program`: its program is leanVM's verifier program (`veBody_eq_compile`), so its
  resources are (`resources_leanVmProgram`) and its completeness experiment is leanVM's
  (`leanVmIop_completenessExperiment`);
* `readsOnly_readAnnouncedSizes`: the announcement reads only.

`completeness_holds_vcv`: every honest prover is complete, by the BCS transformation's completeness
for every script that always wins (`bcsComplete_holds`) at leanVM's IOP.

Knowledge soundness does not go through this instance: leanVM's extractor lifts the fold rounds
past the first permutation the adversary did not query, which the generic extractor of a cut does
not (`Zkvm/EndToEnd/LeanVMRpmAS.lean`, `knowledgeSoundnessAS_holds`).
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Snark Common
  Common.Parameters
open LeanVM.Protocol.Compile Iop _root_.Pcs LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa
  Common.Transcript
open LeanVM.Protocol.EndToEnd.Front Pcs.Whir.Sound LeanVM.Protocol.Whir.Params Pcs.Whir.Params
open Common.KeccakHash
open Pcs (laneBits)
open Pcs.Whir.Sound (tupleStack)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The polynomial IOP -/

/-- **leanVM's polynomial IOP made a SNARK's**: the announced layout and rate, leanVM's reduction
on the layout's stack returning the bus's bytecode point and claimed value, checked after the
opening, the stacks satisfying the leanISA relation at sizes of the announced layout, decoded by
their halting run. -/
noncomputable abbrev leanVmPiop : Snark.SnarkPiop where
  Statement := ProgramAndInput
  Witness x := Execution x.1
  Relation x t := ValidExecution x.1 x.2 t ∧ WithinLimits t
  seeding := leanVmSeeding
  Announcement := Verifier.Layout × ℕ
  announce x := readAnnouncedSizes (bytecodeWords x.1)
  stackLog _ a := a.1.stackLog
  rate _ a := a.2
  lanes _ a := a.1.stackLanes
  Deferred := List E × E
  reduction x a := EndToEnd.Sound.leanVmLsiD a.1 (publicInputDigest x.2)
  check _ a d := computedBytecodeValue a.1.bytecode d.1 d.2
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

/-! ## The program -/

/-- **The program is leanVM's verifier program**: after the announced sizes, the compiled IOP with
the bytecode check after the opening is `verify_execution`'s body (`veBody_eq_compile`). -/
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
  exact ⟨h.cost, h.widths, h.rows, h.grindThenSample, fun h' b k hg ↦ (h.grindBits h' b k hg).trans
    (by norm_num)⟩

/-- **leanVM's completeness experiment is the BCS transformation's** of leanVM's IOP: the two
arguments have the same seeding and the same programs (`leanVmPiop_program`). -/
theorem leanVmIop_completenessExperiment (D : NearDecoder) (script : Iop.Prover.Script Unit)
    (x : ProgramAndInput) (fuel : ℕ) :
    ((leanVmIop D).argument leanVmSeeding).completenessExperimentVcv script x fuel =
      leanVmArgument.completenessExperimentVcv script x fuel := by
  have hfun : leanVmPiop.program (leanVmPcs D) = leanVmArgument.program :=
    funext (leanVmPiop_program D)
  show (Snark.Argument.mk ProgramAndInput leanVmSeeding
      (leanVmPiop.program (leanVmPcs D))).completenessExperimentVcv script x fuel =
    (Snark.Argument.mk ProgramAndInput leanVmSeeding
      leanVmArgument.program).completenessExperimentVcv script x fuel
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

/-! ## Completeness -/

open LeanVM.Prover in
/-- **Completeness holds** (in the random-permutation model), for every honest prover: its
experiment is the BCS transformation's of leanVM's IOP (`leanVmIop_completenessExperiment`), whose seeding is
valid (`leanVmSeeding_valid`) and whose program reads first (`leanVmProgram_read`: neither accepting
nor sampling first) and has the resources
`(28, leanVmCost, 27)` (`resources_leanVmProgram`), so the transformation's completeness for every
script that always wins (`bcsComplete_holds`) bounds it by `fsCompletenessError 28 leanVmCost 27`
at `2^35` nonces (`fsCompletenessError_leanVm`), at most `2^-256` (`RpmVcv.completenessRpm_le`). -/
theorem completeness_holds_vcv : CompletenessVcv := by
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
  exact RpmVcv.completenessRpm_le

end LeanVM

end
