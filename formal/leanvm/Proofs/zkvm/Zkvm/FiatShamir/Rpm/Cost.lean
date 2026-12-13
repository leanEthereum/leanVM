module

public import Snark.Rpm.Cost
import Zkvm.Verifier.Claims
import Zkvm.EndToEnd.LeanVM
import Spec.Zkvm.LeanVm
import Security.LeanVm
import Security.Snark
import Theory.Zkvm.CompletenessChoice
import Common.Transfer
import Zkvm.Facts.Verifier
import Spec.Common.Fast.Keccak
import Common.Prob
public import Zkvm.FiatShamir.WithHash
import Common.ByteArray
public import Zkvm.EndToEnd.Complete.Rom
import Zkvm.Piop.LeanIsa.Complete
public import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.Johnson.FiniteBounds
public import ArkLib.Data.Polynomial.FrobeniusContraction
public import ArkLib.Data.Polynomial.ResultantDegree
public import ArkLib.Data.Polynomial.UniversalHenselNumerator
public import ArkLib.ToMathlib.RingTheory.Nullstellensatz.AgreementIncidence
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Tactic
public import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# leanVM's query and permutation-call bounds

The generic bounds of `Snark/Rpm/Cost.lean` at leanVM's verifier: its commitments'
widths (`widthsLE_leanVmProgram`) and its seeding's version tag (`versionTag_length`).
-/

@[expose] public section

namespace LeanVM.RpmVcv

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
  Snark Snark.RpmVcv Common Common.Parameters

open Snark.Rom LeanVM.Protocol.Verifier Pcs.Verifier Common.KeccakHash

open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound
open Pcs.Whir.Sound (Moves moves_foldRounds moves_ringSwitch moves_sampleQueriesAux moves_sumcheck)

open Snark.Prover (Tree buildTreeWithHash leafDigestsWithHash parentsWithHash levelsWithHash searchM findNonceM)

open OracleComp OracleSpec

theorem bytecodeWords_length (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by
  simp only [bytecodeWords, List.length_flatMap, List.length_map, List.length_finRange,
    List.map_const', List.sum_replicate, smul_eq_mul]

theorem bytecode_length (prog : LeanIsaProgram) :
    ((bytecodeWords prog).flatMap K.toBytes).length ≤ 2 ^ 37 := by
  rw [flatMap_kBytes_length, bytecodeWords_length]
  have h1 : 2 ^ prog.logSize ≤ 2 ^ 30 :=
    Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  have : (2 : ℕ) ^ 37 = 8 * (16 * 2 ^ 30) := by norm_num
  rw [this]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

section

open Snark.RpmVcv.WidthsLE

variable {W : ℕ} {α β : Type}

/-- A program without commitments. -/
theorem _root_.Snark.RpmVcv.WidthsLE.of_moves {g : ℕ → Prop} {Q G : α → Prop} {p : VerifierProgram α}
    (h : Moves g False Q G p) : WidthsLE W p := by
  induction p with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind b k ih => exact ih h.2.2
  | commit ht w r k ih => exact h.1.elim
  | query i ps k ih => exact h.1.elim

end

/-- Every level of an admissible ladder folds at most `6` variables; decided over the 60
admissible pairs. -/
theorem ladder_folds (μ logInvRate : ℕ) (levels : List Whir.Level)
    (h : Whir.ladder μ logInvRate = some levels) : ∀ l ∈ levels, l.fold ≤ 6 := by
  by_cases hadm : Whir.Admissible μ logInvRate
  · have key : ∀ μ < Whir.maxLogStack + 1, ∀ r < 5, Whir.Admissible μ r →
        ∀ levels, Whir.ladder μ r = some levels →
          (levels.all fun l ↦ decide (l.fold ≤ 6)) = true := by
      decide +kernel
    have hk := key μ (Nat.lt_succ_of_le hadm.2.1) logInvRate (Nat.lt_succ_of_le hadm.2.2.2)
      hadm levels h
    simpa using hk
  · simp [Whir.ladder, hadm] at h

section Phases

attribute [local irreducible] WidthsLE Moves

theorem widthsLE_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirState), (∀ l ∈ levels, l.fold ≤ 6) →
      WidthsLE maxWidth (whirLevels logN laneFolds evaluateBasis index levels s)
  | [], _, _, _ => by unfold whirLevels; exact WidthsLE.fail
  | [level], index, s, _ => by
    refine WidthsLE.seq (WidthsLE.of_moves (moves_foldRounds level.fold s)) fun r ↦ ?_
    obtain ⟨s', rounds⟩ := r
    exact WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True)
      (G := fun _ ↦ False) (Moves.readN _)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (Q := fun _ ↦ True) (G := fun _ ↦ True)
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (moves_sampleQueriesAux _ _ _)) fun _ ↦
      WidthsLE.seq (WidthsLE.queryP _ _) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
        (Moves.require _)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (moves_sumcheck (by norm_num) _ _)) fun r ↦ by
        obtain ⟨tail, claim⟩ := r
        exact WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) (Moves.require _)
  | level :: next :: rest, index, s, hf => by
    have hn : next.fold ≤ 6 := hf next (by simp)
    refine WidthsLE.seq (WidthsLE.of_moves (moves_foldRounds level.fold s)) fun r ↦ ?_
    obtain ⟨s', rounds⟩ := r
    exact WidthsLE.seq (WidthsLE.commitP (two_pow_le hn))
      fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True)
        (G := fun _ ↦ False) (Moves.readN _)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (Q := fun _ ↦ True) (G := fun _ ↦ True)
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
        (Moves.sampleN _)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
        Moves.readE) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (Q := fun _ ↦ True) (G := fun _ ↦ True)
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (moves_sampleQueriesAux _ _ _)) fun queries ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
        Moves.sampleE) fun lam ↦
      WidthsLE.seq (WidthsLE.queryP index queries) fun words ↦
        widthsLE_whirLevels logN laneFolds evaluateBasis (next :: rest) (index + 1) _
          fun l hl ↦ hf l (List.mem_cons_of_mem _ hl)

theorem widthsLE_verifyWhir (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E) :
    WidthsLE maxWidth (verifyWhir logN logInvRate target evaluateBasis) :=
  WidthsLE.liftOption_seq fun config hc ↦
    widthsLE_whirLevels logN _ evaluateBasis config 0 _ (ladder_folds _ _ _ hc)

theorem widthsLE_commitStack (logN logInvRate lanes : ℕ) :
    WidthsLE maxWidth (commitStack logN logInvRate lanes) :=
  WidthsLE.liftOption_seq fun config hc ↦ by
    cases config with
    | nil => exact WidthsLE.fail
    | cons level rest =>
      exact WidthsLE.commitP (pow_le (ladder_folds _ _ _ hc level (by simp)))

/-- The commitment's out-of-domain sample commits nothing. -/
theorem widthsLE_readOod (n : ℕ) : WidthsLE maxWidth (readOod n) :=
  WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (Q := fun _ ↦ True) (G := fun _ ↦ True)
    (Moves.grindP fun _ ↦ trivial)) fun _ ↦
    WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
      (Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
        Moves.pure (Q := fun _ ↦ True) trivial)

theorem widthsLE_verifyExecution (bytecode : List K) (publicInput : Digest256) :
    WidthsLE maxWidth (verifyExecution computedBytecodeValue bytecode publicInput) := by
  refine WidthsLE.seq (WidthsLE.of_moves (moves_readSizes bytecode)) fun p ↦ ?_
  obtain ⟨layout, logInverseRate⟩ := p
  refine WidthsLE.seq (widthsLE_commitStack _ _ _) fun _ ↦
    WidthsLE.seq (widthsLE_readOod _) fun _ ↦
    WidthsLE.seq (WidthsLE.of_moves (moves_verifyBusBalance layout))
      fun bus ↦
      WidthsLE.seq (WidthsLE.of_moves (moves_tablePhase layout bus)) fun _ ↦
        WidthsLE.seq (WidthsLE.of_moves (moves_publicInputPhase layout publicInput)) fun _ ↦
          WidthsLE.seq (WidthsLE.of_moves (moves_keccakPhase _ _)) fun r ↦ ?_
  obtain ⟨keccakPoint, keccakSlices⟩ := r
  refine WidthsLE.seq (WidthsLE.of_moves (moves_ringSwitch keccakPoint keccakSlices)) fun r ↦ ?_
  obtain ⟨ringTarget, ringWeight⟩ := r
  dsimp only
  refine WidthsLE.seq ?_ fun _ ↦ WidthsLE.of_moves (moves_computedBytecodeValue _ _ _)
  rw [verifyStackedOpening_nf]
  exact WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
    (Moves.require _)) fun _ ↦
    WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) Moves.sampleE)
      fun _ ↦ widthsLE_verifyWhir _ _ _ _

end Phases

/-- **Every commitment of the leanVM verifier program has width at most `128`.** -/
theorem widthsLE_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    WidthsLE maxWidth (leanVmVerifierProgram bytecode publicInput) :=
  WidthsLE.seq (widthsLE_verifyExecution bytecode publicInput) fun _ ↦ trivial

/-- `TAG` is nine bytes. -/
theorem versionTag_length : versionTag.length = 9 := by
  rw [versionTag, String.length_toList_toUTF8]
  decide

end LeanVM.RpmVcv

end
