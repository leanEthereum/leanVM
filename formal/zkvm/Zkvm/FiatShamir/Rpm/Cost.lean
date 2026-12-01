module

public import Snark.FiatShamir.Rpm.Cost
import Zkvm.Verifier.Claims
import Zkvm.EndToEnd.LeanVM
import Zkvm.Statement.LeanVm
import Common.Transfer
import Zkvm.Facts.Verifier
import Common.Statement.Fast.Keccak
import FastFields.QuadExt
import FastFields.FieldWords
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

The generic bounds of `Snark/FiatShamir/Rpm/Cost.lean` at leanVM's verifier: its commitments'
widths (`widthsLE_leanVmProgram`), its seeding's and its honest run's query counts and weighted
permutation calls (`isWeightBound_romHonest`, `isWeightBound_proverVerifier`).
-/

@[expose] public section

namespace LeanVM.Rpm

open LeanVM.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop Snark Snark.Rpm

open Snark.Rom LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.KeccakHash

open LeanVM.Protocol.EndToEnd LeanVM.Protocol.EndToEnd.Sound Pcs.EndToEnd.Sound

open Snark.Prover (Tree buildTreeWithHash leafDigestsWithHash parentsWithHash levelsWithHash searchM findNonceM)

open OracleComp OracleSpec

theorem bytecodeWords_length (prog : LeanIsaProgram) :
    (bytecodeWords prog).length = 16 * 2 ^ prog.logSize := by
  simp [bytecodeWords, List.length_flatMap]
  omega

theorem bytecode_length (prog : LeanIsaProgram) :
    ((bytecodeWords prog).flatMap K.toBytes).length ≤ 2 ^ 37 := by
  rw [flatMap_kBytes_length, bytecodeWords_length]
  have h1 : 2 ^ prog.logSize ≤ 2 ^ 30 :=
    Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  have : (2 : ℕ) ^ 37 = 8 * (16 * 2 ^ 30) := by norm_num
  rw [this]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

section

open Snark.Rpm.WidthsLE

variable {W : ℕ} {α β : Type}

/-- A program without commitments. -/
theorem _root_.Snark.Rpm.WidthsLE.of_moves {g : ℕ → Prop} {Q G : α → Prop} {p : VerifierProgram α}
    (h : Moves g False Q G p) : WidthsLE W p := by
  induction p with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind b k ih => exact ih h.2.2
  | commit ht w k ih => exact h.1.elim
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

theorem widthsLE_commitStack (logN logInvRate : ℕ) :
    WidthsLE maxWidth (commitStack logN logInvRate) :=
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
  refine WidthsLE.seq (widthsLE_commitStack _ _) fun _ ↦
    WidthsLE.seq (widthsLE_readOod _) fun _ ↦
    WidthsLE.seq (WidthsLE.of_moves (moves_verifyBusBalance moves_computedBytecodeValue layout))
      fun bus ↦
      WidthsLE.seq (WidthsLE.of_moves (moves_tablePhase layout bus)) fun _ ↦
        WidthsLE.seq (WidthsLE.of_moves (moves_publicInputPhase layout publicInput)) fun _ ↦
          WidthsLE.seq (WidthsLE.of_moves (moves_keccakPhase _ _)) fun r ↦ ?_
  obtain ⟨claims, keccakPoint, keccakSlices⟩ := r
  refine WidthsLE.seq (WidthsLE.of_moves (moves_ringSwitch keccakPoint keccakSlices)) fun r ↦ ?_
  obtain ⟨ringTarget, ringWeight⟩ := r
  dsimp only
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

section Verifier

/-- `TAG` is nine bytes. -/
theorem versionTag_length : versionTag.length = 9 := by
  rw [versionTag, String.length_toList_toUTF8]
  decide

theorem allQ_seedRun (prog : LeanIsaProgram) (input : PublicInput) :
    AllQueriesSatisfy ((leanVmSeed (bytecodeWords prog) (publicInputDigest input)).run callKeccak256 callKeccakF1600)
      Short := by
  refine allQueriesSatisfy_bind (allQ_hsRun _ _ fun f hf ds ↦ ?_) fun _ ↦ allQ_queryF _
  simp only [leanVmSeed, List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  rw [List.length_append, versionTag_length]
  have := bytecode_length prog
  omega

/-- The verifier of the statement is the seeded verifier at the leanVM seed and program. -/
theorem verifier_eq (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    verifierWithHash callKeccak256 callKeccakF1600 prog input proof =
      verifierComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
        (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) proof :=
  (verifierComp_leanVm _ _ _).symm

theorem allQ_verifier (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    AllQueriesSatisfy (verifierWithHash callKeccak256 callKeccakF1600 prog input proof) Short := by
  rw [verifier_eq]
  exact allQueriesSatisfy_bind (allQ_seedRun prog input) fun seed ↦
    allQ_runProof _ seed proof (widthsLE_leanVmProgram _ _)

end Verifier

section Prover

theorem allQ_romHonestComp (prog : LeanIsaProgram) (input : PublicInput) (S : Strategy) (fuel : ℕ)
    (hs : ∀ chal, shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S
        chal) :
    AllQueriesSatisfy (Rom.honestComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S fuel) Short := by
  unfold Rom.honestComp
  exact allQueriesSatisfy_bind (allQ_seedRun prog input) fun seed ↦
    allQueriesSatisfy_bind (allQ_proveM _ _ seed fuel (widthsLE_leanVmProgram _ _) hs)
      fun _ ↦ allQ_pure _

end Prover

/-- **A prover of at most `2 + 54825 · (2^29 + 2·fuel + 2)` short queries and the verifier make
at most `completenessPermCalls fuel` permutation calls.** -/
theorem isWeightBound_proverVerifier {X : OracleComp KeccakCalls Proof} (prog : LeanIsaProgram)
    (input : PublicInput) {fuel : ℕ}
    (hX : IsTotalQueryBound X (2 + 54825 * (2 ^ 29 + 2 * fuel + 2)))
    (hXq : AllQueriesSatisfy X Short) :
    Common.QueryCostAtMost (X >>= fun proof ↦ verifierWithHash callKeccak256 callKeccakF1600 prog input proof) hashBlocks
      (completenessPermCalls fuel) := by
  have hN : IsTotalQueryBound (X >>= fun proof ↦ verifierWithHash callKeccak256 callKeccakF1600 prog input proof)
      (completenessQueries fuel) := by
    have h := isTotalQueryBound_bind hX fun proof ↦ by
        have := isTotalQueryBound_leanVm (bytecodeWords prog) (publicInputDigest input) proof
        rw [leanVmQueryBound_eq, ← verifier_eq] at this
        exact this
    refine h.mono ?_
    unfold completenessQueries
    omega
  exact isWeightBound_of_isTotalQueryBound hashBlocks (2 ^ 30) hN
    ((allQueriesSatisfy_bind hXq fun proof ↦
      allQ_verifier prog input proof).mono fun _ h ↦ hashBlocks_le_of_short h)

/-- The specification's honest prover of any strategy makes at most
`2 + 54825 · (2^29 + 2·fuel + 2)` queries. -/
theorem isTotalQueryBound_romHonestComp (prog : LeanIsaProgram) (input : PublicInput) (S : Strategy)
    (fuel : ℕ) :
    IsTotalQueryBound (Rom.honestComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
      (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S fuel)
      (2 + 54825 * (2 ^ 29 + 2 * fuel + 2)) := by
  have h := Rom.isTotalQueryBound_honestComp
    (costLE_leanVmProgram (bytecodeWords prog) (publicInputDigest input)) S fuel
    (σ := leanVmSeed (bytecodeWords prog) (publicInputDigest input))
  have hc : leanVmCost = 54825 := by decide
  rw [hc] at h
  exact h

/-- **The specification's honest prover of a strategy committing well-shaped words, then the
verifier, make at most `completenessPermCalls fuel` permutation calls.** -/
theorem isWeightBound_romHonest {prog : LeanIsaProgram} {input : PublicInput} (S : Strategy)
    (hs : ∀ chal, shapedI (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S
        chal) (fuel : ℕ) :
    Common.QueryCostAtMost
      (Rom.honestComp (leanVmSeed (bytecodeWords prog) (publicInputDigest input))
        (leanVmVerifierProgram (bytecodeWords prog) (publicInputDigest input)) S fuel >>= fun proof ↦
          verifierWithHash callKeccak256 callKeccakF1600 prog input proof) hashBlocks (completenessPermCalls fuel) :=
  isWeightBound_proverVerifier prog input (isTotalQueryBound_romHonestComp prog input S fuel)
    (allQ_romHonestComp prog input S fuel hs)

end LeanVM.Rpm

end
