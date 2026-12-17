module

public import LeanVM.Protocol.EndToEnd.Sound.Moves
public import LeanVM.Protocol.Compile.Prog
import LeanVM.Protocol.Verifier.Phases

/-!
# The widths of the leanVM verifier's commitments

Every commitment the leanVM verifier program reads has leaves of at most `192` words
(`widthsLE_leanVmProgram`): the stack's root has leaves of `2^ℓ_0` words and a deeper level's root
leaves of `3 · 2^ℓ_(i+1)` words, the three limbs of the level's folded lanes, and every level of an
admissible ladder folds at most `6` variables (`ladder_folds`, decided over the `60` admissible
pairs). `WidthsLE W p` is the structural form, composed phase by phase through `bind`;
`WidthsLE.commit_after` reads it along a history, the form the query counts take.

The module imports the prover moves (`Moves`) and the verifier's phases only, so that the query
counts of the privacy layer read the widths without the random-oracle theorem's cone. The same
bound is `RpmVcv.widthsLE_leanVmProgram` of `LeanVM.Protocol.Rpm.Cost`, which that cone imports.
-/

@[expose] public section

namespace LeanVM.Privacy.Widths

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Sound

/-- Every commitment of a program has width at most `W`. -/
def WidthsLE (W : ℕ) {α : Type} : VerifierProgram α → Prop
  | .ret _ => True
  | .fail => True
  | .read k => ∀ x, WidthsLE W (k x)
  | .sample k => ∀ x, WidthsLE W (k x)
  | .grind _ k => WidthsLE W k
  | .commit _ w _ k => w ≤ W ∧ WidthsLE W k
  | .query _ _ k => ∀ rows, WidthsLE W (k rows)

namespace WidthsLE

variable {W : ℕ} {α β : Type}

/-- **Sequencing**: the widths of both parts. -/
theorem bind {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : WidthsLE W p)
    (hf : ∀ a, WidthsLE W (f a)) : WidthsLE W (p.bind f) := by
  induction p with
  | ret a => exact hf a
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (hp x)
  | sample k ih => exact fun x ↦ ih x (hp x)
  | grind b k ih => exact ih hp
  | commit ht w r k ih => exact ⟨hp.1, ih hp.2⟩
  | query i ps k ih => exact fun rows ↦ ih rows (hp rows)

/-- Sequencing in `do` notation. -/
theorem seq {p : VerifierProgram α} {f : α → VerifierProgram β} (hp : WidthsLE W p)
    (hf : ∀ a, WidthsLE W (f a)) : WidthsLE W (p >>= f) :=
  bind hp hf

/-- A program without commitments. -/
theorem of_moves {g : ℕ → Prop} {Q G : α → Prop} {p : VerifierProgram α}
    (h : Moves g False Q G p) : WidthsLE W p := by
  induction p with
  | ret a => trivial
  | fail => trivial
  | read k ih => exact fun x ↦ ih x (h x)
  | sample k ih => exact fun x ↦ ih x (h x)
  | grind b k ih => exact ih h.2.2
  | commit ht w r k ih => exact h.1.elim
  | query i ps k ih => exact fun rows ↦ ih rows (h rows)

/-- A failure commits nothing. -/
theorem fail : WidthsLE W (VerifierProgram.fail : VerifierProgram α) := trivial

/-- A commitment of width at most `W`. -/
theorem commitP {ht w r : ℕ} (hw : w ≤ W) :
    WidthsLE W (VerifierProgram.readCommitment ht w r) := ⟨hw, trivial⟩

/-- A pure step that may fail, then a continuation at its value. -/
theorem liftOption_seq {o : Option α} {f : α → VerifierProgram β}
    (hf : ∀ a, o = some a → WidthsLE W (f a)) : WidthsLE W (liftOption o >>= f) := by
  cases o with
  | none => trivial
  | some a => exact hf a rfl

/-- **Along a history**: a commitment the program reaches after any history has width at most
`W`. -/
theorem commit_after {p : VerifierProgram α} (hp : WidthsLE W p) :
    ∀ (h : List Ev) (ht w r : ℕ) (k : VerifierProgram α),
      p.after h = some (.commit ht w r k) → w ≤ W := by
  induction p with
  | ret a | fail =>
    intro h ht w r k hk
    rcases h with _ | ⟨e, h⟩
    · cases hk
    · cases e <;> cases hk
  | read k ih | sample k ih =>
    intro h ht w r k' hk
    rcases h with _ | ⟨e, h⟩
    · cases hk
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hk
      exact ih _ (hp _) h ht w r k' hk
  | query i ps k ih =>
    intro h ht w r k' hk
    rcases h with _ | ⟨e, h⟩
    · cases hk
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hk
      exact ih _ (hp _) h ht w r k' hk
  | grind b k ih =>
    intro h ht w r k' hk
    rcases h with _ | ⟨e, h⟩
    · cases hk
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hk
      split at hk
      · exact ih hp h ht w r k' hk
      · cases hk
  | commit ht₀ w₀ r₀ k ih =>
    intro h ht w r k' hk
    rcases h with _ | ⟨e, h⟩
    · simp only [VerifierProgram.after, Option.some.injEq, VerifierProgram.commit.injEq] at hk
      exact hk.2.1 ▸ hp.1
    · cases e <;> simp only [VerifierProgram.after, reduceCtorEq] at hk
      split at hk
      · exact ih hp.2 h ht w r k' hk
      · cases hk

end WidthsLE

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

/-- The width bound of the leanVM verifier program's commitments: `3 · 2^6`, the three limbs of a
level's folded lanes. -/
def maxWidth : ℕ := 192

/-- A deeper level's leaves of at most `6` folded lanes fit the bound. -/
theorem three_pow_le {f : ℕ} (h : f ≤ 6) : 3 * 2 ^ f ≤ maxWidth := by
  have : 2 ^ f ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) h
  unfold maxWidth; omega

/-- The stack's leaves of at most `6` folded lanes fit the bound. -/
theorem pow_le {f : ℕ} (h : f ≤ 6) : 2 ^ f ≤ maxWidth := by
  have : 2 ^ f ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) h
  unfold maxWidth; omega

section Phases

attribute [local irreducible] WidthsLE Moves

/-- **The WHIR levels**: each non-final level commits the next level's folded lanes. -/
theorem widthsLE_whirLevels (logN laneFolds : ℕ) (evaluateBasis : List E → E) :
    ∀ (levels : List Whir.Level) (index : ℕ) (s : WhirState), (∀ l ∈ levels, l.fold ≤ 6) →
      WidthsLE maxWidth (whirLevels logN laneFolds evaluateBasis index levels s)
  | [], _, _, _ => by unfold whirLevels; exact WidthsLE.fail
  | [level], index, s, _ => by
    refine WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_sumcheck _ _ _))
      fun r ↦ ?_
    obtain ⟨alphas, claim⟩ := r
    exact WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True)
      (G := fun _ ↦ False) (Moves.readN _)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (Q := fun _ ↦ True) (G := fun _ ↦ True)
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_sampleQueriesAux _ _ _))
        fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (Q := fun _ ↦ True)
        (G := fun _ ↦ False) (Moves.queryP _ _)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
        (Moves.require _)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_sumcheck _ _ _)) fun r ↦ by
        obtain ⟨tail, claim⟩ := r
        exact WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) (Moves.require _)
  | level :: next :: rest, index, s, hf => by
    have hn : next.fold ≤ 6 := hf next (by simp)
    refine WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_sumcheck _ _ _))
      fun r ↦ ?_
    obtain ⟨alphas, claim⟩ := r
    exact WidthsLE.seq (WidthsLE.commitP (three_pow_le hn))
      fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
        (Moves.sampleN _)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
        Moves.readE) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (Q := fun _ ↦ True) (G := fun _ ↦ True)
        (Moves.grindP (g := fun _ ↦ True) fun _ ↦ trivial)) fun _ ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_sampleQueriesAux _ _ _))
        fun queries ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
        Moves.sampleE) fun lam ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (Q := fun _ ↦ True)
        (G := fun _ ↦ False) (Moves.queryP index queries)) fun words ↦
        widthsLE_whirLevels logN laneFolds evaluateBasis (next :: rest) (index + 1) _
          fun l hl ↦ hf l (List.mem_cons_of_mem _ hl)

/-- **WHIR**: the levels of the ladder of the stack and the rate. -/
theorem widthsLE_verifyWhir (logN logInvRate : ℕ) (target : E) (evaluateBasis : List E → E) :
    WidthsLE maxWidth (verifyWhir logN logInvRate target evaluateBasis) :=
  WidthsLE.liftOption_seq fun config hc ↦
    widthsLE_whirLevels logN _ evaluateBasis config 0 _ (ladder_folds _ _ _ hc)

/-- **The stack's commitment**: leaves of `2^ℓ_0` words. -/
theorem widthsLE_commitStack (logN logInvRate lanes : ℕ) :
    WidthsLE maxWidth (commitStack logN logInvRate lanes) :=
  WidthsLE.liftOption_seq fun config hc ↦ by
    cases config with
    | nil => exact WidthsLE.fail
    | cons level rest =>
      exact WidthsLE.commitP (pow_le (ladder_folds _ _ _ hc level (by simp)))

/-- The commitment's out-of-domain sample commits nothing. -/
theorem widthsLE_readOod (n : ℕ) : WidthsLE maxWidth (readOod n) :=
  WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
    (Moves.seq' (Moves.sampleN _) fun _ _ ↦ Moves.seq' Moves.readE fun _ _ ↦
      Moves.pure (Q := fun _ ↦ True) trivial)

/-- **`verify_execution`**: the stack's commitment and WHIR's; no other phase commits. -/
theorem widthsLE_verifyExecution (bytecode : List K) (publicInput : Digest256) :
    WidthsLE maxWidth (verifyExecution computedBytecodeValue bytecode publicInput) := by
  refine WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_readSizes bytecode))
    fun p ↦ ?_
  obtain ⟨layout, logInverseRate⟩ := p
  refine WidthsLE.seq (widthsLE_commitStack _ _ _) fun _ ↦
    WidthsLE.seq (widthsLE_readOod _) fun _ ↦
    WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_verifyBusBalance layout))
      fun bus ↦
      WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_tablePhase layout bus))
        fun _ ↦
        WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True)
          (moves_publicInputPhase layout publicInput)) fun _ ↦
          WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (moves_keccakPhase _ _))
            fun r ↦ ?_
  obtain ⟨keccakPoint, keccakSlices⟩ := r
  refine WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True)
    (moves_ringSwitch keccakPoint keccakSlices)) fun r ↦ ?_
  obtain ⟨ringTarget, ringWeight⟩ := r
  dsimp only
  refine WidthsLE.seq ?_ fun _ ↦
    WidthsLE.of_moves (g := fun _ ↦ True) (moves_computedBytecodeValue _ _ _)
  rw [verifyStackedOpening_nf]
  exact WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False)
    (Moves.require _)) fun _ ↦
    WidthsLE.seq (WidthsLE.of_moves (g := fun _ ↦ True) (G := fun _ ↦ False) Moves.sampleE)
      fun _ ↦ widthsLE_verifyWhir _ _ _ _

end Phases

/-- **Every commitment of the leanVM verifier program has width at most `192`.** -/
theorem widthsLE_leanVmProgram (bytecode : List K) (publicInput : Digest256) :
    WidthsLE maxWidth (leanVmVerifierProgram bytecode publicInput) :=
  WidthsLE.seq (widthsLE_verifyExecution bytecode publicInput) fun _ ↦ trivial

end LeanVM.Privacy.Widths

end
