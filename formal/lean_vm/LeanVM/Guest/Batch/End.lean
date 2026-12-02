module

public import LeanVM.Guest.Batch.Transcript
public import LeanVM.Protocol.ExperimentRpm
public import Common.SchemeNaturality

/-!
# The batching's end statement in the statement's model

`BatchingSound` (`Statement/LeanVmGuest.lean`) takes an adversary of the statement's model
(`Rpm.RpmComp`), run by `Rpm.run`, with its bound in `Rat`; `batch_sound_holds` proves its VCVio form
(`BatchingSoundVcv`, `Guest/Batch/Transcript.lean`). The batching is written for any monad
(`batchWith`), and commutes with any monad morphism (`batchWith_map`), so the statement's game read
in VCVio is VCVio's game of the adversary read in VCVio (`toOracleComp_batchingGame`); the query
bound and the probability are VCVio's (`Rpm.queryCostAtMost_permutationCallCost_iff`,
`Rpm.Pr_run_le`). `batchingSound_holds` concludes.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

/-! ## The batching through a monad morphism -/

section Map

variable {m n : Type → Type} [Monad m] [Monad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (F : KeccakState → m KeccakState)

include hpure hbind in
theorem duplex_map (sp : Sponge) :
    φ (Compile.duplex F sp) = Compile.duplex (fun x ↦ φ (F x)) sp := by
  simp only [Compile.duplex, hbind, hpure]

include hpure hbind in
theorem absorb_map (sp : Sponge) (x : E) (t : ℕ) :
    φ (Compile.absorb F sp x t) = Compile.absorb (fun x ↦ φ (F x)) sp x t := by
  unfold Compile.absorb
  split <;> simp only [hbind, hpure, duplex_map φ hpure hbind]

include hpure hbind in
theorem squeeze_map (sp : Sponge) :
    φ (Compile.squeeze F sp) = Compile.squeeze (fun x ↦ φ (F x)) sp := by
  unfold Compile.squeeze
  split <;> simp only [hbind, hpure, duplex_map φ hpure hbind]

include hpure hbind in
theorem absorbNonce_map (sp : Sponge) (nonce : E) :
    φ (Compile.absorbNonce F sp nonce) = Compile.absorbNonce (fun x ↦ φ (F x)) sp nonce := by
  simp only [Compile.absorbNonce, hbind, hpure, absorb_map φ hpure hbind, duplex_map φ hpure hbind]

include hpure hbind in
theorem absorbAll_map [LawfulMonad m] : ∀ (sp : Sponge) (xs : List E),
    φ (absorbAll F sp xs) = absorbAll (fun x ↦ φ (F x)) sp xs
  | sp, [] => hpure sp
  | sp, x :: xs => by
    simp only [absorbAll, hbind, absorb_map φ hpure hbind]
    exact bind_congr fun sp' ↦ absorbAll_map sp' xs

include hpure hbind in
theorem batchRounds_map [LawfulMonad m] [LawfulMonad n] :
    ∀ (claim : E) (msgs : List (E × E)) (sp : Sponge),
      φ ((batchRounds F claim msgs).run sp) = (batchRounds (fun x ↦ φ (F x)) claim msgs).run sp
  | claim, [], sp => hpure _
  | claim, (g1, gInf) :: rest, sp => by
    simp only [batchRounds, StateT.run_bind, observe_run, sample_run', bind_map_left, hbind,
      absorb_map φ hpure hbind, squeeze_map φ hpure hbind]
    refine bind_congr fun sp1 ↦ bind_congr fun sp2 ↦ bind_congr fun p ↦ ?_
    rw [batchRounds_map _ rest p.2]
    refine bind_congr fun q ↦ ?_
    obtain ⟨⟨rs, final⟩, sp3⟩ := q
    exact hpure _

include hpure hbind in
theorem batchWith_go_map [LawfulMonad m] [LawfulMonad n] (cs : List ChildClaims)
    (h : BatchingHints) (sp : Sponge) :
    φ ((batchWith.go F cs h).run sp) = (batchWith.go (fun x ↦ φ (F x)) cs h).run sp := by
  simp only [batchWith.go, StateT.run_bind, forIn_observe, forIn_children, bind_map_left, hbind,
    absorbAll_map φ hpure hbind]
  refine bind_congr fun sp1 ↦ bind_congr fun sp2 ↦ ?_
  simp only [grind_run', HashSig.OverPermutation.map_natural φ hpure hbind, absorbNonce_map φ hpure hbind, bind_map_left]
  refine bind_congr fun p ↦ ?_
  split
  · simp only [StateT.run_bind, sample_run', hbind, squeeze_map φ hpure hbind]
    refine bind_congr fun q ↦ ?_
    simp only [batchRounds_map φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    obtain ⟨⟨rs, final⟩, sp3⟩ := r
    dsimp only
    split <;> exact hpure _
  · exact hpure _

include hpure hbind in
/-- **The batching through a monad morphism** `φ` is the batching over `φ ∘ F`. -/
theorem batchWith_map [LawfulMonad m] [LawfulMonad n] (vars : ℕ) (cs : List ChildClaims)
    (h : BatchingHints) :
    φ (batchWith F vars cs h) = batchWith (fun x ↦ φ (F x)) vars cs h := by
  unfold batchWith
  split
  · simp only [hbind, keccak256With_map φ hpure hbind, StateT.run'_eq, HashSig.OverPermutation.map_natural φ hpure hbind,
      batchWith_go_map φ hpure hbind]
  · exact hpure _

end Map

/-! ## The game read in VCVio -/

/-- **The statement's batching game, read in VCVio, is VCVio's game** of the adversary read in
VCVio. -/
theorem toOracleComp_batchingGame (A : BatchingAdversary) :
    Rpm.toOracleComp (batchingGame A) = batchingGameVcv (Rpm.toOracleComp A) := by
  unfold batchingGame batchingGameVcv
  rw [Rpm.toOracleComp_bind]
  refine bind_congr fun out ↦ ?_
  obtain ⟨cs, h⟩ := out
  simp only [Rpm.toOracleComp_bind, Rpm.toOracleComp_pure,
    batchWith_map (fun x ↦ Rpm.toOracleComp x) Rpm.toOracleComp_pure Rpm.toOracleComp_bind,
    Rpm.toOracleComp_queryPermutation]

/-- **`BatchingSound` from its VCVio form**, at the adversary read in VCVio. -/
theorem batchingSound_of_vcv (h : BatchingSoundVcv) : BatchingSound := by
  dsimp only [BatchingSound]
  intro A Q hQ
  rw [Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
  refine Rpm.Pr_run_le _ _ (by positivity) ?_
  rw [toOracleComp_batchingGame, (LeanVM.ofReal_bound Q 9 9 125 256).2]
  exact h _ Q hQ

/-- **`BatchingSound` is its VCVio form**, the same statement in the two models. -/
theorem batchingSound_iff_vcv : BatchingSound ↔ BatchingSoundVcv := by
  refine ⟨fun h A Q hQ ↦ ?_, batchingSound_of_vcv⟩
  classical
  obtain ⟨A, rfl⟩ := Rpm.exists_toOracleComp A
  rw [← Rpm.queryCostAtMost_permutationCallCost_iff] at hQ
  rw [← toOracleComp_batchingGame, ← Rpm.Pr_run, ← (LeanVM.ofReal_bound Q 9 9 125 256).2]
  exact ENNReal.ofReal_le_ofReal (by exact_mod_cast h A Q hQ)

/-- **`BatchingSound`**: `batch_sound_holds` for the adversary read in VCVio. -/
theorem batchingSound_holds : BatchingSound := batchingSound_of_vcv batch_sound_holds

end LeanVM.Guest.Batch

end
