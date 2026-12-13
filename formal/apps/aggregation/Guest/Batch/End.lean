module

public import Guest.Batch.Transcript
public import Zkvm.ExperimentRpm
public import HashSignatures.SchemeNaturality

/-!
# The batching's end statement in the statement's model

`BatchingSound` (`Statement/LeanVmGuest.lean`) is over the statement's model;
`batchingSound_holds_vcv` proves its VCVio form (`BatchingSoundVcv`, `Transcript.lean`). The
batching is written for any monad and commutes with any monad morphism (`batchWith_natural`), so the
statement's game read in VCVio is VCVio's game of the adversary read in VCVio
(`toOracleComp_batchingGame`), and `batchingSound_iff_vcv` follows from `Rpm.Pr_run_le_iff`,
`Rpm.forall_toOracleComp` and `Rpm.queryCostAtMost_permutationCallCost_iff`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanVM.Guest.Batch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node
open Common Common.Parameters
open Common.Transcript

/-! ## The batching through a monad morphism -/

section Map

variable {m n : Type → Type} [Monad m] [Monad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (F : KeccakState → m KeccakState)

include hpure hbind in
theorem duplex_natural (sp : Sponge) :
    φ (Common.Transcript.duplex F sp) = Common.Transcript.duplex (fun x ↦ φ (F x)) sp := by
  simp only [Common.Transcript.duplex, hbind, hpure]

include hpure hbind in
theorem absorb_natural (sp : Sponge) (x : E) (t : ℕ) :
    φ (Common.Transcript.absorb F sp x t) = Common.Transcript.absorb (fun x ↦ φ (F x)) sp x t := by
  unfold Common.Transcript.absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

include hpure hbind in
theorem squeeze_natural (sp : Sponge) :
    φ (Common.Transcript.squeeze F sp) = Common.Transcript.squeeze (fun x ↦ φ (F x)) sp := by
  unfold Common.Transcript.squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

include hpure hbind in
theorem absorbNonce_natural (sp : Sponge) (nonce : E) :
    φ (Common.Transcript.absorbNonce F sp nonce) = Common.Transcript.absorbNonce (fun x ↦ φ (F x)) sp nonce := by
  simp only [Common.Transcript.absorbNonce, hbind, hpure, absorb_natural φ hpure hbind,
    duplex_natural φ hpure hbind]

include hpure hbind in
theorem absorbAll_natural [LawfulMonad m] : ∀ (sp : Sponge) (xs : List E),
    φ (absorbAll F sp xs) = absorbAll (fun x ↦ φ (F x)) sp xs
  | sp, [] => hpure sp
  | sp, x :: xs => by
    simp only [absorbAll, hbind, absorb_natural φ hpure hbind]
    exact bind_congr fun sp' ↦ absorbAll_natural sp' xs

include hpure hbind in
theorem batchRounds_natural [LawfulMonad m] [LawfulMonad n] :
    ∀ (claim : E) (msgs : List (E × E)) (sp : Sponge),
      φ ((batchRounds F claim msgs).run sp) = (batchRounds (fun x ↦ φ (F x)) claim msgs).run sp
  | claim, [], sp => hpure _
  | claim, (g1, gInf) :: rest, sp => by
    simp only [batchRounds, StateT.run_bind, observe_run, sample_run', bind_map_left, hbind,
      absorb_natural φ hpure hbind, squeeze_natural φ hpure hbind]
    refine bind_congr fun sp1 ↦ bind_congr fun sp2 ↦ bind_congr fun p ↦ ?_
    rw [batchRounds_natural _ rest p.2]
    refine bind_congr fun q ↦ ?_
    obtain ⟨⟨rs, final⟩, sp3⟩ := q
    exact hpure _

include hpure hbind in
theorem batchWith_go_natural [LawfulMonad m] [LawfulMonad n] (cs : List ChildClaims)
    (h : BatchingHints) (sp : Sponge) :
    φ ((batchWith.go F cs h).run sp) = (batchWith.go (fun x ↦ φ (F x)) cs h).run sp := by
  simp only [batchWith.go, StateT.run_bind, forIn_observe, forIn_children, bind_map_left, hbind,
    absorbAll_natural φ hpure hbind]
  refine bind_congr fun sp1 ↦ bind_congr fun sp2 ↦ ?_
  simp only [grind_run', HashSig.OverPermutation.map_natural φ hpure hbind,
    absorbNonce_natural φ hpure hbind, bind_map_left]
  refine bind_congr fun p ↦ ?_
  split
  · simp only [StateT.run_bind, sample_run', hbind, squeeze_natural φ hpure hbind]
    refine bind_congr fun q ↦ ?_
    simp only [batchRounds_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    obtain ⟨⟨rs, final⟩, sp3⟩ := r
    dsimp only
    split <;> exact hpure _
  · exact hpure _

include hpure hbind in
/-- **The batching through a monad morphism** `φ` is the batching over `φ ∘ F`. -/
theorem batchWith_natural [LawfulMonad m] [LawfulMonad n] (vars : ℕ) (cs : List ChildClaims)
    (h : BatchingHints) :
    φ (batchWith F vars cs h) = batchWith (fun x ↦ φ (F x)) vars cs h := by
  unfold batchWith
  split
  · simp only [hbind, keccak256With_natural φ hpure hbind, StateT.run'_eq,
      HashSig.OverPermutation.map_natural φ hpure hbind, batchWith_go_natural φ hpure hbind]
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
    batchWith_natural (fun x ↦ Rpm.toOracleComp x) Rpm.toOracleComp_pure Rpm.toOracleComp_bind,
    Rpm.toOracleComp_queryPermutation]

/-- **`BatchingSound` is its VCVio form.** -/
theorem batchingSound_iff_vcv : BatchingSound ↔ BatchingSoundVcv := by
  rw [BatchingSoundVcv, ← Rpm.forall_toOracleComp]
  refine forall_congr' fun A ↦ forall_congr' fun Q ↦ ?_
  rw [Rpm.queryCostAtMost_permutationCallCost_iff, Rpm.Pr_run_le_iff _ _ (by positivity),
    toOracleComp_batchingGame, Rpm.ofReal_bound_five Q 9 9 125 256]

/-- **`BatchingSound`**: `batchingSound_holds_vcv` read in the statement's model. -/
theorem batchingSound_holds : BatchingSound := batchingSound_iff_vcv.2 batchingSound_holds_vcv

end LeanVM.Guest.Batch

end
