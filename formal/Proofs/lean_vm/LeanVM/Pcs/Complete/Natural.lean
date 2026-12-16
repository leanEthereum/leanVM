module

public import LeanVM.Pcs.Complete.WithHash
public import LeanVM.Protocol.OpenWithHash
public import Common.MonadMorphism

/-!
# leanPCS with a hash of its own, through a monad morphism

A monad morphism `φ` (`φ (pure a) = pure a`, `φ (x >>= f) = φ x >>= φ ∘ f`) commutes with each
form of `WithHash.lean`: the form over `H` and `F`, mapped by `φ`, is the form over `φ ∘ H` and
`φ ∘ F`. Running a computation over the two calls with any implementation (`simulateQ`) is such a
morphism, so the computation is the form at the implementation's answers.
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script Tree findNonceM buildTreeWithHash)
open LeanPcs.Prover (LaneRandomness SwitchRandomness Committed)

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

include hpure hbind

omit [LawfulMonad m] [LawfulMonad n] in
theorem duplex_natural (sp : Sponge) :
    φ (duplex F sp) = duplex (fun x ↦ φ (F x)) sp := by
  simp only [duplex, hbind, hpure]

omit [LawfulMonad m] [LawfulMonad n] in
theorem absorb_natural (sp : Sponge) (x : E) (t : Nat) :
    φ (absorb F sp x t) = absorb (fun x ↦ φ (F x)) sp x t := by
  unfold absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem squeeze_natural (sp : Sponge) :
    φ (squeeze F sp) = squeeze (fun x ↦ φ (F x)) sp := by
  unfold squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem absorbNonce_natural (sp : Sponge) (x : E) :
    φ (absorbNonce F sp x) = absorbNonce (fun x ↦ φ (F x)) sp x := by
  simp only [absorbNonce, hbind, hpure, absorb_natural φ hpure hbind, duplex_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] in
theorem searchM_natural (bits : Nat) (sp : Sponge) : ∀ (start count : Nat),
    φ (LeanVM.Prover.searchM F bits sp start count) =
      LeanVM.Prover.searchM (fun x ↦ φ (F x)) bits sp start count
  | _, 0 => hpure _
  | start, count + 1 => by
    simp only [LeanVM.Prover.searchM, hbind, absorbNonce_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · exact searchM_natural bits sp (start + 1) count

omit [LawfulMonad m] [LawfulMonad n] in
theorem findNonceM_natural (bits : Nat) (sp : Sponge) (fuel : Nat) :
    φ (findNonceM F bits sp fuel) = findNonceM (fun x ↦ φ (F x)) bits sp fuel :=
  searchM_natural φ hpure hbind F bits sp 0 fuel

theorem arrayMapM_natural {α β : Type} (f : α → m β) (arr : Array α) :
    φ (arr.mapM f) = arr.mapM fun a ↦ φ (f a) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
    HashSig.OverPermutation.map_natural φ hpure hbind,
    HashSig.OverPermutation.mapM_natural φ hpure hbind]

theorem levelsWithHash_natural : ∀ (k : Nat) (level : Array Digest256),
    φ (LeanVM.Prover.levelsWithHash H k level) =
      LeanVM.Prover.levelsWithHash (fun x ↦ φ (H x)) k level
  | 0, level => hpure _
  | k + 1, level => by
    simp only [LeanVM.Prover.levelsWithHash, LeanVM.Prover.parentsWithHash, hbind, hpure,
      arrayMapM_natural φ hpure hbind, levelsWithHash_natural k]

theorem buildTreeWithHash_natural (height : Nat) (word : Word) :
    φ (buildTreeWithHash H height word) = buildTreeWithHash (fun x ↦ φ (H x)) height word := by
  simp only [buildTreeWithHash, LeanVM.Prover.leafDigestsWithHash, hbind, hpure,
    arrayMapM_natural φ hpure hbind, levelsWithHash_natural φ hpure hbind]

theorem openWithHash_natural (root : Digest256) (height width row : Nat)
    (complete : Nat → List K → List K) (ps : List Nat) (bytes : Bytes) :
    φ (openWithHash H root height width row complete ps bytes) =
      openWithHash (fun x ↦ φ (H x)) root height width row complete ps bytes := by
  dsimp only [openWithHash]
  split
  · exact hpure _
  · simp only [hbind, HashSig.OverPermutation.mapM_natural φ hpure hbind, hpure,
      climbLevelsWithHash_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

theorem runWithHash_natural {A : Type} (P : PcsProgram A) : ∀ s : VerifierProgramState,
    φ (runWithHash H F P s) = runWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) P s := by
  induction P with
  | ret a => intro s; exact hpure _
  | fail => intro s; exact hpure _
  | read k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | sample k ih =>
    intro s
    simp only [runWithHash, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [hbind, absorbNonce_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _
      · exact hpure _
    · exact hpure _
  | commit height width row k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | query i ps c k ih =>
    intro s
    simp only [runWithHash]
    split
    · simp only [hbind, openWithHash_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih _ _
      · exact hpure _
    · exact hpure _

theorem oodPointsWithHash_natural (shape : Shape) (root : Digest256) :
    φ (oodPointsWithHash H shape root) = oodPointsWithHash (fun x ↦ φ (H x)) shape root := by
  simp only [oodPointsWithHash, hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind]

omit [LawfulMonad m] [LawfulMonad n] hpure in
theorem claimSeedWithHash_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    φ (claimSeedWithHash H F shape commitment claim) =
      claimSeedWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) shape commitment claim := by
  simp only [claimSeedWithHash, hbind]

/-- **A monad morphism commutes with the verifier.** -/
theorem verifyWithHash_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    φ (verifyWithHash H F shape commitment claim proof) =
      verifyWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) shape commitment claim proof := by
  unfold verifyWithHash
  split
  · simp only [hbind, oodPointsWithHash_natural φ hpure hbind, claimSeedWithHash_natural φ hbind,
      runWithHash_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun r ↦ ?_
    split <;> exact hpure _
  · exact hpure _

theorem runFromWithHash_natural (fuel : Nat) {A B : Type} (P : PcsProgram A) :
    ∀ (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × Nat)),
      φ (runFromWithHash H F fuel P S sp cs) =
        runFromWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; exact hpure _
  | fail => intro S sp cs; exact hpure _
  | read k ih =>
    intro S sp cs
    simp only [runFromWithHash, hbind, hpure, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs
    simp only [runFromWithHash, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFromWithHash, hbind, findNonceM_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w row k ih =>
    intro S sp cs
    simp only [runFromWithHash, hbind, buildTreeWithHash_natural φ hpure hbind]
    refine bind_congr fun tree ↦ ?_
    simp only [hpure, absorb_natural φ hpure hbind, ih]
  | query i ps c k ih =>
    intro S sp cs
    simp only [runFromWithHash]
    split
    · exact hpure _
    · simp only [hbind, hpure, ih]

/-- **A monad morphism commutes with the commitment.** -/
theorem commitWithHash_natural (shape : Shape) (words : Vector K (2 ^ shape.n))
    (randomness : LaneRandomness K) :
    φ (commitWithHash H shape words randomness) =
      commitWithHash (fun x ↦ φ (H x)) shape words randomness := by
  unfold commitWithHash
  split
  · simp only [hbind, hpure, buildTreeWithHash_natural φ hpure hbind,
      oodPointsWithHash_natural φ hpure hbind]
  · exact hpure _

/-- **A monad morphism commutes with the opening.** -/
theorem proveWithHash_natural {shape : Shape} (committed : Committed shape)
    (point : Vector E shape.n) (coins : List SwitchRandomness) (fuel : Nat) :
    φ (proveWithHash H F committed point coins fuel) =
      proveWithHash (fun x ↦ φ (H x)) (fun x ↦ φ (F x)) committed point coins fuel := by
  unfold proveWithHash
  split
  · simp only [hbind, oodPointsWithHash_natural φ hpure hbind,
      claimSeedWithHash_natural φ hbind, runFromWithHash_natural φ hpure hbind]
    refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · simp only [hbind, runWithHash_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split <;> exact hpure _
  · exact hpure _

end Natural

end LeanPcs.Complete

end
