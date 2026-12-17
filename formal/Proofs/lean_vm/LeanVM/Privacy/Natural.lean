module

public import Common.MonadMorphism
public import Spec.Prover.Prove
public import Spec.LeanVm

/-!
# The prover and the verifier through a monad morphism

The specification writes its honest prover (`LeanVM.Prover.prove`) and its verifier
(`leanVmVerifier`) once, over a permutation `F : KeccakState → m KeccakState` in any monad
`m`. A monad morphism `φ : m → n` (`φ (pure a) = pure a`, `φ (x >>= f) = φ x >>= φ ∘ f`)
sends each of them over `F` to the same definition over `φ ∘ F` (`prove_natural`,
`leanVmVerifier_natural`). Lean has no parametricity theorem, so each combinator gets its
own lemma, by induction where it recurses: the sponge (`duplex`, `absorb`, `squeeze`,
`absorbNonce`), the seed, the nonce search, the Merkle trees, the run of a script
(`runFrom`), the openings (`climbLevels`, `openWith`) and the verifier's run (`run`).
Keccak-256, `map` and `List.mapM` are `Common.MonadMorphism`'s.

`LeanVM.Guest.Batch` proves the sponge's three lemmas for the batching; they are proved
again here so that this module does not import the guest's model.
-/

@[expose] public section

namespace LeanVM.Privacy.Natural

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

variable {m n : Type → Type} [Monad m] [Monad n]
  (φ : ∀ {α}, m α → n α) (hpure : ∀ {α} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (F : KeccakState → m KeccakState)

/-! ## The sponge and the nonce search -/

include hpure hbind in
/-- One duplex permutation through a monad morphism. -/
theorem duplex_natural (sp : Sponge) : φ (duplex F sp) = duplex (fun x ↦ φ (F x)) sp := by
  simp only [duplex, hbind, hpure]

include hpure hbind in
/-- Absorbing a scalar through a monad morphism. -/
theorem absorb_natural (sp : Sponge) (x : E) (t : Nat) :
    φ (absorb F sp x t) = absorb (fun x ↦ φ (F x)) sp x t := by
  unfold absorb
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

include hpure hbind in
/-- Squeezing a challenge through a monad morphism. -/
theorem squeeze_natural (sp : Sponge) :
    φ (squeeze F sp) = squeeze (fun x ↦ φ (F x)) sp := by
  unfold squeeze
  split <;> simp only [hbind, hpure, duplex_natural φ hpure hbind]

include hpure hbind in
/-- Absorbing a nonce through a monad morphism. -/
theorem absorbNonce_natural (sp : Sponge) (x : E) :
    φ (absorbNonce F sp x) = absorbNonce (fun x ↦ φ (F x)) sp x := by
  simp only [absorbNonce, hbind, hpure, absorb_natural φ hpure hbind,
    duplex_natural φ hpure hbind]

include hpure hbind in
/-- The sponge's seed through a monad morphism. -/
theorem spongeSeedWith_natural (bytecode : List K) (publicInput : Digest256) :
    φ (spongeSeedWith F bytecode publicInput) =
      spongeSeedWith (fun x ↦ φ (F x)) bytecode publicInput := by
  simp only [spongeSeedWith, fiatShamirIvWith, hbind, keccak256With_natural φ hpure hbind]

include hpure hbind in
/-- The nonce search through a monad morphism. -/
theorem searchM_natural (bits : Nat) (sp : Sponge) : ∀ (k count : Nat),
    φ (searchM F bits sp k count) = searchM (fun x ↦ φ (F x)) bits sp k count
  | _, 0 => hpure none
  | k, count + 1 => by
    simp only [searchM, hbind, absorbNonce_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · exact searchM_natural bits sp (k + 1) count

/-! ## Arrays -/

variable [LawfulMonad m] [LawfulMonad n]

include hpure hbind in
/-- `Array.mapM` through a monad morphism. -/
theorem arrayMapM_natural {α β : Type} (f : α → m β) (xs : Array α) :
    φ (xs.mapM f) = xs.mapM fun a ↦ φ (f a) := by
  rw [Array.mapM_eq_mapM_toList, Array.mapM_eq_mapM_toList,
    HashSig.OverPermutation.map_natural φ hpure hbind,
    HashSig.OverPermutation.mapM_natural φ hpure hbind]

/-! ## The prover -/

include hpure hbind in
/-- A Merkle tree through a monad morphism. -/
theorem buildTreeM_natural (height : Nat) (word : Word) :
    φ (buildTreeM F height word) = buildTreeM (fun x ↦ φ (F x)) height word := by
  have levels : ∀ (k : Nat) (level : Array Digest256),
      φ (levelsM F k level) = levelsM (fun x ↦ φ (F x)) k level := by
    intro k
    induction k with
    | zero => intro level; exact hpure _
    | succ k ih =>
      intro level
      simp only [levelsM, parentsM, hbind, hpure, ih,
        arrayMapM_natural φ hpure hbind, keccak256With_natural φ hpure hbind]
  simp only [buildTreeM, leafDigestsM, hbind, hpure, levels,
    arrayMapM_natural φ hpure hbind, keccak256With_natural φ hpure hbind]

include hpure hbind in
/-- A script's run against a program through a monad morphism. -/
theorem runFrom_natural (fuel : Nat) {α β : Type} (P : VerifierProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List (Tree × Nat)),
      φ (runFrom F fuel P S sp cs) = runFrom (fun x ↦ φ (F x)) fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; exact hpure _
  | fail => intro S sp cs; exact hpure _
  | read k ih =>
    intro S sp cs
    simp only [runFrom, hbind, hpure, absorb_natural φ hpure hbind, ih]
  | sample k ih =>
    intro S sp cs
    simp only [runFrom, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro S sp cs
    simp only [runFrom, findNonceM, hbind, searchM_natural φ hpure hbind]
    refine bind_congr fun o ↦ ?_
    cases o with
    | none => exact hpure _
    | some x => simp only [hbind, hpure, absorbNonce_natural φ hpure hbind, ih]
  | commit ht w row k ih =>
    intro S sp cs
    simp only [runFrom, hbind, hpure, buildTreeM_natural φ hpure hbind,
      absorb_natural φ hpure hbind, ih]
  | query i ps k ih =>
    intro S sp cs
    simp only [runFrom]
    split
    · exact hpure _
    · simp only [hbind, hpure, ih]

include hpure hbind in
/-- **The honest prover through a monad morphism** is the honest prover over `φ ∘ F`. -/
theorem prove_natural (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (ρ fuel : Nat) :
    φ (prove F prog input t ρ fuel) = prove (fun x ↦ φ (F x)) prog input t ρ fuel := by
  unfold prove
  split
  · exact hpure _
  · split
    · simp only [runScript, hbind, spongeSeedWith_natural φ hpure hbind,
        runFrom_natural φ hpure hbind]
    · exact hpure _

/-! ## The verifier -/

include hpure hbind in
/-- Climbing the levels of an opening through a monad morphism. -/
theorem climbLevels_natural : ∀ (height : Nat) (nodes : List (Nat × Digest256)) (bytes : Bytes),
    φ (climbLevels F height nodes bytes) = climbLevels (fun x ↦ φ (F x)) height nodes bytes
  | 0, _, _ => hpure _
  | height + 1, nodes, bytes => by
    simp only [climbLevels]
    split
    · exact hpure _
    · simp only [hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
        keccak256With_natural φ hpure hbind, climbLevels_natural height]
      refine bind_congr fun up ↦ bind_congr fun r ↦ ?_
      split <;> exact hpure _

include hpure hbind in
/-- Opening a commitment through a monad morphism. -/
theorem openWith_natural (root : Digest256) (height width row : Nat) (ps : List Nat)
    (bytes : Bytes) :
    φ (openWith F root height width row ps bytes) =
      openWith (fun x ↦ φ (F x)) root height width row ps bytes := by
  unfold openWith
  dsimp only
  split
  · exact hpure _
  · simp only [hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
      keccak256With_natural φ hpure hbind, climbLevels_natural φ hpure hbind]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    split
    · exact hpure _
    · split <;> exact hpure _

include hpure hbind in
/-- The verifier's run of a program through a monad morphism. -/
theorem run_natural {α : Type} (P : VerifierProgram α) : ∀ s : VerifierProgramState,
    φ (Compile.run F P s) = Compile.run (fun x ↦ φ (F x)) P s := by
  induction P with
  | ret a => intro s; exact hpure _
  | fail => intro s; exact hpure _
  | read k ih =>
    intro s
    simp only [Compile.run]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | sample k ih =>
    intro s
    simp only [Compile.run, hbind, squeeze_natural φ hpure hbind, ih]
  | grind bits k ih =>
    intro s
    simp only [Compile.run]
    split
    · simp only [hbind, absorbNonce_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      split <;> simp only [hpure, ih]
    · exact hpure _
  | commit height width row k ih =>
    intro s
    simp only [Compile.run]
    split
    · simp only [hbind, absorb_natural φ hpure hbind, ih]
    · exact hpure _
  | query i ps k ih =>
    intro s
    simp only [Compile.run]
    split
    · simp only [hbind, openWith_natural φ hpure hbind]
      refine bind_congr fun o ↦ ?_
      split
      · exact ih _ _
      · exact hpure _
    · exact hpure _

include hpure hbind in
/-- **The verifier through a monad morphism** is the verifier over `φ ∘ F`. -/
theorem leanVmVerifier_natural (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) :
    φ (leanVmVerifier F prog input proof) =
      leanVmVerifier (fun x ↦ φ (F x)) prog input proof := by
  simp only [leanVmVerifier, verifyWith, runProof, hbind, spongeSeedWith_natural φ hpure hbind,
    run_natural φ hpure hbind]
  refine bind_congr fun seed ↦ bind_congr fun o ↦ ?_
  split <;> exact hpure _

end LeanVM.Privacy.Natural

end
