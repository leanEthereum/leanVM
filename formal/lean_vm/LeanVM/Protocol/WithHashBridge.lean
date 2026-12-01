/-
  LeanVM.Protocol.WithHashBridge

  The statement's verifier and honest prover, over a permutation `F` alone, are the proofs' forms
  with a hash of their own (`LeanVM.Protocol.WithHash`) at the hash Keccak-256 over `F`.
-/

module

public import LeanVM.Protocol.WithHash

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4 keccak256ToLanesWith keccak256ToLanes)

/-!
# The verifier and the prover over a permutation are the forms with a hash

The statement's compiled verifier hashes with EthLib's Keccak-256 over the permutation it is given
(`keccak256ToLanesWith F`); the proofs' forms take the hash `H` beside the permutation. With
`H = keccak256ToLanesWith F` they are the statement's, by induction on the program for the runs
(`run_eq_withHash`, `runFrom_eq_withHash`) and on the path or the list for the openings
(`climb_eq_withHash`, `openAll_eq_withHash`); with Keccak-f[1600] in `Id`, the deployed definitions
(`verifyDeferred_eq_withHash`, …).
-/

@[expose] public section

namespace LeanVM.Protocol

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash

namespace Compile

/-- Keccak-256 over Keccak-f[1600] in `Id` is EthLib's `keccak256ToLanes`. -/
theorem keccak256ToLanesWith_keccakF (msg : ByteArray) :
    keccak256ToLanesWith (m := Id) keccakF msg = keccak256ToLanes msg :=
  rfl

section Run

variable {m : Type → Type} [Monad m] (F : State → m State)

theorem climb_eq_withHash (path : List Lanes4) : ∀ (node : Lanes4) (q : ℕ),
    climb F node q path = climbWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) node q path := by
  induction path with
  | nil => intro node q; rfl
  | cons s ss ih => intro node q; simp only [climb, climbWithHash, ih, Vector.toArray_toList]

theorem openOne_eq_withHash (root : Lanes4) (height width q : ℕ) (o : Opening) :
    openOne F root height width q o = openOneWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) root height width q o := by
  simp only [openOne, openOneWithHash, climb_eq_withHash]

theorem openAll_eq_withHash (root : Lanes4) (height width : ℕ) (ps : List ℕ) :
    ∀ os : List Opening,
      openAll F root height width ps os = openAllWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) root height width ps os := by
  induction ps with
  | nil => intro os; rfl
  | cons q qs ih =>
    intro os
    cases os with
    | nil => rfl
    | cons o os => simp only [openAll, openAllWithHash, openOne_eq_withHash, ih]

theorem openPhase_eq_withHash (root : Lanes4) (height width : ℕ) (ps : List ℕ)
    (phase : List Opening) :
    openPhase F root height width ps phase =
      openPhaseWithHash
          (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) root height width ps phase := by
  simp only [openPhase, openPhaseWithHash, openAll_eq_withHash]; rfl

theorem run_eq_withHash {α : Type} (P : VerifierProgram α) : ∀ s : VerifierProgramState,
    run F P s = runWithHash (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F P s := by
  induction P with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | sample k ih => intro s; simp only [run, runWithHash, ih]
  | grind bits k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | commit height width k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | query i ps k ih => intro s; simp only [run, runWithHash, ih, openPhase_eq_withHash]; rfl

theorem runProof_eq_withHash (P : VerifierProgram Bool) (seed : State) (π : Proof) :
    runProof F P seed π = runProofWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F P seed π := by
  simp only [runProof, runProofWithHash, run_eq_withHash]; rfl

end Run

/-- The run with every permutation answered by the zero state is the run with every hash answered
by `default` and every permutation by the zero state. -/
theorem runPure_eq_withHash {α : Type} (P : VerifierProgram α) (s : VerifierProgramState) :
    runPure P s =
      Id.run (runWithHash (m := Id) (fun _ ↦ default) (fun _ ↦ State.zero) P s) := by
  -- Keccak-256 over the permutation that answers the zero state is the zero digest: its last
  -- block's permutation answers it.
  have : (fun b : List UInt8 ↦ keccak256ToLanesWith (m := Id) (fun _ ↦ State.zero) ⟨b.toArray⟩) =
      fun _ ↦ default := rfl
  simp only [runPure, run_eq_withHash, this]

end Compile

namespace Verifier

open Compile

section Hash

variable {m : Type → Type} [Monad m] (F : State → m State)

theorem seedWith_eq_withHash (bytecode : List K) (publicInput : Lanes4) :
    spongeSeedWith F bytecode publicInput = seedWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F bytecode
        publicInput := rfl

theorem verifyWith_eq_withHash (bytecode : List K) (publicInput : Lanes4) (π : Proof) :
    verifyWith F bytecode publicInput π =
      verifyWithHash (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F bytecode publicInput π := by
  simp only [verifyWith, verifyWithHash, seedWith_eq_withHash, runProof_eq_withHash]

theorem verifyDeferredWith_eq_withHash (bytecode : List K) (iv publicInput : Lanes4)
    (c : BytecodeClaim)
    (π : Proof) :
    verifyDeferredWith F bytecode iv publicInput c π =
      verifyDeferredWithHash
          (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F bytecode iv publicInput c π := by
  simp only [verifyDeferredWith, verifyDeferredWithHash, runProof_eq_withHash]

end Hash

/-- The deployed deferring verifier is the form with Keccak-256 and Keccak-f[1600]. -/
theorem verifyDeferred_eq_withHash (bytecode : List K) (iv publicInput : Lanes4) (c : BytecodeClaim)
    (π : Proof) :
    verifyDeferred bytecode iv publicInput c π =
      Id.run (verifyDeferredWithHash (m := Id) (fun b ↦ keccak256ToLanes ⟨b.toArray⟩) keccakF
          bytecode iv publicInput c π) := by
  rw [verifyDeferred, verifyDeferredWith_eq_withHash]
  rfl

end Verifier

end LeanVM.Protocol

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

theorem verifier_eq_withHash {m : Type → Type} [Monad m] (F : State → m State)
    (prog : LeanIsaProgram)
    (input : PublicInput) (proof : Proof) :
    leanVmVerifier F prog input proof = verifierWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F prog input proof := by
  simp only [leanVmVerifier, verifierWithHash, verifyWith_eq_withHash]

namespace Prover

section Monadic

variable {m : Type → Type} [Monad m] (F : State → m State)

theorem leafDigestsM_eq_withHash (height : ℕ) (word : Word) :
    leafDigestsM F height word = leafDigestsWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) height word := rfl

theorem parentsM_eq_withHash (level : Array Lanes4) (n : ℕ) :
    parentsM F level n = parentsWithHash (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) level n := by
  simp only [parentsM, parentsWithHash, Vector.toArray_toList]

theorem levelsM_eq_withHash (k : ℕ) : ∀ level : Array Lanes4,
    levelsM F k level = levelsWithHash (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) k level := by
  induction k with
  | zero => intro level; rfl
  | succ k ih => intro level; simp only [levelsM, levelsWithHash, parentsM_eq_withHash, ih]

theorem buildTreeM_eq_withHash (height : ℕ) (word : Word) :
    buildTreeM F height word = buildTreeWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) height word := by
  simp only [buildTreeM, buildTreeWithHash, leafDigestsM_eq_withHash, levelsM_eq_withHash]

theorem runFrom_eq_withHash (fuel : ℕ) {α β : Type} (P : VerifierProgram α) :
    ∀ (S : Option (Script β)) (sp : Sponge) (cs : List Tree),
      runFrom F fuel P S sp cs = runFromWithHash
          (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F fuel P S sp cs := by
  induction P with
  | ret a => intro S sp cs; rfl
  | fail => intro S sp cs; rfl
  | read k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]
  | sample k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]
  | grind bits k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]; rfl
  | commit ht w k ih =>
    intro S sp cs; simp only [runFrom, runFromWithHash, ih, buildTreeM_eq_withHash]
  | query i ps k ih => intro S sp cs; simp only [runFrom, runFromWithHash, ih]; rfl

end Monadic

theorem runScript_eq_withHash {m : Type → Type} [Monad m] (F : State → m State)
    (P : VerifierProgram Bool)
    {β : Type} (S : Script β) (seed : State) (fuel : ℕ) :
    runScript F P S seed fuel = runScriptWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F P S seed fuel := by
  simp only [runScript, runScriptWithHash, runFrom_eq_withHash]

theorem prove_eq_withHash {m : Type → Type} [Monad m] (F : State → m State)
    (prog : LeanIsaProgram)
    (input : PublicInput) (t : Execution prog) (ρ fuel : ℕ) :
    prove F prog input t ρ fuel = proveWithHash
        (fun b ↦ keccak256ToLanesWith F ⟨b.toArray⟩) F prog input t ρ fuel := by
  simp only [prove, proveWithHash, seedWith_eq_withHash, runScript_eq_withHash]; rfl

end Prover

end LeanVM

end
