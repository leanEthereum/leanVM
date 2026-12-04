/-
  Snark.Sponge.RunWithHash

  The compiled verifier with Keccak-256 a call of its own, beside the permutation: the run, the
  seed and the verifier with a hash `H` (`Snark.Sponge.WithHash` adds the honest prover and the
  experiments). Imported by the executables without the proofs.
-/

module

public import Spec.Common.Field
public import Spec.Common.Keccak
public import Spec.Iop.Verifier.Program



/-!
# The verifier with a hash of its own

Each definition here is the statement's with a hash `H : Bytes → m Digest256` beside the permutation
`F`, where the statement hashes with `keccak256With F`: the compiled verifier (`runWithHash`,
`runProofWithHash`) and its openings. An instance's verifiers and seed with the hash are in its
own project.
-/

open Iop Common.Transcript Common

@[expose] public section

namespace Snark

open Common.Parameters Common Common.KeccakHash

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- Climb a Merkle path from `node` at position `q`: at each level the position's low bit says
whether `node` is the left child. -/
def climbWithHash : Digest256 → ℕ → List Digest256 → m Digest256
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then H (digestBytes node ++ digestBytes s)
      else H (digestBytes s ++ digestBytes node)
    climbWithHash parent (q / 2) ss

/-- Check one opening against a root of the given shape at position `q`. -/
def openOneWithHash (root : Digest256) (height width q : ℕ) (o : Opening) : m Bool :=
  if o.leaf.length = width ∧ o.path.length = height then do
    let leafDigest ← H (o.leaf.flatMap K.toBytes)
    let top ← climbWithHash H leafDigest q o.path
    pure (decide (top.toList = root.toList))
  else pure false

/-- Open every position in order, consuming one opening each; the leaves, and the openings
left. -/
def openAllWithHash (root : Digest256) (height width : ℕ) :
    List ℕ → List Opening → m (Option (List (List K) × List Opening))
  | [], os => pure (some ([], os))
  | _ :: _, [] => pure none
  | q :: qs, o :: os => do
    if ← openOneWithHash H root height width q o then
      let rest ← openAllWithHash root height width qs os
      pure (rest.map fun r ↦ (o.leaf :: r.1, r.2))
    else pure none

/-- The root an opening's path climbs to from its leaf's digest, at its position. -/
def climbRootWithHash (o : Opening) : m Digest256 := do
  climbWithHash H (← H (o.leaf.flatMap K.toBytes)) o.leafIndex o.path

/-- Open one phase of a commitment of the given shape at `positions` (the statement's
`openPhase`): reject unless every leaf is `width` words and every
path `height` siblings, then unless the phase's positions are `positions`, in order, then unless
every path climbs to `root`, the first that does not ending the check. The leaves. -/
def openPhaseWithHash (root : Digest256) (height width : ℕ) (positions : List ℕ)
    (phase : List Opening) : m (Option (List (List K))) :=
  if (∀ opening ∈ phase, opening.leaf.length = width ∧ opening.path.length = height) ∧
      phase.map Opening.leafIndex = positions then do
    if ← phase.allM fun o ↦ return (← climbRootWithHash H o).toList = root.toList then
      pure (some (phase.map Opening.leaf))
    else pure none
  else pure none

/-- The compiled reading of a program: run it on the state, every challenge squeezed out of the
sponge and every opening authenticated; `none` on rejection. As the statement's `run`: what absorbs
rejects while a grind's challenge waits, and a proof of work absorbs its nonce and permutes
(`absorbNonce`). -/
def runWithHash {α : Type} : VerifierProgram α → VerifierProgramState → m (Option (α ×
    VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match s.stream, s.sponge.ground with
    | x :: xs, none => do
      let sp ← absorb F s.sponge x dsObserve
      runWithHash (k x) { s with sponge := sp, stream := xs }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sp) ← squeeze F s.sponge
    runWithHash (k c) { s with sponge := sp }
  | .grind bits k, s => match s.stream, s.sponge.ground with
    | n :: xs, none => do
      let (pow, sp) ← absorbNonce F s.sponge n
      if powOk bits pow then runWithHash k { s with sponge := sp, stream := xs } else pure none
    | _, _ => pure none
  | .commit height width k, s => match s.stream, s.sponge.ground with
    | x0 :: x1 :: xs, none => do
      let sp ← absorb F s.sponge x0 dsObserve
      let sp ← absorb F sp x1 dsObserve
      let roots := s.roots ++ [(digestFromHalves (x0, x1), height, width)]
      runWithHash k { s with sponge := sp, stream := xs, roots := roots }
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width), phase :: rest => do
      match ← openPhaseWithHash H root height width ps phase with
      | some rows => runWithHash (k rows) { s with openings := rest }
      | none => pure none
    | _, _ => pure none

/-- Run a program on a proof from a seed state, and accept when it returns `true` with the
stream and the openings fully consumed (`finish`, `transcript.rs`). -/
def runProofWithHash (P : VerifierProgram Bool) (seed : KeccakState) (π : Proof) : m Bool := do
  match ← runWithHash H F P ⟨⟨seed, [], none⟩, π.stream, π.openings, []⟩ with
  | some (true, s) => pure (s.stream.isEmpty && s.openings.isEmpty)
  | _ => pure false

/-- The climb check of an opening of the shape is `openOneWithHash` at its own position. -/
private theorem openOneWithHash_eq_climbRoot [LawfulMonad m] {root : Digest256} {height width : ℕ}
    {o : Opening} (hs : o.leaf.length = width ∧ o.path.length = height) :
    openOneWithHash H root height width o.leafIndex o =
      (do let r ← climbRootWithHash H o; return decide (r.toList = root.toList)) := by
  simp only [openOneWithHash, hs, and_self, ↓reduceIte, climbRootWithHash, bind_assoc]

/-- A check of each opening that is `openOneWithHash`'s, then the leaves, is `openAllWithHash`
at the openings' positions. -/
private theorem allM_openAll [LawfulMonad m] {root : Digest256} {height width : ℕ}
    (p : Opening → m Bool) :
    ∀ phase : List Opening,
      (∀ o ∈ phase, openOneWithHash H root height width o.leafIndex o = p o) →
      (phase.allM p >>= fun b ↦
          if b = true then pure (some (phase.map Opening.leaf)) else pure none) =
        Option.map Prod.fst <$>
          openAllWithHash H root height width (phase.map Opening.leafIndex) phase
  | [], _ => by simp [openAllWithHash]
  | o :: os, hp => by
    have ih := allM_openAll p os fun o' h' ↦ hp o' (List.mem_cons_of_mem _ h')
    simp only [List.allM_cons, List.map_cons, openAllWithHash, hp o List.mem_cons_self,
      bind_assoc, map_bind]
    refine bind_congr fun b ↦ ?_
    cases b
    · simp
    · have hK : (fun b : Bool ↦ if b = true then pure (some (o.leaf :: os.map Opening.leaf))
            else (pure none : m (Option (List (List K))))) =
          fun b ↦ Option.map (o.leaf :: ·) <$>
            (if b = true then pure (some (os.map Opening.leaf)) else pure none) := by
        funext b; cases b <;> simp
      simp only [↓reduceIte, map_bind, map_pure]
      rw [hK, ← map_bind, ih, ← comp_map, ← bind_pure_comp]
      refine bind_congr fun r ↦ ?_
      cases r <;> rfl

/-- **The phase's check one opening at a time**: `openPhaseWithHash` is `openAllWithHash` on a
phase of the shape at the positions, its leaves kept. -/
theorem openPhaseWithHash_eq_openAll [LawfulMonad m] (root : Digest256) (height width : ℕ)
    (ps : List ℕ) (phase : List Opening) :
    openPhaseWithHash H root height width ps phase =
      if (∀ opening ∈ phase, opening.leaf.length = width ∧ opening.path.length = height) ∧
          phase.map Opening.leafIndex = ps then
        Option.map Prod.fst <$> openAllWithHash H root height width ps phase
      else pure none := by
  unfold openPhaseWithHash
  split_ifs with hc
  · obtain ⟨hshape, rfl⟩ := hc
    exact allM_openAll H _ phase fun o ho ↦ openOneWithHash_eq_climbRoot H (hshape o ho)
  · rfl

end Run

/-! ### Runs in `Id` -/

section RunId

variable (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState)

/-- A sequence's run is the first part's, then the continuation's. -/
theorem runWithHash_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (st : VerifierProgramState) :
    runWithHash H F (p.bind f) st =
      (runWithHash H F p st).bind (fun r => runWithHash H F (f r.1) r.2) := by
  induction p generalizing st with
  | ret a => rfl
  | fail => rfl
  | read k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · exact ih _ _
    · rfl
  | sample k ih => exact ih _ _
  | grind b k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · simp only [bind, pure]
      split
      · exact ih _
      · rfl
    · rfl
  | commit h w k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · exact ih _
    · rfl
  | query i ps k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · simp only [bind]
      split
      · exact ih _ _
      · rfl
    · rfl

/-- **A `query` runs** exactly when its commitment is read, a phase of openings is left, the phase
is opened, and the continuation runs on the rest. -/
theorem runWithHash_query_eq_some_iff {α : Type} (i : ℕ) (ps : List ℕ)
    (k : List (List K) → VerifierProgram α) (s : VerifierProgramState)
    (r : α × VerifierProgramState) :
    runWithHash (m := Id) H F (.query i ps k) s = some r ↔
      ∃ root height width phase rest rows, s.roots[i]? = some (root, height, width) ∧
        s.openings = phase :: rest ∧
        openPhaseWithHash (m := Id) H root height width ps phase = some rows ∧
        runWithHash (m := Id) H F (k rows) { s with openings := rest } = some r := by
  simp only [runWithHash]
  rcases hr : s.roots[i]? with _ | ⟨root, height, width⟩ <;>
    rcases ho : s.openings with _ | ⟨phase, rest⟩
  · simp [pure]
  · simp [pure]
  · simp [pure]
  · constructor
    · intro h
      simp only [bind] at h
      split at h
      · next rows hp => exact ⟨root, height, width, phase, rest, rows, rfl, rfl, hp, h⟩
      · simp [pure] at h
    · rintro ⟨root', height', width', phase', rest', rows, h1, h2, hp, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h1 h2
      obtain ⟨rfl, rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      simp only [bind]
      rw [hp]
      exact h

end RunId

end Snark

namespace Snark

open Common.Parameters
open Common Common.KeccakHash

section Hash

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

end Hash

end Snark

end
