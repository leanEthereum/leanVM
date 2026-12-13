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
public import Common.FieldLaws



/-!
# The verifier with a hash of its own

Each definition here is the statement's with a hash `H : Bytes → m Digest256` beside the permutation
`F`, where the statement hashes with `keccak256With F`: the compiled verifier (`runWithHash`,
`runProofWithHash`) and its openings (`openWithHash`, `climbLevelsWithHash`), with the check of
one rebuilt opening (`openOneWithHash`: its shape, and its path's climb from its leaf's digest to
the root, `climbWithHash`), which every opening of `openWithHash` passes
(`Snark.Rom.OpenWithHash`). An instance's verifiers and seed with the hash are in its own project.
-/

open Iop Common.Transcript Common

@[expose] public section

namespace Snark

open Common.Parameters Common Common.KeccakHash

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

/-- Climb a Merkle path from `node` at position `q`: at each level the position's low bit says
whether `node` is the left child (the statement's `climb`). -/
def climbWithHash : Digest256 → ℕ → List Digest256 → m Digest256
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then H (digestBytes node ++ digestBytes s)
      else H (digestBytes s ++ digestBytes node)
    climbWithHash parent (q / 2) ss

/-- Check one opening against a root of the given shape at position `q`: its leaf's width, its
path's length, and its path's climb from its leaf's digest. -/
def openOneWithHash (root : Digest256) (height width q : ℕ) (o : Opening) : m Bool :=
  if o.leaf.length = width ∧ o.path.length = height then do
    let leafDigest ← H (o.leaf.flatMap K.toBytes)
    let top ← climbWithHash H leafDigest q o.path
    pure (decide (top.toList = root.toList))
  else pure false

/-- Climb `height` levels from `nodes`, ascending, reading from the back each sibling no node
gives: every level's pairs, leaves first, and the nodes they reach (the statement's
`climbLevels`). -/
def climbLevelsWithHash : ℕ → List (ℕ × Digest256) → Bytes →
    m (Option (List (List (ℕ × Digest256 × Digest256)) × List (ℕ × Digest256) × Bytes))
  | 0, nodes, bytes => pure (some ([], nodes, bytes))
  | height + 1, nodes, bytes => match pairUp nodes bytes with
    | none => pure none
    | some (pairs, bytes) => do
      let up ← pairs.mapM fun (i, l, r) ↦ do
        pure (i, ← H (digestBytes l ++ digestBytes r))
      match ← climbLevelsWithHash height up bytes with
      | none => pure none
      | some (levels, top, bytes) => pure (some (pairs :: levels, top, bytes))

/-- Open a commitment at `positions` from the back of the proof's bytes (the statement's
`openWith`): the leaves at the distinct positions, ascending, then the siblings a level at a time;
reject unless every node reached at the top is `root`. Each query's opening, in order, and the
bytes left before those read. -/
def openWithHash (root : Digest256) (height width row : ℕ) (positions : List ℕ) (bytes : Bytes) :
    m (Option (List Opening × Bytes)) := do
  let distinct := positions.eraseDups.mergeSort (· ≤ ·)
  let leaves? := distinct.foldlM (m := Option) (init := (([] : List (ℕ × List K)), bytes))
    fun (acc, bytes) q ↦
    (takeRowBack row bytes).map fun (words, bytes) ↦
      (acc ++ [(q, List.replicate (width - row) 0 ++ words)], bytes)
  match leaves? with
  | none => pure none
  | some (leaves, bytes) => do
    let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))
    match ← climbLevelsWithHash H height nodes bytes with
    | none => pure none
    | some (levels, top, bytes) =>
      if top.all (·.2 = root) then
        pure (some (positions.map (fun q ↦
          ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [],
            levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), bytes))
      else pure none

/-- The compiled reading of a program: run it on the state, every challenge squeezed out of the
sponge and every opening authenticated; `none` on rejection. As the statement's `run`: what absorbs
rejects while a grind's challenge waits, a proof of work absorbs its nonce and permutes
(`absorbNonce`), and every scalar read and every opening is recorded. -/
def runWithHash {α : Type} : VerifierProgram α → VerifierProgramState → m (Option (α ×
    VerifierProgramState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x, rest), none => do
      let sponge ← absorb F s.sponge x dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [x] }
      runWithHash (k x) { s with sponge := sponge, proof := rest, read := read }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sponge) ← squeeze F s.sponge
    runWithHash (k c) { s with sponge := sponge }
  | .grind bits k, s => match takeScalar s.proof, s.sponge.ground with
    | some (n, rest), none => do
      let (pow, sponge) ← absorbNonce F s.sponge n
      let read := { s.read with scalars := s.read.scalars ++ [n] }
      if powOk bits pow then runWithHash k { s with sponge := sponge, proof := rest, read := read }
      else pure none
    | _, _ => pure none
  | .commit height width row k, s => match takeScalar s.proof, s.sponge.ground with
    | some (x0, rest), none => match takeScalar rest with
      | some (x1, rest) => do
        let sponge ← absorb F s.sponge x0 dsObserve
        let sponge ← absorb F sponge x1 dsObserve
        let root := digestFromHalves (x0, x1)
        let read := { s.read with scalars := s.read.scalars ++ [x0, x1] }
        let roots := s.roots ++ [(root, height, width, row)]
        runWithHash k { s with sponge := sponge, proof := rest, roots := roots, read := read }
      | none => pure none
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openWithHash H root height width row ps s.proof with
      | some (openings, rest) =>
        let read := { s.read with openings := s.read.openings ++ [openings] }
        runWithHash (k (openings.map (·.leaf))) { s with proof := rest, read := read }
      | none => pure none
    | none => pure none

/-- Run a program on a proof from a seed state, and accept when it returns `true` with every byte
read (the statement's `runProof`). -/
def runProofWithHash (P : VerifierProgram Bool) (seed : KeccakState) (π : Proof) : m Bool := do
  match ← runWithHash H F P ⟨⟨seed, [], none⟩, π, [], {}⟩ with
  | some (true, s) => pure s.proof.isEmpty
  | _ => pure false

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
  | commit h w r k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · split
      · exact ih _
      · rfl
    · rfl
  | query i ps k ih =>
    simp only [VerifierProgram.bind, runWithHash]
    split
    · simp only [bind]
      split
      · exact ih _ _
      · rfl
    · rfl

/-- **A `read` runs** exactly when a scalar is read off the bytes, no grind's challenge waits, and
the continuation runs on the scalar, absorbed and recorded. -/
theorem runWithHash_read_eq_some_iff {α : Type} (k : E → VerifierProgram α)
    (s : VerifierProgramState) (r : α × VerifierProgramState) :
    runWithHash (m := Id) H F (.read k) s = some r ↔
      ∃ x rest, takeScalar s.proof = some (x, rest) ∧ s.sponge.ground = none ∧
        runWithHash (m := Id) H F (k x)
          { s with sponge := absorb (m := Id) F s.sponge x dsObserve, proof := rest,
                   read := { s.read with scalars := s.read.scalars ++ [x] } } = some r := by
  simp only [runWithHash]
  rcases ht : takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases hg : s.sponge.ground with _ | g
  · simp [pure]
  · simp [pure]
  · constructor
    · exact fun h ↦ ⟨x, rest, rfl, rfl, h⟩
    · rintro ⟨x', rest', h1, -, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      exact h
  · simp [pure]

/-- **A `grind` runs** exactly when a nonce is read off the bytes, no grind's challenge waits, the
proof of work passes, and the continuation runs, the nonce absorbed and recorded. -/
theorem runWithHash_grind_eq_some_iff {α : Type} (bits : ℕ) (k : VerifierProgram α)
    (s : VerifierProgramState) (r : α × VerifierProgramState) :
    runWithHash (m := Id) H F (.grind bits k) s = some r ↔
      ∃ n rest, takeScalar s.proof = some (n, rest) ∧ s.sponge.ground = none ∧
        powOk bits (absorbNonce (m := Id) F s.sponge n).1 = true ∧
        runWithHash (m := Id) H F k
          { s with sponge := (absorbNonce (m := Id) F s.sponge n).2, proof := rest,
                   read := { s.read with scalars := s.read.scalars ++ [n] } } = some r := by
  simp only [runWithHash]
  rcases ht : takeScalar s.proof with _ | ⟨n, rest⟩ <;> rcases hg : s.sponge.ground with _ | g
  · simp [pure]
  · simp [pure]
  · constructor
    · intro h
      change (if _ then _ else _) = _ at h
      split at h
      · next hp => exact ⟨n, rest, rfl, rfl, hp, h⟩
      · simp [pure] at h
    · rintro ⟨n', rest', h1, -, hp, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
      change (if _ then _ else _) = _
      simp only [hp, ↓reduceIte]
      exact h
  · simp [pure]

/-- **A `commit` runs** exactly when the root's two halves are read off the bytes, no grind's
challenge waits, and the continuation runs, the halves absorbed and recorded and the root kept
with its shape. -/
theorem runWithHash_commit_eq_some_iff {α : Type} (height width row : ℕ) (k : VerifierProgram α)
    (s : VerifierProgramState) (r : α × VerifierProgramState) :
    runWithHash (m := Id) H F (.commit height width row k) s = some r ↔
      ∃ x0 x1 rest0 rest, takeScalar s.proof = some (x0, rest0) ∧
        takeScalar rest0 = some (x1, rest) ∧ s.sponge.ground = none ∧
        runWithHash (m := Id) H F k
          { s with sponge := absorb (m := Id) F (absorb (m := Id) F s.sponge x0 dsObserve) x1
                     dsObserve,
                   proof := rest,
                   roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)],
                   read := { s.read with scalars := s.read.scalars ++ [x0, x1] } } = some r := by
  simp only [runWithHash]
  rcases ht : takeScalar s.proof with _ | ⟨x0, rest0⟩ <;> rcases hg : s.sponge.ground with _ | g
  · simp [pure]
  · simp [pure]
  · rcases ht1 : takeScalar rest0 with _ | ⟨x1, rest⟩
    · simp [pure, ht1]
    · constructor
      · intro h
        simp only [ht1] at h
        exact ⟨x0, x1, rest0, rest, rfl, ht1, rfl, h⟩
      · rintro ⟨x0', x1', rest0', rest', h1, h2, -, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht1.symm.trans h2))
        simp only [ht1]
        exact h
  · simp [pure]

/-- **A `query` runs** exactly when its commitment is read, the opening is read off the bytes, and
the continuation runs on the leaves, the opening recorded. -/
theorem runWithHash_query_eq_some_iff {α : Type} (i : ℕ) (ps : List ℕ)
    (k : List (List K) → VerifierProgram α) (s : VerifierProgramState)
    (r : α × VerifierProgramState) :
    runWithHash (m := Id) H F (.query i ps k) s = some r ↔
      ∃ root height width row openings rest, s.roots[i]? = some (root, height, width, row) ∧
        openWithHash (m := Id) H root height width row ps s.proof = some (openings, rest) ∧
        runWithHash (m := Id) H F (k (openings.map (·.leaf)))
          { s with proof := rest,
                   read := { s.read with openings := s.read.openings ++ [openings] } } = some r := by
  simp only [runWithHash]
  rcases hr : s.roots[i]? with _ | ⟨root, height, width, row⟩
  · simp [pure]
  · constructor
    · intro h
      simp only [bind] at h
      split at h
      · next openings rest hp => exact ⟨root, height, width, row, openings, rest, rfl, hp, h⟩
      · simp [pure] at h
    · rintro ⟨root', height', width', row', openings, rest, h1, hp, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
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
