/-
  LeanVM.Protocol.Pcs.RunWithHash

  leanPCS's reading of a program with SHAKE256-320 a call of its own, beside the permutation: the
  run and the opening with a hash `H`, equal to the statement's at `H = shake256_320With F`.
-/

module

public import LeanVM.Protocol.OpenWithHash
public import Spec.Schemes.LeanPcsVerifier

/-!
# leanPCS's run with a hash of its own

The statement reads a program in the tree of SHAKE256-320 over the permutation it is given
(`LeanPcs.run`, `LeanPcs.openWith`) and keeps what the run read (`Read`): every scalar, nonces and
roots' two scalars included, and for each opening, each query's leaf and path (`Opening`). The
proofs read it with a hash `H : Bytes → m Digest320` beside the permutation `F`. They are the
siblings of leanVM's `Compile.runWithHash` and `Compile.openWithHash`
(`LeanVM.Protocol.RunWithHash`), for digests of five words. A level and the climbs are leanVM's,
which are for a digest of any width (`Merkle.pairUp`, `climbWithHash`, `climbLevelsWithHash`,
`siblingsOf`).

* the statement's tree is the tree of five words: `pairUp_eq_merkle`, `siblingIn_eq_merkle`,
  `takeDigestBack_eq_merkle`, `digestBytes_eq_merkle`;
* `openOneWithHash`: the check of one rebuilt opening;
* `openWithHash`: the statement's `openWith` (`openWith_eq_withHash`, over
  `climbLevels_eq_withHash`);
* `runWithHash`: the statement's `run` (`run_eq_withHash`);
* in `Id`: a sequence's run (`runWithHash_bind`) and each step's (`runWithHash_read_eq_some_iff`,
  `runWithHash_grind_eq_some_iff`, `runWithHash_commit_eq_some_iff`,
  `runWithHash_query_eq_some_iff`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-- The root two absorbed scalars encode: the three words of the first, then the first two of the
second. -/
def rootOfScalars (scalars : E × E) : Digest320 :=
  #v[scalars.1.c0.lane, scalars.1.c1.lane, scalars.1.c2.lane, scalars.2.c0.lane,
    scalars.2.c1.lane]

/-- **A root as the two scalars it travels in** (`takeRoot`): its first three words, then its last
two and a zero word. -/
def rootScalars (root : Digest320) : E × E :=
  (E.ofLimbs (K.ofLane root[0]) (K.ofLane root[1]) (K.ofLane root[2]),
    E.ofLimbs (K.ofLane root[3]) (K.ofLane root[4]) 0)

-- A path's climb and the position beside one are leanVM's, named in this namespace too.
export LeanVM.Protocol.Compile (climbWithHash besideAt)

/-! ## SHAKE256-320's tree is the tree of five words -/

theorem digestBytes_eq_merkle (digest : Digest320) :
    digestBytes digest = Merkle.digestBytes digest := rfl

theorem takeDigestBack_eq_merkle (bytes : Bytes) :
    takeDigestBack bytes = Merkle.takeDigestBack bytes := rfl

theorem siblingIn_eq_merkle (pairs : List (ℕ × Digest320 × Digest320)) (q : ℕ) :
    siblingIn pairs q = Merkle.siblingIn pairs q := by
  unfold siblingIn Merkle.siblingIn
  generalize List.find? _ pairs = o
  rcases o with _ | ⟨_, l, r⟩ <;> rfl

theorem pairUp_eq_merkle : ∀ (nodes : List (ℕ × Digest320)) (bytes : Bytes),
    pairUp nodes bytes = Merkle.pairUp nodes bytes
  | [], bytes => by rw [pairUp, Merkle.pairUp]
  | [(i, node)], bytes => by
    rw [pairUp, Merkle.pairUp, takeDigestBack_eq_merkle]
    rfl
  | (i, node) :: (j, next) :: rest, bytes => by
    rw [pairUp, Merkle.pairUp, pairUp_eq_merkle rest bytes,
      funext fun b ↦ pairUp_eq_merkle ((j, next) :: rest) b, takeDigestBack_eq_merkle]
    rfl
termination_by nodes => nodes.length

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest320) (F : KeccakState → m KeccakState)

/-- Check one opening against a root of the given shape at position `q`: its leaf's width, its
path's length, and its path's climb from its leaf's digest. -/
def openOneWithHash (root : Digest320) (height width q : ℕ) (o : Opening) : m Bool :=
  if o.leaf.length = width ∧ o.path.length = height then do
    let leafDigest ← H (o.leaf.flatMap K.toBytes)
    let top ← climbWithHash H leafDigest q o.path
    pure (decide (top.toList = root.toList))
  else pure false

/-- Open a commitment at `positions` from the back of the proof's bytes (the statement's
`openWith`): the leaves at the distinct positions, ascending, then the siblings a level at a time;
reject unless every node reached at the top is `root`. Each query's opening, in order, and the
bytes left before those read. -/
def openWithHash (root : Digest320) (height width row : ℕ) (positions : List ℕ) (bytes : Bytes) :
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
            levels.zipIdx.map fun (pairs, level) ↦ Merkle.siblingIn pairs (q / 2 ^ level)⟩), bytes))
      else pure none

/-- The compiled reading of a program (the statement's `run`), every scalar read and every opening
recorded: `none` on rejection. A commitment reads the two scalars of its root, absorbs and records
them, and rejects unless the last word of the second is zero (`takeRoot`). -/
def runWithHash {α : Type} : VerifierProgram α → PcsState → m (Option (α × PcsState))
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
  | .commit height width row k, s => match takeRoot s.proof, s.sponge.ground with
    | some (root, low, high, rest), none => do
      let sponge ← absorb F s.sponge low dsObserve
      let sponge ← absorb F sponge high dsObserve
      let read := { s.read with scalars := s.read.scalars ++ [low, high] }
      let roots := s.roots ++ [(root, height, width, row)]
      runWithHash k { s with sponge := sponge, proof := rest, roots := roots, read := read }
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]? with
    | some (root, height, width, row) => do
      match ← openWithHash H root height width row ps s.proof with
      | some (openings, rest) =>
        let read := { s.read with openings := s.read.openings ++ [openings] }
        runWithHash (k (openings.map (·.leaf))) { s with proof := rest, read := read }
      | none => pure none
    | none => pure none

end Run

/-- **`openWithHash`, its pieces named**: the leaves, their digests, the climb, the root's check and
each position's opening. -/
theorem openWithHash_eq {m : Type → Type} [Monad m] (H : Bytes → m Digest320) (root : Digest320)
    (height width row : ℕ) (ps : List ℕ) (bytes : Bytes) :
    openWithHash H root height width row ps bytes =
      (match readLeaves width row (distinctPositions ps) [] bytes with
      | none => pure none
      | some (leaves, bytes) => do
        let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← H (leaf.flatMap K.toBytes))
        match ← climbLevelsWithHash H height nodes bytes with
        | none => pure none
        | some (levels, top, bytes) =>
          if top.all (·.2 = root) then
            pure (some (ps.map (fun q ↦
              ⟨q, ((leaves.find? (·.1 = q)).map (·.2)).getD [], siblingsOf levels q⟩), bytes))
          else pure none) :=
  rfl

/-! ## The statement's run is the run with SHAKE256-320 -/

section Bridge

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- The statement's climb of the levels is the climb with SHAKE256-320. -/
theorem climbLevels_eq_withHash : ∀ (height : ℕ) (nodes : List (ℕ × Digest320)) (bytes : Bytes),
    climbLevels F height nodes bytes =
      climbLevelsWithHash (shake256_320With F) height nodes bytes
  | 0, _, _ => rfl
  | height + 1, nodes, bytes => by
    simp only [climbLevels, climbLevelsWithHash, pairUp_eq_merkle, hashPairWith,
      digestBytes_eq_merkle, climbLevels_eq_withHash height]
    rcases Merkle.pairUp nodes bytes with _ | ⟨pairs, rest⟩
    · rfl
    · exact bind_congr fun up ↦ bind_congr fun r ↦ by rcases r with _ | ⟨levels, top, rest⟩ <;> rfl

/-- **The statement's opening is the opening with SHAKE256-320.** -/
theorem openWith_eq_withHash (root : Digest320) (height width row : ℕ) (positions : List ℕ)
    (bytes : Bytes) :
    openWith F root height width row positions bytes =
      openWithHash (shake256_320With F) root height width row positions bytes := by
  simp only [openWith, openWithHash, climbLevels_eq_withHash, siblingIn_eq_merkle]
  rfl

/-- **The statement's run is the run with SHAKE256-320.** -/
theorem run_eq_withHash {α : Type} (p : VerifierProgram α) : ∀ s : PcsState,
    run F p s = runWithHash (shake256_320With F) F p s := by
  induction p with
  | ret a => intro s; rfl
  | fail => intro s; rfl
  | read k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | sample k ih => intro s; simp only [run, runWithHash, ih]
  | grind bits k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | commit height width row k ih => intro s; simp only [run, runWithHash, ih]; rfl
  | query i ps k ih => intro s; simp only [run, runWithHash, ih, openWith_eq_withHash]; rfl

end Bridge

/-! ## Runs in `Id` -/

section RunId

variable (H : Bytes → Id Digest320) (F : KeccakState → Id KeccakState)

/-- **A `read` runs** exactly when a scalar is read off the bytes, no grind's challenge waits, and
the continuation runs on the scalar, absorbed and recorded. -/
theorem runWithHash_read_eq_some_iff {α : Type} (k : E → VerifierProgram α)
    (s : PcsState) (r : α × PcsState) :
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
    (s : PcsState) (r : α × PcsState) :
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

/-- **A `commit` runs** exactly when the root's two scalars are read off the proof, the last word
of the second zero, no grind's challenge waits, and the continuation runs, the two scalars absorbed
and recorded and the root kept with its shape. -/
theorem runWithHash_commit_eq_some_iff {α : Type} (height width row : ℕ) (k : VerifierProgram α)
    (s : PcsState) (r : α × PcsState) :
    runWithHash (m := Id) H F (.commit height width row k) s = some r ↔
      ∃ root low high rest, takeRoot s.proof = some (root, low, high, rest) ∧
        s.sponge.ground = none ∧
        runWithHash (m := Id) H F k
          { s with sponge := absorb (m := Id) F (absorb (m := Id) F s.sponge low dsObserve) high
                       dsObserve,
                   proof := rest,
                   roots := s.roots ++ [(root, height, width, row)],
                   read := { s.read with scalars := s.read.scalars ++ [low, high] } } = some r := by
  simp only [runWithHash]
  rcases ht : takeRoot s.proof with _ | ⟨root, low, high, rest⟩ <;>
    rcases hg : s.sponge.ground with _ | g
  · simp [pure]
  · simp [pure]
  · constructor
    · exact fun h ↦ ⟨root, low, high, rest, rfl, rfl, h⟩
    · rintro ⟨root', low', high', rest', h1, -, h⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ : root' = root ∧ low' = low ∧ high' = high ∧ rest' = rest := by
        simpa using (Option.some.inj h1).symm
      exact h
  · simp [pure]

/-- **A `query` runs** exactly when its commitment is read, the opening is read off the bytes, and
the continuation runs on the leaves, the opening recorded. -/
theorem runWithHash_query_eq_some_iff {α : Type} (i : ℕ) (ps : List ℕ)
    (k : List (List K) → VerifierProgram α) (s : PcsState) (r : α × PcsState) :
    runWithHash (m := Id) H F (.query i ps k) s = some r ↔
      ∃ root height width row openings rest, s.roots[i]? = some (root, height, width, row) ∧
        openWithHash (m := Id) H root height width row ps s.proof = some (openings, rest) ∧
        runWithHash (m := Id) H F (k (openings.map (·.leaf)))
          { s with proof := rest,
                   read := { s.read with openings := s.read.openings ++
                       [openings] } } = some r := by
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

end LeanPcs

end
