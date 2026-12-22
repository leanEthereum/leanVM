/-
  LeanVM.Protocol.Pcs.RunWithHash

  leanPCS's reading of a program with SHAKE256-320 a call of its own, beside the permutation, and
  what it read recorded: the run and the opening with a hash `H`, equal to the statement's at
  `H = shake256_320With F`.
-/

module

public import LeanVM.Protocol.OpenWithHash
public import Spec.Schemes.LeanPcsVerifier

/-!
# leanPCS's run with a hash of its own

The statement reads a program in the tree of SHAKE256-320 over the permutation it is given
(`LeanPcs.run`, `LeanPcs.openWith`) and records nothing. The proofs read it with a hash
`H : Bytes → m Digest320` beside the permutation `F`, and with what the run read kept (`Read`):
every scalar, nonces and roots' two scalars included, and for each opening, each query's leaf and
path (`Opening`). They are the siblings of leanVM's `Compile.runWithHash` and `Compile.openWithHash`
(`LeanVM.Protocol.RunWithHash`), for digests of five words.

* `climbWithHash`, `openOneWithHash`: one path's climb and the check of one rebuilt opening;
* `climbLevelsWithHash`, `openWithHash`: the statement's `climbLevels` and `openWith`, the levels'
  pairs kept and each query's opening returned (`climbLevels_eq_withHash`, `openWith_eq_withHash`);
* `runWithHash`: the statement's `run` on a `RunState` (`run_eq_withHash`);
* in `Id`: a sequence's run (`runWithHash_bind`) and each step's (`runWithHash_read_eq_some_iff`,
  `runWithHash_grind_eq_some_iff`, `runWithHash_commit_eq_some_iff`,
  `runWithHash_query_eq_some_iff`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-- One query's opening as the verifier rebuilds it: the position, the leaf's words and the
siblings from the leaf up. -/
structure Opening where
  leafIndex : ℕ
  leaf : List K
  /-- The siblings from the leaf up. -/
  path : List Digest320

/-- What a run read of the proof, in order: every scalar, nonces and roots' two scalars included,
and for each opening, each query's. -/
structure Read where
  scalars : List E := []
  openings : List (List Opening) := []

/-- The state of a run that records what it reads: the statement's `PcsState`, and what was
read. -/
structure RunState where
  sponge : Sponge
  /-- The bytes not yet read: absorbed items are read from the front, openings from the back. -/
  proof : Bytes
  roots : List (Digest320 × ℕ × ℕ × ℕ)
  read : Read := {}

/-- The statement's state of a recording run. -/
def RunState.toPcs (s : RunState) : PcsState := ⟨s.sponge, s.proof, s.roots⟩

/-- The root two absorbed scalars encode: the three words of the first, then the first two of the
second. -/
def rootOfScalars (scalars : E × E) : Digest320 :=
  #v[scalars.1.c0.lane, scalars.1.c1.lane, scalars.1.c2.lane, scalars.2.c0.lane,
    scalars.2.c1.lane]

/-- The sibling of node `q` among a level's pairs. -/
def siblingIn (pairs : List (ℕ × Digest320 × Digest320)) (q : ℕ) : Digest320 :=
  match pairs.find? (·.1 = q / 2) with
  | some (_, l, r) => if q % 2 = 0 then r else l
  | none => default

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest320) (F : KeccakState → m KeccakState)

/-- Climb a Merkle path from `node` at position `q`: at each level the position's low bit says
whether `node` is the left child. -/
def climbWithHash : Digest320 → ℕ → List Digest320 → m Digest320
  | node, _, [] => pure node
  | node, q, s :: ss => do
    let parent ← if q % 2 = 0 then H (digestBytes node ++ digestBytes s)
      else H (digestBytes s ++ digestBytes node)
    climbWithHash parent (q / 2) ss

/-- Check one opening against a root of the given shape at position `q`: its leaf's width, its
path's length, and its path's climb from its leaf's digest. -/
def openOneWithHash (root : Digest320) (height width q : ℕ) (o : Opening) : m Bool :=
  if o.leaf.length = width ∧ o.path.length = height then do
    let leafDigest ← H (o.leaf.flatMap K.toBytes)
    let top ← climbWithHash H leafDigest q o.path
    pure (decide (top.toList = root.toList))
  else pure false

/-- Climb `height` levels from `nodes`, ascending, reading from the back each sibling no node
gives: every level's pairs, leaves first, and the nodes they reach (the statement's `climbLevels`,
the pairs kept). -/
def climbLevelsWithHash : ℕ → List (ℕ × Digest320) → Bytes →
    m (Option (List (List (ℕ × Digest320 × Digest320)) × List (ℕ × Digest320) × Bytes))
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
            levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)⟩), bytes))
      else pure none

/-- The compiled reading of a program (the statement's `run`), every scalar read and every opening
recorded: `none` on rejection. A commitment reads the two scalars of its root, absorbs and records
them, and rejects unless the last word of the second is zero (`takeRoot`). -/
def runWithHash {α : Type} : VerifierProgram α → RunState → m (Option (α × RunState))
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

/-- The siblings of position `q` from the leaves up, among the levels' pairs: an opening's path. -/
def siblingsOf (levels : List (List (ℕ × Digest320 × Digest320))) (q : ℕ) : List Digest320 :=
  levels.zipIdx.map fun (pairs, level) ↦ siblingIn pairs (q / 2 ^ level)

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

variable {m : Type → Type} [Monad m] [LawfulMonad m] (F : KeccakState → m KeccakState)

/-- The statement's climb of the levels is the climb with SHAKE256-320, the levels' pairs
dropped. -/
theorem climbLevels_eq_withHash : ∀ (height : ℕ) (nodes : List (ℕ × Digest320)) (bytes : Bytes),
    climbLevels F height nodes bytes =
      (Option.map fun r ↦ r.2) <$> climbLevelsWithHash (shake256_320With F) height nodes bytes
  | 0, nodes, bytes => by simp [climbLevels, climbLevelsWithHash]
  | height + 1, nodes, bytes => by
    simp only [climbLevels, climbLevelsWithHash]
    rcases pairUp nodes bytes with _ | ⟨pairs, b⟩
    · simp
    · simp only [map_bind, climbLevels_eq_withHash height, hashPairWith]
      refine bind_congr fun up ↦ ?_
      rw [map_eq_pure_bind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | ⟨levels, top, rest⟩ <;> simp

omit [LawfulMonad m] in
/-- **`openWith`, its pieces named**: the leaves, their digests, the climb and the root's check. -/
theorem openWith_eq (root : Digest320) (height width row : ℕ) (ps : List ℕ) (bytes : Bytes) :
    openWith F root height width row ps bytes =
      (match readLeaves width row (distinctPositions ps) [] bytes with
      | none => pure none
      | some (leaves, bytes) => do
        let nodes ← leaves.mapM fun (q, leaf) ↦ do pure (q, ← hashLeafWith F leaf)
        match ← climbLevels F height nodes bytes with
        | none => pure none
        | some (top, bytes) =>
          if top.all (·.2 = root) then
            pure (some (ps.map (fun q ↦ ((leaves.find? (·.1 = q)).map (·.2)).getD []), bytes))
          else pure none) :=
  rfl

/-- **The statement's opening is the opening with SHAKE256-320**, the leaves of its openings
kept. -/
theorem openWith_eq_withHash (root : Digest320) (height width row : ℕ) (positions : List ℕ)
    (bytes : Bytes) :
    openWith F root height width row positions bytes =
      (Option.map fun r ↦ (r.1.map (·.leaf), r.2)) <$>
        openWithHash (shake256_320With F) root height width row positions bytes := by
  rw [openWith_eq, openWithHash_eq]
  rcases readLeaves width row (distinctPositions positions) [] bytes with _ | ⟨leaves, b0⟩
  · simp
  · simp only [climbLevels_eq_withHash, map_bind, bind_map_left, hashLeafWith]
    refine bind_congr fun nodes ↦ bind_congr fun r ↦ ?_
    rcases r with _ | ⟨levels, top, rest⟩
    · simp only [Option.map_none, map_pure]
    · simp only [Option.map_some]
      split
      · simp only [map_pure, Option.map_some, List.map_map]
        rfl
      · simp only [map_pure, Option.map_none]

/-- **The statement's run is the run with SHAKE256-320**, what it read dropped, whatever was read
before. -/
theorem run_eq_withHash {α : Type} (p : VerifierProgram α) : ∀ s : RunState,
    run F p s.toPcs =
      (Option.map fun r ↦ (r.1, r.2.toPcs)) <$> runWithHash (shake256_320With F) F p s := by
  induction p with
  | ret a => intro s; simp [run, runWithHash]
  | fail => intro s; simp [run, runWithHash]
  | read k ih =>
    intro s
    simp only [run, runWithHash, RunState.toPcs]
    rcases takeScalar s.proof with _ | ⟨x, rest⟩ <;> rcases s.sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      exact bind_congr fun sp ↦ ih x ⟨sp, rest, s.roots, _⟩
    · simp
  | sample k ih =>
    intro s
    simp only [run, runWithHash, RunState.toPcs, map_bind]
    exact bind_congr fun r ↦ ih r.1 ⟨r.2, s.proof, s.roots, s.read⟩
  | grind bits k ih =>
    intro s
    simp only [run, runWithHash, RunState.toPcs]
    rcases takeScalar s.proof with _ | ⟨n, rest⟩ <;> rcases s.sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      refine bind_congr fun r ↦ ?_
      split
      · exact ih ⟨r.2, rest, s.roots, _⟩
      · simp
    · simp
  | commit height width row k ih =>
    intro s
    simp only [run, runWithHash, RunState.toPcs]
    rcases takeRoot s.proof with _ | ⟨root, low, high, rest⟩ <;> rcases s.sponge.ground with _ | g
    · simp
    · simp
    · simp only [map_bind]
      exact bind_congr fun sp0 ↦ bind_congr fun sp1 ↦
        ih ⟨sp1, rest, s.roots ++ [(root, height, width, row)], _⟩
    · simp
  | query i ps k ih =>
    intro s
    simp only [run, runWithHash, RunState.toPcs]
    rcases s.roots[i]? with _ | ⟨root, height, width, row⟩
    · simp
    · simp only [openWith_eq_withHash, map_bind, bind_map_left]
      refine bind_congr fun o ↦ ?_
      rcases o with _ | ⟨openings, rest⟩
      · simp
      · exact ih _ ⟨s.sponge, rest, s.roots, _⟩

end Bridge

/-! ## Runs in `Id` -/

section RunId

variable (H : Bytes → Id Digest320) (F : KeccakState → Id KeccakState)

/-- A sequence's run is the first part's, then the continuation's. -/
theorem runWithHash_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (st : RunState) :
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

/-- A `sample` runs the continuation on the challenge squeezed. -/
theorem runWithHash_sample {α : Type} (k : E → VerifierProgram α) (s : RunState) :
    runWithHash (m := Id) H F (.sample k) s =
      runWithHash (m := Id) H F (k (squeeze (m := Id) F s.sponge).1)
        { s with sponge := (squeeze (m := Id) F s.sponge).2 } := rfl

/-- **A `read` runs** exactly when a scalar is read off the bytes, no grind's challenge waits, and
the continuation runs on the scalar, absorbed and recorded. -/
theorem runWithHash_read_eq_some_iff {α : Type} (k : E → VerifierProgram α)
    (s : RunState) (r : α × RunState) :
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
    (s : RunState) (r : α × RunState) :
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
    (s : RunState) (r : α × RunState) :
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
    (k : List (List K) → VerifierProgram α) (s : RunState) (r : α × RunState) :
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

end LeanPcs

end
