/-
  LeanVM.Guest.B1.Common.Typed

  The verifier's programs run on what a walk of the proof read: the scalars as a stream and each
  opening's queries, every query checked on its own path. The form the guest's proofs reason in.
-/

module

public import LeanVM.Protocol.KeccakHash
public import LeanVM.Protocol.RunWithHash

/-!
# Typed runs

The verifier reads a proof's bytes (`Compile.runWithHash`) and records what it read: the scalars
and, per opening, each query's leaf and path (`Read`). The guest is hinted those, not the bytes, so
its proofs run the verifier's programs on them: `runTyped` on a `TypedState`, the scalars a stream,
an opening a phase of one `Opening` per query, each checked by its own climb to the root
(`openPhaseWithHash`), its leaf the commitment's zeros then a row (`LeafShaped`). A root is read as
its two halves, whose top limbs are zero (`digestHalves`), as the bytes' run records them.

* `openPhaseWithHash_eq_openAll`: a phase's check, one opening at a time (`Phase.lean`).
* `runTyped_bind`: a sequence's run splits; `runTyped_query_eq_some_iff`: a query's run.
* A run on the bytes is a typed run on what it records (`Bytes.lean`).
-/

@[expose] public section

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

/-- The state of a typed run: the sponge, the scalars and the openings left, and the roots read so
far, each with its tree's height, leaf width and row width, as the run on the bytes keeps them. -/
structure TypedState where
  sponge : Sponge
  stream : List E
  openings : List (List Opening)
  roots : List (Digest256 × ℕ × ℕ × ℕ)

/-- A leaf of a commitment of leaf width `width` whose proof carries `row` words a leaf:
`width - row` zeros, then `row` words. -/
def LeafShaped (width row : ℕ) (leaf : List K) : Prop :=
  leaf.length = width - row + row ∧ leaf.take (width - row) = List.replicate (width - row) 0

instance (width row : ℕ) (leaf : List K) : Decidable (LeafShaped width row leaf) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem leafShaped_iff {width row : ℕ} {leaf : List K} :
    LeafShaped width row leaf ↔
      ∃ words : List K, words.length = row ∧ leaf = List.replicate (width - row) 0 ++ words := by
  constructor
  · rintro ⟨hl, hz⟩
    refine ⟨leaf.drop (width - row), by rw [List.length_drop, hl]; omega, ?_⟩
    rw [← hz, List.take_append_drop]
  · rintro ⟨words, hw, rfl⟩
    exact ⟨by simp [hw], by simp⟩

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest256) (F : KeccakState → m KeccakState)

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

/-- Open one phase of a commitment of the given shape at `positions`: reject unless every leaf is
`width - row` zeros then `row` words and every path `height` siblings, then unless the phase's
positions are `positions`, in order, then unless every path climbs to `root`. The leaves. -/
def openPhaseWithHash (root : Digest256) (height width row : ℕ) (positions : List ℕ)
    (phase : List Opening) : m (Option (List (List K))) :=
  if (∀ opening ∈ phase, LeafShaped width row opening.leaf ∧ opening.path.length = height) ∧
      phase.map Opening.leafIndex = positions then do
    if ← phase.allM fun o ↦ return (← climbRootWithHash H o).toList = root.toList then
      pure (some (phase.map Opening.leaf))
    else pure none
  else pure none

/-- **A typed run**: as `Compile.runWithHash`, the scalars read off the stream
and each opening a phase of one `Opening` per query (`openPhaseWithHash`); `none` on rejection. -/
def runTyped {α : Type} : VerifierProgram α → TypedState → m (Option (α × TypedState))
  | .ret a, s => pure (some (a, s))
  | .fail, _ => pure none
  | .read k, s => match s.stream, s.sponge.ground with
    | x :: xs, none => do
      let sp ← absorb F s.sponge x dsObserve
      runTyped (k x) { s with sponge := sp, stream := xs }
    | _, _ => pure none
  | .sample k, s => do
    let (c, sp) ← squeeze F s.sponge
    runTyped (k c) { s with sponge := sp }
  | .grind bits k, s => match s.stream, s.sponge.ground with
    | n :: xs, none => do
      let (pow, sp) ← absorbNonce F s.sponge n
      if powOk bits pow then runTyped k { s with sponge := sp, stream := xs } else pure none
    | _, _ => pure none
  | .commit height width row k, s => match s.stream, s.sponge.ground with
    | x0 :: x1 :: xs, none =>
      if x0.limb 2 = 0 ∧ x1.limb 2 = 0 then do
        let sp ← absorb F s.sponge x0 dsObserve
        let sp ← absorb F sp x1 dsObserve
        let roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, row)]
        runTyped k { s with sponge := sp, stream := xs, roots := roots }
      else pure none
    | _, _ => pure none
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width, row), phase :: rest => do
      match ← openPhaseWithHash H root height width row ps phase with
      | some rows => runTyped (k rows) { s with openings := rest }
      | none => pure none
    | _, _ => pure none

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
phase of the shape at the positions, at the leaves' whole width, its leaves kept. -/
theorem openPhaseWithHash_eq_openAll [LawfulMonad m] (root : Digest256) (height width row : ℕ)
    (ps : List ℕ) (phase : List Opening) :
    openPhaseWithHash H root height width row ps phase =
      if (∀ opening ∈ phase, LeafShaped width row opening.leaf ∧ opening.path.length = height) ∧
          phase.map Opening.leafIndex = ps then
        Option.map Prod.fst <$> openAllWithHash H root height (width - row + row) ps phase
      else pure none := by
  unfold openPhaseWithHash
  split_ifs with hc
  · obtain ⟨hshape, rfl⟩ := hc
    exact allM_openAll H _ phase fun o ho ↦
      openOneWithHash_eq_climbRoot H ⟨(hshape o ho).1.1, (hshape o ho).2⟩
  · rfl

end Run

/-! ## Runs in `Id` -/

section RunId

variable (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState)

/-- A sequence's run is the first part's, then the continuation's. -/
theorem runTyped_bind {α β : Type} (p : VerifierProgram α) (f : α → VerifierProgram β)
    (st : TypedState) :
    runTyped H F (p.bind f) st = (runTyped H F p st).bind (fun r => runTyped H F (f r.1) r.2) := by
  induction p generalizing st with
  | ret a => rfl
  | fail => rfl
  | read k ih =>
    simp only [VerifierProgram.bind, runTyped]
    split
    · exact ih _ _
    · rfl
  | sample k ih => exact ih _ _
  | grind b k ih =>
    simp only [VerifierProgram.bind, runTyped]
    split
    · simp only [bind, pure]
      split
      · exact ih _
      · rfl
    · rfl
  | commit h w r k ih =>
    simp only [VerifierProgram.bind, runTyped]
    split
    · split
      · exact ih _
      · rfl
    · rfl
  | query i ps k ih =>
    simp only [VerifierProgram.bind, runTyped]
    split
    · simp only [bind]
      split
      · exact ih _ _
      · rfl
    · rfl

/-- **A `query` runs** exactly when its commitment is read, a phase of openings is left, the phase
is opened, and the continuation runs on the rest. -/
theorem runTyped_query_eq_some_iff {α : Type} (i : ℕ) (ps : List ℕ)
    (k : List (List K) → VerifierProgram α) (s : TypedState) (r : α × TypedState) :
    runTyped (m := Id) H F (.query i ps k) s = some r ↔
      ∃ root height width row phase rest rows, s.roots[i]? = some (root, height, width, row) ∧
        s.openings = phase :: rest ∧
        openPhaseWithHash (m := Id) H root height width row ps phase = some rows ∧
        runTyped (m := Id) H F (k rows) { s with openings := rest } = some r := by
  simp only [runTyped]
  rcases hr : s.roots[i]? with _ | ⟨root, height, width, row⟩ <;>
    rcases ho : s.openings with _ | ⟨phase, rest⟩
  · simp [pure]
  · simp [pure]
  · simp [pure]
  · constructor
    · intro h
      simp only [bind] at h
      split at h
      · next rows hp => exact ⟨root, height, width, row, phase, rest, rows, rfl, rfl, hp, h⟩
      · simp [pure] at h
    · rintro ⟨root', height', width', row', phase', rest', rows, h1, h2, hp, h⟩
      simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at h1 h2
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      obtain ⟨rfl, rfl⟩ := h2
      simp only [bind]
      rw [hp]
      exact h

end RunId

end LeanVM.Guest.B1

end
