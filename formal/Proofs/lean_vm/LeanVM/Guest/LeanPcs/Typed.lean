/-
  LeanVM.Guest.LeanPcs.Typed

  leanPCS's verifier programs run on what a walk of the proof read: the scalars as a stream and each
  opening's queries, every query checked on its own path.
-/

module

public import LeanVM.Protocol.LeanPcs.RunWithHash
public import LeanVM.Guest.B1.Common.Typed

/-!
# Typed runs of leanPCS

The sibling of `LeanVM.Guest.B1.Common.Typed` and `Phase` for leanPCS's tree of five-word digests.
The verifier reads a proof's bytes (`LeanPcs.runWithHash`) and records what it read: the scalars
and, per opening, each query's leaf and path (`Read`). A guest is hinted those, not the bytes, so
its proofs run the verifier's programs on them: `runTyped` on a `TypedState`, the scalars a stream,
an opening a phase of one `Opening` per query, each checked by its own climb to the root
(`openPhaseWithHash`), its leaf the commitment's zeros then a row (`B1.LeafShaped`). A root is read
as its two scalars, the last word of the second zero (`rootOfScalars`), as the bytes' run reads it.

* `openPhaseWithHash_eq_openAll`: a phase's check, one opening at a time.
* `runTyped_bind`: a sequence's run splits; `runTyped_query_eq_some_iff`: a query's run.
* `openOne_shape`: an opening `openOneWithHash` accepts has the shape it is checked at.
* `openPhase_of_openAll`, `openPhase_eq_leaves`: a phase whose every opening is accepted at its
  query is opened, with its leaves; `openPhase_some`: what an accepted phase is.
* A run on the bytes is a typed run on what it records (`LeanVM.Guest.LeanPcs.Bytes`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile
open LeanVM.Guest.B1 (LeafShaped leafShaped_iff)

/-- The state of a typed run: the sponge, the scalars and the openings left, and the roots read so
far, each with its tree's height, leaf width and row width, as the run on the bytes keeps them. -/
structure TypedState where
  sponge : Sponge
  stream : List E
  openings : List (List Opening)
  roots : List (Digest320 × ℕ × ℕ × ℕ)

section Run

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest320) (F : KeccakState → m KeccakState)

/-- Open every position in order, consuming one opening each; the leaves, and the openings
left. -/
def openAllWithHash (root : Digest320) (height width : ℕ) :
    List ℕ → List Opening → m (Option (List (List K) × List Opening))
  | [], os => pure (some ([], os))
  | _ :: _, [] => pure none
  | q :: qs, o :: os => do
    if ← openOneWithHash H root height width q o then
      let rest ← openAllWithHash root height width qs os
      pure (rest.map fun r ↦ (o.leaf :: r.1, r.2))
    else pure none

/-- The root an opening's path climbs to from its leaf's digest, at its position. -/
def climbRootWithHash (o : Opening) : m Digest320 := do
  climbWithHash H (← H (o.leaf.flatMap K.toBytes)) o.leafIndex o.path

/-- Open one phase of a commitment of the given shape at `positions`: reject unless every leaf is
`width - row` zeros then `row` words and every path `height` siblings, then unless the phase's
positions are `positions`, in order, then unless every path climbs to `root`. The leaves. -/
def openPhaseWithHash (root : Digest320) (height width row : ℕ) (positions : List ℕ)
    (phase : List Opening) : m (Option (List (List K))) :=
  if (∀ opening ∈ phase, LeafShaped width row opening.leaf ∧ opening.path.length = height) ∧
      phase.map Opening.leafIndex = positions then do
    if ← phase.allM fun o ↦ return (← climbRootWithHash H o).toList = root.toList then
      pure (some (phase.map Opening.leaf))
    else pure none
  else pure none

/-- **A typed run**: as `runWithHash`, the scalars read off the stream and each opening a phase of
one `Opening` per query (`openPhaseWithHash`); `none` on rejection. A commitment reads the two
scalars of its root, the last word of the second zero. -/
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
      if x1.c2 = 0 then do
        let sp ← absorb F s.sponge x0 dsObserve
        let sp ← absorb F sp x1 dsObserve
        let roots := s.roots ++ [(rootOfScalars (x0, x1), height, width, row)]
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
private theorem openOneWithHash_eq_climbRoot [LawfulMonad m] {root : Digest320} {height width : ℕ}
    {o : Opening} (hs : o.leaf.length = width ∧ o.path.length = height) :
    openOneWithHash H root height width o.leafIndex o =
      (do let r ← climbRootWithHash H o; return decide (r.toList = root.toList)) := by
  simp only [openOneWithHash, hs, and_self, ↓reduceIte, climbRootWithHash, bind_assoc]

/-- A check of each opening that is `openOneWithHash`'s, then the leaves, is `openAllWithHash`
at the openings' positions. -/
private theorem allM_openAll [LawfulMonad m] {root : Digest320} {height width : ℕ}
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
theorem openPhaseWithHash_eq_openAll [LawfulMonad m] (root : Digest320) (height width row : ℕ)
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

variable (H : Bytes → Id Digest320) (F : KeccakState → Id KeccakState)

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

/-! ## A phase of openings -/

section Phase

variable (H : Bytes → Id Digest320)

/-- **An opening `openOneWithHash` accepts has the commitment's shape.** -/
theorem openOne_shape {root : Digest320} {height width q : ℕ} {o : Opening}
    (h : Id.run (openOneWithHash (m := Id) H root height width q o) = true) :
    o.leaf.length = width ∧ o.path.length = height := by
  by_contra hs
  simp only [Id.run, openOneWithHash, hs, ↓reduceIte, pure] at h
  exact Bool.false_ne_true h

/-- `openAllWithHash` consumes one opening per position. -/
theorem openAll_length {root : Digest320} {height width : ℕ} :
    ∀ (ps : List ℕ) (os : List Opening) (rows : List (List K)) (rest : List Opening),
      Id.run (openAllWithHash (m := Id) H root height width ps os) = some (rows, rest) →
        os.length = ps.length + rest.length ∧ rows = (os.take ps.length).map (·.leaf)
  | [], os, rows, rest, h => by
    simp only [Id.run, openAllWithHash, pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp
  | _ :: _, [], _, _, h => by simp [Id.run, openAllWithHash, pure] at h
  | q :: qs, o :: os, rows, rest, h => by
    simp only [Id.run, openAllWithHash, bind] at h
    split at h
    · cases hr : openAllWithHash (m := Id) H root height width qs os with
      | none => simp [hr, pure] at h
      | some v =>
        obtain ⟨rows', rest'⟩ := v
        rw [hr] at h
        simp only [pure, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := openAll_length qs os rows' rest' hr
        refine ⟨by rw [List.length_cons, List.length_cons, h1]; omega, by simp [h2]⟩
    · simp [pure] at h

/-- `openAllWithHash` accepts at each position the opening at the same index. -/
theorem openAll_openOne {root : Digest320} {height width : ℕ} :
    ∀ (ps : List ℕ) (os : List Opening) (rows : List (List K)) (rest : List Opening),
      Id.run (openAllWithHash (m := Id) H root height width ps os) = some (rows, rest) →
        ∀ k (hk : k < ps.length) (ho : k < os.length),
          Id.run (openOneWithHash (m := Id) H root height width ps[k] os[k]) = true
  | [], _, _, _, _, k, hk, _ => by simp at hk
  | _ :: _, [], _, _, h, _, _, _ => by simp [Id.run, openAllWithHash, pure] at h
  | q :: qs, o :: os, rows, rest, h, k, hk, ho => by
    simp only [Id.run, openAllWithHash, bind] at h
    split at h
    · rename_i hok
      cases hr : openAllWithHash (m := Id) H root height width qs os with
      | none => simp [hr, pure] at h
      | some v =>
        obtain ⟨rows', rest'⟩ := v
        rcases k with _ | k
        · exact hok
        · exact openAll_openOne qs os rows' rest' hr k (by simpa using hk) (by simpa using ho)
    · simp [pure] at h

/-- **A phase `openAllWithHash` opens entirely, of the shape and at the queries' positions, is
opened by `openPhaseWithHash`**, with the same leaves. -/
theorem openPhase_of_openAll {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {phase : List Opening} {rows : List (List K)} {rest : List Opening}
    (hshape : ∀ o ∈ phase, LeafShaped width row o.leaf ∧ o.path.length = height)
    (hidx : phase.map Opening.leafIndex = ps)
    (h : Id.run (openAllWithHash (m := Id) H root height (width - row + row) ps phase) =
      some (rows, rest)) :
    Id.run (openPhaseWithHash (m := Id) H root height width row ps phase) = some rows := by
  rw [openPhaseWithHash_eq_openAll, ite_eq_left ⟨hshape, hidx⟩, Id.run_map, h]
  rfl

/-- **A phase at the queries' positions whose every opening leads with the commitment's zeros and
`openOneWithHash` accepts at its query** gives its leaves. -/
theorem openPhase_eq_leaves {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {phase : List Opening} (hl : phase.length = ps.length)
    (hz : ∀ o ∈ phase, o.leaf.take (width - row) = List.replicate (width - row) 0)
    (hok : ∀ k (hk : k < ps.length) (ho : k < phase.length),
      Id.run (openOneWithHash (m := Id) H root height (width - row + row) ps[k] phase[k]) = true)
    (hidx : phase.map Opening.leafIndex = ps) :
    Id.run (openPhaseWithHash (m := Id) H root height width row ps phase) =
      some (phase.map (·.leaf)) := by
  have hall : ∀ (qs : List ℕ) (os : List Opening), os.length = qs.length →
      (∀ k (hk : k < qs.length) (ho : k < os.length),
        Id.run (openOneWithHash (m := Id) H root height (width - row + row) qs[k] os[k]) =
          true) →
      Id.run (openAllWithHash (m := Id) H root height (width - row + row) qs os) =
        some (os.map (·.leaf), []) := by
    intro qs
    induction qs with
    | nil => intro os hl _; cases os <;> simp_all [Id.run, openAllWithHash, pure]
    | cons q qs ih =>
      intro os hl hok
      cases os with
      | nil => simp at hl
      | cons o os =>
        have h0 := hok 0 (by simp) (by simp)
        have ih' := ih os (by simpa using hl)
          (fun k hk ho ↦ hok (k + 1) (by simpa using hk) (by simpa using ho))
        simp only [List.getElem_cons_zero, Id.run] at h0 ih'
        simp only [Id.run, openAllWithHash, bind, h0, ↓reduceIte, ih', pure, Option.map_some,
          List.map_cons]
  refine openPhase_of_openAll H (fun o ho ↦ ?_) hidx (hall ps phase hl hok)
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
  have hs := openOne_shape H (hok k (by omega) hk)
  exact ⟨⟨hs.1, hz _ ho⟩, hs.2⟩

/-- **What an accepted phase is**: of the shape, at the queries' positions, opened by
`openAllWithHash` with nothing left. -/
theorem openPhase_some {root : Digest320} {height width row : ℕ} {ps : List ℕ}
    {phase : List Opening} {rows : List (List K)}
    (h : Id.run (openPhaseWithHash (m := Id) H root height width row ps phase) = some rows) :
    (∀ o ∈ phase, LeafShaped width row o.leaf ∧ o.path.length = height) ∧
      phase.map Opening.leafIndex = ps ∧
      Id.run (openAllWithHash (m := Id) H root height (width - row + row) ps phase) =
        some (rows, []) := by
  rw [openPhaseWithHash_eq_openAll] at h
  split_ifs at h with hc
  · obtain ⟨hshape, hidx⟩ := hc
    refine ⟨hshape, hidx, ?_⟩
    have hlen : phase.length = ps.length := by rw [← hidx, List.length_map]
    rcases hr : Id.run (openAllWithHash (m := Id) H root height (width - row + row) ps phase) with
      _ | ⟨rows', rest⟩
    · rw [Id.run_map, hr] at h
      simp at h
    · rw [Id.run_map, hr] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hl := (openAll_length H ps phase rows' rest hr).1
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      rfl
  · simp at h

end Phase

end LeanPcs

end
