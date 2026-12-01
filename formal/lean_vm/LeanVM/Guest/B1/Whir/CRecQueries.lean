/-
  LeanVM.Guest.B1.Whir.CRecQueries

  A child's queries (`Hints.childQueries`, read off its proof's openings) are its deferring verifier's query steps on a run that consumes every opening, so its Merkle hints (`Hints.merkleHints` of them) are `Hints.levelHints` of its query steps, one level per step.
-/

module

public import LeanVM.Guest.B1.Whir.CCapsRun
public import LeanVM.Guest.Hints

/-!
# A child's queries are its query steps

* `RunSteps`, `runId_steps`: on a run of `p` from `st` to `st'`, the openings consumed are the query steps' phases, and each step's openings are at its positions, with paths of its height;
* `childQueries_eq`: on a run that consumes every opening, each step at some position, a child's queries are its deferring verifier's query steps;
* `stepsHints`, `merkleHints_steps`: `Hints.merkleHints` over the steps and the openings they consume is `Hints.levelHints` per step, the first `first`;
* `childMerkleHints_eq`: a child's Merkle hints are `stepsHints true` of its query steps; `levelHints_zip`: a step's level is its phase's.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.VerifySub (runId_query runId_query_none queryStepsOf_query)
open LeanVM.Node

@[expose] public section

variable {α : Type}

/-- A query step's height and positions. -/
def stepQ (s : ℕ × List (ℕ × Opening)) : ℕ × List ℕ := (s.1, s.2.map Prod.fst)

/-- **What a run of `p` from `st` to `st'` says of its query steps**: the openings it consumes are the steps' phases,
and each step's openings are at its positions, with paths of its height. -/
def RunSteps (p : VerifierProgram α) (st st' : VerifierProgramState) : Prop :=
  st.openings = (Limits.queryStepsOf p st).map (fun s => s.2.map Prod.snd) ++ st'.openings ∧
    ∀ s ∈ Limits.queryStepsOf p st, ∀ q ∈ s.2, q.2.path.length = s.1 ∧ q.2.leafIndex = q.1

/-- **A run's query steps.** -/
theorem runId_steps : ∀ (p : VerifierProgram α) (st : VerifierProgramState) (a : α)
    (st' : VerifierProgramState), runId p st = some (a, st') → RunSteps p st st'
  | .ret b, st, a, st', h => by
    have e : runId (VerifierProgram.ret b) st = some (b, st) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun s hs => by simp [Limits.queryStepsOf] at hs⟩
  | .fail, _, _, _, h => absurd h (by rintro ⟨⟩)
  | .read k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | x :: xs, none, h => exact runId_steps (k x) _ a st' h
  | .sample k, st, a, st', h => runId_steps (k _) _ a st' h
  | .grind bits k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | n :: xs, none, h =>
      simp only [runId, Compile.runWithHash] at h
      unfold RunSteps
      simp only [Limits.queryStepsOf]
      generalize absorbNonce (m := Id) keccakF1600 ⟨S0, P0, none⟩ n = N at h ⊢
      obtain ⟨pw, sp'⟩ := N
      change (if powOk bits pw = true then _ else _) = _ at h
      split at h
      · rename_i hp
        obtain ⟨h1, h2⟩ := runId_steps k _ a st' h
        refine ⟨?_, ?_⟩
        · change _ = List.map _ (if powOk bits pw = true then _ else _) ++ _
          simp only [hp, ↓reduceIte]
          exact h1
        · intro s hs
          change s ∈ (if powOk bits pw = true then _ else _) at hs
          simp only [hp, ↓reduceIte] at hs
          exact h2 s hs
      · exact absurd h (by rintro ⟨⟩)
  | .commit hh ww k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | [_], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | x0 :: x1 :: xs, none, h => exact runId_steps k _ a st' h
  | .query i ps k, ⟨sp, stream, os, R⟩, a, st', h => by
    cases hR : R[i]? with
    | none =>
      rw [runId_query_none _ _ _ _ (Or.inl hR)] at h
      exact absurd h (by rintro ⟨⟩)
    | some v =>
      obtain ⟨root, height, width⟩ := v
      cases os with
      | nil =>
        rw [runId_query_none _ _ _ _ (Or.inr rfl)] at h
        exact absurd h (by rintro ⟨⟩)
      | cons phase rest =>
        rw [runId_query _ _ _ _ _ _ _ _ hR] at h
        unfold RunSteps
        rw [queryStepsOf_query _ _ _ _ _ _ _ _ hR]
        split at h
        · rename_i rows hrows
          obtain ⟨h1, h2⟩ := runId_steps (k rows) _ a st' h
          obtain ⟨hlen, -, hidx, -⟩ := phase_of_some hrows
          obtain ⟨hshape, -, -⟩ := openPhase_some keccak256 hrows
          refine ⟨?_, ?_⟩
          · simp only at h1 ⊢
            rw [List.map_cons, List.cons_append, ← h1, List.map_snd_zip (by omega)]
          · intro s hs q hq
            rcases List.mem_cons.mp hs with rfl | hs
            · have hqp : q.2 ∈ phase := (List.of_mem_zip hq).2
              refine ⟨(hshape q.2 hqp).2, ?_⟩
              rw [← hidx] at hq
              obtain ⟨j, hj, e⟩ := List.getElem_of_mem hq
              rw [List.getElem_zip] at e
              rw [← e]
              simp
            · exact h2 s hs q hq
        · exact absurd h (by rintro ⟨⟩)

/-- **A child's queries are its deferring verifier's query steps**, on a run that consumes every opening, each step at
some position. -/
theorem childQueries_eq {bytecode : List K} {seed : Digest} {c : Child} {a : Bool}
    {st' : VerifierProgramState}
    (h : runId (deferringVerifierProgram c.freshClaim bytecode (statementDigest seed c.statement))
      (Coverage.childVerifierStart seed c) = some (a, st')) (ho : st'.openings = [])
    (hne : ∀ s ∈ Limits.queryStepsOf (deferringVerifierProgram c.freshClaim bytecode
      (statementDigest seed c.statement)) (Coverage.childVerifierStart seed c), s.2 ≠ []) :
    Hints.childQueries c = (Limits.queryStepsOf (deferringVerifierProgram c.freshClaim bytecode
      (statementDigest seed c.statement)) (Coverage.childVerifierStart seed c)).map stepQ := by
  obtain ⟨h1, h2⟩ := runId_steps _ _ _ _ h
  have e : c.proof.openings = (Coverage.childVerifierStart seed c).openings := rfl
  unfold Hints.childQueries
  rw [e, h1, ho, List.append_nil, List.map_map]
  refine List.map_congr_left fun s hs => ?_
  have hq := h2 s hs
  have hn := hne s hs
  obtain ⟨height, qs⟩ := s
  cases qs with
  | nil => exact absurd rfl hn
  | cons q qs =>
    refine Prod.ext ?_ ?_
    · simp only [Function.comp_apply, List.map_cons, List.head?_cons, Option.map_some, Option.getD_some, stepQ]
      exact (hq q List.mem_cons_self).1
    · simp only [Function.comp_apply, List.map_map, stepQ]
      exact List.map_congr_left fun x hx => (hq x hx).2

/-- The Merkle hints of query steps: `Hints.levelHints` per step, at its height, query count and phase, the first
`first`. -/
def stepsHints : Bool → List (ℕ × List (ℕ × Opening)) → List (String × Hints.Entry)
  | _, [] => []
  | first, s :: ss => Hints.levelHints first s.1 s.2.length (s.2.map Prod.snd) ++ stepsHints false ss

/-- **`Hints.merkleHints` over query steps and the openings they consume** is `stepsHints`. -/
theorem merkleHints_steps : ∀ (first : Bool) (steps : List (ℕ × List (ℕ × Opening))) (rest : List (List Opening)),
    Hints.merkleHints first (steps.map stepQ) (steps.map (fun s => s.2.map Prod.snd) ++ rest) = stepsHints first steps
  | _, [], _ => by simp [Hints.merkleHints, stepsHints]
  | first, s :: ss, rest => by
    rw [List.map_cons, List.map_cons, List.cons_append, Hints.merkleHints, merkleHints_steps false ss rest, stepsHints,
      stepQ, List.length_map]

/-- **A child's Merkle hints are its query steps' levels**, on a run that consumes every opening, each step at some
position. -/
theorem childMerkleHints_eq {bytecode : List K} {seed : Digest} {c : Child} {a : Bool}
    {st' : VerifierProgramState}
    (h : runId (deferringVerifierProgram c.freshClaim bytecode (statementDigest seed c.statement))
      (Coverage.childVerifierStart seed c) = some (a, st')) (ho : st'.openings = [])
    (hne : ∀ s ∈ Limits.queryStepsOf (deferringVerifierProgram c.freshClaim bytecode
      (statementDigest seed c.statement)) (Coverage.childVerifierStart seed c), s.2 ≠ []) :
    Hints.merkleHints true (Hints.childQueries c) c.proof.openings =
      stepsHints true (Limits.queryStepsOf (deferringVerifierProgram c.freshClaim bytecode
        (statementDigest seed c.statement)) (Coverage.childVerifierStart seed c)) := by
  obtain ⟨h1, -⟩ := runId_steps _ _ _ _ h
  have e : c.proof.openings = (Coverage.childVerifierStart seed c).openings := rfl
  rw [childQueries_eq h ho hne, e, h1, merkleHints_steps]

/-- A step at the positions `ps` of the phase `phase`, as long, is the level of `phase`. -/
theorem levelHints_zip (first : Bool) (depth : ℕ) {ps : List ℕ} {phase : List Opening}
    (hlen : phase.length = ps.length) :
    Hints.levelHints first depth (ps.zip phase).length ((ps.zip phase).map Prod.snd) =
      Hints.levelHints first depth ps.length phase := by
  rw [List.length_zip, List.map_snd_zip (by omega), hlen, Nat.min_self]
end
end LeanVM.Guest.B1.Whir
