/-
  Guest.Functions.VerifySub.RunId

  Deployed runs of the Spec's programs, for the completeness direction: a sequence's run splits,
  a run's query steps split, and a deployed run that reads all it is given is a `RunsWith`.
-/

module

public import Guest.Functions.Whir.Interface
public import Guest.Functions.Tables.RunF
public import Guest.AcceptableChild
public import Zkvm.FiatShamir.WithHashBridge
public import Zkvm.Verifier.Deferred
import Guest.Functions.Common.Run

/-!
# Deployed runs, for completeness

* `runId_bind_some`: a run of `p.bind f` is a run of `p`, then of `f`.
* `queryStepsOf_bind`: the query steps of `p.bind f` are `p`'s, then `f a`'s, past a run of `p`
  to `a`.
* `runsWith_of_runId`: a run that reads all the words and openings it is given, from a carried
  sponge to one with no ground challenge, is a `RunsWith`.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Protocol.Verifier LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common Common.Parameters
open LeanVM.Protocol Snark LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile Iop
  LeanVM.Protocol.Verifier Common Common.KeccakHash Common.Transcript

@[expose] public section

variable {α β : Type}

/-- **A sequence's run splits.** -/
theorem runId_bind_some {p : VerifierProgram α} {f : α → VerifierProgram β}
    {st : TypedState} {r : β × TypedState}
    (h : runId (p.bind f) st = some r) :
    ∃ a st', runId p st = some (a, st') ∧ runId (f a) st' = some r := by
  rw [run_bind] at h
  obtain ⟨⟨a, st'⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨a, st', h1, h2⟩

/-- A query's run, past its root and phase. -/
theorem runId_query (i : ℕ) (ps : List ℕ) (k : List (List K) → VerifierProgram α) (sp : Sponge)
    (stream : List E) (phase : List Opening) (rest : List (List Opening))
    (R : List (Digest256 × ℕ × ℕ × ℕ)) {root : Digest256} {height width row : ℕ}
    (hR : R[i]? = some (root, height, width, row)) :
    runId (VerifierProgram.query i ps k) ⟨sp, stream, phase :: rest, R⟩ =
      match Id.run (openPhaseWithHash (m := Id) keccak256 root height width row ps phase) with
      | some rows => runId (k rows) ⟨sp, stream, rest, R⟩
      | none => none := by
  simp only [runId, runTyped, hR]
  rfl

/-- A query's run fails without its root or a phase. -/
theorem runId_query_none (i : ℕ) (ps : List ℕ) (k : List (List K) → VerifierProgram α)
    (st : TypedState)
    (h : st.roots[i]? = none ∨ st.openings = []) :
    runId (VerifierProgram.query i ps k) st = none := by
  obtain ⟨sp, stream, os, R⟩ := st
  simp only at h
  rcases h with h | rfl
  · simp only [runId, runTyped, h]
    rfl
  · simp only [runId, runTyped]
    rcases R[i]? with _ | ⟨root, height, width, row⟩ <;> rfl

/-- A query's steps, past its root and phase. -/
theorem queryStepsOf_query (i : ℕ) (ps : List ℕ) (k : List (List K) → VerifierProgram α)
    (sp : Sponge) (stream : List E) (phase : List Opening) (rest : List (List Opening))
    (R : List (Digest256 × ℕ × ℕ × ℕ)) {root : Digest256} {height width row : ℕ}
    (hR : R[i]? = some (root, height, width, row)) :
    Limits.queryStepsOf (VerifierProgram.query i ps k) ⟨sp, stream, phase :: rest, R⟩ =
      match Id.run (openPhaseWithHash (m := Id) keccak256 root height width row ps phase) with
      | some rows => (height, ps.zip phase) :: Limits.queryStepsOf (k rows) ⟨sp, stream, rest, R⟩
      | none => [] := by
  simp only [Limits.queryStepsOf, hR]
  rfl

/-- **A sequence's query steps split** past a run of its first part. -/
theorem queryStepsOf_bind (f : α → VerifierProgram β) : ∀ (p : VerifierProgram α)
    (st : TypedState) (a : α) (st' : TypedState), runId p st = some (a, st') →
      Limits.queryStepsOf (p.bind f) st = Limits.queryStepsOf p st ++ Limits.queryStepsOf (f a) st'
  | .ret b, st, a, st', h => by
    have e : runId (VerifierProgram.ret b) st = some (b, st) := rfl
    rw [e, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .fail, _, _, _, h => absurd h (by rintro ⟨⟩)
  | .read k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | x :: xs, none, h => exact queryStepsOf_bind f (k x) _ a st' h
  | .sample k, st, a, st', h => queryStepsOf_bind f (k _) _ a st' h
  | .grind bits k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | n :: xs, none, h =>
      simp only [runId, runTyped] at h
      simp only [VerifierProgram.bind, Limits.queryStepsOf]
      generalize absorbNonce (m := Id) keccakF1600 ⟨S0, P0, none⟩ n = N at h ⊢
      obtain ⟨pw, sp'⟩ := N
      change (if powOk bits pw = true then _ else _) = _ at h
      split at h
      · rename_i hp
        change (if powOk bits pw = true then _ else _) =
          (if powOk bits pw = true then _ else _) ++ _
        simp only [hp, ↓reduceIte]
        exact queryStepsOf_bind f k _ a st' h
      · exact absurd h (by rintro ⟨⟩)
  | .commit hh ww rr k, ⟨⟨S0, P0, g⟩, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => exact absurd h (by rintro ⟨⟩)
    | [_], _, h => exact absurd h (by rintro ⟨⟩)
    | _ :: _ :: _, some _, h => exact absurd h (by rintro ⟨⟩)
    | x0 :: x1 :: xs, none, h => exact queryStepsOf_bind f k _ a st' h
  | .query i ps k, ⟨sp, stream, os, R⟩, a, st', h => by
    cases hR : R[i]? with
    | none =>
      rw [runId_query_none _ _ _ _ (Or.inl hR)] at h
      exact absurd h (by rintro ⟨⟩)
    | some v =>
      obtain ⟨root, height, width, row⟩ := v
      cases os with
      | nil =>
        rw [runId_query_none _ _ _ _ (Or.inr rfl)] at h
        exact absurd h (by rintro ⟨⟩)
      | cons phase rest =>
        rw [runId_query _ _ _ _ _ _ _ _ hR] at h
        rw [show (VerifierProgram.query i ps k).bind f =
          VerifierProgram.query i ps fun rows ↦ (k rows).bind f from rfl,
          queryStepsOf_query _ _ _ _ _ _ _ _ hR, queryStepsOf_query _ _ _ _ _ _ _ _ hR]
        split at h
        · rename_i rows hrows
          simp only [List.cons_append]
          exact congrArg _ (queryStepsOf_bind f (k rows) _ a st' h)
        · exact absurd h (by rintro ⟨⟩)

/-- A program's successful typed run returns what the program may return. -/
theorem returns_of_runTyped (H : Bytes → Id Digest256) (F : KeccakState → Id KeccakState)
    {p : VerifierProgram α} : ∀ {s : TypedState} {a : α} {s' : TypedState},
      runTyped (m := Id) H F p s = some (a, s') → VerifierProgram.Returns p a := by
  induction p with
  | ret b =>
    intro s a s' h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact .ret b
  | fail => intro s a s' h; cases h
  | read k ih =>
    intro s a s' h
    simp only [runTyped] at h
    split at h
    · next x xs _ _ => exact .read x (ih x h)
    · cases h
  | sample k ih =>
    intro s a s' h
    exact .sample _ (ih _ (s := { s with sponge := (squeeze (m := Id) F s.sponge).2 }) h)
  | grind bits k ih =>
    intro s a s' h
    simp only [runTyped] at h
    split at h
    · next n xs _ _ =>
      change (if powOk bits (absorbNonce (m := Id) F s.sponge n).1 = true then _ else _) = _ at h
      split at h
      · exact .grind bits (ih h)
      · cases h
    · cases h
  | commit height width row k ih =>
    intro s a s' h
    simp only [runTyped] at h
    split at h
    · exact .commit height width row (ih h)
    · cases h
  | query i ps k ih =>
    intro s a s' h
    obtain ⟨_, _, _, _, _, _, rows, -, -, -, h⟩ := (runTyped_query_eq_some_iff H F i ps k s _).mp h
    exact .query i ps rows (ih rows h)

/-- A program's successful deployed run returns what the program may return. -/
theorem returns_of_runId {p : VerifierProgram α} {s : TypedState} {a : α} {s' : TypedState}
    (h : runId p s = some (a, s')) : VerifierProgram.Returns p a :=
  returns_of_runTyped keccak256 keccakF1600 h

/-- **A run reading all it is given is a `RunsWith`**: from a sponge the guest carries to one with
no ground challenge. -/
theorem runsWith_of_runId {p : VerifierProgram α} {s : Fs} {sp : Sponge} (hs : s.Carries sp)
    {xs : List E} {os : List (List Opening)} {R : List (Digest256 × ℕ × ℕ × ℕ)} {a : α}
    {t : TypedState} (h : runId p ⟨sp, xs, os, R⟩ = some (a, t))
    (hst : t.stream = []) (hos : t.openings = []) (hg : t.sponge.ground = none) :
    Whir.RunsWith p s xs os R a (Tables.fsOfT t.sponge) t.roots := by
  obtain ⟨s', hT, hcar⟩ := Tables.runT_of_runId p ⟨s, none, xs, os, R⟩ sp hs a t h
  obtain ⟨pre, opre, hs1, ho1, hf⟩ := Tables.runT_frame p _ a _ hT
  simp only [hst, hos, List.append_nil] at hs1 ho1
  subst hs1 ho1
  intro sp2 hs2 rest orest
  have e := hf rest orest
  obtain ⟨sp', hc, hr⟩ := Tables.runId_of_runT p ⟨s, none, xs ++ rest, os ++ orest, R⟩ sp2 hs2 a _ e
  refine ⟨sp', ?_, hr⟩
  obtain ⟨h1, h2, h3⟩ := hc
  exact ⟨h1.trans hcar.1.symm, h2.trans hcar.2.1.symm, h3.trans hg⟩

end
end LeanVM.Guest.Functions.VerifySub
