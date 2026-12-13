/-
  Guest.Functions.Whir.CStepsAgree

  The query steps of a run along the carried run (`qstT`), equal to the deployed run's.
-/

module

import Guest.Functions.Whir.CRunBack
public import Guest.Functions.Whir.CInvRound
public import Guest.AcceptableChild
import Guest.Functions.Common.Run

/-!
# The query steps along the carried run

`StepsAgree` speaks of the deployed run's query steps (`Limits.queryStepsOf`); `qstT` lists the
same steps along the carried run (`Tables.runT`), and they are equal on a carried sponge
(`qstT_eq`). They split at a `bind` past a run of its first part (`qstT_bind`). `rounds_plain`: a
level's fold rounds, carried. `CStepsEq.lean` reads the honest run's steps level by level.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.Functions.Tables (TSt runT TCar runT_of_runId runId_of_runT tcar_none
  runT_bind)
open Common.KeccakHash Common.Transcript Iop Pcs.Verifier
open Common Common.Parameters

@[expose] public section

variable {α : Type}

/-! ## Query steps along the carried run -/

/-- **The query steps of the carried run**: each `query` as its tree's height and its positions,
each with its opening. -/
def qstT : VerifierProgram α → TSt → List (ℕ × List (ℕ × Opening))
  | .ret _, _ => []
  | .fail, _ => []
  | .read k, s => match s.stream, s.ground with
    | x :: xs, none => qstT (k x) { s with sponge := s.sponge.absorb x dsObserve, stream := xs }
    | _, _ => []
  | .sample k, s => match s.ground with
    | some c => qstT (k c) { s with ground := none }
    | none => qstT (k s.sponge.squeeze.1) { s with sponge := s.sponge.squeeze.2 }
  | .grind bits k, s => match s.stream, s.ground with
    | n :: xs, none =>
      if powOk bits (Keccak.lane (s.sponge.nonceState n) 2) then
        qstT k { s with
          sponge := Fs.mk (s.sponge.nonceState n) []
          ground := some (challengeOf (s.sponge.nonceState n))
          stream := xs }
      else []
    | _, _ => []
  | .commit height width rr k, s => match s.stream, s.ground with
    | x0 :: x1 :: xs, none =>
      qstT k { s with
        sponge := (s.sponge.absorb x0 dsObserve).absorb x1 dsObserve
        stream := xs
        roots := s.roots ++ [(digestFromHalves (x0, x1), height, width, rr)] }
    | _, _ => []
  | .query i ps k, s => match s.roots[i]?, s.openings with
    | some (root, height, width, row), phase :: rest =>
      match Id.run (openPhaseWithHash (m := Id) keccak256 root height width row ps phase) with
      | some rows => (height, ps.zip phase) :: qstT (k rows) { s with openings := rest }
      | none => []
    | _, _ => []

/-- The deployed grind's steps from a carried sponge. -/
theorem qs_grind_carried (bits : ℕ) (k : VerifierProgram α) {s : Fs} {sp : Sponge}
    (hs : s.Carries sp) (n : E) (rest : List E) (os : List (List Opening))
    (roots : List (Digest256 × ℕ × ℕ × ℕ)) :
    Guest.Limits.queryStepsOf (.grind bits k) ⟨sp, n :: rest, os, roots⟩ =
      if powOk bits (Keccak.lane (s.nonceState n) 2) = true then
        Guest.Limits.queryStepsOf k
          ⟨⟨s.nonceState n, [], some (challengeOf (s.nonceState n))⟩, rest, os, roots⟩
      else [] := by
  have ha := carries_absorb hs n dsPowNonce
  have hp := perm_eq ha
  obtain ⟨st, p, g⟩ := sp
  have h3 : g = none := hs.2.2
  subst h3
  rw [Fs.nonceState, ← hp]
  rfl

/-- **The carried run's steps are the deployed run's** on every sponge the state carries. -/
theorem qstT_eq (p : VerifierProgram α) : ∀ (st : TSt) (sp : Sponge),
    TCar st.sponge st.ground sp →
    Guest.Limits.queryStepsOf p ⟨sp, st.stream, st.openings, st.roots⟩ = qstT p st := by
  induction p with
  | ret b => intro st sp _; rfl
  | fail => intro st sp _; rfl
  | read k ih =>
    intro st sp hs
    obtain ⟨s, g, stream, os, R⟩ := st
    obtain ⟨S, P, G⟩ := sp
    obtain ⟨h1, h2, h3⟩ := hs
    simp only at h1 h2 h3
    subst G
    match stream, g with
    | [], _ => rfl
    | _ :: _, some _ => rfl
    | x :: xs, none =>
      exact ih x ⟨s.absorb x dsObserve, none, xs, os, R⟩ _
        (carries_absorb (s := s) (sp := ⟨S, P, none⟩) ⟨h1, h2, rfl⟩ x dsObserve)
  | sample k ih =>
    intro st sp hs
    obtain ⟨s, g, stream, os, R⟩ := st
    obtain ⟨S, P, G⟩ := sp
    obtain ⟨h1, h2, h3⟩ := hs
    simp only at h1 h2 h3
    subst G
    cases g with
    | some c => exact ih c ⟨s, none, stream, os, R⟩ ⟨S, P, none⟩ ⟨h1, h2, rfl⟩
    | none =>
      have hs' : s.Carries ⟨S, P, none⟩ := ⟨h1, h2, rfl⟩
      obtain ⟨e1, e2⟩ := carries_squeeze hs'
      have c2 := ih s.squeeze.1 ⟨s.squeeze.2, none, stream, os, R⟩ _ e2
      show Guest.Limits.queryStepsOf (k (Id.run (Common.Transcript.squeeze (m := Id) keccakF1600 ⟨S, P, none⟩)).1)
        ⟨(Id.run (Common.Transcript.squeeze (m := Id) keccakF1600 ⟨S, P, none⟩)).2, stream, os, R⟩ = _
      rw [e1]; exact c2
  | grind b k ih =>
    intro st sp hs
    obtain ⟨s, g, stream, os, R⟩ := st
    obtain ⟨S, P, G⟩ := sp
    obtain ⟨h1, h2, h3⟩ := hs
    simp only at h1 h2 h3
    subst G
    match stream, g with
    | [], _ => rfl
    | _ :: _, some _ => rfl
    | n :: xs, none =>
      rw [qs_grind_carried b k (s := s) (sp := ⟨S, P, none⟩) ⟨h1, h2, rfl⟩ n xs os R]
      show _ = if powOk b (Keccak.lane (s.nonceState n) 2) = true then _ else _
      split
      · exact ih ⟨⟨s.nonceState n, []⟩, some (challengeOf (s.nonceState n)), xs, os, R⟩
          ⟨s.nonceState n, [], some (challengeOf (s.nonceState n))⟩ ⟨rfl, rfl, rfl⟩
      · rfl
  | commit hh ww rr k ih =>
    intro st sp hs
    obtain ⟨s, g, stream, os, R⟩ := st
    obtain ⟨S, P, G⟩ := sp
    obtain ⟨h1, h2, h3⟩ := hs
    simp only at h1 h2 h3
    subst G
    match stream, g with
    | [], _ => rfl
    | [_], _ => rfl
    | _ :: _ :: _, some _ => rfl
    | x0 :: x1 :: xs, none =>
      have c1 := carries_absorb (s := s) (sp := ⟨S, P, none⟩) ⟨h1, h2, rfl⟩ x0 dsObserve
      have c2 := carries_absorb c1 x1 dsObserve
      exact ih ⟨(s.absorb x0 dsObserve).absorb x1 dsObserve, none, xs, os,
        R ++ [(digestFromHalves (x0, x1), hh, ww, rr)]⟩ _ c2
  | query i ps k ih =>
    intro st sp hs
    obtain ⟨s, g, stream, os, R⟩ := st
    cases hR : R[i]? with
    | none => simp [Guest.Limits.queryStepsOf, qstT, hR]
    | some v =>
      obtain ⟨root, height, width, row⟩ := v
      cases os with
      | nil => simp [Guest.Limits.queryStepsOf, qstT, hR]
      | cons phase rest =>
        simp only [Guest.Limits.queryStepsOf, qstT, hR]
        cases hop : Id.run (openPhaseWithHash (m := Id) keccak256 root height width row ps
            phase) with
        | none => rfl
        | some rows =>
          simp only
          exact congrArg _ (ih rows ⟨s, g, stream, rest, R⟩ sp hs)

/-- **A sequence's steps split** past a carried run of its first part. -/
theorem qstT_bind {β : Type} (f : α → VerifierProgram β) : ∀ (p : VerifierProgram α) (st : TSt)
    (a : α) (st' : TSt), runT p st = some (a, st') → qstT (p.bind f) st = qstT p st ++ qstT (f a) st'
  | .ret b, st, a, st', h => by
    simp only [runT, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | .fail, _, _, _, h => by simp [runT] at h
  | .read k, ⟨s, g, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => simp [runT] at h
    | _ :: _, some _, h => simp [runT] at h
    | x :: xs, none, h => exact qstT_bind f (k x) _ a st' h
  | .sample k, ⟨s, g, stream, os, R⟩, a, st', h => by
    cases g with
    | some c => exact qstT_bind f (k c) _ a st' h
    | none => exact qstT_bind f (k s.squeeze.1) _ a st' h
  | .grind b k, ⟨s, g, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => simp [runT] at h
    | _ :: _, some _, h => simp [runT] at h
    | n :: xs, none, h =>
      simp only [runT] at h
      split at h
      · rename_i hp
        show (if powOk b (Keccak.lane (s.nonceState n) 2) = true then _ else _) =
          (if powOk b (Keccak.lane (s.nonceState n) 2) = true then _ else _) ++ _
        simp only [hp, ↓reduceIte]
        exact qstT_bind f k _ a st' h
      · simp at h
  | .commit hh ww rr k, ⟨s, g, stream, os, R⟩, a, st', h => by
    match stream, g, h with
    | [], _, h => simp [runT] at h
    | [_], _, h => simp [runT] at h
    | _ :: _ :: _, some _, h => simp [runT] at h
    | x0 :: x1 :: xs, none, h => exact qstT_bind f k _ a st' h
  | .query i ps k, ⟨s, g, stream, os, R⟩, a, st', h => by
    cases hR : R[i]? with
    | none => simp [runT, hR] at h
    | some v =>
      obtain ⟨root, height, width, row⟩ := v
      cases os with
      | nil => simp [runT, hR] at h
      | cons phase rest =>
        simp only [runT, hR] at h
        cases hop : Id.run (openPhaseWithHash (m := Id) keccak256 root height width row ps
            phase) with
        | none => simp [hop] at h
        | some rows =>
          simp only [hop] at h
          simp only [VerifierProgram.bind, qstT, hR, hop, List.cons_append]
          exact congrArg _ (qstT_bind f (k rows) _ a st' h)

/-- The fold rounds of a level of the honest run, carried, to a sponge `Sim` to theirs. -/
theorem rounds_plain {n : ℕ} {s : WhirState} {S : KeccakState} {rw rest : List E} {os : List (List Opening)}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {p : WhirState × List FoldRound} {st1 : TSt}
    (hc : ∃ sp, (⟨S, []⟩ : Fs).Carries sp) (hrl : rw.length = 5 * n) (hok : RoundsOk n S rw)
    (h : runT (foldRounds n s) ⟨⟨S, []⟩, none, rw ++ rest, os, R⟩ = some (p, st1)) :
    p = roundsSpec n s S rw ∧ st1.sponge.Sim ⟨roundsCap n S rw, []⟩ ∧
      st1 = ⟨st1.sponge, none, rest, os, R⟩ := by
  obtain ⟨F'', hs, e⟩ := runT_of_runsTo (foldRounds_run n s S rw hrl hok) hc rest os R
  rw [e] at h
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, hs, rfl⟩


end
end LeanVM.Guest.Functions.Whir
