module

public import LeanVM.Pcs.Zk.Steps.Follows

/-!
# Scripts that ask the same kinds of moves

Two scripts are alike (`Alike`) when they ask moves of the same kinds in the same order, whatever
the scalars they send, the matrices they commit and the rows they are shown. The honest prover's
program on two inputs of the levels' lengths is such a pair (`alike_proveWhir`, in
`MerkleBadAlikeProve.lean`).

Alike scripts that send the same messages against the answers of a history (`answersOf`: its
challenges and its openings, in order) reach the same moves after that history and follow it
together (`reaches_of_alike`, `follows_of_alike`). So the honest prover's strategy on an input
reaches a move after a history, or follows it, according to the messages the input sends against
the history's answers alone (`reaches_iff_of_messages`, `follows_iff_of_messages`, with
`alike_proveWhir`), for every history: no opening need be the verifier's.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Prover (Script)
open LeanPcs.Prover

/-- **The answers a history gave**: its challenges and its openings, in order. -/
def answersOf (history : History) : Answers := ⟨challengesOf history, openingsOf history⟩

/-- **Two scripts ask moves of the same kinds in the same order**, on every challenge and whatever
rows each is shown, and end in results that `R` relates. -/
inductive Alike {α β : Type} (R : α → β → Prop) : Script α → Script β → Prop
  | ret {a : α} {b : β} : R a b → Alike R (.ret a) (.ret b)
  | send {x y : E} {k : Script α} {k' : Script β} :
      Alike R k k' → Alike R (.send x k) (.send y k')
  | sample {k : E → Script α} {k' : E → Script β} :
      (∀ c, Alike R (k c) (k' c)) → Alike R (.sample k) (.sample k')
  | grind {k : Script α} {k' : Script β} : Alike R k k' → Alike R (.grind k) (.grind k')
  | commit {w w' : Word} {k : Script α} {k' : Script β} :
      Alike R k k' → Alike R (.commit w k) (.commit w' k')
  | query {k : List (List K) → Script α} {k' : List (List K) → Script β} :
      (∀ r r', Alike R (k r) (k' r')) → Alike R (.query k) (.query k')

set_option hygiene false

/-- The hypothesis `hm` with the runs of the script and of the histories unfolded. -/
local macro "unfold_run" : tactic =>
  `(tactic| simpa only [Script.iopRun, challengesOf, openingsOf, List.filterMap_cons,
    List.headD_cons, List.tail_cons, RunState.nextRows] using hm)

/-- Refute that two different moves are equal. -/
local macro "refute" : tactic => `(tactic| (intro h; cases h; done))

/-- Close the goal where the history's next move is not the one the computation asks. -/
local macro "other_move_reaches" : tactic =>
  `(tactic| all_goals try (exfalso; refine Rpm.Free.not_reaches_query_cons_of_ne ?_ hr; refute))

/-- Close the goal where the history's next move is not the one the computation asks. -/
local macro "other_move_follows" : tactic =>
  `(tactic| all_goals try (exfalso; refine Rpm.Free.not_follows_query_cons_of_ne ?_ hf; refute))

/-- A run only appends messages: those it sends follow the ones it started with. -/
theorem iopRun_messages_append {α : Type} (S : Script α) (s : RunState) :
    ∃ new, (S.iopRun s).2.messages = s.messages ++ new := by
  induction S generalizing s with
  | ret a => exact ⟨[], by simp [Script.iopRun]⟩
  | send x k ih =>
    obtain ⟨n, h⟩ := ih { s with messages := s.messages ++ [.scalar x] }
    exact ⟨.scalar x :: n, by simp [Script.iopRun, h]⟩
  | sample k ih => exact ih _ _
  | grind k ih => exact ih _
  | commit w k ih => exact ih _
  | query k ih =>
    obtain ⟨n, h⟩ := ih s.nextRows
      { s with openings := s.openings.tail, messages := s.messages ++ [.rows s.nextRows] }
    exact ⟨.rows s.nextRows :: n, by simp [Script.iopRun, h]⟩

/-- Two runs that end with the same messages, from messages that differ in their last one only,
send the same last one. -/
theorem message_eq_of_iopRun {α β : Type} (S : Script α) (S' : Script β) (s s' : RunState)
    (ms : List Message) (m m' : Message)
    (hm : (S.iopRun { s with messages := ms ++ [m] }).2.messages =
      (S'.iopRun { s' with messages := ms ++ [m'] }).2.messages) : m = m' := by
  obtain ⟨n, h⟩ := iopRun_messages_append S { s with messages := ms ++ [m] }
  obtain ⟨n', h'⟩ := iopRun_messages_append S' { s' with messages := ms ++ [m'] }
  rw [h, h'] at hm
  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
    List.cons.injEq] at hm
  exact hm.1

/-- Asking `rows a` and answered `rows b` along a history, a computation reaches a move after it
when `a = b` and its continuation does. -/
theorem reaches_rows_cons {α : Type} {a b : List (List K)}
    {k : (Move.rows a : Move Unit).Answer → Rpm.Free (Move Unit) Move.Answer α}
    {r : (Move.rows b : Move Unit).Answer} {tail : History} {move : Move Unit} :
    (Rpm.Free.query (Move.rows a) k).Reaches (⟨.rows b, r⟩ :: tail) move ↔
      a = b ∧ (k r).Reaches tail move := by
  constructor
  · intro h
    by_cases hab : b = a
    · subst hab
      exact ⟨rfl, Rpm.Free.reaches_query_cons_self_iff.1 h⟩
    · exact absurd h (Rpm.Free.not_reaches_query_cons_of_ne (fun e ↦ hab (by injection e)))
  · rintro ⟨rfl, h⟩
    exact Rpm.Free.reaches_query_cons_self_iff.2 h

/-- Asking `rows a` and answered `rows b` along a history, a computation follows it to a result
when `a = b` and its continuation does. -/
theorem follows_rows_cons {α : Type} {a b : List (List K)} {x : α}
    {k : (Move.rows a : Move Unit).Answer → Rpm.Free (Move Unit) Move.Answer α}
    {r : (Move.rows b : Move Unit).Answer} {tail : History} :
    (Rpm.Free.query (Move.rows a) k).Follows (⟨.rows b, r⟩ :: tail) x ↔
      a = b ∧ (k r).Follows tail x := by
  constructor
  · intro h
    by_cases hab : b = a
    · subst hab
      exact ⟨rfl, Rpm.Free.follows_query_cons_self_iff.1 h⟩
    · exact absurd h (Rpm.Free.not_follows_query_cons_of_ne (fun e ↦ hab (by injection e)))
  · rintro ⟨rfl, h⟩
    exact Rpm.Free.follows_query_cons_self_iff.2 h

/-- **Alike scripts that send the same messages reach the same moves.** If two alike scripts,
from any matrices, send the same messages against the answers of a history, after the same
messages, then the second reaches after that history every move the first reaches. -/
theorem reaches_of_alike {α β : Type} {R : α → β → Prop} {S : Script α} {S' : Script β}
    (h : Alike R S S') (words words' : List Word) (history : History) (messages : List Message)
    (hm : (S.iopRun ⟨words, challengesOf history, openingsOf history, messages⟩).2.messages =
      (S'.iopRun ⟨words', challengesOf history, openingsOf history, messages⟩).2.messages)
    {move : Move Unit} (hr : (S.toIop words).Reaches history move) :
    (S'.toIop words').Reaches history move := by
  induction h generalizing words words' history messages move with
  | ret _ =>
    simp only [Script.toIop, Script.moves] at hr
    exact absurd hr Rpm.Free.not_reaches_pure
  | @send x y k k' _ ih =>
    obtain rfl : x = y := by
      have := message_eq_of_iopRun k k' ⟨words, challengesOf history, openingsOf history, []⟩
        ⟨words', challengesOf history, openingsOf history, []⟩ messages (.scalar x) (.scalar y)
        (by unfold_run)
      injection this
    simp only [Script.toIop, Script.moves] at hr ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · rw [Rpm.Free.reaches_query_nil_iff] at hr ⊢
      exact hr
    · cases q
      other_move_reaches
      rename_i x'
      by_cases hx : x' = x
      · subst hx
        rw [Rpm.Free.reaches_query_cons_self_iff] at hr ⊢
        exact ih words words' tail (messages ++ [Message.scalar x']) (by unfold_run) hr
      · exact absurd hr (Rpm.Free.not_reaches_query_cons_of_ne (by simpa using hx))
  | sample _ ih =>
    simp only [Script.toIop, Script.moves] at hr ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · rw [Rpm.Free.reaches_query_nil_iff] at hr ⊢
      exact hr
    · cases q
      other_move_reaches
      rw [Rpm.Free.reaches_query_cons_self_iff] at hr ⊢
      change E at r
      exact ih r words words' tail messages (by unfold_run) hr
  | grind _ ih =>
    simp only [Script.toIop, Script.moves] at hr ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · rw [Rpm.Free.reaches_query_nil_iff] at hr ⊢
      exact hr
    · cases q
      other_move_reaches
      rw [Rpm.Free.reaches_query_cons_self_iff] at hr ⊢
      exact ih words words' tail messages (by unfold_run) hr
  | @commit w w' _ _ _ ih =>
    simp only [Script.toIop, Script.moves] at hr ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · rw [Rpm.Free.reaches_query_nil_iff] at hr ⊢
      exact hr
    · cases q
      other_move_reaches
      rw [Rpm.Free.reaches_query_cons_self_iff] at hr ⊢
      exact ih (words ++ [w]) (words' ++ [w']) tail messages (by unfold_run) hr
  | @query k k' _ ih =>
    simp only [Script.toIop, Script.moves] at hr ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · rw [Rpm.Free.reaches_query_nil_iff] at hr ⊢
      exact hr
    · cases q
      other_move_reaches
      rw [Rpm.Free.reaches_query_cons_self_iff] at hr ⊢
      change Nat × List Nat at r
      have key := message_eq_of_iopRun (k (r.2.map (words.getD r.1 fun _ ↦ [])))
        (k' (r.2.map (words'.getD r.1 fun _ ↦ [])))
        ⟨words, challengesOf tail, openingsOf tail, []⟩
        ⟨words', challengesOf tail, openingsOf tail, []⟩ messages _ _ (by unfold_run)
      injection key with key
      rcases tail with _ | ⟨⟨q2, r2⟩, tail2⟩
      · rw [Rpm.Free.reaches_query_nil_iff] at hr ⊢
        rw [hr]
        exact congrArg Move.rows key
      · cases q2
        other_move_reaches
        simp only [Script.iopRun, challengesOf, openingsOf, List.filterMap_cons, List.headD_cons,
          List.tail_cons, RunState.nextRows] at hm
        rw [← key] at hm
        rw [← key]
        rw [reaches_rows_cons] at hr ⊢
        exact ⟨hr.1, ih _ _ words words' tail2 _ hm hr.2⟩
/-- **Alike scripts that send the same messages follow the same histories**, to results that the
relation of their results relates. -/
theorem follows_of_alike {α β : Type} {R : α → β → Prop} {S : Script α} {S' : Script β}
    (h : Alike R S S') (words words' : List Word) (history : History) (messages : List Message)
    (hm : (S.iopRun ⟨words, challengesOf history, openingsOf history, messages⟩).2.messages =
      (S'.iopRun ⟨words', challengesOf history, openingsOf history, messages⟩).2.messages)
    {a : α} (hf : (S.toIop words).Follows history a) :
    ∃ b, R a b ∧ (S'.toIop words').Follows history b := by
  induction h generalizing words words' history messages a with
  | @ret a₁ b₁ hab =>
    simp only [Script.toIop, Script.moves] at hf
    obtain ⟨rfl, rfl⟩ := Rpm.Free.follows_pure_iff.1 hf
    exact ⟨b₁, hab, Rpm.Free.follows_pure_iff.2 ⟨rfl, rfl⟩⟩
  | @send x y k k' _ ih =>
    obtain rfl : x = y := by
      have := message_eq_of_iopRun k k' ⟨words, challengesOf history, openingsOf history, []⟩
        ⟨words', challengesOf history, openingsOf history, []⟩ messages (.scalar x) (.scalar y)
        (by unfold_run)
      injection this
    simp only [Script.toIop, Script.moves] at hf ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · exact absurd hf Rpm.Free.not_follows_query_nil
    · cases q
      other_move_follows
      rename_i x'
      by_cases hx : x' = x
      · subst hx
        rw [Rpm.Free.follows_query_cons_self_iff] at hf
        obtain ⟨b, hb, hb'⟩ :=
          ih words words' tail (messages ++ [Message.scalar x']) (by unfold_run) hf
        exact ⟨b, hb, Rpm.Free.follows_query_cons_self_iff.2 hb'⟩
      · exact absurd hf (Rpm.Free.not_follows_query_cons_of_ne (by simpa using hx))
  | sample _ ih =>
    simp only [Script.toIop, Script.moves] at hf ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · exact absurd hf Rpm.Free.not_follows_query_nil
    · cases q
      other_move_follows
      rw [Rpm.Free.follows_query_cons_self_iff] at hf
      change E at r
      obtain ⟨b, hb, hb'⟩ := ih r words words' tail messages (by unfold_run) hf
      exact ⟨b, hb, Rpm.Free.follows_query_cons_self_iff.2 hb'⟩
  | grind _ ih =>
    simp only [Script.toIop, Script.moves] at hf ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · exact absurd hf Rpm.Free.not_follows_query_nil
    · cases q
      other_move_follows
      rw [Rpm.Free.follows_query_cons_self_iff] at hf
      obtain ⟨b, hb, hb'⟩ := ih words words' tail messages (by unfold_run) hf
      exact ⟨b, hb, Rpm.Free.follows_query_cons_self_iff.2 hb'⟩
  | @commit w w' _ _ _ ih =>
    simp only [Script.toIop, Script.moves] at hf ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · exact absurd hf Rpm.Free.not_follows_query_nil
    · cases q
      other_move_follows
      rw [Rpm.Free.follows_query_cons_self_iff] at hf
      obtain ⟨b, hb, hb'⟩ := ih (words ++ [w]) (words' ++ [w']) tail messages (by unfold_run) hf
      exact ⟨b, hb, Rpm.Free.follows_query_cons_self_iff.2 hb'⟩
  | @query k k' _ ih =>
    simp only [Script.toIop, Script.moves] at hf ⊢
    rcases history with _ | ⟨⟨q, r⟩, tail⟩
    · exact absurd hf Rpm.Free.not_follows_query_nil
    · cases q
      other_move_follows
      rw [Rpm.Free.follows_query_cons_self_iff] at hf
      change Nat × List Nat at r
      have key := message_eq_of_iopRun (k (r.2.map (words.getD r.1 fun _ ↦ [])))
        (k' (r.2.map (words'.getD r.1 fun _ ↦ [])))
        ⟨words, challengesOf tail, openingsOf tail, []⟩
        ⟨words', challengesOf tail, openingsOf tail, []⟩ messages _ _ (by unfold_run)
      injection key with key
      rcases tail with _ | ⟨⟨q2, r2⟩, tail2⟩
      · exact absurd hf Rpm.Free.not_follows_query_nil
      · cases q2
        other_move_follows
        simp only [Script.iopRun, challengesOf, openingsOf, List.filterMap_cons, List.headD_cons,
          List.tail_cons, RunState.nextRows] at hm
        rw [← key] at hm
        rw [follows_rows_cons] at hf
        obtain ⟨b, hb, hb'⟩ := ih _ _ words words' tail2 _ hm hf.2
        refine ⟨b, hb, Rpm.Free.follows_query_cons_self_iff.2 ?_⟩
        rw [← key, follows_rows_cons]
        exact ⟨hf.1, hb'⟩

end LeanPcs.Zk

end
