module

public import LeanVM.Pcs.Zk.Hybrids
public import LeanVM.Pcs.Zk.Linear
import LeanVM.Protocol.Compile.Prog

/-!
# The history of a script against fixed answers

A script run against fixed answers (`Script.iopRun`) asks the moves of its IOP view in an order,
each with its answer: its history `Script.iopHist`.

* `follows_iopHist`: the IOP view of the script follows that history to the run's value.
* `messages_iopRun`, `challengesOf_iopHist`, `openingsOf_iopHist`: the history holds the messages
  of the run, and its challenges and openings are the first of the fixed answers, read with their
  defaults.
* `history_ext`: a history is the kinds of its moves (`kindsOf`), its challenges, its openings and
  its messages.
* `Script.kinds`: the kinds of the moves of a script against fixed answers, with one lemma for
  each piece of a program (`kinds_bind`, `kinds_sendE`, ...).
* `agrees_of_split`: an answerer gives the answers of a transcript if it gives each of them after
  the moves before it.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open LeanVM.Prover.Script

variable {α β : Type}

/-! ## Lists read with a default -/

/-- The entry of a list at the length of a prefix is the entry after the prefix. -/
theorem getD_append_cons {A : Type} (a b : List A) (r d : A) :
    (a ++ r :: b).getD a.length d = r := by
  simp

/-- An entry of the first `n` entries of a list, read with a default, is the list's entry. -/
theorem getD_of_takeD_eq {A : Type} {d : A} {n : Nat} {l a b : List A} {r : A}
    (h : l.takeD n d = a ++ r :: b) : l.getD a.length d = r := by
  induction a generalizing n l with
  | nil =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : l.headD d :: l.tail.takeD n d = r :: b := h
      cases l with
      | nil => simpa using (List.cons.inj h').1
      | cons y l => simpa using (List.cons.inj h').1
  | cons x a ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : l.headD d :: l.tail.takeD n d = x :: (a ++ r :: b) := h
      have ht := ih (List.cons.inj h').2
      cases l with
      | nil => simpa using ht
      | cons y l => simpa using ht

/-- A prefix of the first `n` entries of a list, read with a default, is the first entries. -/
theorem takeD_length_of_takeD_eq {A : Type} {d : A} {n : Nat} {l a b : List A}
    (h : l.takeD n d = a ++ b) : l.takeD a.length d = a := by
  induction a generalizing n l with
  | nil => rfl
  | cons x a ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : l.headD d :: l.tail.takeD n d = x :: (a ++ b) := h
      show l.headD d :: l.tail.takeD a.length d = x :: a
      rw [(List.cons.inj h').1, ih (List.cons.inj h').2]

/-- Lists with the same first `m + k` entries have the same `k` entries after the first `m`. -/
theorem takeD_drop_congr {A : Type} {d : A} : ∀ (m : Nat) {k : Nat} {l l' : List A},
    l.takeD (m + k) d = l'.takeD (m + k) d → (l.drop m).takeD k d = (l'.drop m).takeD k d
  | 0, k, l, l', h => by simpa using h
  | m + 1, k, l, l', h => by
    rw [show m + 1 + k = (m + k) + 1 by omega] at h
    have h' : l.headD d :: l.tail.takeD (m + k) d = l'.headD d :: l'.tail.takeD (m + k) d := h
    have e : ∀ t : List A, t.drop (m + 1) = t.tail.drop m := fun t ↦ by cases t <;> simp
    rw [e, e]
    exact takeD_drop_congr m (List.cons.inj h').2

/-- Lists with the same first `n` entries have the same first `k ≤ n` entries. -/
theorem takeD_congr_of_le {A : Type} {d : A} : ∀ {k n : Nat} {l l' : List A}, k ≤ n →
    l.takeD n d = l'.takeD n d → l.takeD k d = l'.takeD k d
  | 0, _, _, _, _, _ => rfl
  | k + 1, 0, _, _, hk, _ => absurd hk (by omega)
  | k + 1, n + 1, l, l', hk, h => by
    have h' : l.headD d :: l.tail.takeD n d = l'.headD d :: l'.tail.takeD n d := h
    show l.headD d :: l.tail.takeD k d = l'.headD d :: l'.tail.takeD k d
    rw [(List.cons.inj h').1, takeD_congr_of_le (Nat.le_of_succ_le_succ hk) (List.cons.inj h').2]

/-- A list is its own first entries. -/
theorem takeD_length_self {A : Type} (l : List A) (d : A) : l.takeD l.length d = l := by
  rw [List.takeD_eq_take d (Nat.le_refl _), List.take_length]

/-! ## Answerers -/

/-- An answerer gives the answers of a transcript if it gives each of them after the moves
before it. -/
theorem agrees_of_split {Q : Type} {A : Q → Type} :
    ∀ {τ : Rpm.Free.Transcript Q A} {h : Rpm.Free.Answerer Q A},
      (∀ before x after, τ = before ++ x :: after → h before x.1 = x.2) →
        Rpm.Free.Answerer.Agrees h τ
  | [], _, _ => trivial
  | x :: τ, h, hs =>
    ⟨hs [] x τ rfl,
      agrees_of_split fun before y after e ↦ hs (x :: before) y after (by rw [e]; rfl)⟩

/-- Two computations with the same transcript against an answerer that gives the answers of a
history: what one follows the history to and reaches after it, the other does. -/
theorem follows_reaches_of_play_eq {Q : Type} {A : Q → Type} {c c' : Rpm.Free Q A Unit}
    {h : Rpm.Free.Answerer Q A} {τ : Rpm.Free.Transcript Q A} (hh : Rpm.Free.Answerer.Agrees h τ)
    (hp : (c.play h).1 = (c'.play h).1) :
    (∀ result, c.Follows τ result → c'.Follows τ result) ∧
      ∀ move, c.Reaches τ move → c'.Reaches τ move := by
  refine ⟨fun result hf ↦ ?_, fun move hr ↦ ?_⟩
  · have h₁ : (c.play h).1 = τ := congrArg Prod.fst (Rpm.Free.play_eq_iff.mpr ⟨hh, hf⟩)
    have h₂ := Rpm.Free.follows_play h c'
    rwa [← hp, h₁] at h₂
  · obtain ⟨r, τ', h₁⟩ := (Rpm.Free.reaches_iff_play hh).mp hr
    exact (Rpm.Free.reaches_iff_play hh).mpr ⟨r, τ', hp ▸ h₁⟩

/-! ## The kinds, the challenges, the openings and the messages of a history -/

/-- The kind of a move: its constructor. -/
inductive Kind where
  | send
  | sample
  | grind
  | commit
  | query
  | rows
  deriving DecidableEq

/-- The kind of a move. -/
def Kind.of {W : Type} : Move W → Kind
  | .send _ => .send
  | .sample => .sample
  | .grind => .grind
  | .commit _ => .commit
  | .query => .query
  | .rows _ => .rows

/-- The kinds of the moves of a history, in order. -/
def kindsOf (history : History) : List Kind := history.map fun x ↦ Kind.of x.1

/-- The messages of a history, in order: the scalars sent and the rows opened. -/
def messagesOf (history : History) : List Message :=
  history.filterMap fun
    | ⟨.send value, _⟩ => some (.scalar value)
    | ⟨.rows opened, _⟩ => some (.rows opened)
    | _ => none

/-- The kinds of two histories in a row. -/
theorem kindsOf_append (τ τ' : History) : kindsOf (τ ++ τ') = kindsOf τ ++ kindsOf τ' :=
  List.map_append

/-- The challenges of two histories in a row. -/
theorem challengesOf_append (τ τ' : History) :
    challengesOf (τ ++ τ') = challengesOf τ ++ challengesOf τ' :=
  List.filterMap_append

/-- The openings of two histories in a row. -/
theorem openingsOf_append (τ τ' : History) :
    openingsOf (τ ++ τ') = openingsOf τ ++ openingsOf τ' :=
  List.filterMap_append

/-- A history has as many challenges as sample moves. -/
theorem length_challengesOf (τ : History) :
    (challengesOf τ).length = (kindsOf τ).count .sample := by
  induction τ with
  | nil => rfl
  | cons x τ ih =>
    obtain ⟨q, r⟩ := x
    cases q with
    | sample =>
      show (challengesOf τ).length + 1 = (Kind.sample :: kindsOf τ).count .sample
      rw [List.count_cons_self, ih]
    | send _ =>
      show (challengesOf τ).length = (Kind.send :: kindsOf τ).count .sample
      rw [List.count_cons_of_ne (by decide), ih]
    | grind =>
      show (challengesOf τ).length = (Kind.grind :: kindsOf τ).count .sample
      rw [List.count_cons_of_ne (by decide), ih]
    | commit _ =>
      show (challengesOf τ).length = (Kind.commit :: kindsOf τ).count .sample
      rw [List.count_cons_of_ne (by decide), ih]
    | query =>
      show (challengesOf τ).length = (Kind.query :: kindsOf τ).count .sample
      rw [List.count_cons_of_ne (by decide), ih]
    | rows _ =>
      show (challengesOf τ).length = (Kind.rows :: kindsOf τ).count .sample
      rw [List.count_cons_of_ne (by decide), ih]

/-- A history has as many openings as query moves. -/
theorem length_openingsOf (τ : History) :
    (openingsOf τ).length = (kindsOf τ).count .query := by
  induction τ with
  | nil => rfl
  | cons x τ ih =>
    obtain ⟨q, r⟩ := x
    cases q with
    | query =>
      show (openingsOf τ).length + 1 = (Kind.query :: kindsOf τ).count .query
      rw [List.count_cons_self, ih]
    | send _ =>
      show (openingsOf τ).length = (Kind.send :: kindsOf τ).count .query
      rw [List.count_cons_of_ne (by decide), ih]
    | grind =>
      show (openingsOf τ).length = (Kind.grind :: kindsOf τ).count .query
      rw [List.count_cons_of_ne (by decide), ih]
    | commit _ =>
      show (openingsOf τ).length = (Kind.commit :: kindsOf τ).count .query
      rw [List.count_cons_of_ne (by decide), ih]
    | sample =>
      show (openingsOf τ).length = (Kind.sample :: kindsOf τ).count .query
      rw [List.count_cons_of_ne (by decide), ih]
    | rows _ =>
      show (openingsOf τ).length = (Kind.rows :: kindsOf τ).count .query
      rw [List.count_cons_of_ne (by decide), ih]

/-- **A history is the kinds of its moves, its challenges, its openings and its messages.** -/
theorem history_ext : ∀ {H H' : History}, kindsOf H = kindsOf H' →
    challengesOf H = challengesOf H' → openingsOf H = openingsOf H' →
      messagesOf H = messagesOf H' → H = H'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hk, _, _, _ => by simp [kindsOf] at hk
  | _ :: _, [], hk, _, _, _ => by simp [kindsOf] at hk
  | ⟨q, r⟩ :: H, ⟨q', r'⟩ :: H', hk, hc, ho, hm => by
    have hk' : Kind.of q :: kindsOf H = Kind.of q' :: kindsOf H' := hk
    obtain ⟨hq, hkt⟩ := List.cons.inj hk'
    cases q with
    | send v =>
      cases q' with
      | send v' =>
        have hm' : Message.scalar v :: messagesOf H = Message.scalar v' :: messagesOf H' := hm
        obtain ⟨hv, hmt⟩ := List.cons.inj hm'
        cases hv
        rw [history_ext hkt hc ho hmt]
        rfl
      | _ => simp [Kind.of] at hq
    | sample =>
      cases q' with
      | sample =>
        have hc' : r :: challengesOf H = r' :: challengesOf H' := hc
        obtain ⟨hr, hct⟩ := List.cons.inj hc'
        cases hr
        rw [history_ext hkt hct ho hm]
      | _ => simp [Kind.of] at hq
    | grind =>
      cases q' with
      | grind =>
        rw [history_ext hkt hc ho hm]
        rfl
      | _ => simp [Kind.of] at hq
    | commit u =>
      cases q' with
      | commit u' =>
        rw [history_ext hkt hc ho hm]
        rfl
      | _ => simp [Kind.of] at hq
    | query =>
      cases q' with
      | query =>
        have ho' : r :: openingsOf H = r' :: openingsOf H' := ho
        obtain ⟨hr, hot⟩ := List.cons.inj ho'
        cases hr
        rw [history_ext hkt hc hot hm]
      | _ => simp [Kind.of] at hq
    | rows o =>
      cases q' with
      | rows o' =>
        have hm' : Message.rows o :: messagesOf H = Message.rows o' :: messagesOf H' := hm
        obtain ⟨hv, hmt⟩ := List.cons.inj hm'
        cases hv
        rw [history_ext hkt hc ho hmt]
        rfl
      | _ => simp [Kind.of] at hq

/-! ## The history of a script -/

/-- **The history of a script run against fixed answers** from a state: the moves of its IOP view
in order, each with its answer, as `Script.iopRun` gives them. A query is two moves: the opening
asked, then the rows sent. -/
def _root_.LeanVM.Prover.Script.iopHist : Script α → RunState → History
  | .ret _, _ => []
  | .send x k, s => ⟨.send x, ()⟩ :: k.iopHist { s with messages := s.messages ++ [.scalar x] }
  | .sample k, s =>
    ⟨.sample, s.challenges.headD 0⟩ ::
      (k (s.challenges.headD 0)).iopHist { s with challenges := s.challenges.tail }
  | .grind k, s => ⟨.grind, ()⟩ :: k.iopHist s
  | .commit word k, s => ⟨.commit (), ()⟩ :: k.iopHist { s with words := s.words ++ [word] }
  | .query k, s =>
    ⟨.query, s.openings.headD (0, [])⟩ :: ⟨.rows s.nextRows, ()⟩ ::
      (k s.nextRows).iopHist
        { s with openings := s.openings.tail, messages := s.messages ++ [.rows s.nextRows] }

/-- **The IOP view of a script follows its history** against fixed answers to the value of its
run. -/
theorem follows_iopHist (S : Script α) (s : RunState) :
    (S.toIop s.words).Follows (S.iopHist s) (S.iopRun s).1 := by
  induction S generalizing s with
  | ret a => exact .nil _
  | send x k ih => exact .cons (ih { s with messages := s.messages ++ [.scalar x] })
  | sample k ih => exact .cons (ih _ { s with challenges := s.challenges.tail })
  | grind k ih => exact .cons (ih s)
  | commit word k ih => exact .cons (ih { s with words := s.words ++ [word] })
  | query k ih =>
    exact .cons (.cons (ih _
      { s with openings := s.openings.tail, messages := s.messages ++ [.rows s.nextRows] }))

/-- The messages of a run are those of its history, after the messages it starts from. -/
theorem messages_iopRun (S : Script α) (s : RunState) :
    (S.iopRun s).2.messages = s.messages ++ messagesOf (S.iopHist s) := by
  induction S generalizing s with
  | ret a => exact (List.append_nil _).symm
  | send x k ih =>
    exact (ih { s with messages := s.messages ++ [.scalar x] }).trans (List.append_assoc _ _ _)
  | sample k ih => exact ih _ { s with challenges := s.challenges.tail }
  | grind k ih => exact ih s
  | commit word k ih => exact ih { s with words := s.words ++ [word] }
  | query k ih =>
    exact (ih _ { s with
      openings := s.openings.tail, messages := s.messages ++ [.rows s.nextRows] }).trans
        (List.append_assoc _ _ _)

/-- The challenges of the history of a run are the first of the run's challenges, zero where none
is left. -/
theorem challengesOf_iopHist (S : Script α) (s : RunState) :
    challengesOf (S.iopHist s) = s.challenges.takeD (challengesOf (S.iopHist s)).length 0 := by
  induction S generalizing s with
  | ret a => rfl
  | send x k ih => exact ih { s with messages := s.messages ++ [.scalar x] }
  | sample k ih =>
    exact congrArg (s.challenges.headD 0 :: ·) (ih _ { s with challenges := s.challenges.tail })
  | grind k ih => exact ih s
  | commit word k ih => exact ih { s with words := s.words ++ [word] }
  | query k ih =>
    exact ih _ { s with
      openings := s.openings.tail, messages := s.messages ++ [.rows s.nextRows] }

/-- The openings of the history of a run are the first of the run's openings. -/
theorem openingsOf_iopHist (S : Script α) (s : RunState) :
    openingsOf (S.iopHist s) = s.openings.takeD (openingsOf (S.iopHist s)).length (0, []) := by
  induction S generalizing s with
  | ret a => rfl
  | send x k ih => exact ih { s with messages := s.messages ++ [.scalar x] }
  | sample k ih => exact ih _ { s with challenges := s.challenges.tail }
  | grind k ih => exact ih s
  | commit word k ih => exact ih { s with words := s.words ++ [word] }
  | query k ih =>
    exact congrArg (s.openings.headD (0, []) :: ·) (ih _ { s with
      openings := s.openings.tail, messages := s.messages ++ [.rows s.nextRows] })

/-- **Sequencing**: the history of the first script, then that of the second from the state the
first leaves. -/
theorem iopHist_bind' (S : Script α) (f : α → Script β) (s : RunState) :
    (S.bind f).iopHist s = S.iopHist s ++ (f (S.iopRun s).1).iopHist (S.iopRun s).2 := by
  induction S generalizing s with
  | ret a => rfl
  | send x k ih => exact congrArg (⟨.send x, ()⟩ :: ·) (ih _)
  | sample k ih => exact congrArg (⟨.sample, s.challenges.headD 0⟩ :: ·) (ih _ _)
  | grind k ih => exact congrArg (⟨.grind, ()⟩ :: ·) (ih _)
  | commit word k ih => exact congrArg (⟨.commit (), ()⟩ :: ·) (ih _)
  | query k ih =>
    exact congrArg
      (fun t ↦ ⟨.query, s.openings.headD (0, [])⟩ :: ⟨.rows s.nextRows, ()⟩ :: t) (ih _ _)

/-! ## The kinds of the moves of a script -/

/-- The kinds of the moves of a script run against fixed answers from a state. -/
def _root_.LeanVM.Prover.Script.kinds (S : Script α) (s : RunState) : List Kind :=
  kindsOf (S.iopHist s)

/-- **Sequencing**: the kinds of the first script, then those of the second. -/
theorem kinds_bind' (S : Script α) (f : α → Script β) (s : RunState) :
    (S.bind f).kinds s = S.kinds s ++ (f (S.iopRun s).1).kinds (S.iopRun s).2 := by
  rw [Script.kinds, iopHist_bind', kindsOf_append]
  rfl

/-- **Sequencing** in the monad's notation. -/
theorem kinds_bind (S : Script α) (f : α → Script β) (s : RunState) :
    (S >>= f).kinds s = S.kinds s ++ (f (S.iopRun s).1).kinds (S.iopRun s).2 :=
  kinds_bind' S f s

/-- The challenges of the history of a run: as many as its sample moves. -/
theorem challengesOf_iopHist_kinds (S : Script α) (s : RunState) :
    challengesOf (S.iopHist s) = s.challenges.takeD ((S.kinds s).count .sample) 0 := by
  rw [Script.kinds, ← length_challengesOf]
  exact challengesOf_iopHist S s

/-- The openings of the history of a run: as many as its query moves. -/
theorem openingsOf_iopHist_kinds (S : Script α) (s : RunState) :
    openingsOf (S.iopHist s) = s.openings.takeD ((S.kinds s).count .query) (0, []) := by
  rw [Script.kinds, ← length_openingsOf]
  exact openingsOf_iopHist S s

/-- A script that returns asks no move. -/
theorem kinds_ret (a : α) (s : RunState) : (Script.ret a).kinds s = [] := rfl

/-- A script that returns asks no move, in the monad's notation. -/
theorem kinds_pure (a : α) (s : RunState) : (pure a : Script α).kinds s = [] := rfl

/-- A script whose value is dropped asks the moves of the script. -/
theorem kinds_discard (S : Script α) (s : RunState) : (discard S).kinds s = S.kinds s :=
  (kinds_bind' S _ s).trans (List.append_nil _)

/-- `sendE` sends one scalar. -/
theorem kinds_sendE (x : E) (s : RunState) : (sendE x).kinds s = [.send] := rfl

/-- `sampleE` samples one challenge. -/
theorem kinds_sampleE (s : RunState) : sampleE.kinds s = [.sample] := rfl

/-- `commitS` commits one matrix. -/
theorem kinds_commitS (word : Word) (s : RunState) : (commitS word).kinds s = [.commit] := rfl

/-- `queryS` asks one opening and sends its rows. -/
theorem kinds_queryS (s : RunState) : queryS.kinds s = [.query, .rows] := rfl

/-- `sendList` sends one scalar for each entry. -/
theorem kinds_sendList (xs : List E) (s : RunState) :
    (sendList xs).kinds s = List.replicate xs.length .send := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact congrArg (Kind.send :: ·) (ih _)

/-- `sampleN n` samples `n` challenges. -/
theorem kinds_sampleN (n : Nat) (s : RunState) :
    (sampleN n).kinds s = List.replicate n .sample := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [sampleN, kinds_bind, kinds_sampleE, ih, kinds_pure, List.append_nil]
    rfl

/-- The kinds of a proof of work: one grind, none at `0` bits. -/
def grindKinds (bits : Nat) : List Kind := if bits = 0 then [] else [.grind]

/-- A proof of work is one grind, none at `0` bits. -/
theorem kinds_grindBits (bits : Nat) (s : RunState) :
    (grindBits bits).kinds s = grindKinds bits := by
  by_cases h : bits = 0 <;> simp only [Script.grindBits, grindKinds, h, ↓reduceIte] <;> rfl

/-- The number of challenges that the loop of `sampleQueries` reads. -/
def queryChunks (depth : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, remaining =>
    if remaining = 0 then 0
    else queryChunks depth fuel (remaining - min (192 / depth) remaining) + 1

/-- The loop of `sampleQueries`, followed by a program `f` on its positions. -/
private theorem kinds_follow_sampleQueriesAux {γ : Type} [Inhabited γ] (depth : Nat) :
    ∀ (fuel remaining : Nat) (f : List Nat → VerifierProgram γ) (s : RunState),
      (follow (sampleQueriesAux depth fuel remaining >>= f)).kinds s =
        List.replicate (queryChunks depth fuel remaining) .sample ++
          (follow (f (queryPositionsAux depth fuel remaining s.challenges).1)).kinds
            { s with challenges := (queryPositionsAux depth fuel remaining s.challenges).2 }
  | 0, _, _, _ => rfl
  | fuel + 1, remaining, f, s => by
    by_cases h : remaining = 0
    · simp only [sampleQueriesAux, queryPositionsAux, queryChunks, h, ↓reduceIte]
      rfl
    · simp only [sampleQueriesAux, queryPositionsAux, queryChunks, h, ↓reduceIte, bind_assoc,
        pure_bind]
      exact congrArg (Kind.sample :: ·) (kinds_follow_sampleQueriesAux depth fuel _ _ _)

/-- **The script that follows `sampleQueries`** samples `queryChunks` challenges. -/
theorem kinds_follow_sampleQueries (depth count : Nat) (s : RunState) :
    (follow (sampleQueries depth count)).kinds s =
      List.replicate (queryChunks depth count count) .sample := by
  have h := kinds_follow_sampleQueriesAux depth count count pure s
  rw [bind_pure] at h
  exact h.trans (List.append_nil _)

end LeanPcs.Zk

end
