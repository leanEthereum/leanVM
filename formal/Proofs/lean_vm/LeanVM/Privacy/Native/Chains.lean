module

public import LeanVM.Privacy.Native.Structured

/-!
# Unique chains and fresh programmed calls

A record of native calls (pairs `(input, output)`, the latest first, as `LQuerier.world` keeps
it) gives every block string an input and an output (Definition N.4.1): `inAt σ (b :: s)`
absorbs the block `b` into the output at `s`, and `outAt σ s` is the record's answer to it. A
string is *evaluated* (`Done`) when the record holds the inputs of the string and of all its
prefixes.

**Unique chains (Lemma N.3.4).** If the outputs of distinct inputs have distinct nonzero
capacities (`Cap`), the input of an evaluated string determines the string
(`unique_chains`): a string of one block has a zero capacity, a longer one the capacity of its
parent's output, which `Cap` makes unique to the parent's input.

**Walking a labelled querier.** `LQuerier.Reach q ρ₀ ℓ x ρ` says that answering `q`'s forward
queries as `LQuerier.world false` does, from the labelled record `ρ₀`, determined queries from
the record and the others by any reply recorded with its label, `q` asks the query `(ℓ, x)` when
the record is `ρ`. The labelled querier of a structured querier asks, at every point it reaches,
the input of its label's block string, every proper prefix evaluated (`SQ.toL_fits`): the
format facts F1 to F3 and Definition N.4.1 hold by construction. So does the labelled record
(`Chained`, `SQ.toL_chained`).

**Freshness (Proposition N.3.5).** A programmed call (a duplex step at main position at least
four) whose input the record already holds contradicts the good events (`fresh_of_good`): by
unique chains the earlier call has the same string. It is not a hash block, by the first-block
separation `Sep`; not an earlier duplex step of the same attempt, which has a shorter string or
an earlier candidate's block (`OwnFresh`, from distinct candidates, `SQ.toL_ownFresh`); and not
one of another attempt, since the fourth call of each attempt holds its root (`RootChain`), the
digests of distinct inputs differ (`Dig`), so the two attempts' leftmost Merkle paths coincide
down to the leaf at position zero, against `Leaf0`. `SQ.toL_fresh` states it for a reached call
of the labelled querier. The good events are predicates of the record; that the specification's
prover satisfies the structural ones (`RootChain`, the seed, distinct candidates) and that the
probabilistic ones are likely are later stages.
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Semantics LeanVM.Protocol

/-! ## Inputs and outputs of block strings -/

section Strings

variable (σ : List (KeccakState × KeccakState))

/-- **The record's answer to `x`**: the output of the latest pair with input `x`, as
`LQuerier.world` reads it; the zero state if there is none. -/
def look (x : KeccakState) : KeccakState :=
  ((σ.find? fun p ↦ p.1 = x).map Prod.snd).getD zeroState

/-- **The output at a block string** (latest block first): the zero state at the empty
string, the record's answer to the string's input otherwise (Definition N.4.1, `y` at `s`). -/
def outAt : List Block → KeccakState
  | [] => zeroState
  | b :: s => look σ (absorbLanes (outAt s) b)

/-- **The input of a block string** (Definition N.4.1, `ι`): its last block absorbed into the
output at its parent string. -/
def inAt : List Block → KeccakState
  | [] => zeroState
  | b :: s => absorbLanes (outAt σ s) b

/-- **An evaluated string**: the record holds the input of the string and of every prefix. -/
def Done : List Block → Prop
  | [] => True
  | b :: s => inAt σ (b :: s) ∈ σ.map Prod.fst ∧ Done s

/-- The record holds the inputs of every proper prefix of the string. -/
def Eval (s : List Block) : Prop := Done σ s.tail

/-- **The input `x` is that of the nonempty string `s`**, whose proper prefixes are evaluated. -/
def Fits (s : List Block) (x : KeccakState) : Prop := s ≠ [] ∧ Eval σ s ∧ x = inAt σ s

/-- The capacity of a state, its lanes `17` to `24` (`cap`, N.0.1). -/
def capOf (y : KeccakState) : Fin 8 → UInt64 := fun i ↦ Keccak.lane y (17 + i.val)

/-- **`Cap`** (Definition N.3.3): every output's capacity is nonzero, and outputs of distinct
inputs have distinct capacities. -/
def Cap : Prop := ∀ p ∈ σ, capOf p.2 ≠ 0 ∧ ∀ q ∈ σ, p.1 ≠ q.1 → capOf p.2 ≠ capOf q.2

/-- **`Dig`** (Definition N.3.3, in the strict form of (S1), Definition N.3.7): outputs of
distinct inputs have distinct digests, in particular the final calls of distinct padded
messages. -/
def Dig : Prop := ∀ p ∈ σ, ∀ q ∈ σ, p.1 ≠ q.1 → digestOf p.2 ≠ digestOf q.2

end Strings

section Facts

variable {σ : List (KeccakState × KeccakState)}

/-- A nonempty string is evaluated when the record holds its input and its parent is
evaluated. -/
theorem done_iff {b : Block} {s : List Block} :
    Done σ (b :: s) ↔ inAt σ (b :: s) ∈ σ.map Prod.fst ∧ Done σ s := Iff.rfl

/-- An input the record holds is answered by a pair of the record. -/
theorem look_mem {x : KeccakState} (hx : x ∈ σ.map Prod.fst) : (x, look σ x) ∈ σ := by
  cases h : σ.find? (fun p ↦ p.1 = x) with
  | none =>
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact absurd (List.find?_eq_none.mp h p hp) (by simp)
  | some p =>
    have hp := List.mem_of_find?_eq_some h
    have hpx : p.1 = x := by simpa using List.find?_some h
    simp only [look, h, Option.map_some, Option.getD_some]
    rw [← hpx]
    exact hp

/-- The record's answer when its search finds a pair. -/
theorem look_of_find {x : KeccakState} {p : KeccakState × KeccakState}
    (h : σ.find? (fun p ↦ p.1 = x) = some p) : look σ x = p.2 := by
  simp [look, h]

/-- A search that finds nothing: the input is new. -/
theorem not_mem_of_find {x : KeccakState} (h : σ.find? (fun p ↦ p.1 = x) = none) :
    x ∉ σ.map Prod.fst := by
  intro hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact absurd (List.find?_eq_none.mp h p hp) (by simp)

/-- A new pair answers its own input. -/
theorem look_cons_self (x y : KeccakState) : look ((x, y) :: σ) x = y := by
  simp [look]

/-- A new pair leaves the answers to the inputs already held. -/
theorem look_cons {x y z : KeccakState} (hx : x ∉ σ.map Prod.fst) (hz : z ∈ σ.map Prod.fst) :
    look ((x, y) :: σ) z = look σ z := by
  have hxz : x ≠ z := fun h ↦ hx (h ▸ hz)
  simp [look, hxz]

/-- The output at a nonempty string is the record's answer to its input. -/
theorem outAt_cons (b : Block) (s : List Block) : outAt σ (b :: s) = look σ (inAt σ (b :: s)) :=
  rfl

/-- The lanes of an absorbed input: the first seventeen XOR the block, the others kept. -/
theorem lane_absorbLanes (y : KeccakState) (b : Block) {i : Nat} (hi : i < 25) :
    Keccak.lane (absorbLanes y b) i =
      if i < 17 then Keccak.lane y i ^^^ blockLane b i else Keccak.lane y i :=
  lane_ofFn _ hi

/-- Absorbing keeps the capacity. -/
theorem capOf_absorbLanes (y : KeccakState) (b : Block) : capOf (absorbLanes y b) = capOf y := by
  funext i
  have hi : 17 + i.val < 25 := by omega
  simp only [capOf, lane_absorbLanes y b hi]
  simp

/-- The zero state has a zero capacity. -/
theorem capOf_zeroState : capOf zeroState = 0 := by
  funext i
  have hi : 17 + i.val < 25 := by omega
  simp [capOf, zeroState, Keccak.lane, hi]

/-- Absorbing into one state determines the block. -/
theorem absorbLanes_inj {y : KeccakState} {b b' : Block} (h : absorbLanes y b = absorbLanes y b') :
    b = b' := by
  funext i
  have hl := congrArg (Keccak.lane · i.val) h
  simp only [lane_absorbLanes y _ (by omega : i.val < 25), i.isLt, ↓reduceIte,
    UInt64.xor_right_inj] at hl
  simpa [blockLane, i.isLt] using hl

/-- An evaluated string of at least one block has a nonzero capacity at its output, under
`Cap`. -/
theorem capOf_outAt_ne {b : Block} {s : List Block} (hc : Cap σ) (hd : Done σ (b :: s)) :
    capOf (outAt σ (b :: s)) ≠ 0 :=
  (hc _ (look_mem hd.1)).1

/-- **Unique chains** (Lemma N.3.4). Under `Cap`, two nonempty strings whose proper prefixes are
evaluated and whose inputs are equal are equal: they have the same blocks, the same length and
the same initial block. -/
theorem unique_chains (hc : Cap σ) :
    ∀ {s s' : List Block}, s ≠ [] → s' ≠ [] → Eval σ s → Eval σ s' → inAt σ s = inAt σ s' →
      s = s'
  | [], _, h, _, _, _, _ => absurd rfl h
  | _, [], _, h, _, _, _ => absurd rfl h
  | b :: t, b' :: t', _, _, ht, ht', h => by
    have hcap : capOf (outAt σ t) = capOf (outAt σ t') := by
      simpa only [inAt, capOf_absorbLanes] using congrArg capOf h
    have htt : t = t' := by
      match t, t', ht, ht' with
      | [], [], _, _ => rfl
      | [], c' :: u', _, ht' =>
        exact absurd (hcap.symm.trans capOf_zeroState) (capOf_outAt_ne hc ht')
      | c :: u, [], ht, _ =>
        exact absurd (hcap.trans capOf_zeroState) (capOf_outAt_ne hc ht)
      | c :: u, c' :: u', ht, ht' =>
        have hin : inAt σ (c :: u) = inAt σ (c' :: u') := by
          by_contra hne
          exact (hc _ (look_mem ht.1)).2 _ (look_mem ht'.1) hne hcap
        exact unique_chains hc (List.cons_ne_nil _ _) (List.cons_ne_nil _ _) ht.2 ht'.2 hin
    subst htt
    rw [absorbLanes_inj (show absorbLanes (outAt σ t) b = absorbLanes (outAt σ t) b' from h)]

/-- A new pair keeps the outputs of evaluated strings and their evaluation. -/
theorem done_cons {x y : KeccakState} (hx : x ∉ σ.map Prod.fst) :
    ∀ {s : List Block}, Done σ s → outAt ((x, y) :: σ) s = outAt σ s ∧ Done ((x, y) :: σ) s
  | [], _ => ⟨rfl, trivial⟩
  | b :: s, hd => by
    obtain ⟨ho, hs⟩ := done_cons (y := y) hx hd.2
    have hin : inAt ((x, y) :: σ) (b :: s) = inAt σ (b :: s) := by simp only [inAt, ho]
    refine ⟨?_, ?_, hs⟩
    · rw [outAt_cons, outAt_cons, hin, look_cons hx hd.1]
    · rw [hin, List.map_cons]
      exact List.mem_cons_of_mem _ hd.1

/-- A new pair keeps the inputs of strings whose proper prefixes are evaluated. -/
theorem fits_cons {x y : KeccakState} (hx : x ∉ σ.map Prod.fst) {s : List Block}
    {z : KeccakState} (h : Fits σ s z) : Fits ((x, y) :: σ) s z := by
  obtain ⟨hne, he, rfl⟩ := h
  match s, hne, he with
  | b :: t, _, he =>
    have he' : Done σ t := he
    obtain ⟨ho, hd⟩ := done_cons (y := y) hx he'
    exact ⟨List.cons_ne_nil _ _, hd, by simp only [inAt, ho]⟩

end Facts

/-! ## Walking a labelled querier -/

section Walk

variable {L α β γ : Type} [DecidableEq α]

/-- The pairs of a labelled record. -/
def pairsOf (ρ : List (L × α × α)) : List (α × α) := ρ.map Prod.snd

omit [DecidableEq α] in
/-- The pairs of a record with one more entry. -/
theorem pairsOf_cons (ℓ : L) (x y : α) (ρ : List (L × α × α)) :
    pairsOf ((ℓ, x, y) :: ρ) = (x, y) :: pairsOf ρ := rfl

namespace LQuerier

/-- **`q` asks `(ℓ, x)` with the record `ρ`.** Starting from the labelled record `ρ₀`, a forward
query the record determines is answered from it, as `LQuerier.world false` does, and any other
gets some reply, recorded with its label; the walk reaches the query `(ℓ, x)` with the record
`ρ`. Inverse queries, which a structured querier never asks, end the walk. -/
inductive Reach : LQuerier L α β → List (L × α × α) → L → α → List (L × α × α) → Prop
  /-- The query asked now. -/
  | now (ℓ : L) (x : α) (f : α → LQuerier L α β) (ρ : List (L × α × α)) :
    Reach (.forward ℓ x f) ρ ℓ x ρ
  /-- A determined query, answered from the record. -/
  | old {ℓ ℓ' : L} {x x' : α} {f : α → LQuerier L α β} {ρ ρ' : List (L × α × α)}
    (p : α × α) (h : (pairsOf ρ).find? (fun p ↦ p.1 = x) = some p) :
    Reach (f p.2) ρ ℓ' x' ρ' → Reach (.forward ℓ x f) ρ ℓ' x' ρ'
  /-- A new query, answered by `y` and recorded. -/
  | new {ℓ ℓ' : L} {x x' : α} {f : α → LQuerier L α β} {ρ ρ' : List (L × α × α)}
    (y : α) (h : (pairsOf ρ).find? (fun p ↦ p.1 = x) = none) :
    Reach (f y) ((ℓ, x, y) :: ρ) ℓ' x' ρ' → Reach (.forward ℓ x f) ρ ℓ' x' ρ'

/-- **`q` returns `b` with the record `ρ`**, walked as `Reach` walks it. -/
inductive Ends : LQuerier L α β → List (L × α × α) → β → List (L × α × α) → Prop
  /-- The value returned. -/
  | done (b : β) (ρ : List (L × α × α)) : Ends (.done b) ρ b ρ
  /-- A determined query, answered from the record. -/
  | old {ℓ : L} {x : α} {f : α → LQuerier L α β} {ρ ρ' : List (L × α × α)} {b : β}
    (p : α × α) (h : (pairsOf ρ).find? (fun p ↦ p.1 = x) = some p) :
    Ends (f p.2) ρ b ρ' → Ends (.forward ℓ x f) ρ b ρ'
  /-- A new query, answered by `y` and recorded. -/
  | new {ℓ : L} {x : α} {f : α → LQuerier L α β} {ρ ρ' : List (L × α × α)} {b : β}
    (y : α) (h : (pairsOf ρ).find? (fun p ↦ p.1 = x) = none) :
    Ends (f y) ((ℓ, x, y) :: ρ) b ρ' → Ends (.forward ℓ x f) ρ b ρ'

/-- **A query of `q` followed by `k`** is a query of `q`, or one of `k b` after `q` returned
`b`. -/
theorem Reach.bind_cases {q : LQuerier L α β} {k : β → LQuerier L α γ}
    {ρ₀ ρ : List (L × α × α)} {ℓ : L} {x : α} (h : (q >>= k).Reach ρ₀ ℓ x ρ) :
    q.Reach ρ₀ ℓ x ρ ∨ ∃ b ρ₁, q.Ends ρ₀ b ρ₁ ∧ (k b).Reach ρ₁ ℓ x ρ := by
  induction q generalizing ρ₀ with
  | done b => exact Or.inr ⟨b, ρ₀, .done b ρ₀, h⟩
  | forward ℓ₀ x₀ f ih =>
    cases h with
    | now => exact Or.inl (.now _ _ _ _)
    | old p hp h =>
      rcases ih p.2 h with h | ⟨b, ρ₁, he, hk⟩
      · exact Or.inl (.old p hp h)
      · exact Or.inr ⟨b, ρ₁, .old p hp he, hk⟩
    | new y hp h =>
      rcases ih y h with h | ⟨b, ρ₁, he, hk⟩
      · exact Or.inl (.new y hp h)
      · exact Or.inr ⟨b, ρ₁, .new y hp he, hk⟩
  | inverse y f ih => cases h

end LQuerier

/-- **The record grows by new inputs**: `Grows ρ₀ ρ` when `ρ` is `ρ₀` with pairsOf of new inputs
added in front. -/
inductive Grows : List (L × α × α) → List (L × α × α) → Prop
  /-- No pair added. -/
  | refl (ρ : List (L × α × α)) : Grows ρ ρ
  /-- One more pair, its input new. -/
  | cons {ρ₀ ρ : List (L × α × α)} (ℓ : L) (x y : α) :
    Grows ρ₀ ρ → (pairsOf ρ).find? (fun p ↦ p.1 = x) = none → Grows ρ₀ ((ℓ, x, y) :: ρ)

/-- Growing twice is growing. -/
theorem Grows.trans {ρ₀ ρ₁ ρ₂ : List (L × α × α)} (h₁ : Grows ρ₀ ρ₁) (h₂ : Grows ρ₁ ρ₂) :
    Grows ρ₀ ρ₂ := by
  induction h₂ with
  | refl => exact h₁
  | cons ℓ x y _ hx ih => exact .cons ℓ x y ih hx

/-- A walk to a return grows the record. -/
theorem LQuerier.Ends.grows {q : LQuerier L α β} {ρ₀ ρ : List (L × α × α)} {b : β}
    (h : q.Ends ρ₀ b ρ) : Grows ρ₀ ρ := by
  induction h with
  | done => exact .refl _
  | old _ _ _ ih => exact ih
  | new y hx _ ih => exact (Grows.cons _ _ y (.refl _) hx).trans ih

end Walk

section Records

variable {σ : List (KeccakState × KeccakState)}

/-- A grown record keeps the outputs and the evaluation of evaluated strings. -/
theorem Grows.done {ρ₀ ρ : List (Label × KeccakState × KeccakState)} (h : Grows ρ₀ ρ)
    {s : List Block} (hs : Done (pairsOf ρ₀) s) :
    outAt (pairsOf ρ) s = outAt (pairsOf ρ₀) s ∧ Done (pairsOf ρ) s := by
  induction h with
  | refl => exact ⟨rfl, hs⟩
  | cons ℓ x y _ hx ih =>
    obtain ⟨ho, hd⟩ := done_cons (y := y) (not_mem_of_find hx) ih.2
    exact ⟨ho.trans ih.1, hd⟩

/-- **The labelled record fits its labels**: every entry's input is that of its label's string,
whose proper prefixes the record evaluates. -/
def Chained (ρ : List (Label × KeccakState × KeccakState)) : Prop :=
  ∀ e ∈ ρ, Fits (pairsOf ρ) e.1.str e.2.1

/-- **A structured labelled querier**: wherever it is walked, it asks the input of its label's
string, whose proper prefixes the record evaluates. -/
def LQuerier.Structured {β : Type} (q : LQuerier Label KeccakState β) : Prop :=
  ∀ ρ₀ ℓ x ρ, q.Reach ρ₀ ℓ x ρ → Fits (pairsOf ρ) ℓ.str x

/-- A new pair whose input fits its label keeps the labelled record chained. -/
theorem Chained.cons {ρ : List (Label × KeccakState × KeccakState)} (hρ : Chained ρ)
    {ℓ : Label} {x : KeccakState} (y : KeccakState) (hx : x ∉ (pairsOf ρ).map Prod.fst)
    (hfit : Fits (pairsOf ρ) ℓ.str x) : Chained ((ℓ, x, y) :: ρ) := by
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact fits_cons hx hfit
  · exact fits_cons hx (hρ e he)

/-- The record stays chained along a walk whose queries fit their labels from its start. -/
private theorem chained_of_fits {β : Type} {q : LQuerier Label KeccakState β}
    {ρ₀ ρ : List (Label × KeccakState × KeccakState)} {ℓ : Label} {x : KeccakState}
    (h : q.Reach ρ₀ ℓ x ρ) :
    (∀ ℓ' x' ρ', q.Reach ρ₀ ℓ' x' ρ' → Fits (pairsOf ρ') ℓ'.str x') → Chained ρ₀ → Chained ρ := by
  induction h with
  | now => exact fun _ hρ₀ ↦ hρ₀
  | old p hp _ ih => exact fun hq hρ₀ ↦ ih (fun _ _ _ h ↦ hq _ _ _ (.old p hp h)) hρ₀
  | new y hp _ ih =>
    exact fun hq hρ₀ ↦ ih (fun _ _ _ h ↦ hq _ _ _ (.new y hp h))
      (hρ₀.cons y (not_mem_of_find hp) (hq _ _ _ (.now _ _ _ _)))

/-- **The record of a structured querier stays chained**: walked from a chained record, the
record at every query it asks is chained. -/
theorem LQuerier.Structured.chained {β : Type} {q : LQuerier Label KeccakState β}
    (hq : q.Structured) {ρ₀ ρ : List (Label × KeccakState × KeccakState)} {ℓ : Label}
    {x : KeccakState} (hρ₀ : Chained ρ₀) (h : q.Reach ρ₀ ℓ x ρ) : Chained ρ :=
  chained_of_fits h (fun _ _ _ h ↦ hq _ _ _ _ h) hρ₀

/-- Structured queriers in sequence are structured. -/
theorem LQuerier.Structured.bind {β γ : Type} {q : LQuerier Label KeccakState β}
    {k : β → LQuerier Label KeccakState γ} (hq : q.Structured) (hk : ∀ b, (k b).Structured) :
    (q >>= k).Structured := fun _ _ _ _ h ↦ by
  rcases h.bind_cases with h | ⟨b, _, _, h⟩
  · exact hq _ _ _ _ h
  · exact hk b _ _ _ _ h

end Records

/-! ## The labelled interpretation fits its labels -/

section Interpretation

variable {β : Type}

/-- The hash's walk: block `j + 1` asks the input of the first `j + 1` blocks, the earlier
ones evaluated. -/
theorem absorbQ_fits (m : List UInt8) :
    ∀ (bs pre : List Block) (y : KeccakState) (ρ₀ : List (Label × KeccakState × KeccakState)),
      blocks m = pre ++ bs → Done (pairsOf ρ₀) pre.reverse → y = outAt (pairsOf ρ₀) pre.reverse →
      ∀ ℓ x ρ, (absorbQ m pre.length bs y).Reach ρ₀ ℓ x ρ → Fits (pairsOf ρ) ℓ.str x
  | [], _, _, _, _, _, _, _, _, _, h => nomatch h
  | b :: bs, pre, y, ρ₀, hm, hd, hy, ℓ, x, ρ, h => by
    have hstr : (Label.blk m (pre.length + 1)).str = b :: pre.reverse := by
      simp [Label.str, hm, List.take_append]
    have hin : inAt (pairsOf ρ₀) (b :: pre.reverse) = absorbLanes y b := by rw [inAt, ← hy]
    have hm' : blocks m = (pre ++ [b]) ++ bs := by simp [hm]
    cases h with
    | now => exact ⟨by rw [hstr]; exact List.cons_ne_nil _ _, by rw [hstr]; exact hd, by
        rw [hstr, hin]⟩
    | old p hp h =>
      have hmem : inAt (pairsOf ρ₀) (b :: pre.reverse) ∈ (pairsOf ρ₀).map Prod.fst := by
        rw [hin]
        exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩
      refine absorbQ_fits m bs (pre ++ [b]) p.2 ρ₀ hm' ?_ ?_ ℓ x ρ (by simpa using h)
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
        exact done_iff.mpr ⟨hmem, hd⟩
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, outAt_cons, hin,
          look_of_find hp]
    | new z hp h =>
      have hx := not_mem_of_find hp
      obtain ⟨ho, hd'⟩ := done_cons (y := z) hx hd
      have hin' : inAt ((absorbLanes y b, z) :: pairsOf ρ₀) (b :: pre.reverse) =
          absorbLanes y b := by
        rw [inAt, ho, ← hy]
      refine absorbQ_fits m bs (pre ++ [b]) z _ hm' ?_ ?_ ℓ x ρ (by simpa using h)
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, pairsOf_cons]
        refine done_iff.mpr ⟨?_, hd'⟩
        rw [hin', List.map_cons]
        exact List.mem_cons_self ..
      · rw [List.reverse_append, List.reverse_singleton, List.singleton_append, pairsOf_cons,
          outAt_cons, hin', look_cons_self]

/-- The hash adds only hash blocks to the record and grows it. -/
theorem absorbQ_ends (m : List UInt8) :
    ∀ (j : Nat) (bs : List Block) (y : KeccakState)
      {ρ₀ ρ : List (Label × KeccakState × KeccakState)} {d : Digest256},
      (absorbQ m j bs y).Ends ρ₀ d ρ → ∀ e ∈ ρ, e ∈ ρ₀ ∨ ∃ m' j', e.1 = .blk m' j'
  | _, [], _, _, _, _, h => by cases h; exact fun e he ↦ Or.inl he
  | j, b :: bs, y, ρ₀, ρ, d, h => by
    cases h with
    | old p _ h => exact absorbQ_ends m (j + 1) bs _ h
    | new z _ h =>
      intro e he
      rcases absorbQ_ends m (j + 1) bs z h e he with he | he
      · rcases List.mem_cons.mp he with rfl | he
        · exact Or.inr ⟨m, j + 1, rfl⟩
        · exact Or.inl he
      · exact Or.inr he

/-- A hash's walk asks only hash blocks. -/
theorem absorbQ_reach_blk (m : List UInt8) :
    ∀ (j : Nat) (bs : List Block) (y : KeccakState)
      {ρ₀ ρ : List (Label × KeccakState × KeccakState)} {ℓ : Label} {x : KeccakState},
      (absorbQ m j bs y).Reach ρ₀ ℓ x ρ → ∃ m' j', ℓ = .blk m' j'
  | _, [], _, _, _, _, _, h => nomatch h
  | j, b :: bs, y, ρ₀, ρ, ℓ, x, h => by
    cases h with
    | now => exact ⟨m, j + 1, rfl⟩
    | old p _ h => exact absorbQ_reach_blk m (j + 1) bs _ h
    | new z _ h => exact absorbQ_reach_blk m (j + 1) bs _ h

namespace SQ

/-- From a state that is the output at an evaluated string `s`, the labelled querier asks the
input of its label's string. -/
theorem toLAt_fits (a : Nat) (q : SQ β) :
    ∀ (y : KeccakState) (s : List Block) (c : Nat) (ρ₀ : List (Label × KeccakState × KeccakState)),
      Done (pairsOf ρ₀) s → y = outAt (pairsOf ρ₀) s →
      ∀ ℓ x ρ, (q.toLAt a y s c).Reach ρ₀ ℓ x ρ → Fits (pairsOf ρ) ℓ.str x := by
  induction q with
  | done b => intro _ _ _ _ _ _ _ _ _ h; cases h
  | hash m k ih =>
    intro y s c ρ₀ hd hy ℓ x ρ h
    rcases LQuerier.Reach.bind_cases h with h | ⟨d, ρ₁, he, h⟩
    · exact absorbQ_fits m (blocks m) [] zeroState ρ₀ rfl trivial rfl ℓ x ρ h
    · obtain ⟨ho, hd'⟩ := he.grows.done hd
      exact ih d y s c ρ₁ hd' (hy.trans ho.symm) ℓ x ρ h
  | duplex r adv k ih =>
    intro y s c ρ₀ hd hy ℓ x ρ h
    have hin : inAt (pairsOf ρ₀) (duplexBlock r y :: s) = duplexIn r y := by
      rw [inAt, ← hy, absorbLanes_duplexBlock]
    cases h with
    | now => exact ⟨List.cons_ne_nil _ _, hd, hin.symm⟩
    | old p hp h =>
      have hmem : duplexIn r y ∈ (pairsOf ρ₀).map Prod.fst :=
        List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa using List.find?_some hp⟩
      revert h
      cases hadv : adv p.2 <;> simp only [hadv, Bool.false_eq_true, ↓reduceIte] <;> intro h
      · exact ih p.2 y s (c + 1) ρ₀ hd hy ℓ x ρ h
      · refine ih p.2 p.2 _ 0 ρ₀ (done_iff.mpr ⟨by rw [hin]; exact hmem, hd⟩) ?_ ℓ x ρ h
        rw [outAt_cons, hin, look_of_find hp]
    | new z hp h =>
      have hx := not_mem_of_find hp
      obtain ⟨ho, hd'⟩ := done_cons (y := z) hx hd
      have hin' : inAt ((duplexIn r y, z) :: pairsOf ρ₀) (duplexBlock r y :: s) =
          duplexIn r y := by
        rw [inAt, ho, ← hy, absorbLanes_duplexBlock]
      revert h
      cases hadv : adv z <;> simp only [hadv, Bool.false_eq_true, ↓reduceIte] <;> intro h
      · exact ih z y s (c + 1) _ (by rw [pairsOf_cons]; exact hd')
          (by rw [pairsOf_cons, ho]; exact hy) ℓ x ρ h
      · refine ih z z _ 0 _ (done_iff.mpr ⟨?_, ?_⟩) ?_ ℓ x ρ h
        · rw [pairsOf_cons, hin', List.map_cons]
          exact List.mem_cons_self ..
        · rw [pairsOf_cons]
          exact hd'
        · rw [pairsOf_cons, outAt_cons, hin', look_cons_self]

/-- **The labelled querier fits its labels** (F1 to F3, Definition N.4.1): wherever it is
walked, every query asks the input of its label's block string, the proper prefixes evaluated. -/
theorem toL_fits (a : Nat) (q : SQ β) : (q.toL a).Structured :=
  fun ρ₀ ℓ x ρ h ↦ toLAt_fits a q zeroState [] 0 ρ₀ trivial rfl ℓ x ρ h

/-- **The labelled record stays chained** along the labelled querier's walk from a chained
record. -/
theorem toL_chained (a : Nat) (q : SQ β) {ρ₀ ρ : List (Label × KeccakState × KeccakState)}
    {ℓ : Label} {x : KeccakState} (hρ₀ : Chained ρ₀) (h : (q.toL a).Reach ρ₀ ℓ x ρ) :
    Chained ρ :=
  (toL_fits a q).chained hρ₀ h

end SQ

end Interpretation

end LeanVM.Privacy
