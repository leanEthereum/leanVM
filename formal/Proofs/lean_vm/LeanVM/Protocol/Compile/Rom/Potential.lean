module

public import LeanVM.Protocol.KeccakHash
public import LeanVM.Protocol.Compile.Rom.Extract

/-!
# Decoding a log and the potential

The random-oracle theorem reads the log of the random oracles as moves of the verifier program,
and charges each record a term. In order:

* decoding a log, entry by entry (`decode`, `decode_ok`);
* the potential of a log (`pot`) and its terms' supermartingale step (`term_step_old`).
-/

namespace LeanVM.Protocol.Compile.Rom

@[expose] public section

variable {dw : ℕ} {kit : HashKit dw}

/-!
## Decoding a log

The random-oracle theorem (`LeanVM.Protocol.Compile.Rom.Sound`) reads the log of the random
oracles, entry by entry and in order, as moves of the verifier program `P` from the seed
(`decode`). The reading is a fold: each entry is read with the entries before it (`decStep`).
Only permutation entries are read; a hash entry leaves the decoder as it is.

### What a permutation entry is

The decoder keeps, for each capacity, the decoding of the sponge state with that capacity
(`Dec.info`): an interactive history and a position, a node of the program (`Pos.node`) or the
middle of a commitment whose root's first scalar has been absorbed (`Pos.half`). It also keeps one
record per permutation entry (`Dec.kinds`). An entry `(t, u)` is read as follows.

* **Seeding.** If, for some statement `x` of the family of seedings, the hash entries before it
  answer `x`'s seeding and `t` is its permutation input (`rootAt`), `u` is the seed: the state at
  `x`'s root history under those entries (`SeedsGen.rootH`: the words of the roots the statement
  gives are extracted from them; `rootStep`, when that history is a root of the program,
  `Rooted`).
* **A permutation of the sponge.** Otherwise, if the capacity of `t` is decoded at a history `h`
  and position `pos`, the waiting scalars of `t` (`parsePending`) are consumed from there
  (`consume`): a scalar of tag `1` at a `read` node is the prover's scalar; at a `commit` node the
  root's first scalar, and at a `half` position its second scalar, which completes the commitment,
  recorded with the word extracted for the root from the hash entries *before* this one
  (`extract`); a scalar of tag `4` at a `grind` node, the last one, is the nonce. Openings take
  no query of the sponge: before each scalar the openings are followed, each answered from the
  extracted words (`settle`). Then (`decodeAt`):
  - after a nonce, the permutation is the proof of work's: its third lane's low bits are the check,
    and its first two lanes the challenge the next `sample` returns (`ground`), after the openings
    in between: `u` is the state after that challenge;
  - at a `sample` node (after the openings), the permutation is a squeeze: `u` is the state after
    the challenge `challengeOf u`;
  - with four scalars consumed and the program at an absorption (`read`, `commit`, `grind`, or in
    the middle of a commitment), the permutation is forced by a fifth absorption: `u` is the
    state at the same history and position, the queue emptied.

  Anything else is not decoded.

### The records

Each permutation entry gets a `Shape`, paired with its output in `Dec.kinds`: `st h p pw` if its
output is a state at the boundary history `h` with node `p`, after the seed (`pw = none`) or a
proof of work of `b` bits with nonce `n` (`pw = some (b, n)`); `sq h p` if it is the first
squeeze of the group starting at the boundary `h`, the scalars of the permutation being the
prover's last moves. The potential (below) gives each record a
term. A squeeze after the seed, with no scalar waiting, gets no record: the state's record carries
its group. A proof of work's permutation draws the first challenge of its group itself, and its
record carries the group.

Every record and every decoded state carries a reachable history at which the program is at the
recorded node (`decode_ok`): the certificate's lemmas apply to them.

Nothing here assumes the log is free of failure; the reading is a function of the log. Its
agreement with the compiled verifier's run is proved, under no failure, in
`LeanVM.Protocol.Compile.Rom.Final`.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom

/-! ### Histories -/

theorem getLast?_append_single (h : List Ev) (e : Ev) : (h ++ [e]).getLast? = some e := by
  simp

theorem boundary_append_read (h : List Ev) (x : E) : Boundary (h ++ [Ev.read x]) := by
  unfold Boundary; split
  · simp_all
  · rw [getLast?_append_single]; trivial

theorem boundary_append_grind (h : List Ev) (b : ℕ) : Boundary (h ++ [Ev.grind b]) := by
  unfold Boundary; split
  · simp_all
  · rw [getLast?_append_single]; trivial

theorem boundary_append_commit (h : List Ev) (ht w : ℕ) (W : Word) :
    Boundary (h ++ [Ev.commit ht w W]) := by
  unfold Boundary; split
  · simp_all
  · rw [getLast?_append_single]; trivial

theorem not_boundary_append_sample (h : List Ev) (c : E) : ¬ Boundary (h ++ [Ev.sample c]) := by
  unfold Boundary; split
  · simp_all
  · rw [getLast?_append_single]; simp

theorem not_boundary_append_query (h : List Ev) (rows : List (List K)) :
    ¬ Boundary (h ++ [Ev.query rows]) := by
  unfold Boundary; split
  · simp_all
  · rw [getLast?_append_single]; simp

theorem grindBits_append_read (h : List Ev) (x : E) : grindBits (h ++ [Ev.read x]) = 0 := by
  simp [grindBits]

theorem grindBits_append_commit (h : List Ev) (ht w : ℕ) (W : Word) :
    grindBits (h ++ [Ev.commit ht w W]) = 0 := by
  simp [grindBits]

theorem grindBits_append_grind (h : List Ev) (b : ℕ) : grindBits (h ++ [Ev.grind b]) = b := by
  simp [grindBits]

/-! ### Settling openings -/

/-- Follow the openings at a node, each answered from the words of the history: the history and
node at the next operation that is not an opening, `none` at an opening of a missing
commitment. -/
def settle : List Ev → VerifierProgram Bool → Option (List Ev × VerifierProgram Bool)
  | h, .query i ps k => match answer h i ps with
    | some rows => settle (h ++ [Ev.query rows]) (k rows)
    | none => none
  | h, p => some (h, p)

/-- Settling keeps reachability. -/
theorem settle_ok {P : VerifierProgram Bool} :
    ∀ (p : VerifierProgram Bool) (h : List Ev) {h' : List Ev} {p' : VerifierProgram Bool},
        P.Reachable h →
      P.after h = some p → settle h p = some (h', p') → P.Reachable h' ∧ P.after h' = some p'
  | .query i ps k, h, h', p', hr, ha, hs => by
    simp only [settle] at hs
    split at hs
    · rename_i rows hrows
      refine settle_ok (k rows) _ (VerifierProgram.Reachable.query hr ha hrows) ?_ hs
      rw [VerifierProgram.after_append_single _ ha]
      simp [VerifierProgram.after]
    · simp at hs
  | .ret _, h, _, _, hr, ha, hs => by
    simp only [settle, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hr, ha⟩
  | .fail, h, _, _, hr, ha, hs => by
    simp only [settle, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hr, ha⟩
  | .read _, h, _, _, hr, ha, hs => by
    simp only [settle, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hr, ha⟩
  | .sample _, h, _, _, hr, ha, hs => by
    simp only [settle, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hr, ha⟩
  | .grind _ _, h, _, _, hr, ha, hs => by
    simp only [settle, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hr, ha⟩
  | .commit _ _ _ _, h, _, _, hr, ha, hs => by
    simp only [settle, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact ⟨hr, ha⟩

/-! ### Positions and the consumption of waiting scalars -/

/-- Where the program is, between two absorptions: at a node, or in the middle of a commitment
of `2^ht` leaves of `w` words, each read as a row of `row`, continuing with `k`, whose root's first
half `x₀` has been absorbed. -/
inductive Pos where
  /-- At a node of the program. -/
  | node (p : VerifierProgram Bool)
  /-- In the middle of a commitment. -/
  | half (ht w row : ℕ) (k : VerifierProgram Bool) (x₀ : E)

/-- The result of consuming waiting scalars. -/
inductive Cons where
  /-- All consumed, at a history and position. -/
  | done (h : List Ev) (pos : Pos)
  /-- The last one was the nonce `n` of a proof of work of `b` bits, at the history `h` before
  it, continuing with `k`. -/
  | grd (h : List Ev) (b : ℕ) (k : VerifierProgram Bool) (n : E)
  /-- Not the verifier's. -/
  | bad

/-- Consume waiting scalars from a history and position, the commitments holding the words
`W r ht w` for their roots, a root the one its two scalars encode at the kit: each scalar after the
openings before it. -/
def consume (kit : HashKit dw) (W : Digest dw → ℕ → ℕ → Word) :
    List Ev → Pos → List (E × ℕ) → Cons
  | h, pos, [] => .done h pos
  | h, .node p, (x, tag) :: rest => match settle h p with
    | some (h1, .read k) =>
      if tag = 1 then consume kit W (h1 ++ [Ev.read x]) (.node (k x)) rest else .bad
    | some (h1, .commit ht w r k) => if tag = 1 then consume kit W h1 (.half ht w r k x) rest else .bad
    | some (h1, .grind b k) => if tag = 4 ∧ rest = [] then .grd h1 b k x else .bad
    | _ => .bad
  | h, .half ht w _ k x₀, (x, tag) :: rest =>
    if tag = 1 then
      consume kit W (h ++ [Ev.commit ht w (W (kit.ofScalars (x₀, x)) ht w)]) (.node k) rest
    else .bad

/-! ### The decoder -/

/-- What a decoded state is: the history and position at which it is the sponge's state, with no
scalar waiting. -/
abbrev Info : Type := List Ev × Pos

/-- What a permutation entry starts. -/
inductive Shape where
  /-- Nothing. -/
  | none
  /-- A state at a boundary, after the seed (`pw = none`) or after a proof of work of `b` bits
  with the nonce `n` (`pw = some (b, n)`). -/
  | st (h : List Ev) (p : VerifierProgram Bool) (pw : Option (ℕ × E))
  /-- The first squeeze of the group starting at the boundary `h`, at node `p`. -/
  | sq (h : List Ev) (p : VerifierProgram Bool)

/-- The decoder's state. -/
structure Dec where
  /-- The decoded states, by capacity. -/
  info : (Fin 9 → UInt64) → Option Info
  /-- One record per permutation entry read, with the entry's output. -/
  kinds : List (Shape × KeccakState)

/-- The decoder before any entry. -/
def Dec.init : Dec := ⟨fun _ ↦ none, []⟩

/-- A permutation forced by an absorption: four scalars consumed and the program about to absorb
one more. -/
def forced (h : List Ev) (p : VerifierProgram Bool) (ps : List (E × ℕ)) : Shape × (KeccakState → Option Info) :=
  if ps.length = 4 then (.none, fun _ ↦ some (h, .node p)) else (.none, fun _ ↦ none)

/-- The record and the decoding of the output, once the waiting scalars are consumed. -/
def decodeAt : Cons → List (E × ℕ) → Shape × (KeccakState → Option Info)
  | .done h (.half ht w r k x₀), ps =>
    if ps.length = 4 then (.none, fun _ ↦ some (h, .half ht w r k x₀)) else (.none, fun _ ↦ none)
  | .done h (.node p), ps => match settle h p with
    | some (h1, .sample k) =>
      (if ps = [] then .none else .sq h p,
        fun u ↦ some (h1 ++ [Ev.sample (challengeOf u)], .node (k (challengeOf u))))
    | some (h1, .read k) => forced h1 (.read k) ps
    | some (h1, .commit ht w r k) => forced h1 (.commit ht w r k) ps
    | some (h1, .grind b k) => forced h1 (.grind b k) ps
    | _ => (.none, fun _ ↦ none)
  | .grd h b k n, _ =>
    (.st (h ++ [Ev.grind b]) k (some (b, n)), fun u ↦ match settle (h ++ [Ev.grind b]) k with
      | some (h1, .sample k') => some (h1 ++ [Ev.sample (challengeOf u)], .node (k' (challengeOf u)))
      | _ => none)
  | .bad, _ => (.none, fun _ ↦ none)

/-- A history at which a seed can put the program: reachable, a boundary without proof of work,
at a node of the program. -/
def Rooted (P : VerifierProgram Bool) (h : List Ev) : Prop :=
  P.Reachable h ∧ Boundary h ∧ grindBits h = 0 ∧ (P.after h).isSome

/-- A history at which a stock seed can put the program: reachable, a boundary without proof of
work and without commitment, at a node of the program. -/
def RootOk (P : VerifierProgram Bool) (h : List Ev) : Prop :=
  P.Reachable h ∧ Boundary h ∧ grindBits h = 0 ∧ commits h = [] ∧ (P.after h).isSome

theorem RootOk.rooted {P : VerifierProgram Bool} {h : List Ev} (hr : RootOk P h) : Rooted P h :=
  ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.2⟩

/-- The node of the program at a history (`fail` off the program). -/
def nodeAt (P : VerifierProgram Bool) (h : List Ev) : VerifierProgram Bool := (P.after h).getD .fail

theorem after_nodeAt {P : VerifierProgram Bool} {h : List Ev} (hr : Rooted P h) :
    P.after h = some (nodeAt P h) := by
  obtain ⟨-, -, -, hs⟩ := hr
  rcases ha : P.after h with _ | p
  · rw [ha] at hs; cases hs
  · simp [nodeAt, ha]

section Step

variable {X : Type} (σ : SeedsGen kit X) (P : VerifierProgram Bool)

open Classical in
/-- The statement whose seeding the permutation input `t` completes after the entries `ℓ`, if
any. -/
noncomputable def rootAt (ℓ : Log dw) (t : KeccakState) : Option X :=
  if h : ∃ x ds, Answered (kit.hashAt ℓ) (σ.seed x) ds ∧ (σ.seed x).fin ds = t then some h.choose
  else none

open Classical in
/-- The seed of a statement: a state at its root history, if that history is a root. -/
noncomputable def rootStep (h : List Ev) : Shape × (KeccakState → Option Info) :=
  if Rooted P h then (.st h (nodeAt P h) none, fun _ ↦ some (h, .node (nodeAt P h)))
  else (.none, fun _ ↦ none)

/-- Reading a permutation entry with input `t` after the entries `ℓ`, decoded as `δ`: the
record, and the decoding of the output as a function of the output. -/
noncomputable def stepF (ℓ : Log dw) (δ : Dec) (t : KeccakState) : Shape × (KeccakState → Option Info) :=
  match rootAt σ ℓ t with
  | some x => rootStep P (σ.rootH x (kit.hashAt ℓ))
  | none => match δ.info (capOf t) with
    | some (h, pos) =>
      decodeAt (consume kit (extract (kit.hashAt ℓ)) h pos (parsePending t)) (parsePending t)
    | none => (.none, fun _ ↦ none)

/-- Record a decoding at the capacity `c`, if there is one. -/
def setInfo (f : (Fin 9 → UInt64) → Option Info) (c : Fin 9 → UInt64) :
    Option Info → (Fin 9 → UInt64) → Option Info
  | some i => Function.update f c (some i)
  | none => f

/-- The decoder after an entry, read after the entries `ℓ`. -/
noncomputable def decStep (ℓ : Log dw) (δ : Dec) : Entry dw → Dec
  | .inl _ => δ
  | .inr (t, u) =>
    { info := setInfo δ.info (capOf u) ((stepF σ P ℓ δ t).2 u)
      kinds := δ.kinds ++ [((stepF σ P ℓ δ t).1, u)] }

/-- The decoder with the log read so far. -/
noncomputable def decodeAux (ℓ : Log dw) : Log dw × Dec :=
  ℓ.foldl (fun acc e ↦ (acc.1 ++ [e], decStep σ P acc.1 acc.2 e)) ([], Dec.init)

/-- **The decoding of a log**: the fold of `decStep` over its entries. -/
noncomputable def decode (ℓ : Log dw) : Dec := (decodeAux σ P ℓ).2

theorem decodeAux_append (ℓ : Log dw) (e : Entry dw) :
    decodeAux σ P (ℓ ++ [e]) =
      ((decodeAux σ P ℓ).1 ++ [e], decStep σ P (decodeAux σ P ℓ).1 (decodeAux σ P ℓ).2 e) := by
  simp [decodeAux, List.foldl_append]

theorem decodeAux_fst (ℓ : Log dw) : (decodeAux σ P ℓ).1 = ℓ := by
  induction ℓ using List.reverseRecOn with
  | nil => rfl
  | append_singleton ℓ e ih => rw [decodeAux_append, ih]

@[simp] theorem decode_nil : decode σ P [] = Dec.init := rfl

/-- Decoding one more entry. -/
theorem decode_append (ℓ : Log dw) (e : Entry dw) :
    decode σ P (ℓ ++ [e]) = decStep σ P ℓ (decode σ P ℓ) e := by
  rw [decode, decodeAux_append, decodeAux_fst]
  rfl

theorem decode_append_inl (ℓ : Log dw) (p : Bytes × Digest dw) :
    decode σ P (ℓ ++ [.inl p]) = decode σ P ℓ := by
  rw [decode_append]; rfl

theorem kinds_decode_append_inr (ℓ : Log dw) (t u : KeccakState) :
    (decode σ P (ℓ ++ [.inr (t, u)])).kinds =
      (decode σ P ℓ).kinds ++ [((stepF σ P ℓ (decode σ P ℓ) t).1, u)] := by
  rw [decode_append]; rfl

theorem info_decode_append_inr (ℓ : Log dw) (t u : KeccakState) :
    (decode σ P (ℓ ++ [.inr (t, u)])).info =
      setInfo (decode σ P ℓ).info (capOf u) ((stepF σ P ℓ (decode σ P ℓ) t).2 u) := by
  rw [decode_append]; rfl

end Step

/-! ### Invariants -/

section Invariants

variable {X : Type} {σ : SeedsGen kit X} {P : VerifierProgram Bool}

/-- A decoded state is at a reachable history where the program is at the recorded position. -/
def InfoOk (P : VerifierProgram Bool) : Info → Prop
  | (h, .node p) => P.Reachable h ∧ P.after h = some p
  | (h, .half ht w r k _) => P.Reachable h ∧ P.after h = some (.commit ht w r k)

/-- A record is at a reachable boundary history where the program is at the recorded node, with
the proof-of-work bits that precede it. -/
def ShapeOk (P : VerifierProgram Bool) : Shape → Prop
  | .none => True
  | .st h p pw => P.Reachable h ∧ Boundary h ∧ P.after h = some p ∧
      grindBits h = (pw.map Prod.fst).getD 0
  | .sq h p => P.Reachable h ∧ Boundary h ∧ P.after h = some p ∧ grindBits h = 0

/-- What a consumption guarantees: every position it ends at is reachable, a node reached after
at least one scalar is a boundary without proof of work, and a nonce is read at a `grind`
node. -/
def ConsOk (P : VerifierProgram Bool) (ps : List (E × ℕ)) : Cons → Prop
  | .done h pos => InfoOk P (h, pos) ∧
      (ps ≠ [] → ∀ p, pos = .node p → Boundary h ∧ grindBits h = 0)
  | .grd h b k _ => P.Reachable h ∧ P.after h = some (.grind b k)
  | .bad => True

theorem after_read_step {h : List Ev} {k : E → VerifierProgram Bool} (ha : P.after h = some
    (.read k))
    (x : E) : P.after (h ++ [Ev.read x]) = some (k x) := by
  rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after]

theorem after_sample_step {h : List Ev} {k : E → VerifierProgram Bool} (ha : P.after h = some
    (.sample k))
    (c : E) : P.after (h ++ [Ev.sample c]) = some (k c) := by
  rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after]

theorem after_grind_step {h : List Ev} {b : ℕ} {k : VerifierProgram Bool}
    (ha : P.after h = some (.grind b k)) : P.after (h ++ [Ev.grind b]) = some k := by
  rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after]

theorem after_commit_step {h : List Ev} {ht w r : ℕ} {k : VerifierProgram Bool}
    (ha : P.after h = some (.commit ht w r k)) (W : Word) :
    P.after (h ++ [Ev.commit ht w W]) = some k := by
  rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after]

theorem after_query_step {h : List Ev} {i : ℕ} {ps : List ℕ} {k : List (List K) →
    VerifierProgram Bool}
    (ha : P.after h = some (.query i ps k)) (rows : List (List K)) :
    P.after (h ++ [Ev.query rows]) = some (k rows) := by
  rw [VerifierProgram.after_append_single _ ha]; simp [VerifierProgram.after]

/-- **Consumption keeps the invariants**, for well-shaped words. -/
theorem consume_ok {W : Digest dw → ℕ → ℕ → Word} (hW : ∀ r ht w, WellShaped w (W r ht w)) :
    ∀ (ps : List (E × ℕ)) (h : List Ev) (pos : Pos), InfoOk P (h, pos) →
      ConsOk P ps (consume kit W h pos ps)
  | [], h, pos, hi => ⟨hi, fun hne ↦ absurd rfl hne⟩
  | (x, tag) :: rest, h, .node p, hi => by
    obtain ⟨hr, ha⟩ := hi
    simp only [consume]
    split
    · rename_i h1 k hs
      obtain ⟨hr1, ha1⟩ := settle_ok p h hr ha hs
      split
      · have hc := consume_ok hW rest (h1 ++ [Ev.read x]) (.node (k x))
          ⟨VerifierProgram.Reachable.read x hr1 ha1, after_read_step ha1 x⟩
        rcases hrest : rest with _ | ⟨y, rest'⟩
        · subst hrest
          refine ⟨⟨VerifierProgram.Reachable.read x hr1 ha1, after_read_step ha1 x⟩, fun _ p'
              hp' ↦ ?_⟩
          exact ⟨boundary_append_read _ _, grindBits_append_read _ _⟩
        · rw [← hrest]
          revert hc
          generalize consume kit W (h1 ++ [Ev.read x]) (.node (k x)) rest = c
          intro hc
          rcases c with ⟨h', pos'⟩ | _ | _
          · exact ⟨hc.1, fun _ p' hp' ↦ hc.2 (by rw [hrest]; simp) p' hp'⟩
          · exact hc
          · trivial
      · trivial
    · rename_i h1 ht w r k hs
      obtain ⟨hr1, ha1⟩ := settle_ok p h hr ha hs
      split
      · have hc := consume_ok hW rest h1 (.half ht w r k x) ⟨hr1, ha1⟩
        rcases hrest : rest with _ | ⟨y, rest'⟩
        · subst hrest
          exact ⟨⟨hr1, ha1⟩, fun _ p' hp' ↦ by cases hp'⟩
        · rw [← hrest]
          revert hc
          generalize consume kit W h1 (.half ht w r k x) rest = c
          intro hc
          rcases c with ⟨h', pos'⟩ | _ | _
          · exact ⟨hc.1, fun _ p' hp' ↦ hc.2 (by rw [hrest]; simp) p' hp'⟩
          · exact hc
          · trivial
      · trivial
    · rename_i h1 b k hs
      obtain ⟨hr1, ha1⟩ := settle_ok p h hr ha hs
      split
      · exact ⟨hr1, ha1⟩
      · trivial
    · trivial
  | (x, tag) :: rest, h, .half ht w row k x₀, hi => by
    obtain ⟨hr, ha⟩ := hi
    simp only [consume]
    split
    · set r := kit.ofScalars (x₀, x)
      have hr' := VerifierProgram.Reachable.commit (W r ht w) hr ha (hW r ht w)
      have ha' := after_commit_step ha (W r ht w)
      have hc := consume_ok hW rest (h ++ [Ev.commit ht w (W r ht w)]) (.node k) ⟨hr', ha'⟩
      rcases hrest : rest with _ | ⟨y, rest'⟩
      · subst hrest
        exact ⟨⟨hr', ha'⟩, fun _ p' _ ↦
          ⟨boundary_append_commit _ _ _ _, grindBits_append_commit _ _ _ _⟩⟩
      · rw [← hrest]
        revert hc
        generalize consume kit W (h ++ [Ev.commit ht w (W r ht w)]) (.node k) rest = c
        intro hc
        rcases c with ⟨h', pos'⟩ | _ | _
        · exact ⟨hc.1, fun _ p' hp' ↦ hc.2 (by rw [hrest]; simp) p' hp'⟩
        · exact hc
        · trivial
    · trivial

theorem forced_ok {h : List Ev} {p : VerifierProgram Bool} (hr : P.Reachable h) (ha : P.after h =
    some p)
    (ps : List (E × ℕ)) :
    ShapeOk P (forced h p ps).1 ∧ ∀ u i, (forced h p ps).2 u = some i → InfoOk P i := by
  unfold forced
  split
  · exact ⟨trivial, fun _ i hi ↦ by cases hi; exact ⟨hr, ha⟩⟩
  · exact ⟨trivial, fun _ _ hi ↦ by simp at hi⟩

/-- Reading the consumed scalars keeps the invariants. -/
theorem decodeAt_ok {ps : List (E × ℕ)} {c : Cons} (hc : ConsOk P ps c) :
    ShapeOk P (decodeAt c ps).1 ∧ ∀ u i, (decodeAt c ps).2 u = some i → InfoOk P i := by
  rcases c with ⟨h, ⟨p⟩ | ⟨ht, w, k, x₀⟩⟩ | ⟨h, b, k, n⟩ | _
  · obtain ⟨⟨hr, ha⟩, hb⟩ := hc
    simp only [decodeAt]
    split
    · rename_i h1 k hs
      obtain ⟨hr1, ha1⟩ := settle_ok p h hr ha hs
      refine ⟨?_, fun u i hi ↦ ?_⟩
      · split
        · trivial
        · rename_i hne
          obtain ⟨hb1, hg⟩ := hb hne p rfl
          exact ⟨hr, hb1, ha, hg⟩
      · cases hi
        exact ⟨VerifierProgram.Reachable.sample _ hr1 ha1, after_sample_step ha1 _⟩
    · rename_i h1 k hs
      obtain ⟨hr1, ha1⟩ := settle_ok p h hr ha hs
      exact forced_ok hr1 ha1 ps
    · rename_i h1 ht w k hs
      obtain ⟨hr1, ha1⟩ := settle_ok p h hr ha hs
      exact forced_ok hr1 ha1 ps
    · rename_i h1 b k hs
      obtain ⟨hr1, ha1⟩ := settle_ok p h hr ha hs
      exact forced_ok hr1 ha1 ps
    · exact ⟨trivial, fun _ _ hi ↦ by simp at hi⟩
  · obtain ⟨⟨hr, ha⟩, -⟩ := hc
    simp only [decodeAt]
    split
    · exact ⟨trivial, fun _ i hi ↦ by cases hi; exact ⟨hr, ha⟩⟩
    · exact ⟨trivial, fun _ _ hi ↦ by simp at hi⟩
  · obtain ⟨hr, ha⟩ := hc
    simp only [decodeAt]
    have hr' := VerifierProgram.Reachable.grind hr ha
    have ha' := after_grind_step ha
    refine ⟨⟨hr', boundary_append_grind h b, ha', by simp [grindBits_append_grind]⟩, ?_⟩
    intro u i hi
    split at hi
    · rename_i h1 k' hs
      obtain ⟨hr1, ha1⟩ := settle_ok k _ hr' ha' hs
      cases hi
      exact ⟨VerifierProgram.Reachable.sample _ hr1 ha1, after_sample_step ha1 _⟩
    · simp at hi
  · exact ⟨trivial, fun _ _ hi ↦ by simp [decodeAt] at hi⟩

theorem setInfo_ok {f : (Fin 9 → UInt64) → Option Info} {c : Fin 9 → UInt64} {o : Option Info}
    (hf : ∀ c i, f c = some i → InfoOk P i) (ho : ∀ i, o = some i → InfoOk P i) :
    ∀ c' i, setInfo f c o c' = some i → InfoOk P i := by
  intro c' i hi
  rcases o with _ | j
  · exact hf c' i hi
  · simp only [setInfo, Function.update_apply] at hi
    split at hi
    · cases hi; exact ho _ rfl
    · exact hf c' i hi

/-- A permutation step from a decoder whose decoded states satisfy the invariant keeps it. -/
theorem stepF_ok_of (ℓ : Log dw) (δ : Dec) (t : KeccakState)
    (hδ : ∀ c i, δ.info c = some i → InfoOk P i) :
    ShapeOk P (stepF σ P ℓ δ t).1 ∧ ∀ u i, (stepF σ P ℓ δ t).2 u = some i → InfoOk P i := by
  unfold stepF
  split
  · rename_i x _
    unfold rootStep
    split
    · rename_i hr
      exact ⟨⟨hr.1, hr.2.1, after_nodeAt hr, by simpa using hr.2.2.1⟩,
        fun _ i hi ↦ by cases hi; exact ⟨hr.1, after_nodeAt hr⟩⟩
    · exact ⟨trivial, fun _ _ hi ↦ by simp at hi⟩
  · split
    · rename_i h pos hinfo
      exact decodeAt_ok (consume_ok (fun r ht w ↦ wellShaped_extract _ r ht w) _ h pos
        (hδ _ _ hinfo))
    · exact ⟨trivial, fun _ _ hi ↦ by simp at hi⟩

/-- **The decoder's invariants**: every decoded state and every record is at a reachable history
at which the program is at the recorded position. -/
theorem decode_ok (ℓ : Log dw) :
    (∀ c i, (decode σ P ℓ).info c = some i → InfoOk P i) ∧
      ∀ k ∈ (decode σ P ℓ).kinds, ShapeOk P k.1 := by
  induction ℓ using List.reverseRecOn with
  | nil => exact ⟨fun _ _ h ↦ by simp [Dec.init] at h, fun _ h ↦ by simp [Dec.init] at h⟩
  | append_singleton ℓ e ih =>
    rcases e with p | ⟨t, u⟩
    · rw [decode_append_inl]; exact ih
    have hstep := stepF_ok_of (σ := σ) (P := P) ℓ (decode σ P ℓ) t ih.1
    refine ⟨?_, ?_⟩
    · rw [info_decode_append_inr]
      exact setInfo_ok ih.1 (hstep.2 u)
    · rw [kinds_decode_append_inr]
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact ih.2 k hk
      · rw [List.mem_singleton] at hk
        subst hk
        exact hstep.1

/-- The record of the next permutation entry satisfies the invariant. -/
theorem stepF_shapeOk (ℓ : Log dw) (t : KeccakState) : ShapeOk P (stepF σ P ℓ (decode σ P ℓ) t).1 :=
  (stepF_ok_of ℓ (decode σ P ℓ) t (decode_ok ℓ).1).1

end Invariants

end

/-!
## The potential

Fix a program `P`, a doom certificate `C : Cert P` and the family of seedings `σ`. The potential
of a log `ℓ` is

  `Φ ℓ = 1` if `ℓ` fails (`Fail`), and otherwise `min 1 (∑ term over the records of ℓ)`,

the records being the decoder's (`decode`), one per permutation entry. A record's term is, when
the history at which it starts is doomed, the escape probability of the group of challenges it
starts, *conditioned on the challenges already drawn*:

* `gv ℓ d h p` follows the squeezes the log already answers from the state `d` with no scalar
  waiting (`sqIn`), at history `h` and node `p`, and the openings (answered from the history's
  words), to the first squeeze the log does not answer, where it is `esc C.D` of the history and
  node there; at a prover move or verdict it is `esc` there (`0` or `1`).
* `gv1 ℓ u h p` is the same with the first squeeze answered by `u`.
* A record `st h p pw` of the state `u` has term `[D h] · [pow] · gv ℓ u h p` after the seed, where
  `[pow] = 1`, and `[D h] · [pow] · gv1 ℓ u h p` after a nonce, where `[pow]` is whether the proof
  of work passed on `u`'s third lane: the proof of work's permutation also draws the group's first
  challenge, `u`'s first two lanes.
* A record `sq h p` of the squeeze `u` has term `[D h] · gv1 ℓ u h p`.

A hash entry changes no term (`term_append_inl`). Every term is a supermartingale at a fresh
permutation answer, on the answers whose capacity no permutation input of the log carries
(`Fresh`, `term_step_old`): `gv` is one because `esc` at a `sample` node is the average over the
challenge of `esc` after it, and the challenge of a uniform state is uniform (`gv_step`). The new
record's average and the failure terms are in `LeanVM.Protocol.Compile.Rom.Step`.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Protocol.Rom
open scoped ENNReal

/- The enumerations of the digests and of `KState` must never be unfolded by unification. -/
attribute [local irreducible] instFintypeDigest instFintypeKState

/-! ### Freshness -/

/-- The input of a squeeze from the state `d` with no scalar waiting. -/
def sqIn (d : KeccakState) : KeccakState := duplexOf (capOf d) []

/-- The freshness of a permutation answer: no permutation input of the log carries its
capacity. -/
def Fresh (ℓ : Log dw) (u : KeccakState) : Prop := ∀ y ∈ fIns ℓ, capOf y ≠ capOf u

/-- A fresh state has no squeeze in the log. -/
theorem lookF_sqIn_of_fresh {ℓ : Log dw} {u : KeccakState} (hu : Fresh ℓ u) : lookF ℓ (sqIn u) = none := by
  rw [lookF, lookR_eq_none_iff]
  intro hm
  exact hu _ hm (by simp [sqIn])

theorem fIns_append_inr (ℓ : Log dw) (s u : KeccakState) : fIns (ℓ ++ [.inr (s, u)]) = fIns ℓ ++ [s] := by
  simp [fIns]

theorem fIns_append_inl (ℓ : Log dw) (p : Bytes × Digest dw) : fIns (ℓ ++ [.inl p]) = fIns ℓ := by
  simp [fIns]

theorem fresh_of_not_badF {ℓ : Log dw} {s u : KeccakState} (h : ¬ BadF ℓ s u) :
    Fresh (ℓ ++ [.inr (s, u)]) u := by
  intro y hy hc
  rw [fIns_append_inr, List.mem_append, List.mem_singleton] at hy
  refine h (Or.inr (Or.inl ⟨y, ?_, hc⟩))
  rcases hy with hy | rfl
  · exact List.mem_cons_of_mem _ hy
  · exact List.mem_cons_self

/-! ### Escape probabilities -/

section Esc

variable (D : List Ev → Prop)

theorem esc_sample (h : List Ev) (k : E → VerifierProgram Bool) :
    esc D h (.sample k) =
      (Fintype.card E : ℝ≥0∞)⁻¹ * ∑ c : E, esc D (h ++ [Ev.sample c]) (k c) := by
  simp [esc]

theorem esc_query (h : List Ev) (i : ℕ) (ps : List ℕ) (k : List (List K) → VerifierProgram Bool) :
    esc D h (.query i ps k) = match answer h i ps with
      | some rows => esc D (h ++ [Ev.query rows]) (k rows)
      | none => 0 := by
  simp only [esc]
  rfl

/-- At a doomed boundary, the escape probability is at most the certificate's bound. -/
theorem esc_le_eps {P : VerifierProgram Bool} {G : List Ev → Prop} (C : CertG P G) {h : List Ev} {p : VerifierProgram Bool}
    (hr : P.Reachable h) (hb : Boundary h) (ha : P.after h = some p) (hD : C.D h) :
    esc C.D h p ≤ C.ε h := by
  cases p with
  | sample k => exact C.group hr hb ha (Or.inl ⟨k, rfl⟩) hD
  | query i ps k => exact C.group hr hb ha (Or.inr ⟨i, ps, k, rfl⟩) hD
  | ret a => cases a <;> simp [esc, hD]
  | fail => simp [esc]
  | read _ => simp [esc, hD]
  | grind _ _ => simp [esc, hD]
  | commit _ _ _ _ => simp [esc, hD]

/-- The average of a constant times an indicator. -/
theorem avg_ind_mul_const_le (F : KeccakState → Prop) (c : ℝ≥0∞) :
    (∑ u, ind (F u) * c) / Fintype.card KeccakState ≤ c :=
  avg_le_of_le fun _ ↦ (mul_le_mul_left (ind_le_one _) c).trans (one_mul c).le

/-- **The challenge of a fresh squeeze is uniform**: the average over a state `u` of the escape
probability after the challenge `challengeOf u` is the escape probability before it. -/
theorem avg_esc_sample (h : List Ev) (k : E → VerifierProgram Bool) :
    (∑ u : KeccakState, esc D (h ++ [Ev.sample (challengeOf u)]) (k (challengeOf u))) /
        Fintype.card KeccakState = esc D h (.sample k) := by
  rw [sum_challengeOf_div fun c ↦ esc D (h ++ [Ev.sample c]) (k c), esc_sample,
    div_eq_mul_inv, mul_comm]

end Esc

/-! ### Group values -/

section Gv

variable (D : List Ev → Prop)

/-- The escape probability of a group conditioned on the squeezes the log answers: follow them
from the state `d` with no scalar waiting, at history `h` and node `p`, then `esc`. -/
noncomputable def gv (ℓ : Log dw) : KeccakState → List Ev → VerifierProgram Bool → ℝ≥0∞
  | d, h, .sample k => match lookF ℓ (sqIn d) with
    | some u => gv ℓ u (h ++ [Ev.sample (challengeOf u)]) (k (challengeOf u))
    | none => esc D h (.sample k)
  | d, h, .query i ps k => match answer h i ps with
    | some rows => gv ℓ d (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | _, h, .ret a => esc D h (.ret a)
  | _, h, .fail => esc D h .fail
  | _, h, .read k => esc D h (.read k)
  | _, h, .grind b k => esc D h (.grind b k)
  | _, h, .commit ht w r k => esc D h (.commit ht w r k)

/-- From a fresh state, the group value is the escape probability. -/
theorem gv_fresh {ℓ : Log dw} {d : KeccakState} (hd : Fresh ℓ d) :
    ∀ (h : List Ev) (p : VerifierProgram Bool), gv D ℓ d h p = esc D h p
  | h, .sample k => by simp only [gv, lookF_sqIn_of_fresh hd]
  | h, .query i ps k => by
    simp only [gv, esc_query]
    split
    · exact gv_fresh hd _ _
    · rfl
  | _, .ret _ => rfl
  | _, .fail => rfl
  | _, .read _ => rfl
  | _, .grind _ _ => rfl
  | _, .commit _ _ _ _ => rfl

/-- A hash entry leaves group values unchanged. -/
theorem gv_append_inl (ℓ : Log dw) (e : Bytes × Digest dw) :
    ∀ (d : KeccakState) (h : List Ev) (p : VerifierProgram Bool), gv D (ℓ ++ [.inl e]) d h p = gv D
        ℓ d h p
  | d, h, .sample k => by
    simp only [gv, lookF_append_inl]
    split
    · exact gv_append_inl ℓ e _ _ _
    · rfl
  | d, h, .query i ps k => by
    simp only [gv]
    split
    · exact gv_append_inl ℓ e _ _ _
    · rfl
  | _, _, .ret _ => rfl
  | _, _, .fail => rfl
  | _, _, .read _ => rfl
  | _, _, .grind _ _ => rfl
  | _, _, .commit _ _ _ _ => rfl

/-- **Group values are supermartingales.** For a fresh permutation input `t`, the average over
the answer `u` of the group value after the entry `(t, u)`, on the answers that are fresh, is at
most the group value before it. -/
theorem gv_step {ℓ : Log dw} {t : KeccakState} (ht : lookF ℓ t = none) :
    ∀ (d : KeccakState) (h : List Ev) (p : VerifierProgram Bool),
      (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) * gv D (ℓ ++ [.inr (t, u)]) d h p) /
          Fintype.card KeccakState ≤ gv D ℓ d h p
  | d, h, .sample k => by
    rcases hl : lookF ℓ (sqIn d) with _ | v
    · by_cases hx : sqIn d = t
      · -- the squeeze from the deepest state: a martingale step
        have hval : ∀ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
            gv D (ℓ ++ [.inr (t, u)]) d h (.sample k) ≤
              esc D (h ++ [Ev.sample (challengeOf u)]) (k (challengeOf u)) := by
          intro u
          simp only [gv]
          rw [hx, lookF_append_inr_self ht]
          dsimp only
          by_cases hf : Fresh (ℓ ++ [.inr (t, u)]) u
          · rw [ind_of hf, one_mul, gv_fresh D hf]
          · rw [ind_of_not hf, zero_mul]; exact bot_le
        rw [show gv D ℓ d h (.sample k) = esc D h (.sample k) by simp only [gv, hl]]
        calc (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) *
                gv D (ℓ ++ [.inr (t, u)]) d h (.sample k)) / Fintype.card KeccakState
            ≤ (∑ u, esc D (h ++ [Ev.sample (challengeOf u)]) (k (challengeOf u)))
              / Fintype.card KeccakState := by gcongr with u; exact hval u
          _ = esc D h (.sample k) := avg_esc_sample D h k
      · have : ∀ u, gv D (ℓ ++ [.inr (t, u)]) d h (.sample k) = esc D h (.sample k) := by
          intro u; simp only [gv, lookF_append_inr_of_ne hx, hl]
        simp only [this, gv, hl]
        exact avg_ind_mul_const_le _ _
    · have : ∀ u, gv D (ℓ ++ [.inr (t, u)]) d h (.sample k) =
          gv D (ℓ ++ [.inr (t, u)]) v (h ++ [Ev.sample (challengeOf v)]) (k (challengeOf v)) := by
        intro u; simp only [gv, lookF_append_of_some hl]
      simp only [this, gv, hl]
      exact gv_step ht v _ _
  | d, h, .query i ps k => by
    simp only [gv]
    split
    · exact gv_step ht d _ _
    · simp only [mul_zero, Finset.sum_const_zero, ENNReal.zero_div, le_refl]
  | d, h, .ret a => by simp only [gv]; exact avg_ind_mul_const_le _ _
  | d, h, .fail => by simp only [gv]; exact avg_ind_mul_const_le _ _
  | d, h, .read k => by simp only [gv]; exact avg_ind_mul_const_le _ _
  | d, h, .grind b k => by simp only [gv]; exact avg_ind_mul_const_le _ _
  | d, h, .commit ht' w r k => by simp only [gv]; exact avg_ind_mul_const_le _ _

/-- The group value with its first squeeze answered by `u`: follow the openings to the squeeze,
take `u`'s challenge, then `gv`. -/
noncomputable def gv1 (ℓ : Log dw) (u : KeccakState) : List Ev → VerifierProgram Bool → ℝ≥0∞
  | h, .sample k => gv D ℓ u (h ++ [Ev.sample (challengeOf u)]) (k (challengeOf u))
  | h, .query i ps k => match answer h i ps with
    | some rows => gv1 ℓ u (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | h, .ret a => esc D h (.ret a)
  | h, .fail => esc D h .fail
  | h, .read k => esc D h (.read k)
  | h, .grind b k => esc D h (.grind b k)
  | h, .commit ht w r k => esc D h (.commit ht w r k)

theorem gv1_append_inl (ℓ : Log dw) (e : Bytes × Digest dw) (u : KeccakState) :
    ∀ (h : List Ev) (p : VerifierProgram Bool), gv1 D (ℓ ++ [.inl e]) u h p = gv1 D ℓ u h p
  | h, .sample k => gv_append_inl D ℓ e _ _ _
  | h, .query i ps k => by
    simp only [gv1]
    split
    · exact gv1_append_inl ℓ e u _ _
    · rfl
  | _, .ret _ => rfl
  | _, .fail => rfl
  | _, .read _ => rfl
  | _, .grind _ _ => rfl
  | _, .commit _ _ _ _ => rfl

/-- `gv1` is a supermartingale, as `gv` is. -/
theorem gv1_step {ℓ : Log dw} {t : KeccakState} (ht : lookF ℓ t = none) (u : KeccakState) :
    ∀ (h : List Ev) (p : VerifierProgram Bool),
      (∑ v, ind (Fresh (ℓ ++ [.inr (t, v)]) v) * gv1 D (ℓ ++ [.inr (t, v)]) u h p) /
          Fintype.card KeccakState ≤ gv1 D ℓ u h p
  | h, .sample k => gv_step D ht _ _ _
  | h, .query i ps k => by
    simp only [gv1]
    split
    · exact gv1_step ht u _ _
    · simp only [mul_zero, Finset.sum_const_zero, ENNReal.zero_div, le_refl]
  | h, .ret a => by simp only [gv1]; exact avg_ind_mul_const_le _ _
  | h, .fail => by simp only [gv1]; exact avg_ind_mul_const_le _ _
  | h, .read k => by simp only [gv1]; exact avg_ind_mul_const_le _ _
  | h, .grind b k => by simp only [gv1]; exact avg_ind_mul_const_le _ _
  | h, .commit ht' w r k => by simp only [gv1]; exact avg_ind_mul_const_le _ _

/-- **The first squeeze of a group, fresh, averages to the escape probability.** -/
theorem gv1_new {ℓ : Log dw} {t : KeccakState} :
    ∀ (h : List Ev) (p : VerifierProgram Bool),
      (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) * gv1 D (ℓ ++ [.inr (t, u)]) u h p) /
          Fintype.card KeccakState ≤ esc D h p
  | h, .sample k => by
    calc (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) * gv1 D (ℓ ++ [.inr (t, u)]) u h (.sample k)) /
            Fintype.card KeccakState
        ≤ (∑ u, esc D (h ++ [Ev.sample (challengeOf u)]) (k (challengeOf u))) /
            Fintype.card KeccakState := by
          gcongr with u
          simp only [gv1]
          by_cases hf : Fresh (ℓ ++ [.inr (t, u)]) u
          · rw [ind_of hf, one_mul, gv_fresh D hf]
          · rw [ind_of_not hf, zero_mul]; exact bot_le
      _ = esc D h (.sample k) := avg_esc_sample D h k
  | h, .query i ps k => by
    simp only [gv1, esc_query]
    split
    · exact gv1_new _ _
    · simp only [mul_zero, Finset.sum_const_zero, ENNReal.zero_div, le_refl]
  | h, .ret a => by simp only [gv1]; exact avg_ind_mul_const_le _ _
  | h, .fail => by simp only [gv1]; exact avg_ind_mul_const_le _ _
  | h, .read k => by simp only [gv1]; exact avg_ind_mul_const_le _ _
  | h, .grind b k => by simp only [gv1]; exact avg_ind_mul_const_le _ _
  | h, .commit ht' w r k => by simp only [gv1]; exact avg_ind_mul_const_le _ _

/-- The escape probability of a group whose first challenge is `c`: follow the openings to the
first squeeze, take the challenge `c`, then `esc`. -/
noncomputable def escAt (c : E) : List Ev → VerifierProgram Bool → ℝ≥0∞
  | h, .sample k => esc D (h ++ [Ev.sample c]) (k c)
  | h, .query i ps k => match answer h i ps with
    | some rows => escAt c (h ++ [Ev.query rows]) (k rows)
    | none => 0
  | h, .ret a => esc D h (.ret a)
  | h, .fail => esc D h .fail
  | h, .read k => esc D h (.read k)
  | h, .grind b k => esc D h (.grind b k)
  | h, .commit ht w r k => esc D h (.commit ht w r k)

/-- From a fresh state, `gv1` is the escape probability after the state's challenge. -/
theorem gv1_fresh {ℓ : Log dw} {u : KeccakState} (hu : Fresh ℓ u) :
    ∀ (h : List Ev) (p : VerifierProgram Bool), gv1 D ℓ u h p = escAt D (challengeOf u) h p
  | h, .sample k => gv_fresh D hu _ _
  | h, .query i ps k => by
    simp only [gv1, escAt]
    split
    · exact gv1_fresh hu _ _
    · rfl
  | _, .ret _ => rfl
  | _, .fail => rfl
  | _, .read _ => rfl
  | _, .grind _ _ => rfl
  | _, .commit _ _ _ _ => rfl

/-- Averaging the first challenge gives the escape probability. -/
theorem avg_escAt : ∀ (h : List Ev) (p : VerifierProgram Bool),
    (∑ c : E, escAt D c h p) / Fintype.card E = esc D h p
  | h, .sample k => by
    simp only [escAt, esc_sample]
    rw [div_eq_mul_inv, mul_comm]
  | h, .query i ps k => by
    simp only [escAt, esc_query]
    split
    · exact avg_escAt _ _
    · simp
  | h, .ret a => by
    simp only [escAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  | h, .fail => by
    simp only [escAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  | h, .read k => by
    simp only [escAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  | h, .grind b k => by
    simp only [escAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)
  | h, .commit ht w r k => by
    simp only [escAt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_comm]
    exact ENNReal.mul_div_cancel_right (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)

end Gv

/-! ### Terms and the potential -/

section Terms

variable (D : List Ev → Prop)

/-- The proof-of-work factor of a state record: `1` after the seed, whether the proof of work
of `b` bits passed on the permutation's third lane after a nonce. -/
noncomputable def powF : Option (ℕ × E) → KeccakState → ℝ≥0∞
  | none, _ => 1
  | some (b, _), u => ind (powOk b (Keccak.lane u 3) = true)

/-- The group value of a state record: after the seed the group's first squeeze is a later
permutation (`gv`); after a proof of work it is the state's own challenge (`gv1`). -/
noncomputable def stGv (ℓ : Log dw) : Option (ℕ × E) → KeccakState → List Ev →
    VerifierProgram Bool → ℝ≥0∞
  | none, u, h, p => gv D ℓ u h p
  | some _, u, h, p => gv1 D ℓ u h p

/-- The term of a record. -/
noncomputable def term (ℓ : Log dw) : Shape × KeccakState → ℝ≥0∞
  | (.none, _) => 0
  | (.st h p pw, u) => ind (D h) * (powF pw u * stGv D ℓ pw u h p)
  | (.sq h p, u) => ind (D h) * gv1 D ℓ u h p

theorem term_append_inl (ℓ : Log dw) (e : Bytes × Digest dw) (κ : Shape × KeccakState) :
    term D (ℓ ++ [.inl e]) κ = term D ℓ κ := by
  obtain ⟨s, u⟩ := κ
  cases s with
  | none => rfl
  | st h p pw => cases pw <;> simp only [term, stGv, gv_append_inl, gv1_append_inl]
  | sq h p => simp only [term, gv1_append_inl]

variable {X : Type} (σ : SeedsGen kit X) (P : VerifierProgram Bool)

/-- The sum of the terms of the records of a log. -/
noncomputable def termSum (ℓ : Log dw) : ℝ≥0∞ := ((decode σ P ℓ).kinds.map (term D ℓ)).sum

open Classical in
/-- **The potential**: `1` on a failed log, otherwise the sum of the terms, capped at `1`. -/
noncomputable def pot (ℓ : Log dw) : ℝ≥0∞ := if Fail σ.toHashRefs ℓ then 1 else min 1 (termSum D σ P ℓ)

theorem pot_nil : pot D σ P [] = 0 := by
  have h0 : termSum D σ P [] = 0 := by
    simp only [termSum, decode_nil, Dec.init, List.map_nil, List.sum_nil]
  simp only [pot, not_fail_nil, ↓reduceIte, h0, min_eq_right (zero_le_one' ℝ≥0∞)]

theorem pot_le_one (ℓ : Log dw) : pot D σ P ℓ ≤ 1 := by
  unfold pot; split
  · exact le_rfl
  · exact min_le_left _ _

theorem termSum_append_inl (ℓ : Log dw) (e : Bytes × Digest dw) :
    termSum D σ P (ℓ ++ [.inl e]) = termSum D σ P ℓ := by
  simp only [termSum, decode_append_inl]
  congr 1
  exact List.map_congr_left fun κ _ ↦ term_append_inl D ℓ e κ

end Terms

/-! ### The supermartingale property of old records -/

/-- **Old records are supermartingales** at a fresh permutation answer. -/
theorem term_step_old (D : List Ev → Prop) {ℓ : Log dw} {t : KeccakState} (ht : lookF ℓ t = none)
    (κ : Shape × KeccakState) :
    (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) * term D (ℓ ++ [.inr (t, u)]) κ) /
        Fintype.card KeccakState ≤ term D ℓ κ := by
  obtain ⟨s, d⟩ := κ
  -- pull a constant factor out of the average
  have hpull : ∀ (a : ℝ≥0∞) (f : KeccakState → ℝ≥0∞),
      (∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) * (a * f u)) / Fintype.card KeccakState =
        a * ((∑ u, ind (Fresh (ℓ ++ [.inr (t, u)]) u) * f u) / Fintype.card KeccakState) := by
    intro a f
    rw [← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  cases s with
  | none => simp [term]
  | st h p pw =>
    simp only [term]
    rw [hpull, hpull]
    gcongr
    cases pw
    · exact gv_step D ht d h p
    · exact gv1_step D ht d h p
  | sq h p =>
    simp only [term]
    rw [hpull]
    gcongr
    exact gv1_step D ht d h p

end

end

end LeanVM.Protocol.Compile.Rom
