module

public import ProverAsm.Bus.X64.LayoutOf.DyingNext.Tree
public import ProverAsm.Model.Layout.Verifier.Form

/-!
# `Form::add_scaled`'s model: `entry(m).or_default()` on the tree

`add_scaled` adds each entry of `other` into `self`'s `BTreeMap` (`entryAdd` on the entries in key
order). The code does it on the tree: it searches from the root (`search`), then either updates the
key's value in place, or inserts the key with `E::ZERO` at a leaf (`ins`), splitting each full node
on the way up (`up`) and pushing a new root when the old one splits. This module is that tree
operation, on `Node`s with their addresses (a new node takes the next of the `malloc`s' results),
and its meaning on the entries:

- `entryAdd_found`, `entryAdd_vacant`: on sorted entries, `entryAdd` updates the entry of `m` in
  place, or inserts it between the entries below and above `m`.
- `search`: the code's descent, each node's first key not below `m` (`findKey`), down the path
  `Path` (the parents, innermost first, each with the edge taken); `plug` puts a subtree back.
  `search_spec`: on a sorted tree the found key is `m` with the entries below `m` before it and
  those above after it, or the leaf edge has them on either side.
- `ins`: a node with a key (and, above a leaf, the edge right of it) inserted at an index: the node
  if it has room (`Ins.fit`), else split around `splitIdx` (`Ins.split`), as `insert_fit` and
  `split` then `insert_fit` on the half do. `weave_set_insert`, `weave_split_at`: the entries in key
  order are the inserted ones.
- `up`: the split's halves inserted into the parent, up the path, a new root over the last.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.AddScaled

open ProverAsm.Bus.X64.LayoutTables ProverAsm.Model.Layout.Verifier
open ProverAsm.Bus.X64.LayoutOf.DyingNext (entries_mk)
open LeanVM.Parameters (E)

/-- A node's key: the key's buffer, its monomial and its value. -/
abbrev KV := Buf × List Nat × E

/-! ## `weave` -/

section Weave
variable {α : Type}

theorem weave_nil_right : ∀ cs : List (List α), Node.weave cs [] = cs.flatten
  | [] => rfl
  | _ :: _ => rfl

/-- Replacing child `i` changes the woven list only there. -/
theorem weave_set_split : ∀ (cs : List (List α)) (ks : List α) (i : Nat), i < cs.length →
    ∃ L R, ∀ X, Node.weave (cs.set i X) ks = L ++ X ++ R
  | c :: cs, k :: ks, 0, _ => ⟨[], k :: Node.weave cs ks, fun X => by simp [Node.weave]⟩
  | c :: cs, [], 0, _ => ⟨[], cs.flatten, fun X => by simp [Node.weave]⟩
  | c :: cs, k :: ks, i + 1, h => by
    obtain ⟨L, R, hLR⟩ := weave_set_split cs ks i (by simp at h; omega)
    exact ⟨c ++ k :: L, R, fun X => by simp [Node.weave, hLR]⟩
  | c :: cs, [], i + 1, h => by
    obtain ⟨L, R, hLR⟩ := weave_set_split cs [] i (by simp at h; omega)
    refine ⟨c ++ L, R, fun X => ?_⟩
    have := hLR X
    rw [weave_nil_right] at this
    rw [List.set_cons_succ, weave_nil_right, List.flatten_cons, this]
    simp

/-- **Around child `i`**: the woven list is a prefix, child `i`'s list, a suffix; the prefix ends
with key `i - 1` (none for `i = 0`), the suffix starts with key `i` (none past the keys). -/
theorem weave_around : ∀ (cs : List (List α)) (ks : List α) (i : Nat), cs.length = ks.length + 1 →
    i < cs.length → ∃ L R, (∀ X, Node.weave (cs.set i X) ks = L ++ X ++ R) ∧
      (∀ j (hj : j < ks.length), i = j + 1 → ∃ L', L = L' ++ [ks[j]]) ∧ (i = 0 → L = []) ∧
      (∀ hi : i < ks.length, ∃ R', R = ks[i] :: R') ∧ (i = ks.length → R = [])
  | [c], [], 0, _, _ => ⟨[], [], fun X => by simp [Node.weave], fun _ hj => by simp at hj,
      fun _ => rfl, fun hi => by simp at hi, fun _ => rfl⟩
  | c :: cs, k :: ks, 0, _, _ => ⟨[], k :: Node.weave cs ks, fun X => by
      simp [Node.weave], fun _ _ h => by omega, fun _ => rfl,
      fun _ => ⟨Node.weave cs ks, rfl⟩, fun h => by simp at h⟩
  | c :: cs, k :: ks, i + 1, hl, hi => by
    obtain ⟨L, R, hLR, hL1, hL0, hR1, hR0⟩ :=
      weave_around cs ks i (by simpa using hl) (by simpa using hi)
    refine ⟨c ++ k :: L, R, fun X => by simp [Node.weave, hLR], fun j hj hij => ?_, fun h => by omega,
      fun hi' => hR1 (by simpa using hi'), fun h => hR0 (by simpa using h)⟩
    rcases i with _ | i
    · obtain rfl : j = 0 := by omega
      exact ⟨c, by simp [hL0 rfl]⟩
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨L', hL'⟩ := hL1 j (by simp at hj; omega) (by omega)
      exact ⟨c ++ k :: L', by rw [hL']; simp⟩
  | [], _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [], _, hl, _ => by simp at hl
  | [_], [], _ + 1, _, hi => by simp at hi

/-- **Around key `i`**: the woven list is a prefix, key `i`, a suffix. -/
theorem weave_around_key : ∀ (cs : List (List α)) (ks : List α) (i : Nat),
    (cs = [] ∨ cs.length = ks.length + 1) → i < ks.length →
    ∃ L R, ∀ x, Node.weave cs (ks.set i x) = L ++ x :: R
  | [], ks, i, _, hi => ⟨ks.take i, ks.drop (i + 1), fun x => by
      simp [Node.weave, List.set_eq_take_append_cons_drop, hi]⟩
  | c :: cs, k :: ks, 0, _, _ => ⟨c, Node.weave cs ks, fun x => by simp [Node.weave]⟩
  | c :: cs, k :: ks, i + 1, h, hi => by
    have hl : cs.length = ks.length + 1 := by rcases h with h | h <;> simp_all
    obtain ⟨L, R, hLR⟩ := weave_around_key cs ks i (.inr hl) (by simpa using hi)
    exact ⟨c ++ k :: L, R, fun x => by simp [Node.weave, hLR]⟩
  | _ :: _, [], _, _, hi => by simp at hi

/-- **Child `i`'s list split by `k`** is child `i`'s first part, the key `k` inserted at `i`,
and the second part a new child at `i + 1`. -/
theorem weave_set_insert : ∀ (cs : List (List α)) (ks : List α) (i : Nat) (A B : List α) (k : α),
    cs.length = ks.length + 1 → i < cs.length →
    Node.weave (cs.set i (A ++ k :: B)) ks =
      Node.weave ((cs.set i A).insertIdx (i + 1) B) (ks.insertIdx i k)
  | [c], [], 0, A, B, k, _, _ => by simp [Node.weave]
  | c :: cs, k0 :: ks, 0, A, B, k, _, _ => by simp [Node.weave]
  | c :: cs, k0 :: ks, i + 1, A, B, k, hl, hi => by
    simp only [List.set_cons_succ, List.insertIdx_succ_cons, Node.weave]
    rw [weave_set_insert cs ks i A B k (by simpa using hl) (by simpa using hi)]
  | [], _, _, _, _, _, hl, _ => by simp at hl
  | _ :: _ :: _, [], _, _, _, _, hl, _ => by simp at hl
  | [_], [], _ + 1, _, _, _, _, hi => by simp at hi

/-- **The split at key `s`**: the first `s + 1` children and `s` keys, key `s`, the rest. -/
theorem weave_split_at : ∀ (cs : List (List α)) (ks : List α) (s : Nat) (hs : s < ks.length),
    cs.length = ks.length + 1 →
    Node.weave cs ks = Node.weave (cs.take (s + 1)) (ks.take s) ++
      ks[s] :: Node.weave (cs.drop (s + 1)) (ks.drop (s + 1))
  | c :: cs, k :: ks, 0, _, _ => by simp [Node.weave]
  | c :: cs, k :: ks, s + 1, hs, hl => by
    simp only [List.take_succ_cons, List.drop_succ_cons, Node.weave, List.getElem_cons_succ]
    rw [weave_split_at cs ks s (by simpa using hs) (by simpa using hl)]
    simp
  | [], _, _, _, hl => by simp at hl
  | _ :: _, [], _, hs, _ => by simp at hs

end Weave

theorem insertIdx_take_drop {α : Type} (x : α) : ∀ {i : Nat} {l : List α}, i ≤ l.length →
    l.insertIdx i x = l.take i ++ x :: l.drop i
  | 0, l, _ => by simp
  | i + 1, [], h => by simp at h
  | i + 1, y :: l, h => by
    rw [List.insertIdx_succ_cons, insertIdx_take_drop x (by simpa using h)]
    simp

/-! ## `entryAdd` on sorted entries -/

/-- On sorted entries, `entryAdd` of a key present adds into it in place. -/
theorem entryAdd_found (v : E) : ∀ (L R : List (List Nat × E)) (m : List Nat) (c : E),
    TermsSorted (L ++ (m, c) :: R) → entryAdd (L ++ (m, c) :: R) m v = L ++ (m, c + v) :: R
  | [], R, m, c, _ => by simp [entryAdd, (monoCmp_eq_iff m m).mpr rfl]
  | (m', c') :: L, R, m, c, hs => by
    rw [TermsSorted, List.cons_append, List.pairwise_cons] at hs
    have hlt : monoCmp m' m = .lt := hs.1 (m, c) (by simp)
    have hgt : monoCmp m m' = .gt := by rw [monoCmp_swap, hlt]; rfl
    simp only [List.cons_append, entryAdd, hgt]
    rw [entryAdd_found v L R m c hs.2]

/-- On entries all below `m` (`L`) then all above (`R`), `entryAdd` inserts `m` between. -/
theorem entryAdd_vacant (v : E) (m : List Nat) : ∀ (L R : List (List Nat × E)),
    (∀ x ∈ L, monoCmp m x.1 = .gt) → (∀ x ∈ R, monoCmp m x.1 = .lt) →
    entryAdd (L ++ R) m v = L ++ (m, 0 + v) :: R
  | [], [], _, _ => by simp [entryAdd]
  | [], (m', c) :: R, _, hR => by simp [entryAdd, hR (m', c) (by simp)]
  | (m', c) :: L, R, hL, hR => by
    simp only [List.cons_append, entryAdd, hL (m', c) (by simp)]
    rw [entryAdd_vacant v m L R (fun x hx => hL x (by simp [hx])) hR]

/-! ## The search -/

/-- **A node's search**: the index of its first key not below `m`, and whether that key is `m`
(the code's scan, `.LBB1163_36`). -/
def findKey (m : List Nat) : List KV → Nat × Bool
  | [] => (0, false)
  | k :: ks =>
    match monoCmp m k.2.1 with
    | .gt => ((findKey m ks).1 + 1, (findKey m ks).2)
    | .eq => (0, true)
    | .lt => (0, false)

/-- The parents of a node, innermost first, each with the edge taken to it. -/
abbrev Path := List (Node × Nat)

def _root_.ProverAsm.Bus.X64.LayoutTables.Node.keys : Node → List KV
  | .mk _ ks _ => ks

def _root_.ProverAsm.Bus.X64.LayoutTables.Node.edges : Node → List Node
  | .mk _ _ es => es

/-- The node with child `i` replaced. -/
def _root_.ProverAsm.Bus.X64.LayoutTables.Node.setEdge : Node → Nat → Node → Node
  | .mk a ks es, i, c => .mk a ks (es.set i c)

/-- The node with key `i` replaced. -/
def _root_.ProverAsm.Bus.X64.LayoutTables.Node.setKey : Node → Nat → KV → Node
  | .mk a ks es, i, k => .mk a (ks.set i k) es

/-- The subtree put back into its parents. -/
def plug : Path → Node → Node
  | [], n => n
  | (p, i) :: ctx, n => plug ctx (p.setEdge i n)

/-- The search's result: the key `i` of node `n` is `m`, or the leaf `n`'s edge `i` is where `m`
goes; the path to `n`. -/
inductive Hit where
  | found (ctx : Path) (n : Node) (i : Nat)
  | vacant (ctx : Path) (n : Node) (i : Nat)

/-- **The search for `m`** from `n` below the parents `ctx`: down the edge of the first key not
below `m` until that key is `m` or there is no edge. -/
def search (m : List Nat) : Node → Path → Hit
  | .mk a ks es, ctx =>
    let r := findKey m ks
    if r.2 then .found ctx (.mk a ks es) r.1
    else if h : r.1 < es.length then search m es[r.1] ((.mk a ks es, r.1) :: ctx)
    else .vacant ctx (.mk a ks es) r.1
termination_by n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem h)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The tree's entries with a subtree's replaced by `X`, below the parents `ctx`. -/
def ctxEntries : Path → List (List Nat × E) → List (List Nat × E)
  | [], X => X
  | (p, i) :: ctx, X => ctxEntries ctx (Node.weave ((p.edges.map Node.entries).set i X) (p.keys.map (·.2)))

theorem plug_entries : ∀ (ctx : Path) (n : Node), (plug ctx n).entries = ctxEntries ctx n.entries
  | [], _ => rfl
  | (.mk a ks es, i) :: ctx, n => by
    rw [plug, ctxEntries, plug_entries ctx, Node.setEdge, entries_mk, List.map_set]
    rfl

/-! ## Insertion -/

/-- `splitpoint`, as the index of the inserted node's middle key: `4` below edge `5` (the key goes
left), `5` at edges `5` and `6`, `6` above; in the node with the key inserted, `5`, `6`, `5`, `6`. -/
def splitIdx (i : Nat) : Nat := if i < 5 ∨ i = 6 then 5 else 6

/-- An insertion's result: the node with room, or its two halves around the middle key. -/
inductive Ins where
  | fit (n : Node)
  | split (l : Node) (k : KV) (r : Node)

/-- An insertion's entries in key order: the node's, or the halves' around the middle key. -/
def Ins.entries : Ins → List (List Nat × E)
  | .fit n => n.entries
  | .split l k r => l.entries ++ k.2 :: r.entries

/-- The edges with `e` inserted at `i + 1` (none at a leaf). -/
def insEdge (es : List Node) (i : Nat) : Option Node → List Node
  | some e => es.insertIdx (i + 1) e
  | none => es

/-- **The key `k` inserted at index `i` of `n`**, with the edge `e` right of it above a leaf (none
at a leaf); a full node splits, its right half the new node at `a`. -/
def ins : Node → Nat → KV → Option Node → BitVec 64 → Ins
  | .mk b ks es, i, k, e, a =>
    if ks.length < 11 then .fit (.mk b (ks.insertIdx i k) (insEdge es i e))
    else
      let s := splitIdx i
      .split (.mk b ((ks.insertIdx i k).take s) ((insEdge es i e).take (s + 1))) ((ks.insertIdx i k).getD s k)
        (.mk a ((ks.insertIdx i k).drop (s + 1)) ((insEdge es i e).drop (s + 1)))

/-- **Up the path**: the halves `l`, `k`, `r` of a split child inserted into its parent (whose edge
to the child is now `l`), each further split taking the next new node's address from `as`, and at
the root a new root at the next address over the two halves. -/
def up : Path → Node → KV → Node → List (BitVec 64) → Node
  | [], l, k, r, as => .mk as.head! [k] [l, r]
  | (p, i) :: ctx, l, k, r, as =>
    match ins (p.setEdge i l) i k (some r) as.head! with
    | .fit p' => plug ctx p'
    | .split l' k' r' => up ctx l' k' r' as.tail

/-- **`entry(m).or_default()` inserting `m`** at the leaf `n`'s edge `i` below the parents `ctx`:
the key `k` (its value `E::ZERO`), the new nodes at `as` (the leaf's right half first). -/
def insertAt (ctx : Path) (n : Node) (i : Nat) (k : KV) (as : List (BitVec 64)) : Node :=
  match ins n i k none as.head! with
  | .fit n' => plug ctx n'
  | .split l k' r => up ctx l k' r as.tail

/-! ## The tree's shape -/

/-- **The subtree's shape** at height `h`, as `NodeAt` has it without memory: at most eleven keys,
a leaf at height `0`, otherwise one more child than keys, each at height `h - 1`. -/
def Shape : Nat → Node → Prop
  | h, .mk _ ks es =>
    ks.length ≤ 11 ∧ (h = 0 → es = []) ∧
      (0 < h → es.length = ks.length + 1 ∧ ∀ j (hj : j < es.length), Shape (h - 1) es[j])
termination_by _ n => n
decreasing_by
  refine Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem (List.getElem_mem hj)) ?_
  simp only [Node.mk.sizeOf_spec]
  omega

/-- The parents' facts: each one more child than keys, its edge one of them. -/
def PathOk (ctx : Path) : Prop :=
  ∀ q ∈ ctx, q.1.edges.length = q.1.keys.length + 1 ∧ q.2 < q.1.edges.length

/-! ## The search's facts -/

theorem map_set_self {α β : Type} (f : α → β) (l : List α) (i : Nat) (h : i < l.length) :
    (l.map f).set i (f l[i]) = l.map f := by
  rw [← List.map_set, List.set_getElem_self]

theorem monoCmp_gt_of_lt {m k x : List Nat} (hm : monoCmp m k = .gt) (hx : monoCmp x k = .lt) :
    monoCmp m x = .gt := by
  have hk : monoCmp k m = .lt := by rw [monoCmp_swap, hm]; rfl
  rw [monoCmp_swap, monoCmp_lt_trans _ _ _ hx hk]; rfl

theorem monoCmp_lt_of_lt {m k y : List Nat} (hm : monoCmp m k = .lt) (hy : monoCmp k y = .lt) :
    monoCmp m y = .lt :=
  monoCmp_lt_trans _ _ _ hm hy

/-- `findKey`'s facts: its index at most the keys', the keys before it below `m`; at the index, `m`
if found, else a key above `m`; found only at a key. -/
theorem findKey_spec (m : List Nat) : ∀ ks : List KV,
    (findKey m ks).1 ≤ ks.length ∧
      (∀ j (hj : j < ks.length), j < (findKey m ks).1 → monoCmp m ks[j].2.1 = .gt) ∧
      (∀ hi : (findKey m ks).1 < ks.length,
        if (findKey m ks).2 then ks[(findKey m ks).1].2.1 = m
        else monoCmp m ks[(findKey m ks).1].2.1 = .lt) ∧
      ((findKey m ks).2 = true → (findKey m ks).1 < ks.length)
  | [] => by simp [findKey]
  | k :: ks => by
    obtain ⟨h1, h2, h3, h4⟩ := findKey_spec m ks
    rcases hk : monoCmp m k.2.1 with _ | _ | _
    · simp only [findKey, hk]
      exact ⟨by simp, fun j _ hj => absurd hj (by omega), fun _ => by simpa using hk, by simp⟩
    · simp only [findKey, hk]
      exact ⟨by simp, fun j _ hj => absurd hj (by omega), fun _ => by
        simpa using ((monoCmp_eq_iff _ _).mp hk).symm, fun _ => by simp⟩
    · simp only [findKey, hk]
      refine ⟨by simpa using h1, fun j hj hji => ?_, fun hi => ?_, fun h => by simpa using h4 h⟩
      · rcases j with _ | j
        · exact hk
        · exact h2 j (by simpa using hj) (by simpa using hji)
      · simpa using h3 (by simpa using hi)

/-- The entries of a sorted list: one before another is below it. -/
theorem sorted_before {L A R : List (List Nat × E)} {k : List Nat × E}
    (h : TermsSorted (L ++ (A ++ [k]) ++ R)) {x : List Nat × E} (hx : x ∈ A) : monoCmp x.1 k.1 = .lt := by
  rw [TermsSorted, List.append_assoc, List.pairwise_append, List.append_assoc, List.pairwise_append] at h
  exact h.2.1.2.2 x hx k (by simp)

theorem sorted_after {L R A : List (List Nat × E)} {k : List Nat × E}
    (h : TermsSorted (L ++ (k :: A) ++ R)) {y : List Nat × E} (hy : y ∈ A) : monoCmp k.1 y.1 = .lt := by
  rw [TermsSorted, List.append_assoc, List.pairwise_append, List.cons_append, List.pairwise_cons] at h
  exact h.2.1.1 y (by simp [hy])

/-- **The search's facts at node `n`** below the parents `ctx`, in the tree `T`: `n` put back is
`T`; the parents' facts; `T`'s entries those before `n`'s (`L`, all below `m`), `n`'s, those after
(`R`, all above). -/
def Around (T : Node) (m : List Nat) (ctx : Path) (n : Node) : Prop :=
  plug ctx n = T ∧ PathOk ctx ∧ ∃ L R, (∀ X, ctxEntries ctx X = L ++ X ++ R) ∧
    (∀ x ∈ L, monoCmp m x.1 = .gt) ∧ (∀ x ∈ R, monoCmp m x.1 = .lt)

theorem around_root (T : Node) (m : List Nat) : Around T m [] T :=
  ⟨rfl, fun _ h => by simp at h, [], [], fun X => by simp [ctxEntries], by simp, by simp⟩

theorem Around.entries {T : Node} {m : List Nat} {ctx : Path} {n : Node} (h : Around T m ctx n) :
    T.entries = ctxEntries ctx n.entries := by
  rw [← h.1, plug_entries]

/-- **A step down**: at an internal node whose search does not find `m`, the search's facts hold at
the child it goes down to. -/
theorem around_step {T : Node} {m : List Nat} {ctx : Path} {a : BitVec 64} {ks : List KV}
    {es : List Node} (h : Around T m ctx (.mk a ks es)) (hT : TermsSorted T.entries)
    (hl : es.length = ks.length + 1) (hf : (findKey m ks).2 = false) :
    ∃ hi : (findKey m ks).1 < es.length,
      Around T m ((.mk a ks es, (findKey m ks).1) :: ctx) es[(findKey m ks).1] := by
  obtain ⟨hplug, hok, L, R, hLR, hL, hR⟩ := h
  obtain ⟨f1, f2, f3, -⟩ := findKey_spec m ks
  set i := (findKey m ks).1 with hi_def
  have hi : i < es.length := by omega
  refine ⟨hi, ?_, ?_, ?_⟩
  · show plug ctx (Node.mk a ks (es.set i es[i])) = T
    simpa using hplug
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨hl, hi⟩
    · exact hok q hq
  obtain ⟨L1, R1, hw, hL1, hL0, hR1, hR0⟩ :=
    weave_around (es.map Node.entries) (ks.map (·.2)) i (by simpa using hl) (by simpa using hi)
  have hT' : T.entries = L ++ (L1 ++ es[i].entries ++ R1) ++ R := by
    have := hw es[i].entries
    rw [map_set_self Node.entries es i hi] at this
    rw [Around.entries ⟨hplug, hok, L, R, hLR, hL, hR⟩, hLR, entries_mk, this]
  rw [hT'] at hT
  refine ⟨L ++ L1, R1 ++ R, fun X => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · simp only [ctxEntries, Node.edges, Node.keys, hLR, hw, List.append_assoc]
  · rcases List.mem_append.mp hx with hx | hx
    · exact hL x hx
    rcases Nat.eq_zero_or_eq_succ_pred i with h0 | hs
    · simp [hL0 h0] at hx
    have hj : i - 1 < ks.length := by omega
    obtain ⟨L', hL'⟩ := hL1 (i - 1) (by simpa using hj) (by omega)
    have hk : monoCmp m ks[i - 1].2.1 = .gt := f2 (i - 1) hj (by omega)
    rw [hL'] at hx hT
    rcases List.mem_append.mp hx with hx | hx
    · have := sorted_before (L := L) (R := es[i].entries ++ R1 ++ R)
        (by simpa only [List.append_assoc] using hT) hx
      simp only [List.getElem_map] at this
      exact monoCmp_gt_of_lt hk this
    · simp only [List.mem_singleton] at hx
      subst hx
      simpa using hk
  · rcases List.mem_append.mp hy with hy | hy
    · rcases Nat.lt_or_ge i ks.length with hlt | hge
      · obtain ⟨R', hR'⟩ := hR1 (by simpa using hlt)
        have hk : monoCmp m ks[i].2.1 = .lt := by simpa [hf] using f3 hlt
        rw [hR'] at hy hT
        rcases List.mem_cons.mp hy with rfl | hy
        · simpa using hk
        · have := sorted_after (L := L ++ (L1 ++ es[i].entries)) (R := R)
            (by simpa only [List.append_assoc] using hT) hy
          simp only [List.getElem_map] at this
          exact monoCmp_lt_of_lt hk this
      · simp [hR0 (by simp; omega)] at hy
    · exact hR y hy

/-- **Found**: with `m` key `i` of `n`, the tree with that key's value `c + v` holds `entryAdd`. -/
theorem found_entries {T : Node} {m : List Nat} {ctx : Path} {a : BitVec 64} {ks : List KV}
    {es : List Node} (h : Around T m ctx (.mk a ks es)) (hT : TermsSorted T.entries)
    (hs : es = [] ∨ es.length = ks.length + 1) {i : Nat} (hi : i < ks.length) (hm : ks[i].2.1 = m)
    (v : E) :
    (plug ctx (.mk a (ks.set i (ks[i].1, m, ks[i].2.2 + v)) es)).entries = entryAdd T.entries m v := by
  obtain ⟨hplug, hok, L, R, hLR, -, -⟩ := h
  have hs' : es.map Node.entries = [] ∨ (es.map Node.entries).length = (ks.map (·.2)).length + 1 := by
    rcases hs with rfl | hs
    · simp
    · simp [hs]
  obtain ⟨P, Q, hPQ⟩ := weave_around_key (es.map Node.entries) (ks.map (·.2)) i hs' (by simpa using hi)
  have hpair : ks[i].2 = (m, ks[i].2.2) := by rw [← hm]
  have hT' : T.entries = L ++ P ++ (m, ks[i].2.2) :: Q ++ R := by
    rw [← hplug, plug_entries, hLR, entries_mk]
    have := hPQ (m, ks[i].2.2)
    rw [← hpair, map_set_self (·.2) ks i hi] at this
    rw [this, hpair]
    simp
  rw [plug_entries, hLR, entries_mk, hT', List.map_set, hPQ]
  rw [hT'] at hT
  have := entryAdd_found v (L ++ P) (Q ++ R) m ks[i].2.2 (by simpa using hT)
  simpa using this.symm

/-- **Vacant**: at a leaf whose search does not find `m`, the leaf with `m` inserted at the search's
index holds `entryAdd`. -/
theorem vacant_entries {T : Node} {m : List Nat} {ctx : Path} {a : BitVec 64} {ks : List KV}
    (h : Around T m ctx (.mk a ks [])) (hT : TermsSorted T.entries) (hf : (findKey m ks).2 = false)
    (v : E) :
    ctxEntries ctx ((ks.map (·.2)).insertIdx (findKey m ks).1 (m, 0 + v)) = entryAdd T.entries m v := by
  obtain ⟨hplug, hok, L, R, hLR, hL, hR⟩ := h
  obtain ⟨f1, f2, f3, -⟩ := findKey_spec m ks
  set i := (findKey m ks).1
  have hT' : T.entries = L ++ ks.map (·.2) ++ R := by
    rw [← hplug, plug_entries, hLR, entries_mk]; simp [Node.weave]
  rw [hT'] at hT ⊢
  rw [hLR, insertIdx_take_drop _ (by simpa using f1)]
  have hlo : ∀ x ∈ L ++ (ks.map (·.2)).take i, monoCmp m x.1 = .gt := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hL x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    simp only [List.length_take, List.length_map] at hj
    simpa using f2 j (by omega) (by omega)
  have hhi : ∀ y ∈ (ks.map (·.2)).drop i ++ R, monoCmp m y.1 = .lt := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · have hlt : i < ks.length := by
        rcases Nat.lt_or_ge i ks.length with h | h
        · exact h
        · rw [List.drop_eq_nil_of_le (by simpa using h)] at hy; simp at hy
      have hk : monoCmp m ks[i].2.1 = .lt := by simpa [hf] using f3 hlt
      rw [List.drop_eq_getElem_cons (by simpa using hlt)] at hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simpa using hk
      · have hT2 := hT
        rw [← List.take_append_drop i (ks.map (·.2)),
          List.drop_eq_getElem_cons (by simpa using hlt)] at hT2
        have := sorted_after (L := L ++ (ks.map (·.2)).take i) (R := R)
          (by simpa only [List.append_assoc] using hT2) hy
        simp only [List.getElem_map] at this
        exact monoCmp_lt_of_lt hk this
    · exact hR y hy
  have hsplit : L ++ ks.map (·.2) ++ R = L ++ (ks.map (·.2)).take i ++ ((ks.map (·.2)).drop i ++ R) := by
    calc L ++ ks.map (·.2) ++ R = L ++ ((ks.map (·.2)).take i ++ (ks.map (·.2)).drop i) ++ R := by
          rw [List.take_append_drop]
      _ = _ := by simp only [List.append_assoc]
  rw [hsplit, entryAdd_vacant v m _ _ hlo hhi]
  simp

/-! ## Insertion's entries -/

theorem splitIdx_lt (i : Nat) : splitIdx i < 7 := by unfold splitIdx; split <;> omega

theorem ins_leaf_entries (b : BitVec 64) (ks : List KV) (i : Nat) (hi : i ≤ ks.length) (k : KV)
    (a : BitVec 64) : (ins (.mk b ks []) i k none a).entries = (ks.map (·.2)).insertIdx i k.2 := by
  simp only [ins]
  split
  · simp [Ins.entries, insEdge, entries_mk, Node.weave, List.map_insertIdx]
  · next h =>
    have hl : splitIdx i < (ks.insertIdx i k).length := by
      rw [List.length_insertIdx_of_le_length hi]; have := splitIdx_lt i; omega
    simp only [Ins.entries, insEdge, entries_mk, List.take_nil, List.drop_nil, List.map_nil, Node.weave]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some, ← List.map_insertIdx]
    conv_rhs => rw [← List.take_append_drop (splitIdx i) ((ks.insertIdx i k).map (·.2)),
      List.drop_eq_getElem_cons (by simpa using hl)]
    simp [List.map_take, List.map_drop]

theorem ins_node_entries (b : BitVec 64) (ks : List KV) (es : List Node) (i : Nat)
    (hl : es.length = ks.length + 1) (hi : i < es.length) (l : Node) (k : KV) (r : Node)
    (a : BitVec 64) :
    (ins (.mk b ks (es.set i l)) i k (some r) a).entries =
      Node.weave ((es.map Node.entries).set i (l.entries ++ k.2 :: r.entries)) (ks.map (·.2)) := by
  have hw := weave_set_insert (es.map Node.entries) (ks.map (·.2)) i l.entries r.entries k.2
    (by simpa using hl) (by simpa using hi)
  have hE : ((es.set i l).insertIdx (i + 1) r).map Node.entries =
      ((es.map Node.entries).set i l.entries).insertIdx (i + 1) r.entries := by
    rw [List.map_insertIdx, List.map_set]
  simp only [ins]
  split
  · simp only [Ins.entries, insEdge, entries_mk]
    rw [hw, hE, List.map_insertIdx]
  · have hKl : (ks.insertIdx i k).length = ks.length + 1 :=
      List.length_insertIdx_of_le_length (by omega) k
    have hs : splitIdx i < (ks.insertIdx i k).length := by
      rw [hKl]; have := splitIdx_lt i; omega
    have hEl : (((es.set i l).insertIdx (i + 1) r).map Node.entries).length =
        ((ks.insertIdx i k).map (·.2)).length + 1 := by
      simp [List.length_insertIdx_of_le_length (show i + 1 ≤ (es.set i l).length by simp; omega), hKl, hl]
    simp only [Ins.entries, insEdge, entries_mk]
    rw [hw, ← List.map_insertIdx, ← hE,
      weave_split_at _ _ (splitIdx i) (by simpa using hs) hEl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
          Option.getD_some]
    simp [List.map_take, List.map_drop]

/-- **Up the path**: the tree's entries are the parents' around the split child's halves. -/
theorem up_entries : ∀ (ctx : Path) (l : Node) (k : KV) (r : Node) (as : List (BitVec 64)),
    PathOk ctx → (up ctx l k r as).entries = ctxEntries ctx (l.entries ++ k.2 :: r.entries)
  | [], l, k, r, as, _ => by
    simp [up, ctxEntries, entries_mk, Node.weave]
  | (.mk b ks es, i) :: ctx, l, k, r, as, hok => by
    have hq := hok _ List.mem_cons_self
    simp only [Node.edges, Node.keys] at hq
    have hok' : PathOk ctx := fun q hq' => hok q (List.mem_cons_of_mem _ hq')
    have hI := ins_node_entries b ks es i hq.1 hq.2 l k r as.head!
    simp only [up, Node.setEdge]
    split
    · next n hn =>
      rw [hn, Ins.entries] at hI
      rw [plug_entries, hI]
      rfl
    · next l' k' r' hn =>
      rw [hn, Ins.entries] at hI
      rw [up_entries ctx l' k' r' as.tail hok', hI]
      rfl

/-- **`entry(m).or_default()`'s insertion**: the tree's entries are the parents' around the leaf's
with the key inserted. -/
theorem insertAt_entries (ctx : Path) (b : BitVec 64) (ks : List KV) (i : Nat) (hi : i ≤ ks.length)
    (k : KV) (as : List (BitVec 64)) (hok : PathOk ctx) :
    (insertAt ctx (.mk b ks []) i k as).entries = ctxEntries ctx ((ks.map (·.2)).insertIdx i k.2) := by
  have hI := ins_leaf_entries b ks i hi k as.head!
  unfold insertAt
  split
  · next n hn => rw [hn, Ins.entries] at hI; rw [plug_entries, hI]
  · next l k' r hn => rw [hn, Ins.entries] at hI; rw [up_entries ctx l k' r as.tail hok, hI]

/-! ## Insertion's shape -/

theorem shape_mk {h : Nat} {a : BitVec 64} {ks : List KV} {es : List Node} :
    Shape h (.mk a ks es) ↔ ks.length ≤ 11 ∧ (h = 0 → es = []) ∧
      (0 < h → es.length = ks.length + 1 ∧ ∀ c ∈ es, Shape (h - 1) c) := by
  rw [Shape]
  refine and_congr Iff.rfl (and_congr Iff.rfl (imp_congr_right fun _ => and_congr Iff.rfl ?_))
  exact ⟨fun h c hc => by obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; exact h j hj,
    fun h j hj => h _ (List.getElem_mem hj)⟩

/-- The parents' shapes: the innermost at height `h + 1`, each one up one more, each edge taken one
of its children. -/
def PathShape : Nat → Path → Prop
  | _, [] => True
  | h, (p, i) :: ctx => Shape (h + 1) p ∧ i < p.edges.length ∧ PathShape (h + 1) ctx

theorem PathShape.ok : ∀ {h : Nat} {ctx : Path}, PathShape h ctx → PathOk ctx
  | _, [], _ => fun _ hq => by simp at hq
  | h, (.mk a ks es, i) :: ctx, ⟨hp, hi, hc⟩ => by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨(shape_mk.mp hp).2.2 (by omega) |>.1, hi⟩
    · exact hc.ok q hq

theorem shape_setEdge {h : Nat} {a : BitVec 64} {ks : List KV} {es : List Node} {i : Nat}
    {n : Node} (hp : Shape (h + 1) (.mk a ks es)) (hn : Shape h n) :
    Shape (h + 1) ((Node.mk a ks es).setEdge i n) := by
  obtain ⟨h1, -, h3⟩ := shape_mk.mp hp
  obtain ⟨h3, h4⟩ := h3 (by omega)
  refine shape_mk.mpr ⟨h1, fun h => by omega, fun _ => ⟨by simp [h3], fun c hc => ?_⟩⟩
  rcases List.mem_or_eq_of_mem_set hc with hc | rfl
  · exact h4 c hc
  · simpa using hn

/-- **A subtree put back**: at height `h` below parents of `PathShape h`, the tree's shape. -/
theorem plug_shape : ∀ {h : Nat} {ctx : Path} {n : Node}, PathShape h ctx → Shape h n →
    Shape (h + ctx.length) (plug ctx n)
  | _, [], _, _, hn => hn
  | h, (.mk a ks es, i) :: ctx, n, ⟨hp, _, hc⟩, hn => by
    have := plug_shape hc (shape_setEdge (i := i) hp hn)
    simpa [plug, Nat.add_assoc, Nat.add_comm 1] using this

/-- An insertion's shape: the node's, or its halves'. -/
def Ins.Shape (h : Nat) : Ins → Prop
  | .fit n => AddScaled.Shape h n
  | .split l _ r => AddScaled.Shape h l ∧ AddScaled.Shape h r

theorem ins_shape {h : Nat} {b : BitVec 64} {ks : List KV} {es : List Node} {i : Nat} {k : KV}
    {e : Option Node} {a : BitVec 64} (hn : Shape h (.mk b ks es)) (hi : i ≤ ks.length)
    (he : (h = 0 ∧ e = none) ∨ (0 < h ∧ ∃ r, e = some r ∧ Shape (h - 1) r)) :
    (ins (.mk b ks es) i k e a).Shape h := by
  obtain ⟨h1, h2, h3⟩ := shape_mk.mp hn
  have hK : (ks.insertIdx i k).length = ks.length + 1 := List.length_insertIdx_of_le_length hi k
  -- the edges after the insertion: none at a leaf, else one more than the keys, each at `h - 1`
  have hE : (h = 0 → insEdge es i e = []) ∧ (0 < h → (insEdge es i e).length = ks.length + 2 ∧
      ∀ c ∈ insEdge es i e, Shape (h - 1) c) := by
    rcases he with ⟨rfl, rfl⟩ | ⟨hh, r, rfl, hr⟩
    · exact ⟨fun _ => h2 rfl, fun h => by omega⟩
    · obtain ⟨h3, h4⟩ := h3 hh
      refine ⟨fun h => by omega, fun _ => ⟨?_, fun c hc => ?_⟩⟩
      · simp [insEdge, List.length_insertIdx_of_le_length (show i + 1 ≤ es.length by omega), h3]
      · rcases (List.mem_insertIdx (show i + 1 ≤ es.length by omega)).mp hc with rfl | hc
        · exact hr
        · exact h4 c hc
  simp only [ins]
  split
  · exact shape_mk.mpr ⟨by omega, hE.1, fun hh => ⟨by have := (hE.2 hh).1; omega, (hE.2 hh).2⟩⟩
  · have hs := splitIdx_lt i
    have hs5 : 5 ≤ splitIdx i := by unfold splitIdx; split <;> omega
    refine ⟨shape_mk.mpr ⟨by simp; omega, fun h0 => by simp [hE.1 h0], fun hh => ⟨?_, fun c hc =>
      (hE.2 hh).2 c (List.mem_of_mem_take hc)⟩⟩, shape_mk.mpr ⟨by simp; omega, fun h0 => by
      simp [hE.1 h0], fun hh => ⟨?_, fun c hc => (hE.2 hh).2 c (List.mem_of_mem_drop hc)⟩⟩⟩
    · simp only [List.length_take, (hE.2 hh).1, hK]; omega
    · simp only [List.length_drop, (hE.2 hh).1, hK]; omega

/-- **Up the path's shape**: the halves at height `h` below parents of `PathShape h`, the tree at
the parents' root height, or one more for a new root. -/
theorem up_shape : ∀ {h : Nat} {ctx : Path} {l : Node} {k : KV} {r : Node} (as : List (BitVec 64)),
    PathShape h ctx → Shape h l → Shape h r →
    Shape (h + ctx.length) (up ctx l k r as) ∨ Shape (h + ctx.length + 1) (up ctx l k r as)
  | h, [], l, k, r, as, _, hl, hr => by
    refine .inr (shape_mk.mpr ⟨by simp, fun h => by omega, fun _ => ⟨rfl, fun c hc => ?_⟩⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> simpa
  | h, (.mk b ks es, i) :: ctx, l, k, r, as, ⟨hp, hi, hc⟩, hl, hr => by
    obtain ⟨h1, -, h3⟩ := shape_mk.mp hp
    have hI := ins_shape (k := k) (e := some r) (a := as.head!) (shape_setEdge (i := i) hp hl)
      (show i ≤ ks.length by have := (h3 (by omega)).1; simp [Node.edges] at hi; omega)
      (.inr ⟨by omega, r, rfl, by simpa using hr⟩)
    simp only [up, Node.setEdge]
    split
    · next n hn =>
      rw [hn] at hI
      have := plug_shape hc hI
      exact .inl (by simpa [Nat.add_assoc, Nat.add_comm 1] using this)
    · next l' k' r' hn =>
      rw [hn] at hI
      rcases up_shape as.tail hc hI.1 hI.2 with h' | h'
      · exact .inl (by simpa [Nat.add_assoc, Nat.add_comm 1] using h')
      · exact .inr (by simpa [Nat.add_assoc, Nat.add_comm 1] using h')

/-- **`entry(m).or_default()`'s insertion's shape**: a tree of height `H` stays at `H` or grows to
`H + 1`. -/
theorem insertAt_shape {ctx : Path} {b : BitVec 64} {ks : List KV} {i : Nat} (k : KV)
    (as : List (BitVec 64)) (hc : PathShape 0 ctx) (hn : Shape 0 (.mk b ks [])) (hi : i ≤ ks.length) :
    Shape ctx.length (insertAt ctx (.mk b ks []) i k as) ∨
      Shape (ctx.length + 1) (insertAt ctx (.mk b ks []) i k as) := by
  have hI := ins_shape (k := k) (a := as.head!) hn hi (.inl ⟨rfl, rfl⟩)
  unfold insertAt
  split
  · next n hn' => rw [hn'] at hI; exact .inl (by simpa using plug_shape hc hI)
  · next l k' r hn' =>
    rw [hn'] at hI
    simpa using up_shape as.tail hc hI.1 hI.2

/-- A leaf root with room stays a leaf. -/
theorem insertAt_leaf {b : BitVec 64} {ks : List KV} {i : Nat} (k : KV) (as : List (BitVec 64))
    (h : ks.length < 11) : insertAt [] (.mk b ks []) i k as = .mk b (ks.insertIdx i k) [] := by
  simp [insertAt, ins, h, insEdge, plug]

/-- The low `n` bits of a merge are the merged bits. -/
theorem setWidth_replaceLow {n : Nat} (hn : n ≤ 64) (v : BitVec 64) (y : BitVec n) :
    (v.replaceLow y).setWidth n = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop n) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

end ProverAsm.Bus.X64.LayoutTables.AddScaled

end
