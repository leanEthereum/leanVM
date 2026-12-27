/-
  LeanVM.Protocol.LeanPcs.OpenDecodeFast

  A phase's pruned bytes of leanPCS openings, each node visited once.
-/

module

public import LeanVM.Protocol.LeanPcs.OpenDecode
public import LeanVM.Protocol.OpenDecodeFast

/-!
# The pruned bytes of a phase of leanPCS openings, a level at a time

The sibling of `LeanVM.Protocol.OpenDecodeFast` for leanPCS's tree of five-word digests.
`prunedOfOpenings` looks every node's label up among the openings, and a label is a hash.
`prunedOfOpeningsF` computes its tokens a level at a time: the nodes of a level in ascending
positions, each with its first opening's place and path (`repAt`); a level's pass (leanVM's
`levelF`, at five words) writes the siblings no node gives and pairs the nodes into their parents.
No hash is computed. **`prunedOfOpeningsF_eq`**: it is `prunedOfOpenings`.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile
open LeanVM.Prover (sibling)

/-! ## The first opening satisfying a test -/

/-- The first of the openings satisfying `P`, with its place counted from `n`. -/
def firstFrom (P : Opening → Bool) : List Opening → ℕ → Option (ℕ × Opening)
  | [], _ => none
  | o :: ops, n => if P o then some (n, o) else firstFrom P ops (n + 1)

theorem firstFrom_snd (P : Opening → Bool) : ∀ (ops : List Opening) (n : ℕ),
    (firstFrom P ops n).map (·.2) = ops.find? P
  | [], _ => rfl
  | o :: ops, n => by
    rw [firstFrom, List.find?_cons]
    cases h : P o
    · simp [firstFrom_snd P ops (n + 1)]
    · simp

theorem firstFrom_some {P : Opening → Bool} : ∀ {ops : List Opening} {n : ℕ} {x : ℕ × Opening},
    firstFrom P ops n = some x → n ≤ x.1 ∧ x.2 ∈ ops ∧ P x.2 = true
  | [], _, _, h => by simp [firstFrom] at h
  | o :: ops, n, x, h => by
    rw [firstFrom] at h
    split at h
    · next hp =>
      obtain rfl := Option.some.inj h
      exact ⟨le_rfl, List.mem_cons_self, hp⟩
    · obtain ⟨h1, h2, h3⟩ := firstFrom_some h
      exact ⟨by omega, List.mem_cons_of_mem _ h2, h3⟩

theorem firstFrom_congr {P Q : Opening → Bool} : ∀ {ops : List Opening} (n : ℕ),
    (∀ o ∈ ops, P o = Q o) → firstFrom P ops n = firstFrom Q ops n
  | [], _, _ => rfl
  | o :: ops, n, h => by
    rw [firstFrom, firstFrom, h o List.mem_cons_self,
      firstFrom_congr (n + 1) fun o' ho' ↦ h o' (List.mem_cons_of_mem _ ho')]

theorem firstFrom_isSome {P : Opening → Bool} : ∀ {ops : List Opening} (n : ℕ),
    (∃ o ∈ ops, P o = true) → ∃ x, firstFrom P ops n = some x
  | [], _, ⟨o, ho, _⟩ => by simp at ho
  | o :: ops, n, ⟨o', ho', hp⟩ => by
    rw [firstFrom]
    split
    · exact ⟨_, rfl⟩
    · next hn =>
      rcases List.mem_cons.mp ho' with rfl | ho'
      · exact absurd hp hn
      · exact firstFrom_isSome (n + 1) ⟨o', ho', hp⟩

/-- The first opening satisfying one of two tests is the earlier of their first ones. -/
theorem firstFrom_or {P Q : Opening → Bool} : ∀ {ops : List Opening} {n : ℕ} {x y : ℕ × Opening},
    firstFrom P ops n = some x → firstFrom Q ops n = some y →
    firstFrom (fun o ↦ P o || Q o) ops n = some (if x.1 ≤ y.1 then x else y)
  | [], _, _, _, h, _ => by simp [firstFrom] at h
  | o :: ops, n, x, y, hx, hy => by
    rw [firstFrom] at hx hy ⊢
    cases hp : P o <;> cases hq : Q o <;>
      simp only [hp, hq, Bool.or_self, Bool.or_true, Bool.true_or, ↓reduceIte,
        Bool.false_eq_true] at hx hy ⊢
    · exact firstFrom_or hx hy
    · obtain rfl := Option.some.inj hy
      have := (firstFrom_some hx).1
      rw [ite_eq_right (by dsimp only; omega)]
    · obtain rfl := Option.some.inj hx
      have := (firstFrom_some hy).1
      rw [ite_eq_left (by dsimp only; omega)]
    · obtain rfl := Option.some.inj hx
      obtain rfl := Option.some.inj hy
      simp

/-! ## The pruned bytes -/

/-- The first opening at position `q`: its place and its path. -/
def rep0 (ops : List Opening) (q : ℕ) : Rep 5 :=
  match firstFrom (fun o ↦ o.leafIndex = q) ops 0 with
  | some (a, o) => (a, o.path)
  | none => (0, [])

/-- **The pruned bytes of a phase of openings, a pass a level**: the rows at the distinct
positions, then the siblings, the last token first. -/
def prunedOfOpeningsF (height row : ℕ) (ops : List Opening) : Bytes :=
  (((distinctPositions (ops.map (·.leafIndex))).map fun q ↦
      ((leafOf ops q).drop ((leafOf ops q).length - row)).flatMap K.toBytes) ++
    siblingsF height ((distinctPositions (ops.map (·.leafIndex))).map fun q ↦ (q, rep0 ops q))
    ).reverse.flatten

/-- The nodes of level `l` on the openings' paths, in ascending positions. -/
def nodesAt (ops : List Opening) (l : ℕ) : List ℕ :=
  distinctPositions (ops.map fun o ↦ o.leafIndex / 2 ^ l)

theorem mem_nodesAt {ops : List Opening} {l i : ℕ} :
    i ∈ nodesAt ops l ↔ ∃ o ∈ ops, o.leafIndex / 2 ^ l = i := by
  rw [nodesAt, mem_distinctPositions, List.mem_map]

theorem parentsOf_nodesAt (ops : List Opening) (l : ℕ) :
    parentsOf (nodesAt ops l) = nodesAt ops (l + 1) := by
  refine eq_of_pairwise_lt (parentsOf_pairwise (distinctPositions_pairwise _))
    (distinctPositions_pairwise _) fun p ↦ ?_
  rw [mem_parentsOf, mem_nodesAt]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨o, ho, rfl⟩ := mem_nodesAt.mp hq
    exact ⟨o, ho, by rw [pow_succ, Nat.div_div_eq_div_mul]⟩
  · rintro ⟨o, ho, rfl⟩
    exact ⟨o.leafIndex / 2 ^ l, mem_nodesAt.mpr ⟨o, ho, rfl⟩,
      by rw [pow_succ, Nat.div_div_eq_div_mul]⟩

/-- The first opening through node `i` of level `l`: its place, its path from level `l` up. -/
def repAt (ops : List Opening) (l i : ℕ) : Rep 5 :=
  match firstFrom (fun o ↦ o.leafIndex / 2 ^ l = i) ops 0 with
  | some (a, o) => (a, o.path.drop l)
  | none => (0, [])

theorem rep0_eq (ops : List Opening) (q : ℕ) : rep0 ops q = repAt ops 0 q := by
  unfold rep0 repAt
  rw [firstFrom_congr (Q := fun o ↦ decide (o.leafIndex / 2 ^ 0 = q)) 0 fun o _ ↦ by
    rw [pow_zero, Nat.div_one]]
  rfl

/-- A node without its sibling: its parent's first opening is its own. -/
theorem repAt_single {ops : List Opening} {l i : ℕ} (hi : i ∈ nodesAt ops l)
    (hs : sibling i ∉ nodesAt ops l) :
    ∃ a o, o.leafIndex / 2 ^ l = i ∧ repAt ops l i = (a, o.path.drop l) ∧
      repAt ops (l + 1) (i / 2) = (a, o.path.drop (l + 1)) ∧
      ops.find? (fun o ↦ o.leafIndex / 2 ^ (l + 1) = i / 2) = some o := by
  obtain ⟨o₀, ho₀, h₀⟩ := mem_nodesAt.mp hi
  have hcong : ∀ o ∈ ops, decide (o.leafIndex / 2 ^ (l + 1) = i / 2) =
      decide (o.leafIndex / 2 ^ l = i) := fun o ho ↦ by
    refine decide_eq_decide.mpr ?_
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    have hn : o.leafIndex / 2 ^ l ≠ sibling i := fun h ↦ hs (mem_nodesAt.mpr ⟨o, ho, h⟩)
    unfold sibling at hn
    split at hn <;> omega
  obtain ⟨⟨a, o⟩, hx⟩ := firstFrom_isSome (P := fun o ↦ decide (o.leafIndex / 2 ^ l = i)) 0
    ⟨o₀, ho₀, by simpa using h₀⟩
  obtain ⟨-, -, hP⟩ := firstFrom_some hx
  refine ⟨a, o, by simpa using hP, ?_, ?_, ?_⟩
  · unfold repAt
    rw [hx]
  · unfold repAt
    rw [firstFrom_congr 0 hcong, hx]
  · rw [← firstFrom_snd _ ops 0, firstFrom_congr 0 hcong, hx]
    rfl

/-- The label of a node no opening goes through, beside one an opening goes through: that
opening's sibling there. -/
theorem labelOf_absent (H : Bytes → Digest320) (root : Digest320) {height : ℕ}
    {ops : List Opening} {l i : ℕ} (hl : l < height) {o : Opening}
    (hf : ops.find? (fun o ↦ o.leafIndex / 2 ^ (l + 1) = i / 2) = some o)
    (ho : o.leafIndex / 2 ^ l = i) :
    labelOf H root height ops l (sibling i) = o.path.getD l default := by
  have hs : sibling i / 2 = i / 2 := by unfold sibling; split <;> omega
  unfold labelOf
  rw [ite_eq_left hl, hs, hf]
  dsimp only
  unfold leftAt rightAt
  rw [ho]
  unfold sibling
  by_cases he : i % 2 = 0
  · simp only [he, ↓reduceIte, show ¬(i + 1) % 2 = 0 by omega]
  · simp only [he, ↓reduceIte, show (i - 1) % 2 = 0 by omega]

/-- Two nodes of one parent: the parent's first opening is the earlier of theirs. -/
theorem repAt_pair {ops : List Opening} {l i : ℕ} (he : i % 2 = 0) (hi : i ∈ nodesAt ops l)
    (hi1 : i + 1 ∈ nodesAt ops l) :
    repAt ops (l + 1) (i / 2) =
      if (repAt ops l i).1 ≤ (repAt ops l (i + 1)).1 then
        ((repAt ops l i).1, (repAt ops l i).2.tail)
      else ((repAt ops l (i + 1)).1, (repAt ops l (i + 1)).2.tail) := by
  obtain ⟨o₀, ho₀, h₀⟩ := mem_nodesAt.mp hi
  obtain ⟨o₁, ho₁, h₁⟩ := mem_nodesAt.mp hi1
  have hcong : ∀ o ∈ ops, decide (o.leafIndex / 2 ^ (l + 1) = i / 2) =
      (decide (o.leafIndex / 2 ^ l = i) || decide (o.leafIndex / 2 ^ l = i + 1)) := fun o _ ↦ by
    rw [← Bool.decide_or]
    refine decide_eq_decide.mpr ?_
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  obtain ⟨⟨a, o⟩, hx⟩ := firstFrom_isSome (P := fun o ↦ decide (o.leafIndex / 2 ^ l = i)) 0
    ⟨o₀, ho₀, by simpa using h₀⟩
  obtain ⟨⟨b, o'⟩, hy⟩ := firstFrom_isSome (P := fun o ↦ decide (o.leafIndex / 2 ^ l = i + 1)) 0
    ⟨o₁, ho₁, by simpa using h₁⟩
  unfold repAt
  rw [firstFrom_congr 0 hcong, firstFrom_or hx hy, hx, hy]
  dsimp only
  split <;> simp [List.tail_drop]

/-- The passes over the levels from `l` up write the labelling's siblings. -/
theorem siblingsF_eq (H : Bytes → Digest320) (root : Digest320) (height : ℕ)
    (ops : List Opening) : ∀ (h l : ℕ), l + h ≤ height →
    siblingsF h ((nodesAt ops l).map fun i ↦ (i, repAt ops l i)) =
      prunedSiblings (labelOf H root height ops) l h (nodesAt ops l)
  | 0, _, _ => rfl
  | h + 1, l, hl => by
    have hlev := levelF_spec (labelOf H root height ops l) (repAt ops l) (repAt ops (l + 1))
      (nodesAt ops l) (distinctPositions_pairwise _)
      (fun i hi hs ↦ by
        obtain ⟨a, o, ho, e1, e2, hf⟩ := repAt_single hi hs
        rw [labelOf_absent H root (by omega) hf ho, e1, e2]
        refine ⟨?_, by rw [List.tail_drop]⟩
        rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD])
      (fun i hi he hi1 ↦ repAt_pair he hi hi1)
    rw [siblingsF, hlev, prunedSiblings, parentsOf_nodesAt,
      siblingsF_eq H root height ops h (l + 1) (by omega)]

/-- **The pass a level writes the pruned bytes.** -/
theorem prunedOfOpeningsF_eq (H : Bytes → Digest320) (root : Digest320) (height row : ℕ)
    (ops : List Opening) :
    prunedOfOpeningsF height row ops = prunedOfOpenings H root height row ops := by
  have hn : distinctPositions (ops.map (·.leafIndex)) = nodesAt ops 0 := by
    unfold nodesAt
    congr 1
    exact List.map_congr_left fun o _ ↦ by rw [pow_zero, Nat.div_one]
  have hr : (fun q ↦ (q, rep0 ops q)) = fun q ↦ (q, repAt ops 0 q) :=
    funext fun q ↦ by rw [rep0_eq]
  unfold prunedOfOpeningsF prunedOfOpenings prunedBytes prunedTokens leafRows
  rw [hr, hn, siblingsF_eq H root height ops height 0 (by omega)]

end LeanPcs

end
