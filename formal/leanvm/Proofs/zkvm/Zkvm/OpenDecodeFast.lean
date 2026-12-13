/-
  Zkvm.OpenDecodeFast

  A phase's pruned bytes, each node visited once.
-/

module

public import Zkvm.OpenDecode
import Snark.Sponge.KeccakHash

/-!
# The pruned bytes of a phase, a level at a time

`prunedOfOpenings` looks every node's label up among the openings. `prunedOfOpeningsF` computes its
tokens a level at a time: the nodes of a level in ascending positions, each with its first
opening's place and path (`repAt`); a level's pass (`levelF`) writes the siblings no node gives and
pairs the nodes into their parents. No hash is computed. **`prunedOfOpeningsF_eq`**: it is
`prunedOfOpenings`.
-/

@[expose] public section

namespace LeanVM.Protocol.Compile

open Common.KeccakHash Snark.KeccakHash Common Common.Parameters Common.Transcript Iop Snark Snark.Rom
open Snark.Prover (sibling)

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

/-! ## A level of nodes -/

private theorem sib_ne (i : ℕ) : sibling i ≠ i := by unfold sibling; split <;> omega

private theorem sib_even {i : ℕ} (h : i % 2 = 0) : sibling i = i + 1 := by simp [sibling, h]

private theorem sib_odd {i : ℕ} (h : ¬ i % 2 = 0) : sibling i = i - 1 := by simp [sibling, h]

private theorem sib_sib (i : ℕ) : sibling (sibling i) = i := by
  unfold sibling
  split <;> split <;> omega

/-- Two nodes of one parent at the head of a level: neither's sibling is written. -/
theorem level_pair (lookup : ℕ → Digest256) {i : ℕ} {tl : List ℕ} (hi : i % 2 = 0)
    (hasc : (i :: (i + 1) :: tl).Pairwise (· < ·)) :
    levelSiblings lookup (i :: (i + 1) :: tl) = levelSiblings lookup tl ∧
      parentsOf (i :: (i + 1) :: tl) = i / 2 :: parentsOf tl := by
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hasc
  obtain ⟨-, hjtl, -⟩ := hasc
  constructor
  · unfold levelSiblings
    congr 1
    rw [List.filter_cons_of_neg (by simp [sib_even hi]),
      List.filter_cons_of_neg (by simp [sib_odd (show ¬ (i + 1) % 2 = 0 by omega)])]
    refine List.filter_congr fun k hk ↦ ?_
    have hk1 := hjtl k hk
    have h1 : sibling k ≠ i := by unfold sibling; split <;> omega
    have h2 : sibling k ≠ i + 1 := by unfold sibling; split <;> omega
    simp [h1, h2]
  · unfold parentsOf
    rw [List.map_cons, List.map_cons, List.eraseDups_cons,
      List.filter_cons_of_neg (by simp; omega), List.filter_eq_self.mpr]
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have := hjtl k hk
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    omega

/-- A node at the head of a level without its sibling: its sibling is written. -/
theorem level_single (lookup : ℕ → Digest256) {i j : ℕ} {tl : List ℕ}
    (hasc : (i :: j :: tl).Pairwise (· < ·)) (hc : ¬(i % 2 = 0 ∧ j = i + 1)) :
    sibling i ∉ i :: j :: tl ∧
      levelSiblings lookup (i :: j :: tl) =
        digestBytes (lookup (sibling i)) :: levelSiblings lookup (j :: tl) ∧
      parentsOf (i :: j :: tl) = i / 2 :: parentsOf (j :: tl) := by
  have hasc' := hasc
  simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hasc'
  obtain ⟨⟨hij, hitl⟩, hjtl, -⟩ := hasc'
  have hsi : sibling i ∉ i :: j :: tl := by
    intro hm
    rcases List.mem_cons.mp hm with h | hm
    · exact sib_ne i h
    · have hk : j ≤ sibling i := by
        rcases List.mem_cons.mp hm with h | hm
        · exact h.ge
        · exact (hjtl _ hm).le
      have hne : sibling i ≠ j := by
        intro h
        unfold sibling at h
        split at h
        · next hi => exact hc ⟨hi, h.symm⟩
        · omega
      unfold sibling at hk hne
      split at hk <;> omega
  refine ⟨hsi, ?_, ?_⟩
  · unfold levelSiblings
    rw [List.filter_cons_of_pos (by simpa using hsi), List.map_cons]
    congr 2
    refine List.filter_congr fun k hk ↦ ?_
    have hne : sibling k ≠ i := by
      intro h
      apply hsi
      rw [← h, sib_sib]
      exact List.mem_cons_of_mem _ hk
    simp [hne]
  · unfold parentsOf
    rw [List.map_cons, List.eraseDups_cons, List.filter_eq_self.mpr]
    intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have hjk : j ≤ k := by
      rcases List.mem_cons.mp hk with rfl | hk
      · exact le_rfl
      · exact (hjtl k hk).le
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    by_cases hi : i % 2 = 0
    · have : j ≠ i + 1 := fun h ↦ hc ⟨hi, h⟩
      omega
    · omega

/-- Two lists in ascending order with the same elements are equal. -/
theorem eq_of_pairwise_lt : ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) (by simp)
  | a :: t₁, b :: t₂, h₁, h₂, h => by
    obtain ⟨ha, ht₁⟩ := List.pairwise_cons.mp h₁
    obtain ⟨hb, ht₂⟩ := List.pairwise_cons.mp h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with e | e
      · exact e
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with e' | e'
        · exact e'.symm
        · have := hb a e
          have := ha b e'
          omega
    subst hab
    rw [eq_of_pairwise_lt ht₁ ht₂ fun x ↦ ⟨fun hx ↦ by
      rcases List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem _ hx)) with e | e
      · exact absurd (ha x hx) (by omega)
      · exact e, fun hx ↦ by
      rcases List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem _ hx)) with e | e
      · exact absurd (hb x hx) (by omega)
      · exact e⟩]

/-! ## The pruned bytes -/

/-- A node's first opening among a phase's: its place, and its path from the node's level up. -/
abbrev Rep : Type := ℕ × List Digest256

/-- **A level's pass**: the siblings no node gives, a token each, and the parents, each with the
earlier of its children's first openings. The nodes come in ascending positions. -/
def levelF : List (ℕ × Rep) → List Bytes × List (ℕ × Rep)
  | [] => ([], [])
  | [(i, r)] => ([digestBytes (r.2.headD default)], [(i / 2, r.1, r.2.tail)])
  | (i, r) :: (j, s) :: tl =>
    if i % 2 = 0 ∧ j = i + 1 then
      ((levelF tl).1,
        (i / 2, if r.1 ≤ s.1 then (r.1, r.2.tail) else (s.1, s.2.tail)) :: (levelF tl).2)
    else
      (digestBytes (r.2.headD default) :: (levelF ((j, s) :: tl)).1,
        (i / 2, r.1, r.2.tail) :: (levelF ((j, s) :: tl)).2)
termination_by l => l.length

/-- The siblings of `h` levels, a pass a level. -/
def siblingsF : ℕ → List (ℕ × Rep) → List Bytes
  | 0, _ => []
  | h + 1, reps => (levelF reps).1 ++ siblingsF h (levelF reps).2

/-- The first opening at position `q`: its place and its path. -/
def rep0 (ops : List Opening) (q : ℕ) : Rep :=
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

/-- A level's pass over nodes labelled by `r` gives the level's siblings and the parents labelled
by `r'`, where a lone node's path starts with its sibling. -/
theorem levelF_spec (lookup : ℕ → Digest256) (r r' : ℕ → Rep) : ∀ (is : List ℕ),
    is.Pairwise (· < ·) →
    (∀ i ∈ is, sibling i ∉ is →
      (r i).2.headD default = lookup (sibling i) ∧ r' (i / 2) = ((r i).1, (r i).2.tail)) →
    (∀ i ∈ is, i % 2 = 0 → i + 1 ∈ is → r' (i / 2) =
      if (r i).1 ≤ (r (i + 1)).1 then ((r i).1, (r i).2.tail)
      else ((r (i + 1)).1, (r (i + 1)).2.tail)) →
    levelF (is.map fun i ↦ (i, r i)) =
      (levelSiblings lookup is, (parentsOf is).map fun p ↦ (p, r' p))
  | [], _, _, _ => by
    rw [List.map_nil, levelF]
    rfl
  | [i], _, h1, _ => by
    have hs : sibling i ∉ [i] := by simp [sib_ne]
    obtain ⟨e1, e2⟩ := h1 i List.mem_cons_self hs
    have hl : levelSiblings lookup [i] = [digestBytes (lookup (sibling i))] := by
      simp [levelSiblings, sib_ne]
    rw [List.map_singleton, levelF, hl, e1, ← e2]
    rfl
  | i :: j :: tl, hasc, h1, h2 => by
    rw [List.map_cons, List.map_cons, levelF]
    split
    · next hc =>
      obtain ⟨hi, rfl⟩ := hc
      obtain ⟨hs, hp⟩ := level_pair lookup hi hasc
      have hasc' := hasc
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hasc'
      obtain ⟨-, hjtl, htl⟩ := hasc'
      have ih := levelF_spec lookup r r' tl htl
        (fun k hk hsk ↦ h1 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)) fun hm ↦ by
          have hk1 := hjtl k hk
          rcases List.mem_cons.mp hm with h | hm
          · unfold sibling at h; split at h <;> omega
          · rcases List.mem_cons.mp hm with h | hm
            · unfold sibling at h; split at h <;> omega
            · exact hsk hm)
        (fun k hk he hk1 ↦ h2 k (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk)) he
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk1)))
      rw [ih, hs, hp, List.map_cons,
        h2 i List.mem_cons_self hi (List.mem_cons_of_mem _ List.mem_cons_self)]
    · next hc =>
      obtain ⟨hsi, hs, hp⟩ := level_single lookup hasc hc
      obtain ⟨e1, e2⟩ := h1 i List.mem_cons_self hsi
      have ih := levelF_spec lookup r r' (j :: tl) (List.pairwise_cons.mp hasc).2
        (fun k hk hsk ↦ h1 k (List.mem_cons_of_mem _ hk) fun hm ↦
          (List.mem_cons.mp hm).elim
            (fun h ↦ hsi (by rw [← h, sib_sib]; exact List.mem_cons_of_mem _ hk)) hsk)
        (fun k hk he hk1 ↦ h2 k (List.mem_cons_of_mem _ hk) he (List.mem_cons_of_mem _ hk1))
      rw [List.map_cons] at ih
      rw [ih, hs, hp, List.map_cons, e1, e2]
termination_by is => is.length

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
def repAt (ops : List Opening) (l i : ℕ) : Rep :=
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
theorem labelOf_absent (H : Bytes → Digest256) (root : Digest256) {height : ℕ}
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
theorem siblingsF_eq (H : Bytes → Digest256) (root : Digest256) (height : ℕ)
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
theorem prunedOfOpeningsF_eq (H : Bytes → Digest256) (root : Digest256) (height row : ℕ)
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

end LeanVM.Protocol.Compile

end
