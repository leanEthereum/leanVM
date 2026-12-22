/-
  LeanVM.Protocol.Pcs.AgreeOwnedHonest

  The walk of a phase of leanPCS openings that agree: each path's tie and owner as functions of the
  positions, the checks they pass, and the openings rebuilt from them.
-/

module

public import LeanVM.Protocol.Pcs.AgreeOwned

/-!
# The honest walk of a phase of leanPCS openings

The converse of `LeanVM.Protocol.Pcs.AgreeOwned`. A phase's openings, in the order of their
positions, agree and open to the root (`Walk`). The prover walks them:

* a path's tie is read off the highest bit where its position and that of the path before differ
  (`tieOf`, `tieAt`): none, a level below the cap's leaves, or a level inside the cap;
* the owner of a path that stops at level `t` is the last earlier path that hashes level `t`
  (`ownerAt`);
* a path holds the siblings and the nodes of the levels it hashes (`walkedOf`), and the cap holds
  the nodes the openings give, flagged where a path passes (`labelOf`, `capFlag`).

**`Walk.walkOk`** and **`Walk.capOk`**: this walk passes every check of the guest. So an owner
exists for every path that needs one, and it is a function of the positions alone.
**`Walk.fullOpenings_walkedOf`**: the openings rebuilt from the walk are the phase's.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile

variable (H : Bytes → Digest320)

/-! ## The ties and the owners -/

/-- The tie of a path at position `q` to the path before it, at position `p ≤ q`: by the highest
bit where the two differ. -/
def tieOf (depth p q : ℕ) : Tie :=
  if p = q then .same
  else if Nat.log2 (p ^^^ q) < depth then .level (depth - 1 - Nat.log2 (p ^^^ q))
  else .cap

/-- The tie of the `j`-th of the paths at positions `qs`. -/
def tieAt (depth : ℕ) (qs : List ℕ) : ℕ → Tie
  | 0 => .first
  | j + 1 => tieOf depth (qs.getD j 0) (qs.getD (j + 1) 0)

/-- **The owner of level `t` for the `j`-th path**: the last path before it that hashes level `t`,
counted in the order of the walk. -/
def ownerAt (depth : ℕ) (qs : List ℕ) (t : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if t < (tieAt depth qs j).hashed depth then j else ownerAt depth qs t j

/-- A walked path from its opening, its tie and its owner: the siblings and the nodes of the levels
the tie hashes. -/
def walkedBy (depth : ℕ) (tie : Tie) (owner : ℕ) (o : Opening) : Walked :=
  ⟨o.leafIndex, o.leaf, tie, owner, o.path.take (tie.hashed depth),
    (List.range (tie.hashed depth + 1)).map (ownAt H o)⟩

/-- The `j`-th walked path of the openings at positions `qs`. -/
def walkedAt (depth : ℕ) (qs : List ℕ) (j : ℕ) (o : Opening) : Walked :=
  walkedBy H depth (tieAt depth qs j) (ownerAt depth qs ((tieAt depth qs j).hashed depth) j) o

/-- **The walk of a phase's openings**, in their order. -/
def walkedOf (depth : ℕ) (ops : List Opening) : List Walked :=
  ops.mapIdx (walkedAt H depth (ops.map (·.leafIndex)))

/-- The flag of the node at level `k` and index `i`: a path passes through it. -/
def capFlag (ops : List Opening) (k i : ℕ) : Prop := ∃ o ∈ ops, o.leafIndex / 2 ^ k = i

theorem Tie.hashed_le (depth : ℕ) : ∀ t : Tie, t.hashed depth ≤ depth
  | .first => le_rfl
  | .cap => le_rfl
  | .same => Nat.zero_le _
  | .level _ => (Nat.sub_le _ _).trans (Nat.sub_le _ _)

/-- **Two positions part at the highest bit where they differ.** -/
theorem partsAt_log2_xor {p q : ℕ} (h : p < q) : PartsAt (Nat.log2 (p ^^^ q)) p q := by
  have hx : p ^^^ q ≠ 0 := fun e ↦ Nat.ne_of_lt h (Nat.eq_of_testBit_eq fun i ↦ by
    have h0 : (p ^^^ q).testBit i = false := by rw [e, Nat.zero_testBit]
    rw [Nat.testBit_xor] at h0
    revert h0
    cases p.testBit i <;> cases q.testBit i <;> simp)
  have hlt : p ^^^ q < 2 ^ (Nat.log2 (p ^^^ q) + 1) := (Nat.log2_lt hx).mp (Nat.lt_succ_self _)
  have hge : 2 ^ Nat.log2 (p ^^^ q) ≤ p ^^^ q := Nat.log2_self_le hx
  generalize Nat.log2 (p ^^^ q) = t at hlt hge ⊢
  have habove : ∀ i, t < i → p.testBit i = q.testBit i := fun i hi ↦ by
    have h0 : (p ^^^ q).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hi))
    rw [Nat.testBit_xor] at h0
    revert h0
    cases p.testBit i <;> cases q.testBit i <;> simp
  have hat : p.testBit t ≠ q.testBit t := by
    obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow hge
    obtain rfl : i = t := by
      by_contra hne
      rw [Nat.testBit_xor, habove i (by omega)] at hb
      simp at hb
    rw [Nat.testBit_xor] at hb
    intro e
    rw [e] at hb
    simp at hb
  have h1 : p / 2 ^ (t + 1) = q / 2 ^ (t + 1) := Nat.eq_of_testBit_eq fun i ↦ by
    rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    exact habove _ (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq] at hat
  have hle : p / 2 ^ t ≤ q / 2 ^ t := Nat.div_le_div_right h.le
  have h2 := h1
  rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h2
  refine ⟨h1, ?_, ?_⟩
  all_goals
    generalize p / 2 ^ t = a at hat hle h2 ⊢
    generalize q / 2 ^ t = b at hat hle h2 ⊢
    have hne : a % 2 ≠ b % 2 := fun e ↦ hat (by rw [e])
    omega

/-- A path whose position leaves, at level `t` or above, the subtree of the path before it, which
it enters on the left at level `t`, hashes level `t`. -/
theorem lt_hashed_tieOf {depth t p q : ℕ} (ht : t < depth) (hle : p ≤ q)
    (hne : p / 2 ^ t ≠ q / 2 ^ t) (heven : q / 2 ^ t % 2 = 0) :
    t < (tieOf depth p q).hashed depth := by
  have hlt : p < q := Nat.lt_of_le_of_ne hle fun e ↦ hne (by rw [e])
  have hparts := partsAt_log2_xor hlt
  unfold tieOf
  rw [ite_eq_right (Nat.ne_of_lt hlt)]
  generalize Nat.log2 (p ^^^ q) = s at hparts ⊢
  have hs : t < s := by
    by_contra hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hn) with h1 | h1
    · exact hne (div_pow_of_le (show s + 1 ≤ t from h1) hparts.1)
    · rw [h1] at hparts
      have := hparts.2.2
      omega
  split
  · show t < depth - 1 - (depth - 1 - s)
    omega
  · exact ht

/-- The last path before the `n`-th that hashes level `t`, where there is one. -/
theorem ownerAt_spec {depth : ℕ} {qs : List ℕ} {t : ℕ} : ∀ n,
    (∃ i < n, t < (tieAt depth qs i).hashed depth) →
      ownerAt depth qs t n < n ∧ t < (tieAt depth qs (ownerAt depth qs t n)).hashed depth ∧
        ∀ i < n, t < (tieAt depth qs i).hashed depth → i ≤ ownerAt depth qs t n
  | 0, ⟨_, hi, _⟩ => absurd hi (Nat.not_lt_zero _)
  | n + 1, ⟨i, hi, hti⟩ => by
    rw [ownerAt]
    split
    · next h => exact ⟨Nat.lt_succ_self n, h, fun i hi _ ↦ Nat.le_of_lt_succ hi⟩
    · next h =>
      have hin : i < n := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hti) h
      obtain ⟨h1, h2, h3⟩ := ownerAt_spec n ⟨i, hin, hti⟩
      refine ⟨Nat.lt_succ_of_lt h1, h2, fun k hk htk ↦ h3 k ?_ htk⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h4 | h4
      · exact h4
      · exact absurd (h4 ▸ htk) h

/-! ## A phase in the order of the walk -/

/-- **A phase's openings in the order of the walk**: sorted by position, agreeing, each a path of
`height` siblings that climbs to the root from a position in the tree. -/
structure Walk (root : Digest320) (height : ℕ) (ops : List Opening) : Prop where
  sorted : ops.Pairwise fun a b ↦ a.leafIndex ≤ b.leafIndex
  agree : ∀ o ∈ ops, ∀ o' ∈ ops, PairAgrees H height o o'
  length : ∀ o ∈ ops, o.path.length = height
  top : ∀ o ∈ ops, ownAt H o height = root
  lt : ∀ o ∈ ops, o.leafIndex < 2 ^ height

/-- A phase that agrees, sorted by position, each opening passing the check of one opening at a
position in the tree, is in the order of the walk. -/
theorem Walk.of_open {root : Digest320} {height width : ℕ} {ops : List Opening}
    (hsorted : ops.Pairwise fun a b ↦ a.leafIndex ≤ b.leafIndex) (hag : PhaseAgrees H ops)
    (hok : ∀ o ∈ ops, openOneWithHash (m := Id) H root height width o.leafIndex o = true)
    (hlt : ∀ o ∈ ops, o.leafIndex < 2 ^ height) : Walk H root height ops :=
  ⟨hsorted, fun o ho o' ho' ↦ by
      have h := hag o ho o' ho'
      rwa [(ownAt_of_openOne H (hok o ho)).2.1] at h,
    fun o ho ↦ (ownAt_of_openOne H (hok o ho)).2.1,
    fun o ho ↦ (ownAt_of_openOne H (hok o ho)).2.2, hlt⟩

/-- A phase agrees with its openings in any order. -/
theorem PhaseAgrees.of_mem {ops l : List Opening} (h : PhaseAgrees H ops)
    (hmem : ∀ o ∈ l, o ∈ ops) : PhaseAgrees H l :=
  fun o ho o' ho' ↦ h o (hmem o ho) o' (hmem o' ho')

section Honest

variable {H} {root : Digest320} {depth height : ℕ} {ops : List Opening}

private theorem getD_take {l : List Digest320} {n k : ℕ} (hk : k < n) :
    (l.take n).getD k default = l.getD k default := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]

private theorem ext_getD {l l' : List Digest320} {n : ℕ} (hl : l.length = n) (hl' : l'.length = n)
    (h : ∀ k < n, l.getD k default = l'.getD k default) : l = l' := by
  refine List.ext_getElem (hl.trans hl'.symm) fun k h1 h2 ↦ ?_
  have := h k (hl ▸ h1)
  rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this

private theorem opening_eq {a b : Opening} (h1 : a.leafIndex = b.leafIndex) (h2 : a.leaf = b.leaf)
    (h3 : a.path = b.path) : a = b := by
  obtain ⟨_, _, _⟩ := a
  obtain ⟨_, _, _⟩ := b
  dsimp only at h1 h2 h3
  rw [h1, h2, h3]

/-- Two openings that agree have one sibling at a level where they have one node. -/
theorem PairAgrees.path_eq {o o' : Opening} (h : PairAgrees H height o o') {k : ℕ}
    (hk : k < height) (e : o.leafIndex / 2 ^ k = o'.leafIndex / 2 ^ k) :
    o.path.getD k default = o'.path.getD k default := by
  obtain ⟨hl, hr⟩ := h.2 k hk (div_pow_of_le (Nat.le_succ k) e)
  unfold leftAt at hl
  unfold rightAt at hr
  rw [e] at hl hr
  by_cases he : o'.leafIndex / 2 ^ k % 2 = 0
  · rwa [ite_eq_left he, ite_eq_left he] at hr
  · rwa [ite_eq_right he, ite_eq_right he] at hl

theorem walkedBy_nodes_getD (tie : Tie) (owner : ℕ) (o : Opening) {k : ℕ}
    (hk : k ≤ tie.hashed depth) :
    (walkedBy H depth tie owner o).nodes.getD k default = ownAt H o k := by
  show ((List.range (tie.hashed depth + 1)).map (ownAt H o)).getD k default = ownAt H o k
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (Nat.lt_succ_of_le hk),
    Option.map_some, Option.getD_some]

theorem walkedBy_siblings_getD (tie : Tie) (owner : ℕ) (o : Opening) {k : ℕ}
    (hk : k < tie.hashed depth) :
    (walkedBy H depth tie owner o).siblings.getD k default = o.path.getD k default :=
  getD_take hk

theorem getElem?_walkedOf {j : ℕ} {o : Opening} (ho : ops[j]? = some o) :
    (walkedOf H depth ops)[j]? = some (walkedAt H depth (ops.map (·.leafIndex)) j o) := by
  rw [walkedOf, List.getElem?_mapIdx, ho, Option.map_some]

private theorem getD_positions {j : ℕ} {o : Opening} (ho : ops[j]? = some o) :
    (ops.map (·.leafIndex)).getD j 0 = o.leafIndex := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, ho, Option.map_some, Option.getD_some]

namespace Walk

variable (h : Walk H root height ops)

include h

theorem le {i j : ℕ} {a b : Opening} (hij : i ≤ j) (ha : ops[i]? = some a)
    (hb : ops[j]? = some b) : a.leafIndex ≤ b.leafIndex := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp h.sorted i j hi hj hlt

/-- The labelling's node on an opening's path is the opening's. -/
theorem labelOf_own {o : Opening} (ho : o ∈ ops) {k : ℕ} (hk : k ≤ height) :
    labelOf H root height ops k (o.leafIndex / 2 ^ k) = ownAt H o k := by
  rcases Nat.lt_or_ge k height with hlt | hge
  · exact LeanPcs.labelOf_own h.agree ho hlt
  · obtain rfl : k = height := Nat.le_antisymm hk hge
    rw [labelOf, ite_eq_right (Nat.lt_irrefl _), h.top o ho]

/-- **The honest cap passes the guest's checks.** -/
theorem capOk (depth : ℕ) :
    CapOk H root depth height (labelOf H root height ops) (capFlag ops) := by
  refine ⟨?_, fun k _ hk i _ hf ↦ ?_, fun k _ hk i _ hf ↦ ?_⟩
  · rw [labelOf, ite_eq_right (Nat.lt_irrefl _)]
  · obtain ⟨o, ho, rfl⟩ := hf
    have h0 : o.leafIndex / 2 ^ (k + 1) = 2 * (o.leafIndex / 2 ^ (k + 1)) / 2 := by omega
    have h1 : o.leafIndex / 2 ^ (k + 1) = (2 * (o.leafIndex / 2 ^ (k + 1)) + 1) / 2 := by omega
    rw [h.labelOf_own ho (Nat.succ_le_of_lt hk), ownAt_succ, inputAt,
      labelOf_eq h.agree ho hk h0, labelOf_eq h.agree ho hk h1, ite_eq_left (by omega),
      ite_eq_right (by omega)]
  · refine ⟨fun ⟨o, ho, e⟩ ↦ hf ⟨o, ho, ?_⟩, fun ⟨o, ho, e⟩ ↦ hf ⟨o, ho, ?_⟩⟩
    · rw [pow_succ, ← Nat.div_div_eq_div_mul, e]
      omega
    · rw [pow_succ, ← Nat.div_div_eq_div_mul, e]
      omega

/-- **The tie of each path of the walk**, by cases: the first, one at the position of the path
before, one that parts from it at a level below the cap's leaves, one that parts inside the cap. -/
theorem tieAt_cases (depth : ℕ) {j : ℕ} {o : Opening} (ho : ops[j]? = some o) :
    (j = 0 ∧ tieAt depth (ops.map (·.leafIndex)) j = .first) ∨
    (∃ i p, j = i + 1 ∧ ops[i]? = some p ∧ p.leafIndex = o.leafIndex ∧
      tieAt depth (ops.map (·.leafIndex)) j = .same) ∨
    (∃ i p s, j = i + 1 ∧ ops[i]? = some p ∧ PartsAt s p.leafIndex o.leafIndex ∧ s < depth ∧
      tieAt depth (ops.map (·.leafIndex)) j = .level (depth - 1 - s)) ∨
    (∃ i p, j = i + 1 ∧ ops[i]? = some p ∧ p.leafIndex / 2 ^ depth < o.leafIndex / 2 ^ depth ∧
      tieAt depth (ops.map (·.leafIndex)) j = .cap) := by
  rcases j with _ | i
  · exact Or.inl ⟨rfl, rfl⟩
  · have hi : i < ops.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp ho).1
    have hp : ops[i]? = some ops[i] := List.getElem?_eq_getElem hi
    have htie : tieAt depth (ops.map (·.leafIndex)) (i + 1) =
        tieOf depth ops[i].leafIndex o.leafIndex := by
      rw [tieAt, getD_positions hp, getD_positions ho]
    have hle := h.le (Nat.le_succ i) hp ho
    by_cases hpq : ops[i].leafIndex = o.leafIndex
    · exact Or.inr (Or.inl ⟨i, _, rfl, hp, hpq, by rw [htie, tieOf, ite_eq_left hpq]⟩)
    · have hparts := partsAt_log2_xor (Nat.lt_of_le_of_ne hle hpq)
      rw [tieOf, ite_eq_right hpq] at htie
      generalize Nat.log2 (ops[i].leafIndex ^^^ o.leafIndex) = s at hparts htie
      by_cases hs : s < depth
      · exact Or.inr (Or.inr (Or.inl ⟨i, _, s, rfl, hp, hparts, hs, by
          rw [htie, ite_eq_left hs]⟩))
      · refine Or.inr (Or.inr (Or.inr ⟨i, _, rfl, hp, ?_, by rw [htie, ite_eq_right hs]⟩))
        by_contra hn
        have he : ops[i].leafIndex / 2 ^ depth = o.leafIndex / 2 ^ depth :=
          Nat.le_antisymm (Nat.div_le_div_right hle) (Nat.le_of_not_lt hn)
        exact hparts.ne (div_pow_of_le (Nat.le_of_not_lt hs) he)

/-- Below a node that a path enters on the left at level `t`, a path at or before it hashes level
`t`: the first one under the node. -/
private theorem exists_hashed {t x : ℕ} (ht : t < depth) (hx : x % 2 = 0) : ∀ (i : ℕ) (a : Opening),
    ops[i]? = some a → a.leafIndex / 2 ^ t = x →
      ∃ f b, f ≤ i ∧ ops[f]? = some b ∧ b.leafIndex / 2 ^ t = x ∧
        t < (tieAt depth (ops.map (·.leafIndex)) f).hashed depth
  | 0, a, ha, hax => ⟨0, a, le_rfl, ha, hax, ht⟩
  | i + 1, a, ha, hax => by
    have hi : i < ops.length := Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp ha).1
    have hb : ops[i]? = some ops[i] := List.getElem?_eq_getElem hi
    by_cases e : ops[i].leafIndex / 2 ^ t = x
    · obtain ⟨f, c, hf, hc, hcx, hh⟩ := exists_hashed ht hx i _ hb e
      exact ⟨f, c, Nat.le_succ_of_le hf, hc, hcx, hh⟩
    · refine ⟨i + 1, a, le_rfl, ha, hax, ?_⟩
      rw [tieAt, getD_positions hb, getD_positions ha]
      exact lt_hashed_tieOf ht (h.le (Nat.le_succ i) hb ha) (by rw [hax]; exact e)
        (by rw [hax]; exact hx)

/-- **A path that parts from the one before at a level below the cap's leaves has an owner**: the
last earlier path that hashes that level is under the node the path before is under. -/
theorem owner {j t : ℕ} {p o : Opening} (hp : ops[j]? = some p) (ho : ops[j + 1]? = some o)
    (ht : t < depth) (hparts : PartsAt t p.leafIndex o.leafIndex) :
    ∃ a, ops[ownerAt depth (ops.map (·.leafIndex)) t (j + 1)]? = some a ∧
      ownerAt depth (ops.map (·.leafIndex)) t (j + 1) < j + 1 ∧
      t < (tieAt depth (ops.map (·.leafIndex))
        (ownerAt depth (ops.map (·.leafIndex)) t (j + 1))).hashed depth ∧
      PartsAt t a.leafIndex o.leafIndex := by
  obtain ⟨f, b, hf, hb, hbx, hh⟩ := h.exists_hashed ht hparts.2.1 j p hp rfl
  obtain ⟨h1, h2, h3⟩ := ownerAt_spec (depth := depth) (qs := ops.map (·.leafIndex)) (t := t)
    (j + 1) ⟨f, Nat.lt_succ_of_le hf, hh⟩
  have hfo := h3 f (Nat.lt_succ_of_le hf) hh
  have hlen : ownerAt depth (ops.map (·.leafIndex)) t (j + 1) < ops.length :=
    Nat.lt_trans h1 (List.getElem?_eq_some_iff.mp ho).1
  have ha : ops[ownerAt depth (ops.map (·.leafIndex)) t (j + 1)]? = some _ :=
    List.getElem?_eq_getElem hlen
  refine ⟨_, ha, h1, h2, ?_⟩
  have hdiv : (ops[ownerAt depth (ops.map (·.leafIndex)) t (j + 1)]'hlen).leafIndex / 2 ^ t =
      p.leafIndex / 2 ^ t := by
    have l1 := Nat.div_le_div_right (c := 2 ^ t) (h.le hfo hb ha)
    have l2 := Nat.div_le_div_right (c := 2 ^ t) (h.le (Nat.le_of_lt_succ h1) ha hp)
    omega
  exact ⟨(div_pow_of_le (Nat.le_succ t) hdiv).trans hparts.1, by rw [hdiv]; exact hparts.2.1,
    hparts.2.2⟩

/-- A path of the walk holds a sibling for each level it hashes, and its nodes. -/
private theorem walkedBy_ok (hd : depth ≤ height) {o : Opening} (ho : o ∈ ops) (tie : Tie)
    (owner : ℕ) :
    (walkedBy H depth tie owner o).siblings.length = tie.hashed depth ∧
      ∀ k ≤ tie.hashed depth, (walkedBy H depth tie owner o).nodes.getD k default =
        ownAt H (walkedBy H depth tie owner o).below k := by
  refine ⟨?_, fun k hk ↦ ?_⟩
  · show (o.path.take (tie.hashed depth)).length = tie.hashed depth
    rw [List.length_take, h.length o ho]
    exact Nat.min_eq_left ((Tie.hashed_le depth tie).trans hd)
  · rw [walkedBy_nodes_getD tie owner o hk]
    exact ownAt_congr (o := o) (o' := (walkedBy H depth tie owner o).below) rfl rfl k
      fun i hi ↦ (getD_take (Nat.lt_of_lt_of_le hi hk)).symm

/-- A path hashed whole reaches the honest cap. -/
private theorem reaches (hd : depth ≤ height) {o : Opening} (ho : o ∈ ops) {tie : Tie} (owner : ℕ)
    (hh : tie.hashed depth = depth) :
    (walkedBy H depth tie owner o).Reaches (labelOf H root height ops) (capFlag ops) depth := by
  refine ⟨⟨o, ho, rfl⟩, ?_⟩
  rw [walkedBy_nodes_getD tie owner o hh.ge]
  exact h.labelOf_own ho hd

/-- **The honest walk passes the guest's checks.** -/
theorem walkOk (hd : depth ≤ height) :
    WalkOk H (labelOf H root height ops) (capFlag ops) depth height (walkedOf H depth ops) := by
  intro j w hw
  have hj : j < ops.length := by
    have := (List.getElem?_eq_some_iff.mp hw).1
    rwa [walkedOf, List.length_mapIdx] at this
  have ho : ops[j]? = some ops[j] := List.getElem?_eq_getElem hj
  rw [getElem?_walkedOf ho] at hw
  cases hw
  have hmem : ops[j] ∈ ops := List.getElem_mem hj
  rcases h.tieAt_cases depth ho with ⟨rfl, ht⟩ | ⟨i, p, rfl, hp, hpq, ht⟩ |
    ⟨i, p, s, rfl, hp, hparts, hs, ht⟩ | ⟨i, p, rfl, hp, hlt, ht⟩
  · rw [walkedAt, ht]
    obtain ⟨h1, h2⟩ := h.walkedBy_ok hd hmem .first
      (ownerAt depth (ops.map (·.leafIndex)) (Tie.first.hashed depth) 0)
    refine ⟨h.lt _ hmem, h1, h2, ?_⟩
    show Walked.TieOk _ _ depth _ 0 _ Tie.first
    rw [Walked.TieOk]
    exact ⟨rfl, h.reaches hd hmem _ rfl⟩
  · rw [walkedAt, ht]
    obtain ⟨h1, h2⟩ := h.walkedBy_ok hd hmem .same
      (ownerAt depth (ops.map (·.leafIndex)) (Tie.same.hashed depth) (i + 1))
    refine ⟨h.lt _ hmem, h1, h2, ?_⟩
    show Walked.TieOk _ _ depth _ (i + 1) _ Tie.same
    rw [Walked.TieOk]
    refine ⟨_, getElem?_walkedOf hp, hpq, ?_⟩
    rw [walkedAt, walkedBy_nodes_getD _ _ _ (Nat.zero_le _),
      walkedBy_nodes_getD _ _ _ (Nat.zero_le _), ownAt, ownAt,
      (h.agree p (List.mem_of_getElem? hp) _ hmem).1 hpq]
  · have hds : depth - 1 - (depth - 1 - s) = s := by omega
    have hhs : (Tie.level (depth - 1 - s)).hashed depth = s := hds
    obtain ⟨a, ha, hlt, hto, hpa⟩ := h.owner hp ho hs hparts
    rw [walkedAt, ht, hhs]
    obtain ⟨h1, h2⟩ := h.walkedBy_ok hd hmem (.level (depth - 1 - s))
      (ownerAt depth (ops.map (·.leafIndex)) s (i + 1))
    refine ⟨h.lt _ hmem, h1, h2, ?_⟩
    show Walked.TieOk _ _ depth _ (i + 1) _ (Tie.level (depth - 1 - s))
    rw [Walked.TieOk, hds]
    refine ⟨by omega, _, _, getElem?_walkedOf hp, hparts, hlt, getElem?_walkedOf ha, hto, hpa, ?_⟩
    have hsh : s < height := Nat.lt_of_lt_of_le hs hd
    show (walkedAt H depth (ops.map (·.leafIndex))
        (ownerAt depth (ops.map (·.leafIndex)) s (i + 1)) a).siblings.getD s default =
      (walkedBy H depth (.level (depth - 1 - s))
        (ownerAt depth (ops.map (·.leafIndex)) s (i + 1)) ops[i + 1]).nodes.getD s default
    rw [walkedAt, walkedBy_siblings_getD _ _ _ hto, walkedBy_nodes_getD _ _ _ hhs.ge]
    exact ((h.agree a (List.mem_of_getElem? ha) _ hmem).tie hsh hpa.1 hpa.ne).2
  · rw [walkedAt, ht]
    obtain ⟨h1, h2⟩ := h.walkedBy_ok hd hmem .cap
      (ownerAt depth (ops.map (·.leafIndex)) (Tie.cap.hashed depth) (i + 1))
    refine ⟨h.lt _ hmem, h1, h2, ?_⟩
    show Walked.TieOk _ _ depth _ (i + 1) _ Tie.cap
    rw [Walked.TieOk]
    exact ⟨⟨_, getElem?_walkedOf hp, hlt⟩, h.reaches hd hmem _ rfl⟩

/-- A path hashed whole is rebuilt: its own siblings below the cap, then the honest cap's. -/
private theorem path_reach (hd : depth ≤ height) {o : Opening} (ho : o ∈ ops) :
    o.path.take depth ++ capPath (labelOf H root height ops) depth height o.leafIndex = o.path := by
  have hlen : (o.path.take depth).length = depth := by
    rw [List.length_take, h.length o ho]
    exact Nat.min_eq_left hd
  refine ext_getD (n := height) ?_ (h.length o ho) fun k hk ↦ ?_
  · rw [List.length_append, hlen, capPath, List.length_map, List.length_range]
    omega
  · rcases Nat.lt_or_ge k depth with hlt | hge
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
        ← List.getD_eq_getElem?_getD]
      exact getD_take hlt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, capPath,
        List.getElem?_map, List.getElem?_range (by omega), Option.map_some, Option.getD_some,
        show depth + (k - depth) = k by omega]
      exact labelOf_sibling h.agree ho hk

/-- One step of the walk rebuilds the path's opening from the openings before it. -/
private theorem fullStep_walkedAt (hd : depth ≤ height) {n : ℕ} {o : Opening}
    (ho : ops[n]? = some o) :
    fullStep (labelOf H root height ops) depth height (walkedOf H depth ops) (ops.take n)
      (walkedAt H depth (ops.map (·.leafIndex)) n o) = o := by
  have hmem : o ∈ ops := List.mem_of_getElem? ho
  rcases h.tieAt_cases depth ho with ⟨rfl, ht⟩ | ⟨i, p, rfl, hp, hpq, ht⟩ |
    ⟨i, p, s, rfl, hp, hparts, hs, ht⟩ | ⟨i, p, rfl, hp, hlt, ht⟩
  · rw [walkedAt, ht, fullStep]
    show fullStepAt _ depth height _ _ _ Tie.first = o
    rw [fullStepAt]
    exact opening_eq rfl rfl (h.path_reach hd hmem)
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    rw [walkedAt, ht, fullStep]
    show fullStepAt _ depth height _ _ _ Tie.same = o
    rw [fullStepAt, List.take_succ_eq_append_getElem hi, List.getLastD_eq_getLast?,
      List.getLast?_concat, Option.getD_some]
    have hag := h.agree _ (List.getElem_mem hi) o hmem
    exact opening_eq hpq (hag.1 hpq) (ext_getD (h.length _ (List.getElem_mem hi))
      (h.length o hmem) fun k hk ↦ hag.path_eq hk (by rw [hpq]))
  · have hds : depth - 1 - (depth - 1 - s) = s := by omega
    have hhs : (Tie.level (depth - 1 - s)).hashed depth = s := hds
    obtain ⟨a, ha, hlt, hto, hpa⟩ := h.owner hp ho hs hparts
    have hma : a ∈ ops := List.mem_of_getElem? ha
    have hsh : s < height := Nat.lt_of_lt_of_le hs hd
    have hag := h.agree a hma o hmem
    rw [walkedAt, ht, hhs, fullStep]
    show fullStepAt _ depth height _ _ _ (Tie.level (depth - 1 - s)) = o
    rw [fullStepAt, hds]
    refine opening_eq rfl rfl ?_
    show o.path.take ((Tie.level (depth - 1 - s)).hashed depth) ++
      ((walkedOf H depth ops).getD (ownerAt depth (ops.map (·.leafIndex)) s (i + 1))
        default).nodes.getD s default ::
      ((ops.take (i + 1)).getD (ownerAt depth (ops.map (·.leafIndex)) s (i + 1))
        default).path.drop (s + 1) = o.path
    have hlen : (o.path.take s).length = s := by
      rw [List.length_take, h.length o hmem]
      exact Nat.min_eq_left hsh.le
    have hwd : (walkedOf H depth ops).getD (ownerAt depth (ops.map (·.leafIndex)) s (i + 1))
        default = walkedAt H depth (ops.map (·.leafIndex))
          (ownerAt depth (ops.map (·.leafIndex)) s (i + 1)) a := by
      rw [List.getD_eq_getElem?_getD, getElem?_walkedOf ha, Option.getD_some]
    have htk : (ops.take (i + 1)).getD (ownerAt depth (ops.map (·.leafIndex)) s (i + 1))
        default = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt, ha, Option.getD_some]
    rw [hhs, hwd, htk, walkedAt, walkedBy_nodes_getD _ _ _ hto.le]
    refine ext_getD (n := height) ?_ (h.length o hmem) fun k hk ↦ ?_
    · rw [List.length_append, List.length_cons, List.length_drop, hlen, h.length a hma]
      omega
    · rw [getD_splice hlen]
      split
      · next hlt' => exact getD_take hlt'
      · split
        · next e => rw [e]; exact (hag.tie hsh hpa.1 hpa.ne).1.symm
        · exact hag.path_eq hk (div_pow_of_le (show s + 1 ≤ k by omega) hpa.1)
  · rw [walkedAt, ht, fullStep]
    show fullStepAt _ depth height _ _ _ Tie.cap = o
    rw [fullStepAt]
    exact opening_eq rfl rfl (h.path_reach hd hmem)

/-- **The openings rebuilt from the honest walk are the phase's.** -/
theorem fullOpenings_walkedOf (hd : depth ≤ height) :
    fullOpenings (labelOf H root height ops) depth height (walkedOf H depth ops) = ops := by
  have key : ∀ n, n ≤ ops.length →
      fullUpTo (labelOf H root height ops) depth height (walkedOf H depth ops) n = ops.take n := by
    intro n
    induction n with
    | zero => exact fun _ ↦ rfl
    | succ n ih =>
      intro hn
      have ho : ops[n]? = some ops[n] := List.getElem?_eq_getElem hn
      rw [fullUpTo, ih (Nat.le_of_succ_le hn), List.getD_eq_getElem?_getD, getElem?_walkedOf ho,
        Option.getD_some, h.fullStep_walkedAt hd ho, List.take_succ_eq_append_getElem hn]
  rw [fullOpenings, walkedOf, List.length_mapIdx, ← walkedOf, key _ le_rfl, List.take_length]

end Walk

end Honest

end LeanPcs

end
