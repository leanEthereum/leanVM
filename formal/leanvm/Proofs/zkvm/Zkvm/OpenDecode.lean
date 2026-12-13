/-
  Zkvm.OpenDecode

  From one opening per query, the openings agreeing where they meet, back to the pruned bytes the
  verifier reads.
-/

module

public import Snark.Rom.OpenPruned
import Snark.Sponge.KeccakHash

/-!
# The pruned bytes of a phase of openings

A phase holds one opening per query, each with its own leaf and path (`openOneWithHash` accepts
each). The proof's bytes hold each node once. `prunedOfOpenings` writes them: the tree's nodes are
labelled from the openings (`labelOf`: a node's two children as the first opening through it gives
them; `leafOf`), and the bytes are the labelling's (`prunedBytes`). The verifier reads them back
where the openings agree: two openings at one position have one leaf, and two openings through one
node have the same two children under it.

* `PairAgrees`, **`PhaseAgrees`**: the agreement, of two openings and of a phase;
  `pairAgrees_of_tie` gives it of two openings tied at the level where they part, and
  `phaseAgrees_of_chain` of a phase from the neighbours of its openings sorted by position;
* **`openWithHash_prunedOfOpenings`**: on a phase that agrees, `openWithHash` reads the bytes from
  the back and returns the phase's openings.
-/
@[expose] public section

namespace LeanVM.Protocol.Compile

open Common.KeccakHash Snark.KeccakHash Common Common.Parameters Common.Transcript Iop Snark Snark.Rom
open Snark.Prover (sibling)

variable (H : Bytes → Digest256)

/-! ## An opening's climb, a level at a time -/

/-- An opening's own node at level `k`: its leaf's digest, then each parent's. -/
def ownAt (o : Opening) : ℕ → Digest256
  | 0 => H (o.leaf.flatMap K.toBytes)
  | k + 1 =>
    if o.leafIndex / 2 ^ k % 2 = 0 then
      H (digestBytes (ownAt o k) ++ digestBytes (o.path.getD k default))
    else H (digestBytes (o.path.getD k default) ++ digestBytes (ownAt o k))

/-- The left child of an opening's node at level `k + 1`: its own node or its sibling. -/
def leftAt (o : Opening) (k : ℕ) : Digest256 :=
  if o.leafIndex / 2 ^ k % 2 = 0 then ownAt H o k else o.path.getD k default

/-- The right child of an opening's node at level `k + 1`. -/
def rightAt (o : Opening) (k : ℕ) : Digest256 :=
  if o.leafIndex / 2 ^ k % 2 = 0 then o.path.getD k default else ownAt H o k

/-- The bytes an opening's climb hashes at level `k`. -/
def inputAt (o : Opening) (k : ℕ) : Bytes :=
  digestBytes (leftAt H o k) ++ digestBytes (rightAt H o k)

theorem ownAt_succ (o : Opening) (k : ℕ) : ownAt H o (k + 1) = H (inputAt H o k) := by
  unfold inputAt leftAt rightAt
  rw [ownAt]
  split <;> rfl

/-- The climb from an opening's node at level `j` reaches its top node. -/
private theorem climb_ownAt (o : Opening) : ∀ (ss : List Digest256) (j : ℕ), j ≤ o.path.length →
    o.path.drop j = ss →
    climbWithHash (m := Id) H (ownAt H o j) (o.leafIndex / 2 ^ j) ss = ownAt H o o.path.length
  | [], j, hj, hd => by
    have : o.path.length ≤ j := List.drop_eq_nil_iff.mp hd
    rw [show j = o.path.length by omega]
    rfl
  | s :: ss, j, hj, hd => by
    have hlt : j < o.path.length := by
      by_contra hn
      rw [List.drop_eq_nil_iff.mpr (by omega)] at hd
      cases hd
    have hs : o.path.getD j default = s := by
      have h0 : o.path[j]? = some s := by
        have := congrArg (·[0]?) hd
        simpa [List.getElem?_drop] using this
      rw [List.getD_eq_getElem?_getD, h0, Option.getD_some]
    have hd' : o.path.drop (j + 1) = ss := by
      rw [← List.drop_drop, hd]
      rfl
    have ih := climb_ownAt o ss (j + 1) hlt hd'
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at ih
    rw [climbWithHash]
    split
    · next he => rw [← ih, ownAt, ite_eq_left he, hs]; rfl
    · next he => rw [← ih, ownAt, ite_eq_right he, hs]; rfl

/-- An opening the check accepts has the shape, and its top node is the root. -/
theorem ownAt_of_openOne {root : Digest256} {height width : ℕ} {o : Opening}
    (h : openOneWithHash (m := Id) H root height width o.leafIndex o = true) :
    o.leaf.length = width ∧ o.path.length = height ∧ ownAt H o height = root := by
  obtain ⟨hw, hl, hc⟩ := (openOneWithHash_id_iff H).mp h
  refine ⟨hw, hl, ?_⟩
  have := climb_ownAt H o o.path 0 (Nat.zero_le _) rfl
  rw [pow_zero, Nat.div_one] at this
  rw [← hl, ← this]
  exact hc

/-! ## Agreement -/

/-- **Two openings of one tree agree**, up to `height` levels: at one position they have one leaf,
and under a node both climb through they have the same two children. -/
def PairAgrees (height : ℕ) (o o' : Opening) : Prop :=
  (o.leafIndex = o'.leafIndex → o.leaf = o'.leaf) ∧
    ∀ k < height, o.leafIndex / 2 ^ (k + 1) = o'.leafIndex / 2 ^ (k + 1) →
      leftAt H o k = leftAt H o' k ∧ rightAt H o k = rightAt H o' k

/-- **A phase's openings agree**: any two of them, along their paths. They give each position one
leaf and each node of the tree one digest, so they are the paths of one pruned opening. -/
def PhaseAgrees (phase : List Opening) : Prop :=
  ∀ o ∈ phase, ∀ o' ∈ phase, PairAgrees H o.path.length o o'

section Pair

variable {H} {height : ℕ}

theorem PairAgrees.refl (o : Opening) : PairAgrees H height o o :=
  ⟨fun _ ↦ rfl, fun _ _ _ ↦ ⟨rfl, rfl⟩⟩

theorem PairAgrees.symm {o o' : Opening} (h : PairAgrees H height o o') :
    PairAgrees H height o' o :=
  ⟨fun e ↦ (h.1 e.symm).symm, fun k hk e ↦
    ⟨(h.2 k hk e.symm).1.symm, (h.2 k hk e.symm).2.symm⟩⟩

/-- Agreement passes through an opening at a position between the two. -/
theorem PairAgrees.trans {a b c : Opening} (hab : a.leafIndex ≤ b.leafIndex)
    (hbc : b.leafIndex ≤ c.leafIndex) (h1 : PairAgrees H height a b)
    (h2 : PairAgrees H height b c) : PairAgrees H height a c := by
  refine ⟨fun e ↦ (h1.1 (by omega)).trans (h2.1 (by omega)), fun k hk e ↦ ?_⟩
  have hb1 := Nat.div_le_div_right (c := 2 ^ (k + 1)) hab
  have hb2 := Nat.div_le_div_right (c := 2 ^ (k + 1)) hbc
  obtain ⟨l1, r1⟩ := h1.2 k hk (by omega)
  obtain ⟨l2, r2⟩ := h2.2 k hk (by omega)
  exact ⟨l1.trans l2, r1.trans r2⟩

/-- Two numbers equal above bit `j` are equal above every bit `k ≥ j`. -/
theorem div_pow_of_le {a b j k : ℕ} (hjk : j ≤ k) (h : a / 2 ^ j = b / 2 ^ j) :
    a / 2 ^ k = b / 2 ^ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

/-- **Two openings tied where they part agree.** They part at level `t`: one node above it, two at
it. There each one's sibling is the other's node, and above it they have the same siblings. -/
theorem pairAgrees_of_tie {t : ℕ} {o o' : Opening}
    (hpart : o.leafIndex / 2 ^ (t + 1) = o'.leafIndex / 2 ^ (t + 1))
    (hne : o.leafIndex / 2 ^ t ≠ o'.leafIndex / 2 ^ t)
    (hsib : o.path.getD t default = ownAt H o' t) (hsib' : o'.path.getD t default = ownAt H o t)
    (habove : ∀ k, t < k → k < height → o.path.getD k default = o'.path.getD k default) :
    PairAgrees H height o o' := by
  have hbit : ∀ k, t < k → o.leafIndex / 2 ^ k = o'.leafIndex / 2 ^ k := fun k hk ↦
    div_pow_of_le (show t + 1 ≤ k from hk) hpart
  have hat : leftAt H o t = leftAt H o' t ∧ rightAt H o t = rightAt H o' t := by
    have h2 : o.leafIndex / 2 ^ t / 2 = o'.leafIndex / 2 ^ t / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ]
      exact hpart
    unfold leftAt rightAt
    by_cases he : o.leafIndex / 2 ^ t % 2 = 0
    · have he' : ¬ o'.leafIndex / 2 ^ t % 2 = 0 := by omega
      simp only [he, he', ↓reduceIte]
      exact ⟨hsib'.symm, hsib⟩
    · have he' : o'.leafIndex / 2 ^ t % 2 = 0 := by omega
      simp only [he, he', ↓reduceIte]
      exact ⟨hsib, hsib'.symm⟩
  have hown : ∀ d, t + 1 + d ≤ height → ownAt H o (t + 1 + d) = ownAt H o' (t + 1 + d) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.add_zero, ownAt_succ, ownAt_succ, inputAt, inputAt, hat.1, hat.2]
    | succ d ih =>
      intro hd
      rw [← Nat.add_assoc, ownAt, ownAt, ih (by omega), hbit (t + 1 + d) (by omega),
        habove (t + 1 + d) (by omega) (by omega)]
  refine ⟨fun e ↦ absurd (by rw [e]) hne, fun k hk e ↦ ?_⟩
  rcases Nat.lt_trichotomy k t with hlt | heq | hgt
  · exact absurd (div_pow_of_le (show k + 1 ≤ t from hlt) e) hne
  · rw [heq]
    exact hat
  · obtain ⟨d, rfl⟩ : ∃ d, k = t + 1 + d := ⟨k - (t + 1), by omega⟩
    unfold leftAt rightAt
    rw [hown d (by omega), hbit (t + 1 + d) (by omega), habove (t + 1 + d) (by omega) hk]
    exact ⟨rfl, rfl⟩

/-- In a list sorted by position whose neighbours agree, any two openings agree. -/
theorem pairAgrees_of_chain : ∀ {l : List Opening},
    l.Pairwise (fun a b ↦ a.leafIndex ≤ b.leafIndex) → l.IsChain (PairAgrees H height) →
    ∀ o ∈ l, ∀ o' ∈ l, PairAgrees H height o o'
  | [], _, _ => by simp
  | [a], _, _ => by
    intro o ho o' ho'
    rw [List.mem_singleton.mp ho, List.mem_singleton.mp ho']
    exact PairAgrees.refl a
  | a :: b :: tl, hp, hc => by
    have hab : PairAgrees H height a b := (List.isChain_cons_cons.mp hc).1
    have ih := pairAgrees_of_chain (List.pairwise_cons.mp hp).2 (List.isChain_cons_cons.mp hc).2
    have hale : ∀ y ∈ b :: tl, a.leafIndex ≤ y.leafIndex := (List.pairwise_cons.mp hp).1
    have hble : ∀ y ∈ b :: tl, b.leafIndex ≤ y.leafIndex := fun y hy ↦ by
      rcases List.mem_cons.mp hy with hyb | hy
      · rw [hyb]
      · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 y hy
    have key : ∀ y ∈ b :: tl, PairAgrees H height a y := fun y hy ↦
      PairAgrees.trans (hale b List.mem_cons_self) (hble y hy) hab (ih b List.mem_cons_self y hy)
    intro x hx y hy
    rcases List.mem_cons.mp hx with hxa | hx <;> rcases List.mem_cons.mp hy with hya | hy
    · rw [hxa, hya]
      exact PairAgrees.refl a
    · rw [hxa]
      exact key y hy
    · rw [hya]
      exact (key x hx).symm
    · exact ih x hx y hy

/-- **A phase agrees where its openings are among a list sorted by position whose neighbours
agree**, its paths of `height` levels. -/
theorem phaseAgrees_of_chain {l phase : List Opening}
    (hsorted : l.Pairwise fun a b ↦ a.leafIndex ≤ b.leafIndex)
    (hchain : l.IsChain (PairAgrees H height)) (hmem : ∀ o ∈ phase, o ∈ l)
    (hlen : ∀ o ∈ phase, o.path.length = height) : PhaseAgrees H phase := fun o ho o' ho' ↦ by
  rw [hlen o ho]
  exact pairAgrees_of_chain hsorted hchain o (hmem o ho) o' (hmem o' ho')

end Pair

/-! ## The labelling -/

/-- The node `i` of level `k` as the openings give it: below the top, a child of the first opening
through its parent; from the top on, the root. -/
def labelOf (root : Digest256) (height : ℕ) (ops : List Opening) (k i : ℕ) : Digest256 :=
  if k < height then
    match ops.find? fun o ↦ o.leafIndex / 2 ^ (k + 1) = i / 2 with
    | some o => if i % 2 = 0 then leftAt H o k else rightAt H o k
    | none => default
  else root

/-- The leaf at position `q` as the openings give it: the first opening's there. -/
def leafOf (ops : List Opening) (q : ℕ) : List K :=
  ((ops.find? (·.leafIndex = q)).map (·.leaf)).getD []

/-- **The pruned bytes of a phase of openings**: of the labelling the openings give. -/
def prunedOfOpenings (root : Digest256) (height row : ℕ) (ops : List Opening) : Bytes :=
  prunedBytes (labelOf H root height ops) (leafOf ops) height row (ops.map (·.leafIndex))

/-! ## The labelling of openings that agree -/

section Agree

variable {H} {root : Digest256} {height : ℕ} {ops : List Opening}
  (hag : ∀ o ∈ ops, ∀ o' ∈ ops, PairAgrees H height o o')

include hag in
/-- The labelling at a child of an opening's node is that opening's. -/
private theorem labelOf_eq {o : Opening} (ho : o ∈ ops) {k i : ℕ} (hk : k < height)
    (hi : o.leafIndex / 2 ^ (k + 1) = i / 2) :
    labelOf H root height ops k i = if i % 2 = 0 then leftAt H o k else rightAt H o k := by
  unfold labelOf
  rw [ite_eq_left hk]
  split
  · next o' hf =>
    have ho' := List.mem_of_find?_eq_some hf
    have hi' : o'.leafIndex / 2 ^ (k + 1) = i / 2 := by simpa using List.find?_some hf
    obtain ⟨hl, hr⟩ := (hag o' ho' o ho).2 k hk (hi'.trans hi.symm)
    rw [hl, hr]
  · next hf => exact absurd (List.find?_eq_none.mp hf o ho) (by simpa using hi)

include hag in
private theorem labelOf_own {o : Opening} (ho : o ∈ ops) {k : ℕ} (hk : k < height) :
    labelOf H root height ops k (o.leafIndex / 2 ^ k) = ownAt H o k := by
  rw [labelOf_eq hag ho hk (by rw [pow_succ, Nat.div_div_eq_div_mul])]
  unfold leftAt rightAt
  split <;> rfl

include hag in
private theorem labelOf_sibling {o : Opening} (ho : o ∈ ops) {k : ℕ} (hk : k < height) :
    labelOf H root height ops k (sibling (o.leafIndex / 2 ^ k)) = o.path.getD k default := by
  have hs : ∀ a : ℕ, sibling a / 2 = a / 2 := fun a ↦ by unfold sibling; split <;> omega
  rw [labelOf_eq hag ho hk (by rw [hs, pow_succ, Nat.div_div_eq_div_mul])]
  unfold leftAt rightAt sibling
  generalize o.leafIndex / 2 ^ k = a
  by_cases he : a % 2 = 0
  · simp only [he, ↓reduceIte, show ¬(a + 1) % 2 = 0 by omega]
  · simp only [he, ↓reduceIte, show (a - 1) % 2 = 0 by omega]

include hag in
private theorem leafOf_eq {o : Opening} (ho : o ∈ ops) : leafOf ops o.leafIndex = o.leaf := by
  have key : ∀ r, ops.find? (·.leafIndex = o.leafIndex) = r →
      (r.map (·.leaf)).getD [] = o.leaf := by
    rintro (_ | o') hf
    · exact absurd (List.find?_eq_none.mp hf o ho) (by simp)
    · exact (hag o' (List.mem_of_find?_eq_some hf) o ho).1 (by simpa using List.find?_some hf)
  exact key _ rfl

end Agree

/-- **The pruned bytes of a phase of openings that agree are read back**: `openWithHash` accepts
them at the openings' positions and returns the openings, with the bytes before them. Each opening
passes the check of one opening at its position, and its leaf is `width - row` zeros then `row`
words. -/
theorem openWithHash_prunedOfOpenings {root : Digest256} {height width row : ℕ}
    {ops : List Opening} (rest : Bytes)
    (hok : ∀ o ∈ ops,
      openOneWithHash (m := Id) H root height (width - row + row) o.leafIndex o = true)
    (hleaf : ∀ o ∈ ops, ∃ words : List K, words.length = row ∧
      o.leaf = List.replicate (width - row) 0 ++ words)
    (hag : PhaseAgrees H ops) :
    openWithHash (m := Id) H root height width row (ops.map (·.leafIndex))
        (rest ++ prunedOfOpenings H root height row ops) = some (ops, rest) := by
  have hag' : ∀ o ∈ ops, ∀ o' ∈ ops, PairAgrees H height o o' := fun o ho o' ho' ↦ by
    have h := hag o ho o' ho'
    rwa [(ownAt_of_openOne H (hok o ho)).2.1] at h
  have hmem {q : ℕ} (hq : q ∈ ops.map (·.leafIndex)) : ∃ o ∈ ops, o.leafIndex = q :=
    List.mem_map.mp hq
  have htop (o : Opening) (ho : o ∈ ops) : ownAt H o height = root :=
    (ownAt_of_openOne H (hok o ho)).2.2
  have hown {o : Opening} (ho : o ∈ ops) (k : ℕ) (hk : k ≤ height) :
      labelOf H root height ops k (o.leafIndex / 2 ^ k) = ownAt H o k := by
    rcases Nat.lt_or_ge k height with hlt | hge
    · exact labelOf_own hag' ho hlt
    · obtain rfl : k = height := by omega
      rw [labelOf, ite_eq_right (Nat.lt_irrefl _), htop o ho]
  have hopen := openWithHash_pruned H (labelOf H root height ops) (leafOf ops) root height width
    row (ops.map (·.leafIndex)) rest
    (fun q hq ↦ by
      obtain ⟨o, ho, rfl⟩ := hmem hq
      rw [leafOf_eq hag' ho]
      exact hleaf o ho)
    (fun q hq ↦ by
      obtain ⟨o, ho, rfl⟩ := hmem hq
      have := hown ho 0 (Nat.zero_le _)
      rw [pow_zero, Nat.div_one] at this
      rw [this, leafOf_eq hag' ho]
      rfl)
    (fun k hk q hq ↦ by
      obtain ⟨o, ho, rfl⟩ := hmem hq
      have hi : o.leafIndex / 2 ^ (k + 1) = 2 * (o.leafIndex / 2 ^ (k + 1)) / 2 := by omega
      have hi' : o.leafIndex / 2 ^ (k + 1) = (2 * (o.leafIndex / 2 ^ (k + 1)) + 1) / 2 := by omega
      rw [hown ho (k + 1) hk, ownAt_succ, inputAt, labelOf_eq hag' ho hk hi,
        labelOf_eq hag' ho hk hi', ite_eq_left (by omega), ite_eq_right (by omega)])
    (fun q hq ↦ by rw [labelOf, ite_eq_right (Nat.lt_irrefl _)])
  rw [prunedOfOpenings, hopen, List.map_map]
  refine congrArg some (Prod.ext ?_ rfl)
  conv_rhs => rw [← List.map_id ops]
  refine List.map_congr_left fun o ho ↦ ?_
  obtain ⟨-, hlen, -⟩ := ownAt_of_openOne H (hok o ho)
  have hpath : pathAt (labelOf H root height ops) height o.leafIndex = o.path := by
    refine List.ext_getElem (by simp [pathAt, hlen]) fun k h1 h2 ↦ ?_
    have hk : k < height := by simpa [pathAt] using h1
    simp only [pathAt, List.getElem_map, List.getElem_range]
    rw [labelOf_sibling hag' ho hk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
      Option.getD_some]
  show (⟨o.leafIndex, leafOf ops o.leafIndex, _⟩ : Opening) = o
  rw [leafOf_eq hag' ho, hpath]

end LeanVM.Protocol.Compile

end
