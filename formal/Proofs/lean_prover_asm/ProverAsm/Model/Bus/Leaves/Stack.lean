module

public import Spec.Prover.Bus
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# The stack of a side's blocks

`stackOffsets ks` places blocks of log-sizes `ks` end to end along `blockOrder ks` (the stable sort
by size, larger first; `stackOffsets_order`), so block `b` holds the cells
`off b ..< off b + 2^k_b`: the blocks lie in `0 ..< Σ 2^k` (`off_add_le_total`), every cell of it
in exactly one (`stack_cover`, `stack_disjoint`), each block aligned to its size (`stack_dvd`),
and the blocks of size `2^t` or more before the smaller ones, up to a multiple `A` of `2^t`
(`stack_split`).

The order lemmas (`mergeSort_range_stackLe`, the fold of the offsets) follow
`LeanVM.Protocol.EndToEnd.Front.LayoutStack` (package `lean_vm`, not a dependency of this one).
-/

@[expose] public section

namespace ProverAsm.Model.Bus.Leaves

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover List

theorem eq_of_pair_sublist {L : List ℕ} (hL : L.Nodup) {a b : ℕ} (h1 : [a, b] <+ L)
    (h2 : [b, a] <+ L) : a = b := by
  have key : ∀ {x y}, [x, y] <+ L → x ≠ y → L.idxOf x < L.idxOf y := by
    intro x y h hxy
    obtain ⟨r1, r2, rfl, hx, hy⟩ := List.cons_sublist_iff.mp h
    have hy' : y ∈ r2 := List.singleton_sublist.mp hy
    have hy1 : y ∉ r1 := fun hy1 ↦ List.disjoint_of_nodup_append hL hy1 hy'
    rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hy1]
    have := List.idxOf_lt_length_of_mem hx
    omega
  by_contra hab
  have := key h1 hab
  have := key h2 (Ne.symm hab)
  omega

theorem pair_sublist_range {n a b : ℕ} (hab : a < b) (hb : b < n) : [a, b] <+ List.range n := by
  have : List.range n = List.range (a + 1) ++ (List.range (n - (a + 1))).map fun x ↦ a + 1 + x := by
    rw [← List.range_add]; congr 1; omega
  rw [this, show [a, b] = [a] ++ [b] from rfl]
  refine List.Sublist.append ?_ ?_
  · exact List.singleton_sublist.mpr (List.mem_range.mpr (by omega))
  · exact List.singleton_sublist.mpr
      (List.mem_map.mpr ⟨b - (a + 1), List.mem_range.mpr (by omega), by omega⟩)

/-- `stackOffsets`' comparator. -/
def stackLe (size : ℕ → ℕ) (i j : ℕ) : Bool :=
  decide (size j < size i) || (decide (size i = size j) && decide (i ≤ j))

/-- Breaking ties by index is the stability of `mergeSort`. -/
theorem mergeSort_range_stackLe (size : ℕ → ℕ) (n : ℕ) :
    (List.range n).mergeSort (stackLe size) =
      (List.range n).mergeSort fun i j ↦ decide (size j ≤ size i) := by
  have trans1 : ∀ a b c, stackLe size a b → stackLe size b c → stackLe size a c := by
    intro a b c; simp only [stackLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  have total1 : ∀ a b, stackLe size a b || stackLe size b a := by
    intro a b; simp only [stackLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  have trans2 : ∀ a b c : ℕ, decide (size b ≤ size a) → decide (size c ≤ size b) →
      decide (size c ≤ size a) := by
    intro a b c; simp only [decide_eq_true_eq]; omega
  have total2 : ∀ a b : ℕ, decide (size b ≤ size a) || decide (size a ≤ size b) := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  apply List.Perm.eq_of_pairwise (le := fun a b ↦ stackLe size a b = true)
  · intro a b _ _ h1 h2
    simp only [stackLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    omega
  · exact List.pairwise_mergeSort trans1 total1 _
  · have hs := List.pairwise_mergeSort trans2 total2 (List.range n)
    have hnd : ((List.range n).mergeSort fun i j ↦ decide (size j ≤ size i)).Nodup :=
      (List.mergeSort_perm _ _).nodup_iff.mpr List.nodup_range
    rw [List.pairwise_iff_forall_sublist] at hs ⊢
    intro a b hab
    have hle := hs hab
    simp only [decide_eq_true_eq] at hle
    simp only [stackLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    by_cases hlt : size b < size a
    · exact Or.inl hlt
    · refine Or.inr ⟨by omega, ?_⟩
      by_contra hba
      have hmem := fun x (hx : x ∈ [a, b]) ↦
        (List.mergeSort_perm (List.range n) _).mem_iff.mp (hab.subset hx)
      have hb := List.mem_range.mp (hmem a (by simp))
      have h2 := List.pair_sublist_mergeSort trans2 total2 (by simp only [decide_eq_true_eq]; omega)
        (pair_sublist_range (n := n) (show b < a by omega) hb)
      have := eq_of_pair_sublist hnd hab h2
      omega
  · exact (List.mergeSort_perm _ _).trans (List.mergeSort_perm _ _).symm

/-- The step of `stackOffsets`' fold. -/
def placeStep (w : ℕ → ℕ) (acc : List ℕ × ℕ) (i : ℕ) : List ℕ × ℕ :=
  (acc.1.set i acc.2, acc.2 + w i)

theorem placeFold_snd (w : ℕ → ℕ) (l : List ℕ) (acc : List ℕ × ℕ) :
    (l.foldl (placeStep w) acc).2 = acc.2 + (l.map w).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih => simp [ih, placeStep]; omega

theorem placeFold_getElem?_of_not_mem (w : ℕ → ℕ) (l : List ℕ) (acc : List ℕ × ℕ) (i : ℕ)
    (hi : i ∉ l) : (l.foldl (placeStep w) acc).1[i]? = acc.1[i]? := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, not_or] at hi
    simp only [List.foldl_cons]
    rw [ih _ hi.2]
    simp [placeStep, Ne.symm hi.1]

theorem placeFold_getElem? (w : ℕ → ℕ) (l : List ℕ) (hl : l.Nodup) (acc : List ℕ × ℕ)
    (hlt : ∀ i ∈ l, i < acc.1.length) (k : ℕ) (hk : k < l.length) :
    (l.foldl (placeStep w) acc).1[l[k]]? = some (acc.2 + ((l.take k).map w).sum) := by
  induction l generalizing acc k with
  | nil => simp at hk
  | cons a l ih =>
    simp only [List.foldl_cons]
    rcases k with _ | k
    · simp only [List.getElem_cons_zero, List.take_zero, List.map_nil, List.sum_nil, add_zero]
      rw [placeFold_getElem?_of_not_mem _ _ _ _ (List.nodup_cons.mp hl).1]
      simp [placeStep, hlt a (by simp)]
    · simp only [List.getElem_cons_succ, List.take_succ_cons, List.map_cons, List.sum_cons]
      rw [ih (List.nodup_cons.mp hl).2 _
        (fun i hi ↦ by simpa [placeStep] using hlt i (by simp [hi]))
        k (by simpa using hk)]
      simp [placeStep, add_assoc]

/-! ## The order and the prefix sums -/

variable (ks : List ℕ)

/-- Block `b`'s log-size. -/
abbrev kOf (b : ℕ) : ℕ := ks.getD b 0

/-- Block `b`'s offset. -/
def off (b : ℕ) : ℕ := (stackOffsets ks).1.getD b 0

/-- The sizes of the first `r` blocks of the order. -/
def pre (r : ℕ) : ℕ := (((blockOrder ks).take r).map fun i ↦ 2 ^ kOf ks i).sum

/-- The blocks' total size. -/
def total : ℕ := (ks.map (2 ^ ·)).sum

theorem blockOrder_perm : (blockOrder ks).Perm (List.range ks.length) := List.mergeSort_perm _ _

theorem length_blockOrder : (blockOrder ks).length = ks.length := by
  rw [(blockOrder_perm ks).length_eq, List.length_range]

theorem blockOrder_nodup : (blockOrder ks).Nodup := (blockOrder_perm ks).nodup_iff.mpr List.nodup_range

theorem blockOrder_lt {i : ℕ} (hi : i ∈ blockOrder ks) : i < ks.length :=
  List.mem_range.mp ((blockOrder_perm ks).subset hi)

/-- Along the order, sizes do not increase. -/
theorem blockOrder_sorted {r r' : ℕ} (h : r < r') (hr' : r' < (blockOrder ks).length) :
    kOf ks (blockOrder ks)[r'] ≤ kOf ks (blockOrder ks)[r] := by
  have trans2 : ∀ a b c : ℕ, decide (ks.getD b 0 ≤ ks.getD a 0) →
      decide (ks.getD c 0 ≤ ks.getD b 0) → decide (ks.getD c 0 ≤ ks.getD a 0) := by
    intro a b c; simp only [decide_eq_true_eq]; omega
  have total2 : ∀ a b : ℕ, decide (ks.getD b 0 ≤ ks.getD a 0) || decide (ks.getD a 0 ≤ ks.getD b 0) := by
    intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
  have hs := List.pairwise_mergeSort trans2 total2 (List.range ks.length)
  have := List.pairwise_iff_getElem.mp hs r r' (lt_trans h hr') hr' h
  simp only [decide_eq_true_eq] at this
  exact this

/-- `stackOffsets`' order is `blockOrder`, its offsets the prefix sums along it. -/
theorem off_blockOrder (r : ℕ) (hr : r < ks.length) :
    off ks ((blockOrder ks)[r]'(by rw [length_blockOrder]; exact hr)) = pre ks r := by
  have e : ((List.range ks.length).mergeSort fun i j ↦
      decide (ks.getD j 0 < ks.getD i 0) || (decide (ks.getD i 0 = ks.getD j 0) && decide (i ≤ j))) =
      blockOrder ks := mergeSort_range_stackLe (fun i ↦ ks.getD i 0) _
  unfold off pre stackOffsets
  dsimp only
  rw [e]
  have h := placeFold_getElem? (fun i ↦ 2 ^ kOf ks i) (blockOrder ks) (blockOrder_nodup ks)
    (List.replicate ks.length 0, 0) (fun i hi ↦ by simpa using blockOrder_lt ks hi) r
    (by rw [length_blockOrder]; exact hr)
  rw [List.getD_eq_getElem?_getD]
  show ((blockOrder ks).foldl (placeStep fun i ↦ 2 ^ kOf ks i)
    (List.replicate ks.length 0, 0)).1[(blockOrder ks)[r]'(by rw [length_blockOrder]; exact hr)]?.getD 0 = _
  rw [h]
  simp

theorem pre_succ (r : ℕ) (hr : r < ks.length) :
    pre ks (r + 1) = pre ks r + 2 ^ kOf ks ((blockOrder ks)[r]'(by rw [length_blockOrder]; exact hr)) := by
  unfold pre
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [length_blockOrder]; exact hr),
    Option.toList_some, List.map_append, List.sum_append]
  simp

theorem pre_mono {r r' : ℕ} (h : r ≤ r') : pre ks r ≤ pre ks r' := by
  unfold pre
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.map_append, List.sum_append]
  omega

theorem pre_length : pre ks ks.length = total ks := by
  unfold pre total
  rw [← length_blockOrder, List.take_length]
  have := ((blockOrder_perm ks).map fun i ↦ 2 ^ kOf ks i).sum_eq
  rw [this]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [kOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h1)]

/-- Every block is the `r`-th of the order for some `r`. -/
theorem exists_rank {b : ℕ} (hb : b < ks.length) :
    ∃ r, ∃ hr : r < ks.length, (blockOrder ks)[r]'(by rw [length_blockOrder]; exact hr) = b := by
  have hm : b ∈ blockOrder ks := (blockOrder_perm ks).mem_iff.mpr (List.mem_range.mpr hb)
  obtain ⟨r, hr, he⟩ := List.getElem_of_mem hm
  exact ⟨r, by rw [length_blockOrder] at hr; exact hr, he⟩

/-! ## The facts -/

theorem off_add_le_total {b : ℕ} (hb : b < ks.length) : off ks b + 2 ^ kOf ks b ≤ total ks := by
  obtain ⟨r, hr, rfl⟩ := exists_rank ks hb
  rw [off_blockOrder ks r hr, ← pre_succ ks r hr, ← pre_length]
  exact pre_mono ks (by omega)

/-- **Every cell of the stack is in a block.** -/
theorem stack_cover {p : ℕ} (hp : p < total ks) :
    ∃ b < ks.length, off ks b ≤ p ∧ p < off ks b + 2 ^ kOf ks b := by
  rw [← pre_length] at hp
  have hex : ∃ r, p < pre ks (r + 1) ∧ r < ks.length := by
    refine ⟨ks.length - 1, ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos ks.length with h | h
      · rw [h] at hp; simp [pre] at hp
      · rw [Nat.sub_add_cancel h]; exact hp
    · rcases Nat.eq_zero_or_pos ks.length with h | h
      · rw [h] at hp; simp [pre] at hp
      · omega
  classical
  let r := Nat.find hex
  have ⟨h1, h2⟩ := Nat.find_spec hex
  have hlo : pre ks r ≤ p := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h]; simp [pre]
    · have := Nat.find_min hex (show r - 1 < r by omega)
      rw [Nat.sub_add_cancel h] at this
      by_contra hc
      exact this ⟨by omega, by omega⟩
  refine ⟨(blockOrder ks)[r]'(by rw [length_blockOrder]; exact h2), blockOrder_lt ks (List.getElem_mem _), ?_⟩
  rw [off_blockOrder ks r h2]
  rw [pre_succ ks r h2] at h1
  exact ⟨hlo, h1⟩

/-- **The blocks are disjoint.** -/
theorem stack_disjoint {b c p : ℕ} (hb : b < ks.length) (hc : c < ks.length)
    (h1 : off ks b ≤ p ∧ p < off ks b + 2 ^ kOf ks b) (h2 : off ks c ≤ p ∧ p < off ks c + 2 ^ kOf ks c) :
    b = c := by
  obtain ⟨r, hr, rfl⟩ := exists_rank ks hb
  obtain ⟨r', hr', rfl⟩ := exists_rank ks hc
  rw [off_blockOrder ks r hr, ← pre_succ ks r hr] at h1
  rw [off_blockOrder ks r' hr', ← pre_succ ks r' hr'] at h2
  rcases Nat.lt_trichotomy r r' with h | h | h
  · have := pre_mono ks (show r + 1 ≤ r' by omega); omega
  · subst h; rfl
  · have := pre_mono ks (show r' + 1 ≤ r by omega); omega

theorem dvd_sum_of {d : ℕ} : ∀ (l : List ℕ), (∀ x ∈ l, d ∣ x) → d ∣ l.sum
  | [], _ => by simp
  | x :: l, h => by
    rw [List.sum_cons]
    exact Nat.dvd_add (h x (by simp)) (dvd_sum_of l fun y hy ↦ h y (by simp [hy]))

/-- The sizes of the first `r` blocks of the order are multiples of any size from the `r`-th on. -/
theorem dvd_pre {r : ℕ} (hr : r ≤ ks.length) (t : ℕ)
    (ht : ∀ j (hj : j < r), t ≤ kOf ks ((blockOrder ks)[j]'(by rw [length_blockOrder]; omega))) :
    2 ^ t ∣ pre ks r := by
  unfold pre
  apply dvd_sum_of
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
  simp only [List.length_take, List.getElem_take] at hj ⊢
  exact Nat.pow_dvd_pow 2 (ht j (by omega))

/-- **Each block is aligned to its size.** -/
theorem stack_dvd {b : ℕ} (hb : b < ks.length) : 2 ^ kOf ks b ∣ off ks b := by
  obtain ⟨r, hr, rfl⟩ := exists_rank ks hb
  rw [off_blockOrder ks r hr]
  exact dvd_pre ks (by omega) _ fun j hj ↦ blockOrder_sorted ks hj (by rw [length_blockOrder]; exact hr)

/-- **The large blocks come first**: up to a multiple `A` of `2^t`, the smaller ones from `A` on,
`A` the first smaller one's offset or the total. -/
theorem stack_split (t : ℕ) :
    ∃ A, 2 ^ t ∣ A ∧ A ≤ total ks ∧
      (∀ b < ks.length, t ≤ kOf ks b → off ks b + 2 ^ kOf ks b ≤ A) ∧
      (∀ b < ks.length, kOf ks b < t → A ≤ off ks b) ∧
      (A = total ks ∨ ∃ b < ks.length, kOf ks b < t ∧ off ks b = A) := by
  classical
  have hex : ∃ m, m = ks.length ∨ ∃ hm : m < ks.length,
      kOf ks ((blockOrder ks)[m]'(by rw [length_blockOrder]; exact hm)) < t := ⟨_, Or.inl rfl⟩
  let m := Nat.find hex
  have hspec := Nat.find_spec hex
  have hmle : m ≤ ks.length := by
    rcases hspec with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  have hbig : ∀ j (hj : j < m), t ≤ kOf ks ((blockOrder ks)[j]'(by rw [length_blockOrder]; omega)) := by
    intro j hj
    by_contra hc
    exact Nat.find_min hex hj (Or.inr ⟨by omega, by omega⟩)
  have hsmall : ∀ j (hj : j < ks.length), m ≤ j →
      kOf ks ((blockOrder ks)[j]'(by rw [length_blockOrder]; exact hj)) < t := by
    intro j hj hmj
    rcases hspec with h | ⟨hm, hk⟩
    · omega
    · rcases Nat.eq_or_lt_of_le hmj with e | e
      · subst e; exact hk
      · exact lt_of_le_of_lt (blockOrder_sorted ks e (by rw [length_blockOrder]; exact hj)) hk
  refine ⟨pre ks m, dvd_pre ks hmle t hbig, pre_length ks ▸ pre_mono ks hmle, ?_, ?_, ?_⟩
  · intro b hb hk
    obtain ⟨r, hr, rfl⟩ := exists_rank ks hb
    rw [off_blockOrder ks r hr, ← pre_succ ks r hr]
    apply pre_mono
    by_contra hc
    exact absurd (hsmall r hr (by omega)) (by omega)
  · intro b hb hk
    obtain ⟨r, hr, rfl⟩ := exists_rank ks hb
    rw [off_blockOrder ks r hr]
    apply pre_mono
    by_contra hc
    exact absurd (hbig r (by omega)) (by omega)
  · rcases hspec with h | ⟨hm, hk⟩
    · left; show pre ks (Nat.find hex) = total ks; rw [h, pre_length]
    · right
      exact ⟨_, blockOrder_lt ks (List.getElem_mem _), hk, off_blockOrder ks m hm⟩

end ProverAsm.Model.Bus.Leaves

end
