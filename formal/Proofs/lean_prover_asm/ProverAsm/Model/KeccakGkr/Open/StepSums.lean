module

public import ProverAsm.Model.KeccakGkr.Open.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# `step_sums` sums each step's weighted bits

`stepSums_getD`: entry `K·x + k` of `stepSums` is `Σ_(o, z) w_k[64 o + z]·[bit z of committed[o·n +
x]]`, over every slot `o` of the table `w_k`, whatever the grouping of its weighted slots. Hence
`stepSums_getD_spec`: it is the statement's `stepSums` at `x`.

The steps: a group's fold at row `q` is its slots' weighted bits at step `stepOf q`
(`foldGroup_getD`); the loop adds each to its step (`foldl_modify_getD`), the chunk, block and row
of a step being unique (`stepOf_inv`); the groups of a table cover its weighted slots
(`flatten_splitGroups`), and the other slots weigh nothing.
-/

namespace ProverAsm.Model.KeccakGkr

open LeanVM.Parameters LeanVM.Prover LeanVM.Prover.KeccakGkr LeanVM.Protocol.Verifier Finset

@[expose] public section

/-! ## Bytes -/

theorem toNat_byte (word : UInt64) {b : ℕ} (hb : b < 8) :
    ((word >>> (8 * b).toUInt64).toUInt8).toNat = (word.toNat >>> (8 * b)) % 256 := by
  simp only [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  congr 3
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega

/-! ## Rows of a block -/

/-- The row of a block that holds step `s`. -/
def stepInv (s : ℕ) : ℕ := s / 4 % 16 + 16 * (s / 2 % 2) + 32 * (s % 2)

theorem stepOf_lt {q : ℕ} (hq : q < 64) : stepOf q < 64 := by unfold stepOf; omega

private theorem stepInv_stepOf : ∀ q < 64, stepInv (stepOf q) = q := by decide

private theorem stepOf_stepInv : ∀ s < 64, stepOf (stepInv s) = s := by decide

theorem stepOf_stepInv' {s : ℕ} (hs : s < 64) : stepOf (stepInv s) = s := stepOf_stepInv s hs

theorem stepOf_inv {q s : ℕ} (hq : q < 64) (hs : s < 64) : stepOf q = s ↔ q = stepInv s := by
  constructor
  · rintro rfl; exact (stepInv_stepOf q hq).symm
  · rintro rfl; exact stepOf_stepInv s hs

theorem stepInv_lt (s : ℕ) : stepInv s < 64 := by unfold stepInv; omega

/-! ## Groups -/

theorem splitGroups_spec : ∀ (fuel : ℕ) (l : List ℕ), l.length ≤ fuel →
    (splitGroups fuel l).flatten = l ∧ ∀ g ∈ splitGroups fuel l, 1 ≤ g.length ∧ g.length ≤ 8
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [splitGroups]
  | fuel + 1, [], _ => by simp [splitGroups]
  | fuel + 1, a :: l, h => by
    have hpos : 1 ≤ 2 ^ Nat.log2 (a :: l).length := Nat.one_le_two_pow
    have hle : 2 ^ Nat.log2 (a :: l).length ≤ (a :: l).length :=
      Nat.log2_self_le (by simp)
    set size := min 8 (2 ^ Nat.log2 (a :: l).length) with hsize
    have hs1 : 1 ≤ size := by omega
    have hs2 : size ≤ (a :: l).length := by omega
    obtain ⟨ih1, ih2⟩ := splitGroups_spec fuel ((a :: l).drop size)
      (by simp only [List.length_drop] at h ⊢; omega)
    simp only [splitGroups]
    rw [← hsize]
    refine ⟨by rw [List.flatten_cons, ih1, List.take_append_drop], fun g hg ↦ ?_⟩
    rcases List.mem_cons.mp hg with hg | hg
    · subst hg; rw [List.length_take]; omega
    · exact ih2 g hg

theorem groupChunks_ge {len : ℕ} (h1 : 1 ≤ len) (h8 : len ≤ 8) : 8 * len ≤ groupChunks len := by
  interval_cases len <;> decide

/-! ## The fold of a group -/

theorem foldColumns_getD (f : BitFold) (cols : Array (Array UInt8)) {p : ℕ} (hp : p < 64) :
    (f.foldColumns cols).getD p 0 =
      ∑ j ∈ range cols.size, (f.tables.getD j #[]).getD ((cols.getD j #[]).getD p 0).toNat 0 := by
  rw [BitFold.foldColumns, getD_ofFn_lt _ hp]
  exact (foldl_range_add _ _ (fun _ _ ↦ rfl) _ _).trans (zero_add _)

theorem tables_new_getD (w : Array E) (j : ℕ) :
    (BitFold.new w).tables.getD j #[] =
      if j < w.size / 8 then byteSums fun t ↦ w.getD (8 * j + t) 0 else #[] := by
  rw [BitFold.new, getD_ofFn]
  split <;> rfl

theorem size_groupRow (w : Array E) (slots : List ℕ) : (groupRow w slots).size = 64 * slots.length := by
  rw [groupRow, List.size_toArray]
  induction slots with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem groupRow_getD (w : Array E) :
    ∀ (slots : List ℕ) {i z : ℕ}, i < slots.length → z < 64 →
      (groupRow w slots).getD (64 * i + z) 0 = w.getD (64 * slots.getD i 0 + z) 0
  | [], i, z, hi, _ => by simp at hi
  | a :: l, i, z, hi, hz => by
    have hrow : groupRow w (a :: l) = ((List.range 64).map fun z ↦ w.getD (64 * a + z) 0).toArray ++
        groupRow w l := by simp [groupRow, List.flatMap_cons]
    rw [hrow]
    rcases i with _ | i
    · simp only [Array.getD_eq_getD_getElem?, mul_zero, zero_add]
      rw [Array.getElem?_append_left (by simpa using hz)]
      simp [hz]
    · have h64 : ((List.range 64).map fun z ↦ w.getD (64 * a + z) 0).toArray.size = 64 := by simp
      have e : 64 * (i + 1) + z = 64 + (64 * i + z) := by ring
      rw [Array.getD_eq_getD_getElem?, e, Array.getElem?_append_right (by rw [h64]; omega), h64,
        Nat.add_sub_cancel_left, ← Array.getD_eq_getD_getElem?,
        groupRow_getD w l (by simp at hi; omega) hz]
      simp

/-- The weighted bits of slot `s` at step `x`. -/
def slotBits (committed : Array K) (n : ℕ) (w : Array E) (s x : ℕ) : E :=
  ∑ z ∈ range 64, if (committed.getD (s * n + x) 0).lane.toNat.testBit z then w.getD (64 * s + z) 0 else 0

/-- Row `q` of a group's fold: its slots' weighted bits at step `start + stepOf q`. -/
theorem foldGroup_getD (chunks : ℕ) (committed : Array K) (n : ℕ) (w : Array E)
    (slots : List ℕ) (start : ℕ) (hlen : 8 * slots.length ≤ chunks) {q : ℕ} (hq : q < 64) :
    (foldGroup chunks (BitFold.new (groupRow w slots)) committed n slots start).getD q 0 =
      ∑ i ∈ range slots.length, slotBits committed n w (slots.getD i 0) (start + stepOf q) := by
  rw [foldGroup, foldColumns_getD _ _ hq, Array.size_ofFn,
    show chunks = slots.length * 8 + (chunks - slots.length * 8) by omega, Finset.sum_range_add]
  have hrest : ∑ j ∈ range (chunks - slots.length * 8),
      ((BitFold.new (groupRow w slots)).tables.getD (slots.length * 8 + j) #[]).getD
        (((Array.ofFn (n := slots.length * 8 + (chunks - slots.length * 8)) fun jj ↦
          if jj.val / 8 < slots.length then
            (byteColumns fun s ↦ committed.getD (slots.getD (jj.val / 8) 0 * n + start + s) 0).getD
              (jj.val % 8) #[]
          else Array.replicate 64 0).getD (slots.length * 8 + j) #[]).getD q 0).toNat 0 = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [tables_new_getD, size_groupRow]
    simp [show ¬(slots.length * 8 + j < 64 * slots.length / 8) by omega]
  rw [hrest, add_zero, sum_range_blocks _ 8]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi : i < slots.length := Finset.mem_range.mp hi
  rw [slotBits, show (64 : ℕ) = 8 * 8 by rfl, sum_range_blocks _ 8 8]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb : b < 8 := Finset.mem_range.mp hb
  have hj : 8 * i + b < slots.length * 8 + (chunks - slots.length * 8) := by omega
  have hdiv : (8 * i + b) / 8 = i := by omega
  have hmod : (8 * i + b) % 8 = b := by omega
  have hlt : 8 * i + b < 64 * slots.length / 8 := by omega
  rw [getD_ofFn_lt _ hj, tables_new_getD, size_groupRow]
  simp only [hdiv, hmod, hi, hlt, ↓reduceIte]
  rw [byteColumns, getD_ofFn_lt _ hb, getD_ofFn_lt _ hq, toNat_byte _ hb,
    byteSums_getD _ (Nat.mod_lt _ (by omega))]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht : t < 8 := Finset.mem_range.mp ht
  rw [testBit_shift_mod _ _ ht, show 8 * (8 * i + b) + t = 64 * i + (8 * b + t) by ring,
    groupRow_getD w slots hi (by omega), Nat.add_assoc]

/-! ## The sums -/

theorem mem_stepGroups {weights : List (Array E)} {a : ℕ × List ℕ} (ha : a ∈ stepGroups weights) :
    a.1 < weights.length ∧ 1 ≤ a.2.length ∧ a.2.length ≤ 8 := by
  simp only [stepGroups, List.mem_flatMap, List.mem_range, List.mem_map] at ha
  obtain ⟨k, hk, g, hg, rfl⟩ := ha
  exact ⟨hk, (splitGroups_spec _ _ le_rfl).2 g hg⟩

private theorem index_iff {K x k c b q j : ℕ} (hk : k < K) (hj : j < K) (hb : b < 8) (hq : q < 64) :
    K * x + k = K * (c * 512 + b * 64 + stepOf q) + j ↔
      j = k ∧ c = x / 512 ∧ b = x % 512 / 64 ∧ q = stepInv (x % 64) := by
  have hs := stepOf_lt hq
  constructor
  · intro h
    have hK : 0 < K := by omega
    have h1 : (K * x + k) / K = (K * (c * 512 + b * 64 + stepOf q) + j) / K := by rw [h]
    have h2 : (K * x + k) % K = (K * (c * 512 + b * 64 + stepOf q) + j) % K := by rw [h]
    rw [Nat.mul_add_div hK, Nat.mul_add_div hK, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hj] at h1
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj] at h2
    have h3 : stepOf q = x % 64 := by omega
    refine ⟨h2.symm, by omega, by omega, (stepOf_inv hq (Nat.mod_lt _ (by omega))).mp h3⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rw [stepOf_stepInv' (Nat.mod_lt _ (by omega)),
      show x / 512 * 512 + x % 512 / 64 * 64 + x % 64 = x by omega]

/-- **`step_sums`, entry `K·x + k`**: the weighted bits of every slot of the table `k` at step
`x`. -/
theorem stepSums_getD (sh : Shape) (hn : 9 ≤ sh.nLog) (committed : Array K)
    (weights : List (Array E)) {x k : ℕ} (hx : x < sh.n) (hk : k < weights.length) :
    (stepSums sh committed weights).getD (weights.length * x + k) 0 =
      ∑ o ∈ range ((weights.getD k #[]).size / 64),
        slotBits committed sh.n (weights.getD k #[]) o x := by
  have h512 : 512 ≤ sh.n := by
    unfold Shape.n
    calc 512 = 2 ^ 9 := rfl
      _ ≤ 2 ^ sh.nLog := Nat.pow_le_pow_right (by norm_num) hn
  have hX : weights.length * x + k < (Array.replicate (sh.n * weights.length) (0 : E)).size := by
    have := Nat.mul_le_mul_left weights.length hx
    rw [Array.size_replicate, mul_comm sh.n, Nat.mul_succ] at *
    omega
  unfold stepSums
  dsimp only
  rw [min_eq_left h512]
  refine (adds_foldl_getD (fun c ↦ adds_foldl fun gf ↦ adds_foldl fun b ↦ adds_foldl fun q ↦
    adds_modify _ _) hX).trans ?_
  rw [getD_replicate_zero, zero_add, sum_range_list]
  simp only [zip_map_self, List.map_map, Function.comp_def]
  set K := weights.length
  set n := sh.n
  set wk := weights.getD k #[]
  set q0 := stepInv (x % 64)
  set s0 := x / 512 * 512 + x % 512 / 64 * 64
  have hs0 : s0 + stepOf q0 = x := by
    rw [stepOf_stepInv' (Nat.mod_lt _ (by omega))]; omega
  -- the chunk, block and row of step `x` are unique
  have hcollapse : ∀ c, ∀ a ∈ stepGroups weights,
      ((List.range 8).map fun b ↦ ((List.range 64).map fun q ↦
        if K * x + k = K * (c * 512 + b * 64 + stepOf q) + a.1 then
          (foldGroup (groupChunks a.2.length) (BitFold.new (groupRow (weights.getD a.1 #[]) a.2))
            committed n a.2 (c * 512 + b * 64)).getD q 0
        else 0).sum).sum =
      if c = x / 512 ∧ a.1 = k then
        (foldGroup (groupChunks a.2.length) (BitFold.new (groupRow (weights.getD a.1 #[]) a.2))
          committed n a.2 s0).getD q0 0
      else 0 := by
    intro c a ha
    have ha1 := (mem_stepGroups ha).1
    simp only [sum_range_list]
    rw [Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun q hq ↦
      ite_congr_prop (index_iff hk ha1 (Finset.mem_range.mp hb) (Finset.mem_range.mp hq))]
    by_cases hc : c = x / 512 ∧ a.1 = k
    · rw [if_pos' hc, Finset.sum_eq_single (x % 512 / 64), Finset.sum_eq_single q0]
      · rw [if_pos' ⟨hc.2, hc.1, rfl, rfl⟩, hc.1]
      · intro q _ hq; exact if_neg' fun h ↦ hq h.2.2.2
      · intro h; exact absurd (Finset.mem_range.mpr (stepInv_lt _)) h
      · intro b _ hb
        exact Finset.sum_eq_zero fun q _ ↦ if_neg' fun h ↦ hb h.2.2.1
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [if_neg' hc]
      exact Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun q _ ↦
        if_neg' fun h ↦ hc ⟨h.2.1, h.1⟩
  have hdvd : 512 ∣ n := by
    unfold n Shape.n
    exact (Nat.pow_dvd_pow 2 hn : 2 ^ 9 ∣ 2 ^ sh.nLog)
  rw [show (512 : ℕ) / 64 = 8 from rfl,
    Finset.sum_congr rfl fun c _ ↦ congrArg List.sum (List.map_congr_left (hcollapse c)),
    Finset.sum_eq_single (x / 512)]
  rotate_left
  · intro c _ hc; exact sum_map_eq_zero fun a _ ↦ if_neg' fun h ↦ hc h.1
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.div_lt_div_of_lt_of_dvd hdvd hx)) h
  -- a group's fold at step `x`
  have hgroup : ∀ a ∈ stepGroups weights,
      (if x / 512 = x / 512 ∧ a.1 = k then
        (foldGroup (groupChunks a.2.length) (BitFold.new (groupRow (weights.getD a.1 #[]) a.2))
          committed n a.2 s0).getD q0 0
      else 0) = if a.1 = k then (a.2.map fun o ↦ slotBits committed n wk o x).sum else 0 := by
    intro a ha
    obtain ⟨-, h1, h8⟩ := mem_stepGroups ha
    by_cases h : a.1 = k
    · rw [if_pos' ⟨rfl, h⟩, if_pos' h, foldGroup_getD _ _ _ _ _ _ (groupChunks_ge h1 h8)
        (stepInv_lt _), hs0, sum_map_eq_sum_getD, h]
    · rw [if_neg' fun h' ↦ h h'.2, if_neg' h]
  rw [List.map_congr_left hgroup, stepGroups, sum_map_flatMap]
  simp only [List.map_map, Function.comp_def]
  rw [sum_range_list, Finset.sum_eq_single k]
  rotate_left
  · intro k' _ hk'; exact sum_map_eq_zero fun g _ ↦ if_neg' hk'
  · intro h; exact absurd (Finset.mem_range.mpr hk) h
  simp only [ite_true]
  rw [← sum_map_flatten, (splitGroups_spec _ _ le_rfl).1, weightedSlots, sum_map_filter,
    sum_range_list]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  by_cases hp : ((List.range 64).any fun z ↦ wk.getD (64 * o + z) 0 != 0) = true
  · exact if_pos' hp
  · rw [if_neg' hp, slotBits]
    simp only [Bool.not_eq_true, List.any_eq_false, List.mem_range, bne_iff_ne, ne_eq,
      Decidable.not_not] at hp
    exact (Finset.sum_eq_zero fun z hz ↦ by rw [hp z (Finset.mem_range.mp hz)]; simp).symm

theorem sumE_eq (l : List E) : sumE l = l.sum := by
  suffices h : ∀ a : E, l.foldl (· + ·) a = a + l.sum from (h 0).trans (zero_add _)
  induction l with
  | nil => intro a; simp
  | cons b l ih => intro a; rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-- The statement's `stepSums` at `x`: the weighted bits of every slot. -/
theorem stepSumsSpec_getD (col : ℕ → K) (h : ℕ) (W : ℕ → ℕ → E) {x : ℕ} (hx : x < 2 ^ h) :
    (LeanVM.Prover.KeccakGkr.stepSums col h W).getD x 0 =
      ∑ o ∈ range 64, ∑ z ∈ range 64,
        if (col (x + 2 ^ h * o)).lane.toNat.testBit z then W o z else 0 := by
  rw [LeanVM.Prover.KeccakGkr.stepSums, getD_ofFn_lt _ hx, sumE_eq, List.map_map]
  simp only [Function.comp_def]
  rw [sum_range_list]
  exact Finset.sum_congr rfl fun o _ ↦ wordDot_eq (W o) _

/-- **`step_sums` is the statement's `stepSums`**: entry `K·x + k` under a table `w_k` of `64` slots
is the statement's step sum at `x` under `w_k`'s weights, the committed block read as `col`. -/
theorem stepSums_eq_spec (P : ℕ) (committed : Array K) (weights : List (Array E))
    (hP : 5 ≤ P) {x k : ℕ} (hx : x < 2 ^ (P + 4)) (hk : k < weights.length)
    (hsize : (weights.getD k #[]).size = 4096) :
    (stepSums ⟨P + 4, 12⟩ committed weights).getD (weights.length * x + k) 0 =
      (LeanVM.Prover.KeccakGkr.stepSums (fun i ↦ committed.getD i 0) (P + 4)
        fun o z ↦ (weights.getD k #[]).getD (64 * o + z) 0).getD x 0 := by
  rw [stepSums_getD _ (by simp only; omega) _ _ hx hk, stepSumsSpec_getD _ _ _ hx, hsize]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [slotBits, Shape.n, mul_comm o, add_comm]

end

end ProverAsm.Model.KeccakGkr
