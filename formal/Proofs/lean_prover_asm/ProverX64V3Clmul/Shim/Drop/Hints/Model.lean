module

public import ProverAsm.Model.End.Layout
public import ProverX64V3Clmul.Pool.Fixups.ProbeModel

/-!
# The hint map's drop, on numbers: the scan of the full buckets

The drop visits the table's full buckets (`fi`, by index) from the lowest, group by group: a group's
mask holds its full buckets from where the scan resumes (`cur`), its lowest bit is the next full
bucket (`GrpInv.hit`), else the scan moves to the next group (`GrpInv.miss`, `GrpInv.next`); a
bucket done, its bit is cleared (`GrpInv.clear`).
-/

namespace ProverX64V3Clmul.Shim.Drop.Hints

open ProverAsm.Model.End
open ProverAsm.Runtime (wordOf)

@[expose] public section

variable (d : DataMem) (ctrl : BitVec 64) (mask : Nat)

/-- The table's full buckets, in order. -/
def fi : List Nat := (List.range (mask + 1)).filter (bucketFull d ctrl)

/-- The `t`th full bucket (`0` past the last). -/
def fiAt (t : Nat) : Nat := (fi d ctrl mask).getD t 0

/-- Bucket `i`'s 32 bytes, below the control bytes. -/
def bkt (i : Nat) : BitVec 64 := ctrl - BitVec.ofNat 64 (32 * (i + 1))

/-- The blocks of the `t`th full bucket. -/
def bblk (t : Nat) : List HeapBlock := bucketBlocks d (bkt ctrl (fiAt d ctrl mask t))

/-- The table's block: the buckets and the control bytes. -/
def table : HeapBlock := (ctrl - BitVec.ofNat 64 (32 * (mask + 1)), 33 * (mask + 1) + 16)

/-- Where the scan resumes after `t` full buckets: past the last. -/
def cur (t : Nat) : Nat := if t = 0 then 0 else (fi d ctrl mask).getD (t - 1) 0 + 1

/-- **A group's mask in the scan**, after `t` full buckets: below `2 ^ 16`, bit `j` set exactly when
bucket `16 g + j` is full and not before `cur t`; the scan resumed in or before the group, and no
full bucket of the table from `cur t` lies in an earlier group; a full bucket left. -/
structure GrpInv (t g B : Nat) : Prop where
  lt : B < 2 ^ 16
  bits : ∀ j < 16, B.testBit j = (bucketFull d ctrl (16 * g + j) && decide (cur d ctrl mask t ≤ 16 * g + j))
  cur_le : cur d ctrl mask t ≤ 16 * g + 16
  skip : ∀ i, cur d ctrl mask t ≤ i → i < 16 * g → ¬ (i ≤ mask ∧ bucketFull d ctrl i = true)
  tlt : t < (fi d ctrl mask).length

/-- The blocks of the first `n` of `bl`'s. -/
def ups (bl : Nat → List HeapBlock) (n : Nat) : List HeapBlock := (List.range n).flatMap bl

end

public section

theorem ups_zero (bl : Nat → List HeapBlock) : ups bl 0 = [] := rfl

theorem ups_succ (bl : Nat → List HeapBlock) (i : Nat) : ups bl (i + 1) = ups bl i ++ bl i := by
  simp [ups, List.range_succ, List.flatMap_append]

theorem ups_prefix (bl : Nat → List HeapBlock) {i j : Nat} (h : i ≤ j) : ups bl i <+: ups bl j := by
  induction j with
  | zero => rw [Nat.le_zero.mp h]; exact List.prefix_refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le h with h | rfl
    · rw [ups_succ]
      exact (ih (by omega)).trans (List.prefix_append _ _)
    · exact List.prefix_refl _

theorem mem_ups {bl : Nat → List HeapBlock} {n : Nat} {b : HeapBlock} :
    b ∈ ups bl n ↔ ∃ i < n, b ∈ bl i := by
  simp [ups, List.mem_flatMap]

/-- A list's blocks, by index. -/
theorem flatMap_eq_ups (f : Nat → List HeapBlock) :
    ∀ l : List Nat, l.flatMap f = ups (fun t ↦ f (l.getD t 0)) l.length
  | [] => rfl
  | x :: l => by
    rw [List.flatMap_cons, flatMap_eq_ups f l, List.length_cons]
    unfold ups
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    rfl

/-- A `Vec`'s elements' blocks. -/
theorem arrayBlocks_eq (size ptr n : Nat) (f : BitVec 64 → List HeapBlock) :
    arrayBlocks size ptr n f = ups (fun j ↦ f (BitVec.ofNat 64 ptr + BitVec.ofNat 64 (size * j))) n := rfl

/-- **The hint map's blocks**: its full buckets', in order, then the table's. -/
theorem hintsBlocks_eq {d : DataMem} {h : BitVec 64} (hm : fieldOf d h 1 ≠ 0)
    (hlen : (fi d (BitVec.ofNat 64 (fieldOf d h 0)) (fieldOf d h 1)).length = fieldOf d h 3) :
    hintsBlocks d h = ups (bblk d (BitVec.ofNat 64 (fieldOf d h 0)) (fieldOf d h 1)) (fieldOf d h 3) ++
      [table (BitVec.ofNat 64 (fieldOf d h 0)) (fieldOf d h 1)] := by
  unfold hintsBlocks
  simp only [hm, ↓reduceIte]
  rw [fullBuckets, ← fi, ← hlen, List.take_length, flatMap_eq_ups]
  rfl

/-! ## Words and bytes -/

theorem wordOf_succ (d : DataMem) (a : BitVec 64) (n : Nat) :
    wordOf d a (n + 1) = wordOf d a n + ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n := by
  simp [wordOf, List.range_succ, List.sum_append]

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    have hb := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    have h1 := Nat.mul_le_mul_right (256 ^ n)
      (show ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat ≤ 255 by omega)
    rw [wordOf_succ, Nat.pow_succ]
    omega

/-- Byte `i` of a word read from memory. -/
theorem wordOf_digit (d : DataMem) (a : BitVec 64) :
    ∀ {n i : Nat}, i < n → wordOf d a n / 256 ^ i % 256 = ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hlt := wordOf_lt d a n
    have hb := ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat_lt
    rw [wordOf_succ]
    rcases Nat.lt_or_ge i n with hi | hi
    · obtain ⟨e, rfl⟩ : ∃ e, n = i + (e + 1) := ⟨n - i - 1, by omega⟩
      rw [Nat.pow_add, ← Nat.mul_assoc, Nat.mul_comm _ (256 ^ i), Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.pow_succ, ← Nat.mul_assoc,
        Nat.add_mul_mod_self_right]
      exact wordOf_digit d a (by omega)
    · have : i = n := by omega
      subst this
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlt,
        Nat.zero_add, Nat.mod_eq_of_lt hb]

/-- A mapped word's bytes. -/
theorem get?_of_wordOf {d : DataMem} {a : BitVec 64} {n : Nat} (hm : ∀ i < n, (d.get? (a + BitVec.ofNat 64 i)).isSome = true)
    {i : Nat} (hi : i < n) :
    d.get? (a + BitVec.ofNat 64 i) = some (UInt8.ofNat (wordOf d a n / 256 ^ i)) := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hm i hi)
  rw [hv]
  congr 1
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', ← Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.toNat_lt (by decide : 256 ≤ 2 ^ 8)),
    show (2 : Nat) ^ 8 = 256 from rfl, wordOf_digit d a hi, hv, Option.getD_some,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le v.toNat_lt (by decide : 2 ^ 8 ≤ 256))]

variable {d : DataMem} {ctrl : BitVec 64} {mask : Nat}

theorem mem_fi {i : Nat} : i ∈ fi d ctrl mask ↔ i ≤ mask ∧ bucketFull d ctrl i = true := by
  simp [fi, List.mem_filter, List.mem_range, Nat.lt_succ_iff]

theorem fi_sorted : (fi d ctrl mask).Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

/-- Indices of a sorted list in the order of its elements. -/
theorem fi_lt_iff {s t : Nat} (hs : s < (fi d ctrl mask).length) (ht : t < (fi d ctrl mask).length) :
    (fi d ctrl mask)[s] < (fi d ctrl mask)[t] ↔ s < t := by
  have hp := List.pairwise_iff_getElem.mp (fi_sorted (d := d) (ctrl := ctrl) (mask := mask))
  constructor
  · intro h
    by_contra hc
    rcases Nat.lt_or_ge t s with h' | h'
    · have := hp t s ht hs h'
      omega
    · have : s = t := by omega
      subst this
      omega
  · exact hp s t hs ht

theorem fi_getElem_mem {t : Nat} (ht : t < (fi d ctrl mask).length) :
    (fi d ctrl mask)[t] ≤ mask ∧ bucketFull d ctrl (fi d ctrl mask)[t] = true :=
  mem_fi.mp (List.getElem_mem ht)

theorem cur_succ {t : Nat} (ht : t < (fi d ctrl mask).length) :
    cur d ctrl mask (t + 1) = (fi d ctrl mask)[t] + 1 := by
  simp [cur, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]

/-- **The next full bucket**: from where the scan resumes, the first full bucket of the table. -/
theorem fi_next {t : Nat} (ht : t < (fi d ctrl mask).length) :
    cur d ctrl mask t ≤ (fi d ctrl mask)[t] ∧
      ∀ i, cur d ctrl mask t ≤ i → i < (fi d ctrl mask)[t] → ¬ (i ≤ mask ∧ bucketFull d ctrl i = true) := by
  refine ⟨?_, fun i hc hi hm ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | hpos
    · simp [cur]
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [cur_succ (by omega)]
      have := (fi_lt_iff (d := d) (ctrl := ctrl) (mask := mask) (s := t') (t := t' + 1) (by omega) ht).mpr
        (by omega)
      omega
  · obtain ⟨s, hs, hsi⟩ := List.getElem_of_mem (mem_fi.mpr hm)
    have hst : s < t := (fi_lt_iff hs ht).mp (by omega)
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · omega
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      rw [cur_succ (by omega)] at hc
      have : s ≤ t' := by omega
      rcases Nat.lt_or_ge s t' with h | h
      · have := (fi_lt_iff (d := d) (ctrl := ctrl) (mask := mask) hs (by omega : t' < _)).mpr h
        omega
      · have : s = t' := by omega
        subst this
        omega

variable {t g B : Nat}

/-- **A nonzero mask's lowest bit is the next full bucket**, in the group. -/
theorem GrpInv.hit (I : GrpInv d ctrl mask t g B) (hB : B ≠ 0) :
    16 * g ≤ (fi d ctrl mask)[t]'I.tlt ∧ (fi d ctrl mask)[t]'I.tlt < 16 * g + 16 ∧
      B.testBit ((fi d ctrl mask)[t]'I.tlt - 16 * g) = true ∧
      ∀ j < (fi d ctrl mask)[t]'I.tlt - 16 * g, B.testBit j = false := by
  have ht := I.tlt
  obtain ⟨hc, hnone⟩ := fi_next I.tlt
  obtain ⟨hfm, hff⟩ := fi_getElem_mem I.tlt
  -- Some bit of the mask is set: a full bucket not before `cur t`, in the group.
  obtain ⟨j, hj, hjb⟩ : ∃ j, j < 16 ∧ B.testBit j = true := by
    by_contra hc'
    simp only [not_exists, not_and, Bool.not_eq_true] at hc'
    apply hB
    apply Nat.eq_of_testBit_eq
    intro j
    rcases Nat.lt_or_ge j 16 with h | h
    · simpa using hc' j h
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le I.lt (Nat.pow_le_pow_right (by decide) h))]
      simp
  have hbj := I.bits j hj
  rw [hjb, eq_comm, Bool.and_eq_true, decide_eq_true_iff] at hbj
  -- That bucket is past `mask` only if it is after the next full bucket.
  have hge : 16 * g ≤ (fi d ctrl mask)[t] := by
    by_contra hlt
    exact I.skip _ hc (by omega) ⟨hfm, hff⟩
  have hlt : (fi d ctrl mask)[t] < 16 * g + 16 := by
    by_contra hge'
    exact hnone (16 * g + j) hbj.2 (by omega) ⟨by omega, hbj.1⟩
  refine ⟨hge, hlt, ?_, fun j' hj' ↦ ?_⟩
  · rw [I.bits _ (by omega), show 16 * g + ((fi d ctrl mask)[t] - 16 * g) = (fi d ctrl mask)[t] by omega,
      hff]
    simp [hc]
  · rw [I.bits _ (by omega)]
    by_contra hb
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hnone _ hb.2 (by omega) ⟨by omega, hb.1⟩

/-- **A zero mask**: the next full bucket is in a later group. -/
theorem GrpInv.miss (I : GrpInv d ctrl mask t g B) (hB : B = 0) :
    16 * g + 16 ≤ (fi d ctrl mask)[t]'I.tlt := by
  have ht := I.tlt
  obtain ⟨hc, -⟩ := fi_next I.tlt
  obtain ⟨hfm, hff⟩ := fi_getElem_mem I.tlt
  by_contra hlt
  rcases Nat.lt_or_ge (fi d ctrl mask)[t] (16 * g) with h | h
  · exact I.skip _ hc h ⟨hfm, hff⟩
  · have := I.bits ((fi d ctrl mask)[t] - 16 * g) (by omega)
    rw [hB, show 16 * g + ((fi d ctrl mask)[t] - 16 * g) = (fi d ctrl mask)[t] by omega, hff] at this
    simp [hc] at this

/-- **The next group**, the mask zero: its full buckets. -/
theorem GrpInv.next (I : GrpInv d ctrl mask t g B) (hB : B = 0) {B' : Nat} (hlt : B' < 2 ^ 16)
    (hbits : ∀ j < 16, B'.testBit j = bucketFull d ctrl (16 * (g + 1) + j)) :
    GrpInv d ctrl mask t (g + 1) B' := by
  have ht := I.tlt
  have hm := I.miss hB
  obtain ⟨hc, hnone⟩ := fi_next I.tlt
  have hcl := I.cur_le
  refine ⟨hlt, fun j hj ↦ ?_, by omega, fun i hi hig h ↦ ?_, I.tlt⟩
  · rw [hbits j hj]
    simp [show cur d ctrl mask t ≤ 16 * (g + 1) + j by have := I.cur_le; omega]
  · rcases Nat.lt_or_ge i (16 * g) with h' | h'
    · exact I.skip i hi h' h
    · exact hnone i hi (by omega) h

/-- **The bucket's bit cleared**: the mask of the scan after one more full bucket. -/
theorem GrpInv.clear (I : GrpInv d ctrl mask t g B) (hB : B ≠ 0) (ht : t + 1 < (fi d ctrl mask).length) :
    GrpInv d ctrl mask (t + 1) g (B &&& (B - 1)) := by
  have ht' := I.tlt
  obtain ⟨hge, hlt, hb, hlow⟩ := I.hit hB
  obtain ⟨hc, hnone⟩ := fi_next I.tlt
  have hand := Pool.Fixups.testBit_and_sub_one hb hlow
  refine ⟨Nat.lt_of_le_of_lt Nat.and_le_left I.lt, fun j hj ↦ ?_, ?_, fun i hi hig h ↦ ?_, ht⟩
  · rw [hand, I.bits j hj, cur_succ I.tlt]
    by_cases hfj : bucketFull d ctrl (16 * g + j) = true
    · rw [hfj]
      by_cases hle : (fi d ctrl mask)[t] + 1 ≤ 16 * g + j
      · simp [hle, show cur d ctrl mask t ≤ 16 * g + j by omega, show j ≠ (fi d ctrl mask)[t] - 16 * g by omega]
      · simp only [hle, decide_false, Bool.true_and]
        by_cases hcj : cur d ctrl mask t ≤ 16 * g + j
        · have : j = (fi d ctrl mask)[t] - 16 * g := by
            by_contra hne
            exact hnone _ hcj (by omega) ⟨by have := (fi_getElem_mem I.tlt).1; omega, hfj⟩
          simp [this]
        · simp [hcj]
    · simp [Bool.not_eq_true] at hfj
      simp [hfj]
  · rw [cur_succ I.tlt]; omega
  · rw [cur_succ I.tlt] at hi
    omega

/-- **The first group.** -/
theorem grpInv_start (hpos : 0 < (fi d ctrl mask).length) {B : Nat} (hlt : B < 2 ^ 16)
    (hbits : ∀ j < 16, B.testBit j = bucketFull d ctrl j) : GrpInv d ctrl mask 0 0 B := by
  refine ⟨hlt, fun j hj ↦ ?_, by simp [cur], fun i _ hi ↦ absurd hi (by omega), hpos⟩
  rw [hbits j hj]
  simp [cur]

end

end ProverX64V3Clmul.Shim.Drop.Hints
