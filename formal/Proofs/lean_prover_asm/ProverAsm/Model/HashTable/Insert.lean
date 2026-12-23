module

public import ProverAsm.Model.HashTable.Probe
import ProverAsm.Heavy

/-!
# hashbrown's lookup, insert slot and insert

- `RawTable.findInsertSlot t h`: `find_insert_slot`, as the machine code runs it: along the probe
  sequence of `h`, the first group with an `EMPTY` or `DELETED` byte (a byte whose top bit is set,
  `vpmovmskb`), its lowest such byte's bucket; if that bucket is full (a table of fewer than 16
  buckets, whose group runs into the trailing bytes), the lowest such byte of the group at 0.
- `findInsertSlot_isSome`: a table holding a map has an insert slot for every hash.
- `findInsertSlot_spec`: the slot is a bucket that is `EMPTY` or `DELETED`, in a group of the probe
  sequence with no `EMPTY` byte in the groups before.
- `RawTable.setSlot`, `Rep.insert`: writing a key's `h2` to the slot's control byte and its mirror
  (`((i - 16) & mask) + 16`), the key and the value to its bucket, one more item and, for an `EMPTY`
  slot, one less to grow into, gives a table holding the map with the key added.
-/

namespace ProverAsm.Runtime.HashTable

@[expose] public section

namespace RawTable

variable {K V : Type}

/-- The lowest byte of the group at `pos` whose top bit is set (`EMPTY` or `DELETED`). -/
def firstSpecial (t : RawTable K V) (pos : Nat) : Option Nat :=
  (List.range 16).find? fun j ↦ decide (0x80 ≤ (t.ctrl (pos + j)).toNat)

/-- The insert slot's search from the group at `pos`, `stride` the triangular step so far, for at
most `fuel` groups. -/
def slotFrom (t : RawTable K V) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel + 1, pos, stride =>
    match t.firstSpecial pos with
    | some j => some ((pos + j) &&& t.mask)
    | none => t.slotFrom fuel ((pos + stride + 16) &&& t.mask) (stride + 16)

/-- `find_insert_slot`'s fix-up: a full bucket (found through the trailing bytes of a small table)
is replaced by the lowest special byte of the group at 0. -/
def fixup (t : RawTable K V) (i : Nat) : Nat :=
  if t.Full i then (t.firstSpecial 0).getD 0 else i

/-- **hashbrown's `find_insert_slot` for the hash `h`.** -/
def findInsertSlot (t : RawTable K V) (h : Nat) : Option Nat :=
  (t.slotFrom (t.mask + 1) (h &&& t.mask) 0).map t.fixup

/-- Where `set_ctrl` writes bucket `i`'s mirror: `((i - 16) & mask) + 16`. -/
def mirrorPos (mask i : Nat) : Nat := (i + 16 * mask) % (mask + 1) + 16

/-- Bucket `i` set to hold `k` and `v`, its control byte `c`, one more item, one less to grow into
if it was `EMPTY`. -/
def setSlot (t : RawTable K V) (i : Nat) (k : K) (v : V) (c : UInt8) : RawTable K V where
  mask := t.mask
  items := t.items + 1
  growth := if t.ctrl i = ctrlEmpty then t.growth - 1 else t.growth
  ctrl j := if j = i ∨ j = mirrorPos t.mask i then c else t.ctrl j
  key j := if j = i then k else t.key j
  val j := if j = i then v else t.val j

/-! ## Groups -/

theorem firstSpecial_some {t : RawTable K V} {pos j : Nat} (h : t.firstSpecial pos = some j) :
    j < 16 ∧ 0x80 ≤ (t.ctrl (pos + j)).toNat := by
  unfold firstSpecial at h
  exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

theorem firstSpecial_none {t : RawTable K V} {pos : Nat} (h : t.firstSpecial pos = none) :
    ∀ j < 16, (t.ctrl (pos + j)).toNat < 0x80 := fun j hj ↦ by
  unfold firstSpecial at h
  have := List.find?_eq_none.1 h j (List.mem_range.2 hj)
  simp only [decide_eq_true_eq, Nat.not_le] at this
  exact this

theorem firstSpecial_isSome {t : RawTable K V} {pos j : Nat} (hj : j < 16)
    (h : 0x80 ≤ (t.ctrl (pos + j)).toNat) : ∃ j' ≤ j, t.firstSpecial pos = some j' := by
  rcases hf : t.firstSpecial pos with _ | j'
  · exact absurd h (Nat.not_le.2 (firstSpecial_none hf j hj))
  · refine ⟨j', ?_, rfl⟩
    by_contra hlt
    unfold firstSpecial at hf
    have := (List.find?_eq_some_iff_getElem.1 hf).2
    obtain ⟨i, hi, hget, hbefore⟩ := this
    simp only [List.getElem_range] at hget
    subst hget
    have := hbefore j (by simp at hi ⊢; omega)
    simp at this
    omega

/-- What the search finds: the lowest special byte of the first group of the sequence with one. -/
theorem slotFrom_spec (t : RawTable K V) (h : Nat) :
    ∀ fuel s i, t.slotFrom fuel (t.probeAt h s) (16 * s) = some i →
      ∃ n, s ≤ n ∧ n < s + fuel ∧ ∃ j, t.firstSpecial (t.probeAt h n) = some j ∧
        i = (t.probeAt h n + j) &&& t.mask ∧
        ∀ n', s ≤ n' → n' < n → t.firstSpecial (t.probeAt h n') = none
  | 0, _, _, hs => by simp [slotFrom] at hs
  | fuel + 1, s, i, hs => by
    simp only [slotFrom] at hs
    split at hs
    · rename_i j hj
      cases hs
      exact ⟨s, le_rfl, by omega, j, hj, rfl, fun n' h1 h2 ↦ by omega⟩
    · rename_i hn
      rw [show (t.probeAt h s + 16 * s + 16) &&& t.mask = t.probeAt h (s + 1) from rfl,
        show 16 * s + 16 = 16 * (s + 1) by omega] at hs
      obtain ⟨n, h1, h2, j, hj, hi, hb⟩ := slotFrom_spec t h fuel (s + 1) i hs
      refine ⟨n, by omega, by omega, j, hj, hi, fun n' h1' h2' ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le h1' with rfl | h'
      · exact hn
      · exact hb n' (by omega) h2'

/-- The search finds something if a group of the sequence within its fuel has a special byte. -/
theorem slotFrom_isSome (t : RawTable K V) (h : Nat) :
    ∀ fuel s, (∃ n, s ≤ n ∧ n < s + fuel ∧ (t.firstSpecial (t.probeAt h n)).isSome) →
      ∃ i, t.slotFrom fuel (t.probeAt h s) (16 * s) = some i
  | 0, _, ⟨_, h1, h2, _⟩ => by omega
  | fuel + 1, s, ⟨n, h1, h2, hn⟩ => by
    simp only [slotFrom]
    split
    · exact ⟨_, rfl⟩
    · rename_i hs
      have hne : s ≠ n := by rintro rfl; simp [hs] at hn
      have := slotFrom_isSome t h fuel (s + 1) ⟨n, by omega, by omega, hn⟩
      rwa [show t.probeAt h (s + 1) = (t.probeAt h s + 16 * s + 16) &&& t.mask from rfl,
        show 16 * (s + 1) = 16 * s + 16 by omega] at this

/-! ## Control bytes through the trailing group -/

/-- **A table's shape**: its buckets a power of two, each bucket's control byte `EMPTY`, `DELETED`
or full, the trailing group mirroring them. What the probe lemmas need, and what holds through
`reserve_rehash`'s in-place rehash as well as of a table holding a map. -/
structure Shape (t : RawTable K V) : Prop where
  pow2 : ∃ n, t.mask + 1 = 2 ^ n
  ctrlOk : ∀ i ≤ t.mask, t.ctrl i = ctrlEmpty ∨ t.ctrl i = ctrlDeleted ∨ t.Full i
  mirror : ∀ j < 16, t.ctrl (t.mask + 1 + j) = t.trail j

variable {hash : K → Nat} {t : RawTable K V} {m : K → Option V}

theorem Rep.shape (hr : t.Rep hash m) : t.Shape := ⟨hr.pow2, hr.ctrlOk, hr.mirror⟩

theorem Shape.special (hr : t.Shape) {i : Nat} (hi : i ≤ t.mask) (hf : ¬ t.Full i) :
    0x80 ≤ (t.ctrl i).toNat := by
  rcases hr.ctrlOk i hi with h | h | h
  · rw [h]; decide
  · rw [h]; decide
  · exact absurd h hf

theorem Shape.and_mask (hr : t.Shape) (x : Nat) : x &&& t.mask = x % (t.mask + 1) := by
  obtain ⟨b, hb⟩ := hr.pow2
  exact RawTable.and_mask hb x

/-- With 16 buckets or more, byte `pos + j` of a group is its bucket's. -/
theorem Shape.ctrl_group (hr : t.Shape) (h16 : 16 ≤ t.mask + 1) {pos j : Nat}
    (hpos : pos ≤ t.mask) (hj : j < 16) : t.ctrl (pos + j) = t.ctrl ((pos + j) &&& t.mask) := by
  rw [hr.and_mask]
  by_cases hle : pos + j ≤ t.mask
  · rw [Nat.mod_eq_of_lt (by omega)]
  · obtain ⟨d, hd⟩ : ∃ d, pos + j = t.mask + 1 + d := ⟨pos + j - (t.mask + 1), by omega⟩
    have hm := hr.mirror d (by omega)
    simp only [trail, h16, ↓reduceIte] at hm
    rw [hd, hm, Nat.add_comm (t.mask + 1) d, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- A table of fewer than 16 buckets: byte `mask + 1` (the trailing group's first) is `EMPTY`. -/
theorem Shape.ctrl_pad (hr : t.Shape) (h16 : t.mask + 1 < 16) : t.ctrl (t.mask + 1) = ctrlEmpty := by
  have := hr.mirror 0 (by decide)
  simp only [trail, Nat.add_zero, show ¬ 16 ≤ t.mask + 1 by omega, h16, ↓reduceIte] at this
  exact this

/-! ## Counts -/

theorem count_none_le (hr : t.Rep hash m) : t.items ≤ capOf t.mask := by
  have := hr.growth; rw [hr.items] at this ⊢; omega

theorem capOf_lt (mask : Nat) : capOf mask < mask + 1 := by
  unfold capOf
  split
  · omega
  · have := Nat.div_mul_le_self (mask + 1) 8; omega

/-- A table holding a map has a bucket that is not full. -/
theorem Rep.exists_not_full (hr : t.Rep hash m) : ∃ e ≤ t.mask, ¬ t.Full e := by
  have hlt : t.count none < (List.range (t.mask + 1)).length := by
    rw [List.length_range, ← hr.items]
    exact Nat.lt_of_le_of_lt (count_none_le hr) (capOf_lt _)
  unfold count at hlt
  obtain ⟨e, he, hne⟩ := List.length_filter_lt_length_iff_exists.1 hlt
  refine ⟨e, by have := List.mem_range.1 he; omega, fun hf ↦ hne ?_⟩
  simp [hf]

/-! ## The insert slot -/

/-- **A table holding a map has an insert slot for every hash.** -/
theorem Shape.findInsertSlot_isSome (hr : t.Shape) (hne : ∃ e ≤ t.mask, ¬ t.Full e) (h : Nat) :
    ∃ i, t.findInsertSlot h = some i := by
  obtain ⟨b, hb⟩ := hr.pow2
  suffices ∃ i, t.slotFrom (t.mask + 1) (t.probeAt h 0) (16 * 0) = some i by
    obtain ⟨i, hi⟩ := this
    exact ⟨t.fixup i, by rw [findInsertSlot]; rw [show t.probeAt h 0 = h &&& t.mask from rfl] at hi; simp [hi]⟩
  refine slotFrom_isSome t h _ 0 ?_
  by_cases h16 : 16 ≤ t.mask + 1
  · obtain ⟨e, he, hne⟩ := hne
    obtain ⟨n, hn, j, hj, hij⟩ := probeAt_covers hb h16 h he
    have hsp : 0x80 ≤ (t.ctrl (t.probeAt h n + j)).toNat := by
      rw [hr.ctrl_group h16 (probeAt_le t h n) hj, hij]
      exact hr.special he hne
    obtain ⟨j', -, hj'⟩ := firstSpecial_isSome hj hsp
    exact ⟨n, Nat.zero_le _, by have := Nat.div_le_self (t.mask + 1) 16; omega, by simp [hj']⟩
  · -- The group at the first probe runs into the `EMPTY` byte after the buckets.
    have hp := probeAt_le t h 0
    have hsp : 0x80 ≤ (t.ctrl (t.probeAt h 0 + (t.mask + 1 - t.probeAt h 0))).toNat := by
      rw [show t.probeAt h 0 + (t.mask + 1 - t.probeAt h 0) = t.mask + 1 by omega,
        hr.ctrl_pad (by omega)]
      decide
    obtain ⟨j', -, hj'⟩ := firstSpecial_isSome (by omega) hsp
    exact ⟨0, le_rfl, by omega, by simp [hj']⟩

/-- **The insert slot is a bucket that is `EMPTY` or `DELETED`**, byte `j` of group `n` of the
probe sequence of `h`, with no `EMPTY` byte in the groups before. -/
theorem Shape.findInsertSlot_spec (hr : t.Shape) (hne : ∃ e ≤ t.mask, ¬ t.Full e) {h i : Nat}
    (hs : t.findInsertSlot h = some i) :
    i ≤ t.mask ∧ ¬ t.Full i ∧ ∃ n < t.mask + 1, ∃ j < 16, (t.probeAt h n + j) &&& t.mask = i ∧
      ∀ n' < n, ∀ j' < 16, (t.ctrl (t.probeAt h n' + j')).toNat < 0x80 := by
  unfold findInsertSlot at hs
  obtain ⟨i0, hi0, rfl⟩ := Option.map_eq_some_iff.1 hs
  rw [show h &&& t.mask = t.probeAt h 0 from rfl,
    show (0 : Nat) = 16 * 0 from rfl] at hi0
  obtain ⟨n, -, hn, j, hj, rfl, hbefore⟩ := slotFrom_spec t h _ 0 _ hi0
  obtain ⟨hj16, hsp⟩ := firstSpecial_some hj
  have hlt : ∀ x, x &&& t.mask ≤ t.mask := fun x ↦ Nat.and_le_right
  by_cases hfull : t.Full ((t.probeAt h n + j) &&& t.mask)
  · -- Found through the trailing bytes of a small table: the fix-up's bucket.
    have h16 : t.mask + 1 < 16 := by
      by_contra h16
      have := hr.ctrl_group (by omega) (probeAt_le t h n) hj16
      rw [this] at hsp
      exact absurd hfull (by unfold Full; omega)
    obtain ⟨e, he, hne⟩ := hne
    obtain ⟨i, hie, hi⟩ := firstSpecial_isSome (pos := 0) (j := e) (by omega)
      (by rw [Nat.zero_add]; exact hr.special he hne)
    have hfix : t.fixup ((t.probeAt h n + j) &&& t.mask) = i := by simp [fixup, hfull, hi]
    rw [hfix]
    obtain ⟨-, hspi⟩ := firstSpecial_some hi
    rw [Nat.zero_add] at hspi
    have him : i ≤ t.mask := by omega
    refine ⟨him, by unfold Full; omega, 0, by omega, ?_⟩
    -- Group 0 of the sequence covers every bucket of a small table.
    have hp := probeAt_le t h 0
    have h16m : 16 % (t.mask + 1) = 0 := by
      obtain ⟨b, hb⟩ := hr.pow2
      have : b ≤ 4 := by
        by_contra hgt
        have : 2 ^ 5 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      rw [hb]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 this)
    by_cases hge : t.probeAt h 0 ≤ i
    · refine ⟨i - t.probeAt h 0, by omega, ?_, fun n' hn' ↦ absurd hn' (Nat.not_lt_zero _)⟩
      rw [show t.probeAt h 0 + (i - t.probeAt h 0) = i by omega, hr.and_mask,
        Nat.mod_eq_of_lt (by omega)]
    · refine ⟨16 + i - t.probeAt h 0, by omega, ?_, fun n' hn' ↦ absurd hn' (Nat.not_lt_zero _)⟩
      rw [show t.probeAt h 0 + (16 + i - t.probeAt h 0) = i + 16 by omega, hr.and_mask,
        Nat.add_mod, h16m, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  · have hfix : t.fixup ((t.probeAt h n + j) &&& t.mask) = (t.probeAt h n + j) &&& t.mask := by
      simp [fixup, hfull]
    rw [hfix]
    exact ⟨hlt _, hfull, n, by omega, j, hj16, rfl, fun n' hn' j' hj' ↦
      firstSpecial_none (hbefore n' (Nat.zero_le _) hn') j' hj'⟩

/-- **A table holding a map has an insert slot for every hash.** -/
theorem Rep.findInsertSlot_isSome (hr : t.Rep hash m) (h : Nat) :
    ∃ i, t.findInsertSlot h = some i :=
  hr.shape.findInsertSlot_isSome hr.exists_not_full h

/-- **The insert slot is a bucket that is `EMPTY` or `DELETED`**, byte `j` of group `n` of the
probe sequence of `h`, with no `EMPTY` byte (indeed no byte that is not full) in the groups
before. -/
theorem Rep.findInsertSlot_spec (hr : t.Rep hash m) {h i : Nat} (hs : t.findInsertSlot h = some i) :
    i ≤ t.mask ∧ ¬ t.Full i ∧ ∃ n < t.mask + 1, ∃ j < 16, (t.probeAt h n + j) &&& t.mask = i ∧
      ∀ n' < n, ∀ j' < 16, t.ctrl (t.probeAt h n' + j') ≠ ctrlEmpty := by
  obtain ⟨h1, h2, n, hn, j, hj, hij, hb⟩ := hr.shape.findInsertSlot_spec hr.exists_not_full hs
  exact ⟨h1, h2, n, hn, j, hj, hij, fun n' hn' j' hj' he ↦ by
    have := hb n' hn' j' hj'; rw [he] at this; exact absurd this (by decide)⟩

/-! ## An insert -/

/-- Filtering a range by two predicates that differ only at `i`. -/
theorem filter_len_update {i : Nat} {p q : Nat → Bool} :
    ∀ n, i < n → (∀ j < n, j ≠ i → p j = q j) →
      ((List.range n).filter q).length + (if p i then 1 else 0) =
        ((List.range n).filter p).length + (if q i then 1 else 0)
  | 0, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, hi, h => by
    rw [List.range_succ, List.filter_append, List.filter_append, List.length_append,
      List.length_append]
    rcases Nat.lt_or_ge i n with hin | hin
    · have ih := filter_len_update n hin fun j hj hne ↦ h j (by omega) hne
      have hn : p n = q n := h n (by omega) (by omega)
      simp only [List.filter_cons, List.filter_nil, hn]
      omega
    · have hin : i = n := by omega
      subst hin
      have hc : (List.range i).filter q = (List.range i).filter p :=
        List.filter_congr fun j hj ↦ (h j (by have := List.mem_range.1 hj; omega)
          (by have := List.mem_range.1 hj; omega)).symm
      rw [hc]
      rcases hp : p i <;> rcases hq : q i <;> simp [hp, hq]

/-- Where the mirror goes: the bucket itself (16 buckets or more, the bucket at 16 or above), the
trailing byte `mask + 1 + i` (16 buckets or more, the bucket below 16), or byte `i + 16` (fewer
than 16 buckets). -/
theorem Shape.mirrorPos_eq (hr : t.Shape) {i : Nat} (hi : i ≤ t.mask) :
    (16 ≤ t.mask + 1 → (16 ≤ i → mirrorPos t.mask i = i) ∧
      (i < 16 → mirrorPos t.mask i = t.mask + 1 + i)) ∧
    (t.mask + 1 < 16 → mirrorPos t.mask i = i + 16) := by
  obtain ⟨b, hb⟩ := hr.pow2
  unfold mirrorPos
  refine ⟨fun h16 ↦ ⟨fun hi16 ↦ ?_, fun hi16 ↦ ?_⟩, fun h16 ↦ ?_⟩
  · rw [show i + 16 * t.mask = (i - 16) + (t.mask + 1) * 16 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [show i + 16 * t.mask = (t.mask + 1 + i - 16) + (t.mask + 1) * 15 by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hb4 : b ≤ 4 := by
      by_contra hgt
      have : 2 ^ 5 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨c, hc⟩ : t.mask + 1 ∣ 16 := by rw [hb]; exact Nat.pow_dvd_pow 2 hb4
    rw [show i + 16 * t.mask = i + (t.mask + 1) * (c * t.mask) by rw [← Nat.mul_assoc, ← hc],
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem probeAt_setSlot (t : RawTable K V) (i : Nat) (k : K) (v : V) (c : UInt8) (h : Nat) :
    ∀ n, (t.setSlot i k v c).probeAt h n = t.probeAt h n
  | 0 => rfl
  | n + 1 => by
    show ((t.setSlot i k v c).probeAt h n + 16 * n + 16) &&& t.mask = _
    rw [probeAt_setSlot t i k v c h n]; rfl

theorem setSlot_mask (t : RawTable K V) (i : Nat) (k : K) (v : V) (c : UInt8) :
    (t.setSlot i k v c).mask = t.mask := rfl

theorem h2_lt {x : Nat} (hx : x < 2 ^ 64) : (h2 x).toNat < 0x80 := by
  have : x / 2 ^ 57 < 0x80 := Nat.div_lt_of_lt_mul (by omega)
  rw [h2, UInt8.toNat_ofNat']
  omega

/-- **An insert into the slot `find_insert_slot` gives**: a table holding a map, a key it does not
hold, of a hash below `2^64`, its insert slot `i` (with room to grow into if `i` is `EMPTY`): bucket
`i` set to the key and the value, its control byte and its mirror the key's `h2`, holds the map with
the key added. -/
theorem Rep.insert [DecidableEq K] (hr : t.Rep hash m) {k : K} {v : V} (hk : m k = none)
    (hh : hash k < 2 ^ 64) {i : Nat} (hs : t.findInsertSlot (hash k) = some i)
    (hg : t.ctrl i = ctrlEmpty → 0 < t.growth) :
    (t.setSlot i k v (h2 (hash k))).Rep hash (fun k' ↦ if k' = k then some v else m k') := by
  obtain ⟨hi, hnf, n0, hn0, j0, hj0, hij0, hb0⟩ := hr.findInsertSlot_spec hs
  have hmp := hr.shape.mirrorPos_eq hi
  have hc : (h2 (hash k)).toNat < 0x80 := h2_lt hh
  have hcE : h2 (hash k) ≠ ctrlEmpty := fun he ↦ by rw [he] at hc; exact absurd hc (by decide)
  -- The mirror is the bucket itself or beyond the buckets.
  have hmp' : mirrorPos t.mask i = i ∨ t.mask < mirrorPos t.mask i := by
    by_cases h16 : 16 ≤ t.mask + 1
    · by_cases hi16 : 16 ≤ i
      · exact .inl ((hmp.1 h16).1 hi16)
      · exact .inr (by rw [(hmp.1 h16).2 (by omega)]; omega)
    · exact .inr (by rw [hmp.2 (by omega)]; omega)
  -- Below the trailing group, only bucket `i` changes.
  have hctrl : ∀ j ≤ t.mask, j ≠ i → (t.setSlot i k v (h2 (hash k))).ctrl j = t.ctrl j :=
    fun j hj hne ↦ by
      simp only [setSlot]
      rw [ite_eq_right]
      rintro (h | h)
      · exact hne h
      · rcases hmp' with h' | h' <;> omega
  have hfi : (t.setSlot i k v (h2 (hash k))).Full i := by
    simp only [Full, setSlot, true_or, ↓reduceIte]; exact hc
  have hfull' : ∀ j ≤ t.mask, j ≠ i → ((t.setSlot i k v (h2 (hash k))).Full j ↔ t.Full j) :=
    fun j hj hne ↦ by unfold Full; rw [hctrl j hj hne]
  have hkey : ∀ j ≤ t.mask, t.Full j → t.key j ≠ k := fun j hj hf he ↦ by
    have := hr.full j hj hf; rw [he, hk] at this; cases this
  -- Bytes of the groups: the new control bytes are `EMPTY` only where the old ones were.
  have hnotE : ∀ x, (t.setSlot i k v (h2 (hash k))).ctrl x = ctrlEmpty → t.ctrl x = ctrlEmpty :=
    fun x hx ↦ by
      simp only [setSlot] at hx
      split at hx
      · exact absurd hx hcE
      · exact hx
  -- Counts.
  have e1 : (t.setSlot i k v (h2 (hash k))).count none =
      ((List.range (t.mask + 1)).filter fun j ↦ decide ((t.setSlot i k v (h2 (hash k))).Full j)).length :=
    rfl
  have e2 : t.count none = ((List.range (t.mask + 1)).filter fun j ↦ decide (t.Full j)).length := rfl
  have e3 : (t.setSlot i k v (h2 (hash k))).count (some ctrlDeleted) =
      ((List.range (t.mask + 1)).filter
        fun j ↦ (t.setSlot i k v (h2 (hash k))).ctrl j == ctrlDeleted).length := rfl
  have e4 : t.count (some ctrlDeleted) =
      ((List.range (t.mask + 1)).filter fun j ↦ t.ctrl j == ctrlDeleted).length := rfl
  have hcnone := filter_len_update (i := i) (p := fun j ↦ decide (t.Full j))
    (q := fun j ↦ decide ((t.setSlot i k v (h2 (hash k))).Full j)) (t.mask + 1) (by omega)
    fun j hj hne ↦ by simp only [hfull' j (by omega) hne]
  have hcdel := filter_len_update (i := i) (p := fun j ↦ t.ctrl j == ctrlDeleted)
    (q := fun j ↦ (t.setSlot i k v (h2 (hash k))).ctrl j == ctrlDeleted) (t.mask + 1) (by omega)
    fun j hj hne ↦ by simp only [hctrl j (by omega) hne]
  rw [← e1, ← e2] at hcnone
  rw [← e3, ← e4] at hcdel
  have hsi : (t.setSlot i k v (h2 (hash k))).ctrl i = h2 (hash k) := by simp [setSlot]
  have hcD : (h2 (hash k) == ctrlDeleted) = false := by
    rw [beq_eq_false_iff_ne]; intro he; rw [he] at hc; exact absurd hc (by decide)
  simp only [hnf, hfi, decide_false, decide_true, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero] at hcnone
  simp only [hsi, hcD, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcdel
  have hgr := hr.growth
  have hit := hr.items
  refine ⟨hr.pow2, hr.small, fun h0 ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj hf ↦ ?_,
    fun j hj hf ↦ ?_, fun j hj j' hj' hf hf' he ↦ ?_, fun k' v' hk' ↦ ?_, ?_, ?_⟩
  · -- The empty table has no room: its slot is `EMPTY` and it has nothing to grow into.
    have h0' : t.mask = 0 := h0
    obtain ⟨-, hg0, hE⟩ := hr.empty h0'
    have := hg (hE i (by omega))
    omega
  · by_cases hji : j = i
    · subst hji; exact .inr (.inr hfi)
    · rw [hctrl j hj hji]
      rcases hr.ctrlOk j hj with h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr ((hfull' j hj hji).2 h))
  · -- The trailing group.
    have hm := hr.mirror j hj
    simp only [setSlot, trail] at hm ⊢
    by_cases h16 : 16 ≤ t.mask + 1
    · simp only [h16, ↓reduceIte] at hm ⊢
      have hmpi := hmp.1 h16
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left (.inr (hmpi.2 (by omega)).symm), ite_eq_left (.inl rfl)]
      · rw [ite_eq_right, ite_eq_right, hm]
        · rintro (h | h)
          · exact hji h
          · by_cases hi16 : 16 ≤ i
            · rw [hmpi.1 hi16] at h; omega
            · rw [hmpi.2 (by omega)] at h; omega
        · rintro (h | h)
          · omega
          · by_cases hi16 : 16 ≤ i
            · rw [hmpi.1 hi16] at h; omega
            · rw [hmpi.2 (by omega)] at h; omega
    · have hmpi := hmp.2 (by omega)
      simp only [h16, ↓reduceIte] at hm ⊢
      rw [hmpi]
      by_cases hlow : t.mask + 1 + j < 16
      · simp only [hlow, ↓reduceIte] at hm ⊢
        rw [ite_eq_right (by omega), hm]
      · simp only [hlow, ↓reduceIte] at hm ⊢
        by_cases hq : t.mask + 1 + j - 16 = i
        · rw [ite_eq_left (.inr (by omega)), ite_eq_left (.inl hq)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), hm]
  · by_cases hji : j = i
    · subst hji; simp [setSlot]
    · have hfo := (hfull' j hj hji).1 hf
      simp only [setSlot, hji, ↓reduceIte, hkey j hj hfo]
      exact hr.full j hj hfo
  · by_cases hji : j = i
    · subst hji; simp [setSlot]
    · have hfo := (hfull' j hj hji).1 hf
      rw [hctrl j hj hji]
      simp only [setSlot, hji, ↓reduceIte]
      exact hr.h2Ok j hj hfo
  · by_cases hji : j = i
    · subst hji
      by_contra hne
      have hfo := (hfull' j' hj' (Ne.symm hne)).1 hf'
      simp only [setSlot, ↓reduceIte, Ne.symm hne] at he
      exact hkey j' hj' hfo he.symm
    · by_cases hji' : j' = i
      · subst hji'
        have hfo := (hfull' j hj hji).1 hf
        simp only [setSlot, ↓reduceIte, hji] at he
        exact absurd he (hkey j hj hfo)
      · have := hr.uniq j hj j' hj' ((hfull' j hj hji).1 hf) ((hfull' j' hj' hji').1 hf')
        simp only [setSlot, hji, hji', ↓reduceIte] at he
        exact this he
  · simp only [probeAt_setSlot, setSlot_mask]
    by_cases hkk : k' = k
    · subst hkk
      refine ⟨n0, hn0, j0, hj0, by rw [hij0]; exact hfi, by rw [hij0]; simp [setSlot],
        fun n' hn' j' hj' he ↦ hb0 n' hn' j' hj' (hnotE _ he)⟩
    · simp only [hkk, ↓reduceIte] at hk'
      obtain ⟨n, hn, j, hj, hf, hkey', hb⟩ := hr.reach k' v' hk'
      have hle : (t.probeAt (hash k') n + j) &&& t.mask ≤ t.mask := Nat.and_le_right
      have hne : (t.probeAt (hash k') n + j) &&& t.mask ≠ i := fun he ↦ hnf (he ▸ hf)
      refine ⟨n, hn, j, hj, (hfull' _ hle hne).2 hf, ?_,
        fun n' hn' j' hj' he ↦ hb n' hn' j' hj' (hnotE _ he)⟩
      simp only [setSlot, hne, ↓reduceIte]
      exact hkey'
  · show t.items + 1 = _
    omega
  · show (if t.ctrl i = ctrlEmpty then t.growth - 1 else t.growth) + (t.items + 1) +
      (t.setSlot i k v (h2 (hash k))).count (some ctrlDeleted) = capOf t.mask
    rcases hr.ctrlOk i hi with he | hd | hf
    · have hg' := hg he
      have hnd : (t.ctrl i == ctrlDeleted) = false := by rw [he]; decide
      rw [hnd] at hcdel
      simp only [he, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcdel ⊢
      omega
    · have hne : t.ctrl i ≠ ctrlEmpty := by rw [hd]; decide
      have hnd : (t.ctrl i == ctrlDeleted) = true := by rw [hd]; decide
      rw [hnd] at hcdel
      simp only [hne, ↓reduceIte] at hcdel ⊢
      omega
    · exact absurd hf hnf

/-! ## Lookup -/

/-- A full byte of a group is its bucket's: the trailing bytes mirror the buckets, and a small
table's bytes past its buckets and below 16 are `EMPTY`. -/
theorem Shape.ctrl_full (hr : t.Shape) {pos j : Nat} (hpos : pos ≤ t.mask) (hj : j < 16)
    (hf : (t.ctrl (pos + j)).toNat < 0x80) : t.ctrl (pos + j) = t.ctrl ((pos + j) &&& t.mask) := by
  by_cases h16 : 16 ≤ t.mask + 1
  · exact hr.ctrl_group h16 hpos hj
  rw [hr.and_mask]
  by_cases hle : pos + j ≤ t.mask
  · rw [Nat.mod_eq_of_lt (by omega)]
  obtain ⟨d, hd⟩ : ∃ d, pos + j = t.mask + 1 + d := ⟨pos + j - (t.mask + 1), by omega⟩
  have hm := hr.mirror d (by omega)
  simp only [trail, h16, ↓reduceIte] at hm
  rw [hd] at hf ⊢
  by_cases hlow : t.mask + 1 + d < 16
  · simp only [hlow, ↓reduceIte] at hm
    rw [hm] at hf; exact absurd hf (by decide)
  · simp only [hlow, ↓reduceIte] at hm
    obtain ⟨b, hb⟩ := hr.pow2
    have hb4 : b ≤ 4 := by
      by_contra hgt
      have : 2 ^ 5 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨c, hc⟩ : t.mask + 1 ∣ 16 := by rw [hb]; exact Nat.pow_dvd_pow 2 hb4
    rw [hm]
    conv_rhs => rw [show t.mask + 1 + d = (t.mask + 1 + d - 16) + (t.mask + 1) * c by omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show t.mask + 1 + d - 16 < t.mask + 1 by omega)]

/-- A bucket in the window of a group is a byte of the group that holds the bucket's control byte
(itself, or its mirror past the buckets). -/
theorem Shape.byte_of_bucket (hr : t.Shape) {pos j : Nat} (hpos : pos ≤ t.mask) (hj : j < 16) :
    ∃ j' < 16, (pos + j') &&& t.mask = (pos + j) &&& t.mask ∧
      t.ctrl (pos + j') = t.ctrl ((pos + j) &&& t.mask) := by
  by_cases h16 : 16 ≤ t.mask + 1
  · exact ⟨j, hj, rfl, hr.ctrl_group h16 hpos hj⟩
  obtain ⟨b, hb⟩ := hr.pow2
  have hb4 : b ≤ 4 := by
    by_contra hgt
    have : 2 ^ 5 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨c, hc⟩ : t.mask + 1 ∣ 16 := by rw [hb]; exact Nat.pow_dvd_pow 2 hb4
  set e := (pos + j) &&& t.mask with he
  have hel : e ≤ t.mask := Nat.and_le_right
  by_cases hge : pos ≤ e
  · refine ⟨e - pos, by omega, ?_, ?_⟩
    · rw [show pos + (e - pos) = e by omega, hr.and_mask, Nat.mod_eq_of_lt (by omega)]
    · rw [show pos + (e - pos) = e by omega]
  · refine ⟨e + 16 - pos, by omega, ?_, ?_⟩
    · rw [show pos + (e + 16 - pos) = e + (t.mask + 1) * c by omega, hr.and_mask,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · have hm := hr.mirror (e + 16 - (t.mask + 1)) (by omega)
      simp only [trail, h16, ↓reduceIte, show ¬ (t.mask + 1 + (e + 16 - (t.mask + 1)) < 16) by omega]
        at hm
      rw [show pos + (e + 16 - pos) = t.mask + 1 + (e + 16 - (t.mask + 1)) by omega, hm]
      congr 1; omega

/-- What the probe finds is a matching byte's bucket. -/
theorem probe_some [DecidableEq K] (t : RawTable K V) (k : K) :
    ∀ fuel pos stride i, pos ≤ t.mask → t.probe hash k fuel pos stride = some i →
      ∃ p ≤ t.mask, ∃ j < 16, t.hit hash k p j = true ∧ i = (p + j) &&& t.mask
  | 0, _, _, _, _, h => by simp [probe] at h
  | fuel + 1, pos, stride, i, hp, h => by
    simp only [probe] at h
    split at h
    · rename_i j hj
      cases h
      exact ⟨pos, hp, j, List.mem_range.1 (List.mem_of_find?_eq_some hj), List.find?_some hj, rfl⟩
    · split at h
      · cases h
      · exact probe_some t k fuel _ _ i Nat.and_le_right h

/-- The probe finds a key that lies in a group of its sequence from group `s` on, with no `EMPTY`
byte in the groups before it. -/
theorem probe_reach [DecidableEq K] (t : RawTable K V) (k : K) (h : Nat) :
    ∀ fuel s, (∃ n, s ≤ n ∧ n < s + fuel ∧ (∃ j < 16, t.hit hash k (t.probeAt h n) j = true) ∧
        ∀ n', s ≤ n' → n' < n → ∀ j < 16, t.ctrl (t.probeAt h n' + j) ≠ ctrlEmpty) →
      ∃ i, t.probe hash k fuel (t.probeAt h s) (16 * s) = some i
  | 0, _, ⟨_, h1, h2, _⟩ => by omega
  | fuel + 1, s, ⟨n, h1, h2, ⟨j, hj, hh⟩, hne⟩ => by
    simp only [probe]
    split
    · exact ⟨_, rfl⟩
    · rename_i hn
      have hs : s ≠ n := by
        rintro rfl
        exact List.find?_eq_none.1 hn j (List.mem_range.2 hj) hh
      have hany : ((List.range 16).any fun j ↦ t.ctrl (t.probeAt h s + j) == ctrlEmpty) =
          false := by
        rw [List.any_eq_false]
        intro j' hj' he
        exact hne s le_rfl (by omega) j' (List.mem_range.1 hj') (beq_iff_eq.1 he)
      rw [hany]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have := probe_reach t k h fuel (s + 1)
        ⟨n, by omega, by omega, ⟨j, hj, hh⟩, fun n' h1' h2' ↦ hne n' (by omega) h2'⟩
      rwa [show t.probeAt h (s + 1) = (t.probeAt h s + 16 * s + 16) &&& t.mask from rfl,
        show 16 * (s + 1) = 16 * s + 16 by omega] at this

/-- **`find` finds a key of `m` at a bucket holding it.** -/
theorem Rep.find_some [DecidableEq K] (hr : t.Rep hash m) {k : K} (hh : hash k < 2 ^ 64) {i : Nat}
    (h : t.find hash k = some i) : i ≤ t.mask ∧ t.Full i ∧ t.key i = k ∧ m k = some (t.val i) := by
  obtain ⟨p, hp, j, hj, hhit, rfl⟩ := probe_some t k _ _ _ _ Nat.and_le_right h
  simp only [hit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hhit
  obtain ⟨hc, hk⟩ := hhit
  have hlt : (t.ctrl (p + j)).toNat < 0x80 := by rw [hc]; exact h2_lt hh
  have hf : t.Full ((p + j) &&& t.mask) := by
    unfold Full; rw [← hr.shape.ctrl_full hp hj hlt]; exact hlt
  have := hr.full _ Nat.and_le_right hf
  rw [hk] at this
  exact ⟨Nat.and_le_right, hf, hk, this⟩

/-- **`find` finds nothing `m` does not hold.** -/
theorem Rep.find_of_not_mem [DecidableEq K] (hr : t.Rep hash m) {k : K} (hh : hash k < 2 ^ 64)
    (hk : m k = none) : t.find hash k = none := by
  rcases h : t.find hash k with _ | i
  · rfl
  · rw [(hr.find_some hh h).2.2.2] at hk
    cases hk

/-- **`find` finds every key `m` holds**, at a bucket holding its value. -/
theorem Rep.find_of_mem [DecidableEq K] (hr : t.Rep hash m) {k : K} {v : V}
    (hk : m k = some v) (hh : hash k < 2 ^ 64) :
    ∃ i, t.find hash k = some i ∧ t.key i = k ∧ t.val i = v := by
  obtain ⟨n, hn, j, hj, hf, hkey, hne⟩ := hr.reach k v hk
  obtain ⟨j', hj', hb, hc⟩ := hr.shape.byte_of_bucket (probeAt_le t (hash k) n) hj
  have hhit : t.hit hash k (t.probeAt (hash k) n) j' = true := by
    simp only [hit, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    refine ⟨?_, by rw [hb]; exact hkey⟩
    rw [hc, hr.h2Ok _ Nat.and_le_right hf, hkey]
  obtain ⟨i, hi⟩ := probe_reach t k (hash k) (t.mask + 1) 0
    ⟨n, Nat.zero_le _, by omega, ⟨j', hj', hhit⟩, fun n' _ h' ↦ hne n' h'⟩
  have hfi : t.find hash k = some i := hi
  obtain ⟨-, -, h1, h2⟩ := hr.find_some hh hfi
  rw [hk] at h2
  exact ⟨i, hfi, h1, (Option.some.inj h2).symm⟩

end RawTable

end

#guard_axioms RawTable.Rep.findInsertSlot_spec
#guard_axioms RawTable.Rep.insert
#guard_axioms RawTable.Rep.find_of_not_mem

end ProverAsm.Runtime.HashTable
