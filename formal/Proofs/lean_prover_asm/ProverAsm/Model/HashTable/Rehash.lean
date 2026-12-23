module

public import ProverAsm.Model.HashTable.Insert
import ProverAsm.Heavy

/-!
# hashbrown's `reserve_rehash` on the table's values

`RawTable::reserve_rehash` (one more entry, `Infallible`) either moves the entries into a new,
larger table (`resize`) or, when at least half the capacity is taken by `DELETED` buckets, rehashes
them in place (`rehash_in_place`). Both are stated here as the machine code runs them:

- `RawTable.insertFrom hash src t is`: the entries of `src`'s buckets `is`, in order, each into its
  `find_insert_slot` of `t` (`setSlot`): `resize`'s loop, over `src`'s full buckets (`fullList`)
  into a table of `EMPTY` buckets. `insertFrom_rep`: it holds `src`'s map.
- `RawTable.prepare`: `prepare_rehash_in_place`: full buckets to `DELETED`, the others to `EMPTY`,
  the trailing group rewritten (`withCtrl`).
- `RawTable.placeStep`, `place`, `rehashLoop`: the in-place loop over the buckets: a `DELETED`
  bucket's entry goes to its insert slot; if that is in the same group of the entry's probe
  sequence as the bucket, the bucket is just marked full (`sameGroup`); else to an `EMPTY` slot it
  moves, and with a `DELETED` slot it swaps, and the loop goes on with the entry swapped in.
- `rehashInPlace_rep`: the result, its `growth_left` the capacity less the items, holds the map.
-/

namespace ProverAsm.Runtime.HashTable

@[expose] public section

namespace RawTable

variable {K V : Type}

/-! ## Control bytes -/

/-- Bucket `i`'s control byte and its mirror set to `c`. -/
def setCtrl (t : RawTable K V) (i : Nat) (c : UInt8) : RawTable K V :=
  { t with ctrl := fun j ↦ if j = i ∨ j = mirrorPos t.mask i then c else t.ctrl j }

/-- Bucket `dst` given bucket `src`'s entry. -/
def move (t : RawTable K V) (src dst : Nat) : RawTable K V :=
  { t with key := fun j ↦ if j = dst then t.key src else t.key j
           val := fun j ↦ if j = dst then t.val src else t.val j }

/-- Buckets `a` and `b`'s entries exchanged. -/
def swap (t : RawTable K V) (a b : Nat) : RawTable K V :=
  { t with key := fun j ↦ if j = a then t.key b else if j = b then t.key a else t.key j
           val := fun j ↦ if j = a then t.val b else if j = b then t.val a else t.val j }

/-- The trailing group's byte `j` of a table whose buckets' bytes are `f`. -/
def trailOf (mask : Nat) (f : Nat → UInt8) (j : Nat) : UInt8 :=
  if 16 ≤ mask + 1 then f j else if mask + 1 + j < 16 then ctrlEmpty else f (mask + 1 + j - 16)

/-- The buckets' control bytes `f`, the trailing group mirroring them. -/
def withCtrl (t : RawTable K V) (f : Nat → UInt8) : RawTable K V :=
  { t with ctrl := fun j ↦ if j ≤ t.mask then f j
      else if j < t.mask + 1 + 16 then trailOf t.mask f (j - (t.mask + 1)) else ctrlEmpty }

/-- `prepare_rehash_in_place`: full buckets `DELETED`, the others `EMPTY`. -/
def prepare (t : RawTable K V) : RawTable K V :=
  t.withCtrl fun j ↦ if t.Full j then ctrlDeleted else ctrlEmpty

/-- A bucket that holds an entry: full or `DELETED`. -/
def Live (t : RawTable K V) (b : Nat) : Prop := t.Full b ∨ t.ctrl b = ctrlDeleted

/-- The full buckets, in order. -/
def fullList (t : RawTable K V) : List Nat := (List.range (t.mask + 1)).filter fun i ↦ decide (t.Full i)

/-! ## `resize` -/

variable (hash : K → Nat)

/-- The entries of `src`'s buckets `is`, in order, each into its insert slot of `t`. -/
def insertFrom (src : RawTable K V) : RawTable K V → List Nat → RawTable K V
  | t, [] => t
  | t, i :: is =>
    insertFrom src (t.setSlot ((t.findInsertSlot (hash (src.key i))).getD 0) (src.key i) (src.val i)
      (h2 (hash (src.key i)))) is

/-- The map `m` with the entries of `src`'s buckets `is` added, in order. -/
def mapFrom [DecidableEq K] (src : RawTable K V) (m : K → Option V) : List Nat → K → Option V
  | [] => m
  | i :: is => mapFrom src (fun k ↦ if k = src.key i then some (src.val i) else m k) is

/-! ## The in-place rehash -/

/-- The machine's test of bucket `i` and slot `j` in the same group of the probe sequence from
`pos`: `((i - pos) ^ (j - pos)) & mask < 16`, the differences on 64 bits. -/
def sameGroup (mask pos i j : Nat) : Bool :=
  decide ((((i + 2 ^ 64 - pos) % 2 ^ 64) ^^^ ((j + 2 ^ 64 - pos) % 2 ^ 64)) &&& mask < 16)

/-- One step on the `DELETED` bucket `i`: its entry's slot `ni`; marked full in place if `ni` is in
its group; else moved to an `EMPTY` `ni` (done), or swapped with a `DELETED` `ni` (not done). -/
def placeStep (t : RawTable K V) (i : Nat) : RawTable K V × Bool :=
  let h := hash (t.key i)
  let ni := (t.findInsertSlot h).getD 0
  if sameGroup t.mask (h &&& t.mask) i ni then (t.setCtrl i (h2 h), true)
  else if t.ctrl ni = ctrlEmpty then (((t.setCtrl ni (h2 h)).setCtrl i ctrlEmpty).move i ni, true)
  else (((t.setCtrl ni (h2 h))).swap i ni, false)

/-- The work on bucket `i`, for at most `fuel` steps. -/
def place (t : RawTable K V) (i : Nat) : Nat → RawTable K V
  | 0 => t
  | fuel + 1 =>
    if t.ctrl i = ctrlDeleted then
      if (placeStep hash t i).2 then (placeStep hash t i).1 else place (placeStep hash t i).1 i fuel
    else t

/-- The loop over the `n` buckets from `i`. -/
def rehashLoop : RawTable K V → Nat → Nat → RawTable K V
  | t, _, 0 => t
  | t, i, n + 1 => rehashLoop (place hash t i (t.mask + 2)) (i + 1) n

/-- **`rehash_in_place`**: prepared, every bucket placed, `growth_left` the capacity less the
items. -/
def rehashInPlace (t : RawTable K V) : RawTable K V :=
  let t1 := rehashLoop hash t.prepare 0 (t.mask + 1)
  { t1 with growth := capOf t.mask - t.items }

/-! ## Facts on control bytes -/

variable {hash} {t : RawTable K V} {m : K → Option V} {i : Nat}

@[simp] theorem setCtrl_mask (t : RawTable K V) (i : Nat) (c : UInt8) : (t.setCtrl i c).mask = t.mask := rfl
@[simp] theorem setCtrl_items (t : RawTable K V) (i : Nat) (c : UInt8) : (t.setCtrl i c).items = t.items := rfl
@[simp] theorem setCtrl_key (t : RawTable K V) (i : Nat) (c : UInt8) : (t.setCtrl i c).key = t.key := rfl
@[simp] theorem setCtrl_val (t : RawTable K V) (i : Nat) (c : UInt8) : (t.setCtrl i c).val = t.val := rfl
@[simp] theorem move_mask (t : RawTable K V) (a b : Nat) : (t.move a b).mask = t.mask := rfl
@[simp] theorem move_ctrl (t : RawTable K V) (a b : Nat) : (t.move a b).ctrl = t.ctrl := rfl
@[simp] theorem move_items (t : RawTable K V) (a b : Nat) : (t.move a b).items = t.items := rfl
@[simp] theorem swap_mask (t : RawTable K V) (a b : Nat) : (t.swap a b).mask = t.mask := rfl
@[simp] theorem swap_ctrl (t : RawTable K V) (a b : Nat) : (t.swap a b).ctrl = t.ctrl := rfl
@[simp] theorem swap_items (t : RawTable K V) (a b : Nat) : (t.swap a b).items = t.items := rfl
@[simp] theorem withCtrl_mask (t : RawTable K V) (f : Nat → UInt8) : (t.withCtrl f).mask = t.mask := rfl
@[simp] theorem withCtrl_items (t : RawTable K V) (f : Nat → UInt8) :
    (t.withCtrl f).items = t.items := rfl

theorem probeAt_congr {t t' : RawTable K V} (hm : t'.mask = t.mask) (h : Nat) :
    ∀ n, t'.probeAt h n = t.probeAt h n
  | 0 => by simp [probeAt, hm]
  | n + 1 => by simp only [probeAt, probeAt_congr hm h n, hm]

/-- A bucket's mirror holds its byte. -/
theorem Shape.ctrl_mirrorPos (hs : t.Shape) {i : Nat} (hi : i ≤ t.mask) :
    t.ctrl (mirrorPos t.mask i) = t.ctrl i := by
  have hmp := hs.mirrorPos_eq hi
  by_cases h16 : 16 ≤ t.mask + 1
  · by_cases hi16 : 16 ≤ i
    · rw [(hmp.1 h16).1 hi16]
    · rw [(hmp.1 h16).2 (by omega), hs.mirror i (by omega)]
      simp [trail, h16]
  · rw [hmp.2 (by omega), show i + 16 = t.mask + 1 + (i + 16 - (t.mask + 1)) by omega,
      hs.mirror _ (by omega)]
    simp only [trail, h16, ↓reduceIte, show ¬ (t.mask + 1 + (i + 16 - (t.mask + 1)) < 16) by omega]
    congr 1; omega

/-- A bucket's mirror is not another bucket, and not another bucket's mirror. -/
theorem Shape.mirrorPos_ne (hs : t.Shape) {i j : Nat} (hi : i ≤ t.mask) (hj : j ≤ t.mask)
    (hne : i ≠ j) : mirrorPos t.mask i ≠ j ∧ mirrorPos t.mask i ≠ mirrorPos t.mask j := by
  have hmi := hs.mirrorPos_eq hi
  have hmj := hs.mirrorPos_eq hj
  by_cases h16 : 16 ≤ t.mask + 1
  · constructor
    · by_cases hi16 : 16 ≤ i
      · rw [(hmi.1 h16).1 hi16]; exact hne
      · rw [(hmi.1 h16).2 (by omega)]; omega
    · by_cases hi16 : 16 ≤ i <;> by_cases hj16 : 16 ≤ j
      · rw [(hmi.1 h16).1 hi16, (hmj.1 h16).1 hj16]; exact hne
      · rw [(hmi.1 h16).1 hi16, (hmj.1 h16).2 (by omega)]; omega
      · rw [(hmi.1 h16).2 (by omega), (hmj.1 h16).1 hj16]; omega
      · rw [(hmi.1 h16).2 (by omega), (hmj.1 h16).2 (by omega)]; omega
  · rw [hmi.2 (by omega), hmj.2 (by omega)]
    omega

/-- **Setting a non-full bucket's byte keeps every full byte.** -/
theorem Shape.setCtrl_full (hs : t.Shape) {p x : Nat} (hp : p ≤ t.mask) (hnf : ¬ t.Full p)
    (c : UInt8) (hx : (t.ctrl x).toNat < 0x80) : (t.setCtrl p c).ctrl x = t.ctrl x := by
  have hn : ¬ (x = p ∨ x = mirrorPos t.mask p) := by
    rintro (rfl | rfl)
    · exact hnf hx
    · rw [hs.ctrl_mirrorPos hp] at hx; exact hnf hx
  simp only [RawTable.setCtrl, hn, ↓reduceIte]

/-- Bucket `j`'s byte, `j` another bucket. -/
theorem Shape.setCtrl_other (hs : t.Shape) {p j : Nat} (hp : p ≤ t.mask) (hj : j ≤ t.mask)
    (hne : j ≠ p) (c : UInt8) : (t.setCtrl p c).ctrl j = t.ctrl j := by
  have hn : ¬ (j = p ∨ j = mirrorPos t.mask p) := by
    rintro (h | h)
    · exact hne h
    · exact (hs.mirrorPos_ne hp hj (fun h' ↦ hne h'.symm)).1 h.symm
  simp only [RawTable.setCtrl, hn, ↓reduceIte]

theorem setCtrl_self (t : RawTable K V) (p : Nat) (c : UInt8) : (t.setCtrl p c).ctrl p = c := by
  simp [setCtrl]

/-- **Setting a bucket's byte to `EMPTY`, `DELETED` or a full one keeps the shape.** -/
theorem Shape.setCtrl (hs : t.Shape) {p : Nat} (hp : p ≤ t.mask) {c : UInt8}
    (hc : c = ctrlEmpty ∨ c = ctrlDeleted ∨ c.toNat < 0x80) : (t.setCtrl p c).Shape := by
  have hmp := hs.mirrorPos_eq hp
  refine ⟨hs.pow2, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · show _ ∨ _ ∨ ((t.setCtrl p c).ctrl j).toNat < 0x80
    by_cases hjp : j = p
    · subst hjp; rw [setCtrl_self]; exact hc
    · rw [hs.setCtrl_other hp hj hjp]; exact hs.ctrlOk j hj
  · have hm := hs.mirror j hj
    show (t.setCtrl p c).ctrl (t.mask + 1 + j) = (t.setCtrl p c).trail j
    unfold trail at hm ⊢
    simp only [RawTable.setCtrl]
    by_cases h16 : 16 ≤ t.mask + 1
    · have hmpi := hmp.1 h16
      have e : (t.mask + 1 + j = p ∨ t.mask + 1 + j = mirrorPos t.mask p) ↔
          (j = p ∨ j = mirrorPos t.mask p) := by
        by_cases hp16 : 16 ≤ p
        · rw [hmpi.1 hp16]; omega
        · rw [hmpi.2 (by omega)]; omega
      simp only [h16, ↓reduceIte, e] at hm ⊢
      rw [hm]
    · have hmpi := hmp.2 (by omega)
      simp only [h16, ↓reduceIte, hmpi] at hm ⊢
      by_cases hlow : t.mask + 1 + j < 16
      · simp only [hlow, ↓reduceIte,
          show ¬ (t.mask + 1 + j = p ∨ t.mask + 1 + j = p + 16) by omega] at hm ⊢
        exact hm
      · simp only [hlow, ↓reduceIte] at hm ⊢
        have e : (t.mask + 1 + j = p ∨ t.mask + 1 + j = p + 16) ↔
            (t.mask + 1 + j - 16 = p ∨ t.mask + 1 + j - 16 = p + 16) := by omega
        simp only [e]
        rw [hm]

theorem Shape.withCtrl (hp : ∃ n, t.mask + 1 = 2 ^ n) {f : Nat → UInt8}
    (hf : ∀ j ≤ t.mask, f j = ctrlEmpty ∨ f j = ctrlDeleted ∨ (f j).toNat < 0x80) :
    (t.withCtrl f).Shape := by
  refine ⟨hp, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · show _ ∨ _ ∨ ((t.withCtrl f).ctrl j).toNat < 0x80
    have hj' : j ≤ t.mask := hj
    simp only [RawTable.withCtrl, hj', ↓reduceIte]
    exact hf j hj'
  · show (t.withCtrl f).ctrl (t.mask + 1 + j) = (t.withCtrl f).trail j
    simp only [RawTable.withCtrl, trail, trailOf,
      show ¬ (t.mask + 1 + j ≤ t.mask) by omega, show t.mask + 1 + j < t.mask + 1 + 16 by omega,
      show t.mask + 1 + j - (t.mask + 1) = j by omega, ↓reduceIte]
    by_cases h16 : 16 ≤ t.mask + 1
    · simp only [h16, show j ≤ t.mask by omega, ↓reduceIte]
    · simp only [h16, ↓reduceIte]
      by_cases hlow : t.mask + 1 + j < 16
      · simp [hlow]
      · simp only [hlow, show t.mask + 1 + j - 16 ≤ t.mask by omega, ↓reduceIte]

/-! ## Counts -/

theorem count_eq {t' : RawTable K V} (hm : t'.mask = t.mask) (c : Option UInt8)
    (h : ∀ j ≤ t.mask, t'.ctrl j = t.ctrl j) : t'.count c = t.count c := by
  unfold count
  rw [hm]
  congr 1
  refine List.filter_congr fun j hj ↦ ?_
  have := List.mem_range.1 hj
  cases c with
  | none => simp only [Full, h j (by omega)]
  | some b => simp only [h j (by omega)]

/-- A count after one bucket's byte changes: the counts of `t'` and `t` differ by bucket `p`'s
bytes. -/
theorem count_update {t' : RawTable K V} (hm : t'.mask = t.mask) {p : Nat} (hp : p ≤ t.mask)
    (h : ∀ j ≤ t.mask, j ≠ p → t'.ctrl j = t.ctrl j) (P : UInt8 → Bool) :
    ((List.range (t'.mask + 1)).filter fun j ↦ P (t'.ctrl j)).length + (if P (t.ctrl p) then 1 else 0) =
      ((List.range (t.mask + 1)).filter fun j ↦ P (t.ctrl j)).length +
        (if P (t'.ctrl p) then 1 else 0) := by
  rw [hm]
  exact filter_len_update (i := p) (p := fun j ↦ P (t.ctrl j)) (q := fun j ↦ P (t'.ctrl j))
    (t.mask + 1) (by omega) fun j hj hne ↦ by simp only [h j (by omega) hne]

theorem count_none_eq (t : RawTable K V) :
    t.count none = ((List.range (t.mask + 1)).filter fun j ↦ decide ((t.ctrl j).toNat < 0x80)).length :=
  rfl

theorem count_some_eq (t : RawTable K V) (b : UInt8) :
    t.count (some b) = ((List.range (t.mask + 1)).filter fun j ↦ t.ctrl j == b).length := rfl

theorem count_le (t : RawTable K V) (c : Option UInt8) : t.count c ≤ t.mask + 1 := by
  unfold count
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## The machine's group test -/

theorem xor_lt_16 {x y : Nat} : x ^^^ y < 16 ↔ x / 16 = y / 16 := by
  have hx : x ^^^ y < 16 ↔ (x ^^^ y) / 16 = 0 := by omega
  rw [hx, show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]
  constructor
  · intro h
    have := congrArg (x >>> 4 ^^^ ·) h
    simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero] at this
    exact this.symm
  · intro h; rw [h, Nat.xor_self]

/-- **The machine's group test**: on a table of at most `2^64` buckets, `i`, `j` and `pos` buckets,
the two offsets from `pos` modulo the buckets' count are in the same 16. -/
theorem sameGroup_iff (hs : t.Shape) (hB : t.mask < 2 ^ 64) {pos i j : Nat} (hpos : pos ≤ t.mask) :
    sameGroup t.mask pos i j = true ↔
      (i + (t.mask + 1) - pos) % (t.mask + 1) / 16 = (j + (t.mask + 1) - pos) % (t.mask + 1) / 16 := by
  obtain ⟨b, hb⟩ := hs.pow2
  have hb64 : b ≤ 64 := by
    by_contra h
    have : 2 ^ 65 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hdvd : t.mask + 1 ∣ 2 ^ 64 := by rw [hb]; exact Nat.pow_dvd_pow 2 hb64
  have hmod : ∀ x, x % 2 ^ 64 % (t.mask + 1) = x % (t.mask + 1) := fun x ↦ Nat.mod_mod_of_dvd x hdvd
  have hoff : ∀ x, (x + 2 ^ 64 - pos) % 2 ^ 64 % (t.mask + 1) = (x + (t.mask + 1) - pos) % (t.mask + 1) := by
    intro x
    rw [hmod]
    obtain ⟨c, hc⟩ := hdvd
    rw [hc, show x + (t.mask + 1) * c - pos = (x + (t.mask + 1) - pos) + (t.mask + 1) * (c - 1) by
      have : 1 ≤ c := by rcases c with _ | c <;> simp_all
      rw [Nat.mul_sub, Nat.mul_one]
      have : t.mask + 1 ≤ (t.mask + 1) * c := Nat.le_mul_of_pos_right _ (by omega)
      omega, Nat.add_mul_mod_self_left]
  unfold sameGroup
  rw [decide_eq_true_iff, hs.and_mask, hb, Nat.xor_mod_two_pow, ← hb, hoff, hoff, xor_lt_16]

/-! ## `resize`: the new table -/

theorem count_all_false (t : RawTable K V) (P : UInt8 → Bool) (h : ∀ j ≤ t.mask, P (t.ctrl j) = false) :
    ((List.range (t.mask + 1)).filter fun j ↦ P (t.ctrl j)).length = 0 := by
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro j hj
  have := List.mem_range.1 hj
  simp [h j (by omega)]

theorem deleted_not_full : ¬ (ctrlDeleted.toNat < 0x80) := by decide
theorem empty_not_full : ¬ (ctrlEmpty.toNat < 0x80) := by decide

/-- **A table of `EMPTY` bytes holds the empty map.** -/
theorem rep_fresh (hp : ∃ n, t.mask + 1 = 2 ^ n) (hsmall : t.mask = 0 ∨ 3 ≤ t.mask)
    (hi : t.items = 0) (hg : t.growth = capOf t.mask)
    (hc : ∀ j < t.mask + 1 + 16, t.ctrl j = ctrlEmpty) : t.Rep hash (fun _ ↦ none) := by
  have hnf : ∀ j < t.mask + 1 + 16, ¬ t.Full j := fun j hj hf ↦ by
    unfold Full at hf; rw [hc j hj] at hf; exact empty_not_full hf
  exact {
    pow2 := hp
    small := hsmall
    empty := fun h0 ↦ ⟨hi, by rw [hg, h0]; rfl, fun j hj ↦ hc j (by omega)⟩
    ctrlOk := fun j hj ↦ .inl (hc j (by omega))
    mirror := fun j hj ↦ by
      rw [hc _ (by omega)]
      unfold trail
      split
      · rw [hc _ (by omega)]
      · split
        · rfl
        · rw [hc _ (by omega)]
    full := fun j hj hf ↦ absurd hf (hnf j (by omega))
    h2Ok := fun j hj hf ↦ absurd hf (hnf j (by omega))
    uniq := fun j hj _ _ hf _ _ ↦ absurd hf (hnf j (by omega))
    reach := fun _ _ h ↦ by cases h
    items := by
      rw [hi, count_none_eq, count_all_false t (fun c ↦ decide (c.toNat < 0x80))
        fun j hj ↦ by simp only [hc j (by omega), decide_eq_false_iff_not]; exact empty_not_full]
    growth := by
      rw [hi, hg, count_some_eq, count_all_false t (fun c ↦ c == ctrlDeleted)
        fun j hj ↦ by simp only [hc j (by omega)]; decide]
      rfl }

/-- `mapFrom` at a key: the entry of the first of the buckets with the key, keys distinct. -/
theorem mapFrom_apply [DecidableEq K] (src : RawTable K V) :
    ∀ (is : List Nat) (m : K → Option V) (k : K), (is.map src.key).Nodup →
      mapFrom src m is k = match is.find? (fun i ↦ decide (src.key i = k)) with
        | some i => some (src.val i)
        | none => m k
  | [], _, _, _ => rfl
  | i :: is, m, k, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    simp only [mapFrom]
    rw [mapFrom_apply src is _ k hnd.2]
    by_cases hk : src.key i = k
    · subst hk
      have : is.find? (fun i' ↦ decide (src.key i' = src.key i)) = none := by
        rw [List.find?_eq_none]
        intro i' hi' he
        exact hnd.1 (List.mem_map.2 ⟨i', hi', of_decide_eq_true he⟩)
      simp [this]
    · simp [hk, Ne.symm hk]

theorem fullList_keys_nodup [DecidableEq K] (hr : t.Rep hash m) : (t.fullList.map t.key).Nodup := by
  refine List.Nodup.map_on (fun a ha b hb he ↦ ?_) (List.nodup_range.filter _)
  simp only [fullList, List.mem_filter, List.mem_range, decide_eq_true_eq] at ha hb
  exact hr.uniq a (by omega) b (by omega) ha.2 hb.2 he

/-- **The full buckets' entries, in order, make the map.** -/
theorem mapFrom_full [DecidableEq K] (hr : t.Rep hash m) : mapFrom t (fun _ ↦ none) t.fullList = m := by
  funext k
  rw [mapFrom_apply t _ _ k (fullList_keys_nodup hr)]
  split
  · rename_i i hi
    have hmem := List.mem_of_find?_eq_some hi
    have hk : t.key i = k := by
      have := List.find?_some hi
      simpa using this
    simp only [fullList, List.mem_filter, List.mem_range, decide_eq_true_eq] at hmem
    rw [← hk, hr.full i (by omega) hmem.2]
  · rename_i hn
    rcases hm : m k with _ | v
    · rfl
    · obtain ⟨n, -, j, -, hf, hkey, -⟩ := hr.reach k v hm
      exfalso
      refine List.find?_eq_none.1 hn ((t.probeAt (hash k) n + j) &&& t.mask) ?_ (by simp [hkey])
      simp only [fullList, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨Nat.lt_succ_of_le Nat.and_le_right, hf⟩

/-- **`resize`'s loop holds the map**: the entries of `src`'s buckets `is`, of distinct keys not in
`m`, inserted into a table holding `m` with room for them, hold `m` with them added. -/
theorem insertFrom_rep [DecidableEq K] (src : RawTable K V) (hh : ∀ k, hash k < 2 ^ 64) :
    ∀ (is : List Nat) (t : RawTable K V) (m : K → Option V), t.Rep hash m →
      (∀ i ∈ is, m (src.key i) = none) → (is.map src.key).Nodup → is.length ≤ t.growth →
      (insertFrom hash src t is).Rep hash (mapFrom src m is)
  | [], _, _, hr, _, _, _ => hr
  | i :: is, t, m, hr, hm, hnd, hg => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨s, hs⟩ := hr.findInsertSlot_isSome (hash (src.key i))
    have hr1 := hr.insert (v := src.val i) (hm i (List.mem_cons_self ..)) (hh _) hs
      (fun _ ↦ by simp at hg; omega)
    simp only [insertFrom, mapFrom, hs, Option.getD_some]
    refine insertFrom_rep src hh is _ _ hr1 (fun i' hi' ↦ ?_) hnd.2 ?_
    · have hne : src.key i' ≠ src.key i := fun he ↦ hnd.1 (List.mem_map.2 ⟨i', hi', he⟩)
      simp only [hne, ↓reduceIte]
      exact hm i' (List.mem_cons_of_mem _ hi')
    · simp only [List.length_cons] at hg
      show is.length ≤ (if t.ctrl s = ctrlEmpty then t.growth - 1 else t.growth)
      split <;> omega

/-! ## The in-place rehash: its invariant -/

/-- **The in-place loop's invariant** at bucket `i`, for the map `m`: the table's shape; no bucket
below `i` `DELETED`; each full bucket's byte its key's `h2`, the bucket in a group of the key's
probe sequence with only full bytes in the groups before; the live buckets (full or `DELETED`)
hold `m`'s entries, one bucket a key; `items` the live buckets' count. -/
structure Inv [DecidableEq K] (hash : K → Nat) (m : K → Option V) (t : RawTable K V) (i : Nat) :
    Prop where
  shape : t.Shape
  below : ∀ j < i, j ≤ t.mask → t.ctrl j ≠ ctrlDeleted
  fullOk : ∀ b ≤ t.mask, t.Full b → t.ctrl b = h2 (hash (t.key b)) ∧
    ∃ n < t.mask + 1, ∃ jj < 16, (t.probeAt (hash (t.key b)) n + jj) &&& t.mask = b ∧
      ∀ n' < n, ∀ j' < 16, (t.ctrl (t.probeAt (hash (t.key b)) n' + j')).toNat < 0x80
  map : ∀ k v, m k = some v ↔ ∃ b ≤ t.mask, t.Live b ∧ t.key b = k ∧ t.val b = v
  uniq : ∀ b ≤ t.mask, ∀ b' ≤ t.mask, t.Live b → t.Live b' → t.key b = t.key b' → b = b'
  items : t.items = t.count none + t.count (some ctrlDeleted)


theorem prepare_ctrl {b : Nat} (hb : b ≤ t.mask) :
    t.prepare.ctrl b = if t.Full b then ctrlDeleted else ctrlEmpty := by
  simp only [prepare, RawTable.withCtrl, hb, ↓reduceIte]

/-- **The invariant from a table holding `m`, prepared.** -/
theorem Rep.inv_prepare [DecidableEq K] (hr : t.Rep hash m) : Inv hash m t.prepare 0 := by
  have hc : ∀ b ≤ t.mask, t.prepare.ctrl b = if t.Full b then ctrlDeleted else ctrlEmpty :=
    fun b hb ↦ prepare_ctrl hb
  have hlive : ∀ b ≤ t.mask, t.prepare.Live b ↔ t.Full b := fun b hb ↦ by
    unfold Live Full
    rw [hc b hb]
    split <;> simp_all [ctrlDeleted, ctrlEmpty]
  have hnf : ∀ b ≤ t.mask, ¬ t.prepare.Full b := fun b hb hf ↦ by
    unfold Full at hf; rw [hc b hb] at hf
    split at hf
    · exact deleted_not_full hf
    · exact empty_not_full hf
  refine ⟨Shape.withCtrl hr.pow2 fun j hj ↦ ?_, fun j hj ↦ absurd hj (Nat.not_lt_zero _),
    fun b hb hf ↦ absurd hf (hnf b hb), fun k v ↦ ?_, fun b hb b' hb' h1 h2 he ↦ ?_, ?_⟩
  · split
    · exact .inr (.inl rfl)
    · exact .inl rfl
  · constructor
    · intro hm
      obtain ⟨n, -, j, -, hf, hkey, -⟩ := hr.reach k v hm
      refine ⟨_, Nat.and_le_right, (hlive _ Nat.and_le_right).2 hf, hkey, ?_⟩
      have := hr.full _ Nat.and_le_right hf
      rw [hkey, hm] at this
      exact (Option.some.inj this).symm
    · rintro ⟨b, hb, hl, rfl, rfl⟩
      exact hr.full b hb ((hlive b hb).1 hl)
  · exact hr.uniq b hb b' hb' ((hlive b hb).1 h1) ((hlive b' hb').1 h2) he
  · rw [show t.prepare.items = t.items from rfl, count_none_eq,
      count_all_false t.prepare (fun c ↦ decide (c.toNat < 0x80)) fun j hj ↦ by
        simpa using hnf j hj, hr.items, count_none_eq, count_some_eq]
    simp only [Nat.zero_add]
    congr 1
    refine List.filter_congr fun j hj ↦ ?_
    have hj' : j ≤ t.mask := by have := List.mem_range.1 hj; omega
    show _ = (t.prepare.ctrl j == ctrlDeleted)
    rw [hc j hj']
    split <;> simp_all [ctrlDeleted, ctrlEmpty]

/-- **The invariant at the end, no bucket `DELETED`**: with `growth_left` the capacity less the
items, the table holds `m`. -/
theorem Inv.rep [DecidableEq K] (hi : Inv hash m t (t.mask + 1)) (hsmall : 3 ≤ t.mask)
    (hcap : t.items ≤ capOf t.mask) :
    ({ t with growth := capOf t.mask - t.items } : RawTable K V).Rep hash m := by
  have hnd : ∀ b ≤ t.mask, t.ctrl b ≠ ctrlDeleted := fun b hb ↦ hi.below b (by omega) hb
  have hlive : ∀ b ≤ t.mask, t.Live b ↔ t.Full b := fun b hb ↦
    ⟨fun h ↦ h.resolve_right (hnd b hb), .inl⟩
  have hdel : t.count (some ctrlDeleted) = 0 := by
    rw [count_some_eq, count_all_false t (fun c ↦ c == ctrlDeleted)]
    intro j hj; simp [hnd j hj]
  have hpa : ∀ h n, ({ t with growth := capOf t.mask - t.items } : RawTable K V).probeAt h n =
      t.probeAt h n := probeAt_congr rfl
  refine ⟨hi.shape.pow2, .inr hsmall, fun h0 ↦ by simp at h0; omega, hi.shape.ctrlOk, hi.shape.mirror,
    fun b hb hf ↦ (hi.map _ _).2 ⟨b, hb, .inl hf, rfl, rfl⟩, fun b hb hf ↦ (hi.fullOk b hb hf).1,
    fun b hb b' hb' hf hf' he ↦ hi.uniq b hb b' hb' (.inl hf) (.inl hf') he,
    fun k v hm ↦ ?_, ?_, ?_⟩
  · obtain ⟨b, hb, hl, rfl, rfl⟩ := (hi.map k v).1 hm
    have hf := (hlive b hb).1 hl
    obtain ⟨-, n, hn, jj, hjj, hpos, hbefore⟩ := hi.fullOk b hb hf
    refine ⟨n, hn, jj, hjj, ?_, ?_, fun n' hn' j' hj' he ↦ ?_⟩
    · rw [hpa]
      show t.Full ((t.probeAt (hash (t.key b)) n + jj) &&& t.mask)
      rw [hpos]; exact hf
    · rw [hpa]
      show t.key ((t.probeAt (hash (t.key b)) n + jj) &&& t.mask) = t.key b
      rw [hpos]
    · rw [hpa] at he
      have := hbefore n' hn' j' hj'
      rw [show t.ctrl _ = ctrlEmpty from he] at this
      exact empty_not_full this
  · show t.items = t.count none
    rw [hi.items, hdel, Nat.add_zero]
  · show capOf t.mask - t.items + t.items + t.count (some ctrlDeleted) = capOf t.mask
    rw [hdel]; omega

/-! ## The in-place rehash: a step -/

theorem mod_add_sub {B pos w : Nat} (hpos : pos < B) (hw : w < B) :
    ((pos + w) % B + B - pos) % B = w := by
  by_cases h : pos + w < B
  · rw [Nat.mod_eq_of_lt h, show pos + w + B - pos = w + B by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hw]
  · have e : (pos + w) % B = pos + w - B := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e, show pos + w - B + B - pos = w by omega, Nat.mod_eq_of_lt hw]

theorem add_mod_sub {B pos i : Nat} (hi : i < B) (hpos : pos < B) :
    (pos + (i + B - pos) % B) % B = i := by
  by_cases h : pos ≤ i
  · have e : (i + B - pos) % B = i - pos := by
      rw [show i + B - pos = (i - pos) + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e, show pos + (i - pos) = i by omega, Nat.mod_eq_of_lt hi]
  · have e : (i + B - pos) % B = i + B - pos := Nat.mod_eq_of_lt (by omega)
    rw [e, show pos + (i + B - pos) = i + B by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

/-- **The machine's group test places the bucket in the slot's group**: if bucket `i` passes the
test against the slot at byte `j0` of group `n` of the probe sequence of `h`, it is a byte of that
group. -/
theorem Shape.group_of_sameGroup (hs : t.Shape) (hB : t.mask < 2 ^ 64) {h n j0 i : Nat}
    (hi : i ≤ t.mask) (hj0 : j0 < 16)
    (hsg : sameGroup t.mask (h &&& t.mask) i ((t.probeAt h n + j0) &&& t.mask) = true) :
    ∃ j1 < 16, (t.probeAt h n + j1) &&& t.mask = i := by
  obtain ⟨b, hb⟩ := hs.pow2
  set B := t.mask + 1 with hBdef
  have hBpos : 0 < B := by omega
  have hpos : h &&& t.mask = h % B := hs.and_mask h
  have hposlt : h % B < B := Nat.mod_lt _ hBpos
  have hpa : ∀ x, (t.probeAt h n + x) &&& t.mask = (h + 16 * tri n + x) % B := fun x ↦ by
    rw [hs.and_mask, probeAt_eq hb, Nat.mod_add_mod]
  rw [hpa] at hsg
  rw [sameGroup_iff hs hB (by rw [hpos]; omega), hpos] at hsg
  set pos := h % B with hposdef
  set d := (i + B - pos) % B with hd
  have hdlt : d < B := Nat.mod_lt _ hBpos
  have hinv : (pos + d) % B = i := add_mod_sub (by omega) hposlt
  by_cases h16 : 16 ≤ B
  · -- `B = 16 · G`.
    have hb4 : 4 ≤ b := by
      by_contra hlt
      have : 2 ^ b < 2 ^ 4 := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    set G := 2 ^ (b - 4) with hG
    have hBG : B = 16 * G := by
      rw [hb, hG, show b = 4 + (b - 4) by omega, Nat.pow_add]; simp
    have hGpos : 0 < G := Nat.two_pow_pos _
    -- The group's offset from `pos`.
    have hsplit : ∀ x, (h + 16 * tri n + x) % B = (pos + 16 * (tri n % G) + x) % B := fun x ↦ by
      have e1 := Nat.mod_add_div h B
      have e2 := Nat.mod_add_div (tri n) G
      have : h + 16 * tri n + x = (pos + 16 * (tri n % G) + x) + B * (h / B + tri n / G) := by
        rw [hposdef]
        conv_lhs => rw [← e1, ← e2]
        rw [hBG]; ring
      rw [this, Nat.add_mul_mod_self_left]
    have hw : 16 * (tri n % G) + j0 < B := by
      have := Nat.mod_lt (tri n) hGpos; omega
    rw [hsplit, show pos + 16 * (tri n % G) + j0 = pos + (16 * (tri n % G) + j0) by omega,
      mod_add_sub hposlt hw] at hsg
    refine ⟨d % 16, Nat.mod_lt _ (by decide), ?_⟩
    rw [hpa, hsplit]
    have : 16 * (tri n % G) + d % 16 = d := by
      have : (16 * (tri n % G) + j0) / 16 = tri n % G := by omega
      omega
    rw [show pos + 16 * (tri n % G) + d % 16 = pos + d by omega, hinv]
  · -- `B` divides 16: every group's bytes are the buckets from `pos`.
    have hb4 : b < 4 := by
      by_contra hge
      have : 2 ^ 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨c, hc⟩ : B ∣ 16 := by
      rw [show B = 2 ^ b from hb, show (16 : Nat) = 2 ^ 4 from rfl]
      exact Nat.pow_dvd_pow 2 (show b ≤ 4 by omega)
    refine ⟨d, by omega, ?_⟩
    rw [hpa]
    have e1 := Nat.mod_add_div h B
    have : h + 16 * tri n + d = (pos + d) + B * (h / B + c * tri n) := by
      rw [hposdef]
      conv_lhs => rw [← e1]
      rw [hc]; ring
    rw [this, Nat.add_mul_mod_self_left, hinv]

/-- The full bytes of `t` are `t'`'s. -/
def KeepsFull (t t' : RawTable K V) : Prop := ∀ x, (t.ctrl x).toNat < 0x80 → t'.ctrl x = t.ctrl x

theorem KeepsFull.trans {t1 t2 t3 : RawTable K V} (h1 : KeepsFull t1 t2) (h2 : KeepsFull t2 t3) :
    KeepsFull t1 t3 := fun x hx ↦ by
  rw [h2 x (by rw [h1 x hx]; exact hx), h1 x hx]

/-- The slot of a `DELETED` bucket's entry, under the invariant. -/
theorem Inv.slot [DecidableEq K] (hinv : Inv hash m t i) {p : Nat} (hp : p ≤ t.mask)
    (hdel : t.ctrl p = ctrlDeleted) :
    ∃ ni, t.findInsertSlot (hash (t.key p)) = some ni ∧ ni ≤ t.mask ∧ ¬ t.Full ni ∧
      ∃ n < t.mask + 1, ∃ j0 < 16, (t.probeAt (hash (t.key p)) n + j0) &&& t.mask = ni ∧
        ∀ n' < n, ∀ j' < 16, (t.ctrl (t.probeAt (hash (t.key p)) n' + j')).toNat < 0x80 := by
  have hne : ∃ e ≤ t.mask, ¬ t.Full e := ⟨p, hp, by unfold Full; rw [hdel]; exact deleted_not_full⟩
  obtain ⟨ni, hni⟩ := hinv.shape.findInsertSlot_isSome hne (hash (t.key p))
  exact ⟨ni, hni, hinv.shape.findInsertSlot_spec hne hni⟩

/-- A new full bucket's facts: its byte its key's `h2`, in a group of the key's probe sequence with
only full bytes before, carried from `t` to `t'` that keeps `t`'s full bytes. -/
theorem fullOk_new {t t' : RawTable K V} (hm : t'.mask = t.mask) (hk : KeepsFull t t') {k : K}
    {b n j0 : Nat} (hn : n < t.mask + 1) (hj0 : j0 < 16)
    (hpos : (t.probeAt (hash k) n + j0) &&& t.mask = b)
    (hb : ∀ n' < n, ∀ j' < 16, (t.ctrl (t.probeAt (hash k) n' + j')).toNat < 0x80) :
    ∃ n < t'.mask + 1, ∃ jj < 16, (t'.probeAt (hash k) n + jj) &&& t'.mask = b ∧
      ∀ n' < n, ∀ j' < 16, (t'.ctrl (t'.probeAt (hash k) n' + j')).toNat < 0x80 := by
  refine ⟨n, by rw [hm]; exact hn, j0, hj0, by rw [probeAt_congr hm, hm]; exact hpos,
    fun n' hn' j' hj' ↦ ?_⟩
  rw [probeAt_congr hm, hk _ (hb n' hn' j' hj')]
  exact hb n' hn' j' hj'

/-- An old full bucket's facts in `t'`, which keeps its byte and key and `t`'s full bytes. -/
theorem fullOk_old [DecidableEq K] (hinv : Inv hash m t i) {t' : RawTable K V} (hm : t'.mask = t.mask)
    (hk : KeepsFull t t') {b : Nat} (hb : b ≤ t.mask) (hc : t'.ctrl b = t.ctrl b)
    (hkey : t'.key b = t.key b) (hf : t'.Full b) :
    t'.ctrl b = h2 (hash (t'.key b)) ∧
    ∃ n < t'.mask + 1, ∃ jj < 16, (t'.probeAt (hash (t'.key b)) n + jj) &&& t'.mask = b ∧
      ∀ n' < n, ∀ j' < 16, (t'.ctrl (t'.probeAt (hash (t'.key b)) n' + j')).toNat < 0x80 := by
  have hf0 : t.Full b := by unfold Full at hf ⊢; rwa [hc] at hf
  obtain ⟨h1, n, hn, jj, hjj, hpos, hbef⟩ := hinv.fullOk b hb hf0
  rw [hkey, hc]
  exact ⟨h1, fullOk_new hm hk hn hjj hpos hbef⟩

theorem h2_ne_deleted {x : Nat} (hx : x < 2 ^ 64) : h2 x ≠ ctrlDeleted := fun he ↦ by
  have := h2_lt hx; rw [he] at this; exact deleted_not_full this

theorem h2_ne_empty {x : Nat} (hx : x < 2 ^ 64) : h2 x ≠ ctrlEmpty := fun he ↦ by
  have := h2_lt hx; rw [he] at this; exact empty_not_full this

theorem sameGroup_self (mask pos i : Nat) : sameGroup mask pos i i = true := by
  simp [sameGroup, Nat.xor_self]

theorem Shape.move (hs : t.Shape) (a b : Nat) : (t.move a b).Shape := ⟨hs.pow2, hs.ctrlOk, hs.mirror⟩
theorem Shape.swap (hs : t.Shape) (a b : Nat) : (t.swap a b).Shape := ⟨hs.pow2, hs.ctrlOk, hs.mirror⟩

theorem Shape.keepsFull_setCtrl (hs : t.Shape) {p : Nat} (hp : p ≤ t.mask) (hnf : ¬ t.Full p)
    (c : UInt8) : KeepsFull t (t.setCtrl p c) := fun _ hx ↦ hs.setCtrl_full hp hnf c hx

/-- The counts after bucket `p`'s byte goes from `a` to `c`. -/
theorem count_setCtrl (hs : t.Shape) {p : Nat} (hp : p ≤ t.mask) (c : UInt8) (P : UInt8 → Bool) :
    ((List.range (t.mask + 1)).filter fun j ↦ P ((t.setCtrl p c).ctrl j)).length +
        (if P (t.ctrl p) then 1 else 0) =
      ((List.range (t.mask + 1)).filter fun j ↦ P (t.ctrl j)).length + (if P c then 1 else 0) := by
  have := count_update (t := t) (t' := t.setCtrl p c) rfl hp
    (fun j hj hne ↦ hs.setCtrl_other hp hj hne c) P
  rw [setCtrl_self] at this
  exact this

variable [DecidableEq K]

/-- **The step that marks the bucket full in place.** -/
theorem Inv.step_same (hinv : Inv hash m t i) (hh : ∀ k, hash k < 2 ^ 64) (hi : i ≤ t.mask)
    (hdel : t.ctrl i = ctrlDeleted) {n j1 : Nat} (hn : n < t.mask + 1) (hj1 : j1 < 16)
    (hpos : (t.probeAt (hash (t.key i)) n + j1) &&& t.mask = i)
    (hbef : ∀ n' < n, ∀ j' < 16, (t.ctrl (t.probeAt (hash (t.key i)) n' + j')).toNat < 0x80) :
    Inv hash m (t.setCtrl i (h2 (hash (t.key i)))) (i + 1) := by
  set c := h2 (hash (t.key i))
  have hs := hinv.shape
  have hnf : ¬ t.Full i := by unfold Full; rw [hdel]; exact deleted_not_full
  have hkf := hs.keepsFull_setCtrl hi hnf c
  have hc : c.toNat < 0x80 := h2_lt (hh _)
  have hlive : ∀ b ≤ t.mask, (t.setCtrl i c).Live b ↔ t.Live b := fun b hb ↦ by
    by_cases hbi : b = i
    · subst hbi
      unfold Live Full
      rw [setCtrl_self, hdel]
      exact ⟨fun _ ↦ .inr rfl, fun _ ↦ .inl hc⟩
    · unfold Live Full; rw [hs.setCtrl_other hi hb hbi]
  refine ⟨hs.setCtrl hi (.inr (.inr hc)), fun j hj hjm ↦ ?_, fun b hb hf ↦ ?_, fun k v ↦ ?_,
    fun b hb b' hb' h1 h2 he ↦ hinv.uniq b hb b' hb' ((hlive b hb).1 h1) ((hlive b' hb').1 h2) he, ?_⟩
  · by_cases hji : j = i
    · subst hji; rw [setCtrl_self]; exact h2_ne_deleted (hh _)
    · rw [hs.setCtrl_other hi hjm hji]; exact hinv.below j (by omega) hjm
  · by_cases hbi : b = i
    · subst hbi
      exact ⟨setCtrl_self _ _ _, fullOk_new (t := t) (t' := t.setCtrl b c) rfl hkf hn hj1 hpos hbef⟩
    · exact fullOk_old (t' := t.setCtrl i c) hinv rfl hkf hb (hs.setCtrl_other hi hb hbi c) rfl hf
  · rw [hinv.map]
    exact ⟨fun ⟨b, hb, hl, h1, h2⟩ ↦ ⟨b, hb, (hlive b hb).2 hl, h1, h2⟩,
      fun ⟨b, hb, hl, h1, h2⟩ ↦ ⟨b, hb, (hlive b hb).1 hl, h1, h2⟩⟩
  · have h1 := count_setCtrl hs hi c (fun x ↦ decide (x.toNat < 0x80))
    have h2 := count_setCtrl hs hi c (fun x ↦ x == ctrlDeleted)
    simp only [hdel, decide_eq_true hc, beq_self_eq_true, ↓reduceIte] at h1 h2
    have hcd : (c == ctrlDeleted) = false := by simp [h2_ne_deleted (hh _), c]
    rw [hcd] at h2
    simp only [decide_eq_false deleted_not_full, Bool.false_eq_true, ↓reduceIte] at h1 h2
    show t.items = (t.setCtrl i c).count none + (t.setCtrl i c).count (some ctrlDeleted)
    rw [hinv.items, count_none_eq, count_some_eq, count_none_eq, count_some_eq]
    simp only [setCtrl_mask]
    omega

/-- **The step that moves the entry to an `EMPTY` slot**, `ni` in group `n` of its probe sequence
with only full bytes before. -/
theorem Inv.step_empty (hinv : Inv hash m t i) (hh : ∀ k, hash k < 2 ^ 64) (hi : i ≤ t.mask)
    (hdel : t.ctrl i = ctrlDeleted) {ni n j0 : Nat} (hni : ni ≤ t.mask) (hE : t.ctrl ni = ctrlEmpty)
    (hn : n < t.mask + 1) (hj0 : j0 < 16)
    (hpos : (t.probeAt (hash (t.key i)) n + j0) &&& t.mask = ni)
    (hbef : ∀ n' < n, ∀ j' < 16, (t.ctrl (t.probeAt (hash (t.key i)) n' + j')).toNat < 0x80) :
    Inv hash m (((t.setCtrl ni (h2 (hash (t.key i)))).setCtrl i ctrlEmpty).move i ni) (i + 1) := by
  set c := h2 (hash (t.key i))
  have hs := hinv.shape
  have hne : ni ≠ i := by rintro rfl; rw [hE] at hdel; exact absurd hdel (by decide)
  have hc : c.toNat < 0x80 := h2_lt (hh _)
  have hnfi : ¬ t.Full i := by unfold Full; rw [hdel]; exact deleted_not_full
  have hnfn : ¬ t.Full ni := by unfold Full; rw [hE]; exact empty_not_full
  set t1 := t.setCtrl ni c with ht1
  have hs1 : t1.Shape := hs.setCtrl hni (.inr (.inr hc))
  set t2 := t1.setCtrl i ctrlEmpty with ht2
  have hs2 : t2.Shape := hs1.setCtrl hi (.inl rfl)
  have h1i : t1.ctrl i = ctrlDeleted := by rw [hs.setCtrl_other hni hi (Ne.symm hne)]; exact hdel
  have hnf1 : ¬ t1.Full i := by unfold Full; rw [h1i]; exact deleted_not_full
  have hkf : KeepsFull t t2 :=
    (hs.keepsFull_setCtrl hni hnfn c).trans (hs1.keepsFull_setCtrl hi hnf1 ctrlEmpty)
  have c2i : t2.ctrl i = ctrlEmpty := setCtrl_self _ _ _
  have c2n : t2.ctrl ni = c := by rw [hs1.setCtrl_other hi hni hne]; exact setCtrl_self _ _ _
  have c2o : ∀ b ≤ t.mask, b ≠ i → b ≠ ni → t2.ctrl b = t.ctrl b := fun b hb h1 h2 ↦ by
    rw [hs1.setCtrl_other hi hb h1, hs.setCtrl_other hni hb h2]
  set t' := t2.move i ni
  have kn : t'.key ni = t.key i := by simp [t', move, t2, t1]
  have vn : t'.val ni = t.val i := by simp [t', move, t2, t1]
  have ko : ∀ b, b ≠ ni → t'.key b = t.key b := fun b hb ↦ by simp [t', move, t2, t1, hb]
  have vo : ∀ b, b ≠ ni → t'.val b = t.val b := fun b hb ↦ by simp [t', move, t2, t1, hb]
  have lv : ∀ b ≤ t.mask, t'.Live b ↔ (b = ni ∨ (b ≠ i ∧ t.Live b)) := fun b hb ↦ by
    show t2.Live b ↔ _
    by_cases hbi : b = i
    · subst hbi; unfold Live Full; rw [c2i]
      constructor
      · rintro (h | h)
        · exact absurd h empty_not_full
        · exact absurd h (by decide)
      · rintro (h | ⟨h, -⟩)
        · exact absurd h.symm hne
        · exact absurd rfl h
    · by_cases hbn : b = ni
      · subst hbn; unfold Live Full; rw [c2n]; simp [hc]
      · unfold Live Full; rw [c2o b hb hbi hbn]; simp [hbi, hbn]
  refine ⟨hs2.move i ni, fun j hj hjm ↦ ?_, fun b hb hf ↦ ?_, fun k v ↦ ?_,
    fun b hb b' hb' h1 h2 he ↦ ?_, ?_⟩
  · show t2.ctrl j ≠ ctrlDeleted
    by_cases hji : j = i
    · subst hji; rw [c2i]; decide
    · by_cases hjn : j = ni
      · subst hjn; rw [c2n]; exact h2_ne_deleted (hh _)
      · rw [c2o j hjm hji hjn]; exact hinv.below j (by omega) hjm
  · by_cases hbn : b = ni
    · subst hbn
      refine ⟨by show t2.ctrl b = _; rw [c2n, kn], ?_⟩
      rw [kn]
      exact fullOk_new (t := t) (t' := t') rfl hkf hn hj0 hpos hbef
    · have hbi : b ≠ i := by
        rintro rfl; unfold Full at hf; change (t2.ctrl b).toNat < 0x80 at hf
        rw [c2i] at hf; exact empty_not_full hf
      exact fullOk_old (t' := t') hinv rfl hkf hb (c2o b hb hbi hbn) (ko b hbn) hf
  · rw [hinv.map]
    constructor
    · rintro ⟨b, hb, hl, rfl, rfl⟩
      by_cases hbi : b = i
      · subst hbi; exact ⟨ni, hni, (lv ni hni).2 (.inl rfl), kn, vn⟩
      · have hbn : b ≠ ni := by
          rintro rfl; rcases hl with hl | hl
          · exact hnfn hl
          · rw [hE] at hl; exact absurd hl (by decide)
        exact ⟨b, hb, (lv b hb).2 (.inr ⟨hbi, hl⟩), ko b hbn, vo b hbn⟩
    · rintro ⟨b, hb, hl, rfl, rfl⟩
      rcases (lv b hb).1 hl with rfl | ⟨hbi, hl'⟩
      · exact ⟨i, hi, .inr hdel, kn.symm, vn.symm⟩
      · have hbn : b ≠ ni := by
          rintro rfl; rcases hl' with hl' | hl'
          · exact hnfn hl'
          · rw [hE] at hl'; exact absurd hl' (by decide)
        exact ⟨b, hb, hl', (ko b hbn).symm, (vo b hbn).symm⟩
  · -- Each live bucket of `t'` stands for one of `t`: `ni` for `i`.
    let σ : Nat → Nat := fun x ↦ if x = ni then i else x
    have hσ : ∀ x ≤ t.mask, t'.Live x → σ x ≤ t.mask ∧ t.Live (σ x) ∧ t'.key x = t.key (σ x) :=
      fun x hx hl ↦ by
        rcases (lv x hx).1 hl with rfl | ⟨hxi, hl'⟩
        · simp only [σ, ↓reduceIte]; exact ⟨hi, .inr hdel, kn⟩
        · have hxn : x ≠ ni := by
            rintro rfl; rcases hl' with hl' | hl'
            · exact hnfn hl'
            · rw [hE] at hl'; exact absurd hl' (by decide)
          simp only [σ, hxn, ↓reduceIte]; exact ⟨hx, hl', ko x hxn⟩
    have hil : ¬ t'.Live i := fun h ↦ by
      rcases (lv i hi).1 h with h | ⟨h, -⟩
      · exact hne h.symm
      · exact h rfl
    obtain ⟨a1, a2, a3⟩ := hσ b hb h1
    obtain ⟨b1, b2, b3⟩ := hσ b' hb' h2
    have he' := hinv.uniq _ a1 _ b1 a2 b2 (by rw [← a3, ← b3]; exact he)
    simp only [σ] at he'
    by_cases hbn : b = ni <;> by_cases hbn' : b' = ni <;> simp only [hbn, hbn', ↓reduceIte] at he'
    · rw [hbn, hbn']
    · rw [← he'] at h2; exact absurd h2 hil
    · rw [he'] at h1; exact absurd h1 hil
    · exact he'
  · have e1 := count_setCtrl hs hni c (fun x ↦ decide (x.toNat < 0x80))
    have e2 := count_setCtrl hs hni c (fun x ↦ x == ctrlDeleted)
    have e3 := count_setCtrl hs1 hi ctrlEmpty (fun x ↦ decide (x.toNat < 0x80))
    have e4 := count_setCtrl hs1 hi ctrlEmpty (fun x ↦ x == ctrlDeleted)
    have hcd : (c == ctrlDeleted) = false := by simp [h2_ne_deleted (hh _), c]
    simp only [hE, h1i, decide_eq_true hc, hcd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false empty_not_full, decide_eq_false deleted_not_full,
      show (ctrlEmpty == ctrlDeleted) = false by decide] at e1 e2 e3 e4
    show t.items = t2.count none + t2.count (some ctrlDeleted)
    rw [hinv.items, count_none_eq, count_some_eq, count_none_eq, count_some_eq]
    simp only [t2, t1, setCtrl_mask] at e1 e2 e3 e4 ⊢
    omega

/-- **The step that swaps the entry with a `DELETED` slot's**: the bucket stays `DELETED`, with the
slot's entry, and one bucket fewer is `DELETED`. -/
theorem Inv.step_swap (hinv : Inv hash m t i) (hh : ∀ k, hash k < 2 ^ 64) (hi : i ≤ t.mask)
    (hdel : t.ctrl i = ctrlDeleted) {ni n j0 : Nat} (hni : ni ≤ t.mask) (hD : t.ctrl ni = ctrlDeleted)
    (hne : ni ≠ i) (hn : n < t.mask + 1) (hj0 : j0 < 16)
    (hpos : (t.probeAt (hash (t.key i)) n + j0) &&& t.mask = ni)
    (hbef : ∀ n' < n, ∀ j' < 16, (t.ctrl (t.probeAt (hash (t.key i)) n' + j')).toNat < 0x80) :
    let t' := (t.setCtrl ni (h2 (hash (t.key i)))).swap i ni
    Inv hash m t' i ∧ t'.ctrl i = ctrlDeleted ∧
      t'.count (some ctrlDeleted) + 1 = t.count (some ctrlDeleted) := by
  intro t'
  set c := h2 (hash (t.key i))
  have hs := hinv.shape
  have hc : c.toNat < 0x80 := h2_lt (hh _)
  have hnfn : ¬ t.Full ni := by unfold Full; rw [hD]; exact deleted_not_full
  have hgt : i < ni := by
    by_contra hle
    exact hinv.below ni (by omega) hni hD
  set t1 := t.setCtrl ni c with ht1
  have hs1 : t1.Shape := hs.setCtrl hni (.inr (.inr hc))
  have hkf : KeepsFull t t1 := hs.keepsFull_setCtrl hni hnfn c
  have c1n : t1.ctrl ni = c := setCtrl_self _ _ _
  have c1o : ∀ b ≤ t.mask, b ≠ ni → t1.ctrl b = t.ctrl b := fun b hb h ↦ hs.setCtrl_other hni hb h c
  have c1i : t1.ctrl i = ctrlDeleted := by rw [c1o i hi (Ne.symm hne)]; exact hdel
  have kn : t'.key ni = t.key i := by simp [t', swap, hne]
  have vn : t'.val ni = t.val i := by simp [t', swap, hne]
  have ki : t'.key i = t.key ni := by simp [t', swap]
  have vi : t'.val i = t.val ni := by simp [t', swap]
  have ko : ∀ b, b ≠ ni → b ≠ i → t'.key b = t.key b := fun b h1 h2 ↦ by simp [t', swap, h1, h2]
  have vo : ∀ b, b ≠ ni → b ≠ i → t'.val b = t.val b := fun b h1 h2 ↦ by simp [t', swap, h1, h2]
  have lv : ∀ b ≤ t.mask, t'.Live b ↔ t.Live b := fun b hb ↦ by
    show t1.Live b ↔ _
    by_cases hbn : b = ni
    · subst hbn; unfold Live Full; rw [c1n, hD]
      exact ⟨fun _ ↦ .inr rfl, fun _ ↦ .inl hc⟩
    · unfold Live Full; rw [c1o b hb hbn]
  refine ⟨⟨hs1.swap i ni, fun j hj hjm ↦ ?_, fun b hb hf ↦ ?_, fun k v ↦ ?_,
    fun b hb b' hb' h1 h2 he ↦ ?_, ?_⟩, c1i, ?_⟩
  · show t1.ctrl j ≠ ctrlDeleted
    rw [c1o j hjm (by omega)]; exact hinv.below j hj hjm
  · by_cases hbn : b = ni
    · subst hbn
      refine ⟨by show t1.ctrl b = _; rw [c1n, kn], ?_⟩
      rw [kn]
      exact fullOk_new (t := t) (t' := t') rfl hkf hn hj0 hpos hbef
    · have hbi : b ≠ i := by
        rintro rfl; change (t1.ctrl b).toNat < 0x80 at hf
        rw [c1i] at hf; exact deleted_not_full hf
      exact fullOk_old (t' := t') hinv rfl hkf hb (c1o b hb hbn) (ko b hbn hbi) hf
  · -- Swapping `i` and `ni` permutes the live buckets.
    rw [hinv.map]
    let τ : Nat → Nat := fun x ↦ if x = i then ni else if x = ni then i else x
    have hτ : ∀ x ≤ t.mask, τ x ≤ t.mask ∧ t'.key x = t.key (τ x) ∧ t'.val x = t.val (τ x) :=
      fun x hx ↦ by
        by_cases hxi : x = i
        · subst hxi; simp only [τ, ↓reduceIte]; exact ⟨hni, ki, vi⟩
        · by_cases hxn : x = ni
          · subst hxn; simp only [τ, hxi, ↓reduceIte]; exact ⟨hi, kn, vn⟩
          · simp only [τ, hxi, hxn, ↓reduceIte]; exact ⟨hx, ko x hxn hxi, vo x hxn hxi⟩
    have hτl : ∀ x ≤ t.mask, t.Live (τ x) ↔ t.Live x := fun x hx ↦ by
      by_cases hxi : x = i
      · subst hxi; simp only [τ, ↓reduceIte]
        exact ⟨fun _ ↦ .inr hdel, fun _ ↦ .inr hD⟩
      · by_cases hxn : x = ni
        · subst hxn; simp only [τ, hxi, ↓reduceIte]
          exact ⟨fun _ ↦ .inr hD, fun _ ↦ .inr hdel⟩
        · simp only [τ, hxi, hxn, ↓reduceIte]
    have hττ : ∀ x, τ (τ x) = x := fun x ↦ by
      by_cases hxi : x = i
      · subst hxi; simp [τ, hne]
      · by_cases hxn : x = ni
        · subst hxn; simp [τ, hxi]
        · simp [τ, hxi, hxn]
    constructor
    · rintro ⟨b, hb, hl, rfl, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hτ (τ b) (hτ b hb).1
      refine ⟨τ b, (hτ b hb).1, (lv _ (hτ b hb).1).2 ((hτl b hb).2 hl), ?_, ?_⟩
      · rw [h2, hττ]
      · rw [h3, hττ]
    · rintro ⟨b, hb, hl, rfl, rfl⟩
      obtain ⟨h1, h2, h3⟩ := hτ b hb
      exact ⟨τ b, h1, (hτl b hb).2 ((lv b hb).1 hl), h2.symm, h3.symm⟩
  · let τ : Nat → Nat := fun x ↦ if x = i then ni else if x = ni then i else x
    have hτ : ∀ x ≤ t.mask, τ x ≤ t.mask ∧ t'.key x = t.key (τ x) ∧ (t.Live (τ x) ↔ t.Live x) :=
      fun x hx ↦ by
        by_cases hxi : x = i
        · subst hxi; simp only [τ, ↓reduceIte]
          exact ⟨hni, ki, fun _ ↦ .inr hdel, fun _ ↦ .inr hD⟩
        · by_cases hxn : x = ni
          · subst hxn; simp only [τ, hxi, ↓reduceIte]
            exact ⟨hi, kn, fun _ ↦ .inr hD, fun _ ↦ .inr hdel⟩
          · simp only [τ, hxi, hxn, ↓reduceIte]; exact ⟨hx, ko x hxn hxi, by simp⟩
    obtain ⟨a1, a2, a3⟩ := hτ b hb
    obtain ⟨b1, b2, b3⟩ := hτ b' hb'
    have := hinv.uniq _ a1 _ b1 (a3.2 ((lv b hb).1 h1)) (b3.2 ((lv b' hb').1 h2))
      (by rw [← a2, ← b2]; exact he)
    simp only [τ] at this
    by_cases hbi : b = i <;> by_cases hbn : b = ni <;> by_cases hbi' : b' = i <;>
      by_cases hbn' : b' = ni <;> simp only [hbi, hbn, hbi', hbn', hne, ↓reduceIte] at this <;> omega
  · have e1 := count_setCtrl hs hni c (fun x ↦ decide (x.toNat < 0x80))
    have e2 := count_setCtrl hs hni c (fun x ↦ x == ctrlDeleted)
    have hcd : (c == ctrlDeleted) = false := by simp [h2_ne_deleted (hh _), c]
    simp only [hD, decide_eq_true hc, hcd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
      decide_eq_false deleted_not_full] at e1 e2
    show t.items = t1.count none + t1.count (some ctrlDeleted)
    rw [hinv.items, count_none_eq, count_some_eq, count_none_eq, count_some_eq]
    simp only [t1, setCtrl_mask] at e1 e2 ⊢
    omega
  · have e2 := count_setCtrl hs hni c (fun x ↦ x == ctrlDeleted)
    have hcd : (c == ctrlDeleted) = false := by simp [h2_ne_deleted (hh _), c]
    simp only [hD, hcd, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at e2
    show t1.count (some ctrlDeleted) + 1 = _
    rw [count_some_eq, count_some_eq]
    simp only [t1, setCtrl_mask] at e2 ⊢
    omega

/-! ## The in-place rehash: the loops -/

omit [DecidableEq K] in
theorem placeStep_mask (t : RawTable K V) (i : Nat) : (placeStep hash t i).1.mask = t.mask := by
  rw [placeStep]
  split
  · rfl
  · split <;> rfl

omit [DecidableEq K] in
theorem placeStep_items (t : RawTable K V) (i : Nat) : (placeStep hash t i).1.items = t.items := by
  rw [placeStep]
  split
  · rfl
  · split <;> rfl

omit [DecidableEq K] in
theorem place_mask (i : Nat) : ∀ fuel (t : RawTable K V), (place hash t i fuel).mask = t.mask
  | 0, _ => rfl
  | fuel + 1, t => by
    rw [place]; split
    · split
      · exact placeStep_mask t i
      · rw [place_mask i fuel, placeStep_mask]
    · rfl

omit [DecidableEq K] in
theorem place_items (i : Nat) : ∀ fuel (t : RawTable K V), (place hash t i fuel).items = t.items
  | 0, _ => rfl
  | fuel + 1, t => by
    rw [place]; split
    · split
      · exact placeStep_items t i
      · rw [place_items i fuel, placeStep_items]
    · rfl

omit [DecidableEq K] in
theorem rehashLoop_mask : ∀ n (t : RawTable K V) i, (rehashLoop hash t i n).mask = t.mask
  | 0, _, _ => rfl
  | n + 1, t, i => by simp only [rehashLoop]; rw [rehashLoop_mask n, place_mask]

omit [DecidableEq K] in
theorem rehashLoop_items : ∀ n (t : RawTable K V) i, (rehashLoop hash t i n).items = t.items
  | 0, _, _ => rfl
  | n + 1, t, i => by simp only [rehashLoop]; rw [rehashLoop_items n, place_items]

/-- The invariant past a bucket that is not `DELETED`. -/
theorem Inv.succ (hinv : Inv hash m t i) (h : i ≤ t.mask → t.ctrl i ≠ ctrlDeleted) :
    Inv hash m t (i + 1) :=
  { hinv with
    below := fun j hj hjm ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hinv.below j hj hjm
      · exact h hjm }

/-- **One step on a `DELETED` bucket**: done, with the invariant past it; or not, with the bucket
still `DELETED` and one bucket fewer `DELETED`. -/
theorem Inv.placeStep (hinv : Inv hash m t i) (hh : ∀ k, hash k < 2 ^ 64) (hB : t.mask < 2 ^ 64)
    (hi : i ≤ t.mask) (hdel : t.ctrl i = ctrlDeleted) :
    ((placeStep hash t i).2 = true ∧ Inv hash m (placeStep hash t i).1 (i + 1)) ∨
      ((placeStep hash t i).2 = false ∧ Inv hash m (placeStep hash t i).1 i ∧
        (placeStep hash t i).1.ctrl i = ctrlDeleted ∧
        (placeStep hash t i).1.count (some ctrlDeleted) + 1 = t.count (some ctrlDeleted)) := by
  obtain ⟨ni, hsl, hni, hnf, n, hn, j0, hj0, hpos, hbef⟩ := hinv.slot hi hdel
  rw [RawTable.placeStep]
  simp only [hsl, Option.getD_some]
  by_cases hsg : sameGroup t.mask (hash (t.key i) &&& t.mask) i ni = true
  · simp only [hsg, ↓reduceIte]
    rw [← hpos] at hsg
    obtain ⟨j1, hj1, hpos1⟩ := hinv.shape.group_of_sameGroup hB hi hj0 hsg
    exact .inl ⟨by simp, hinv.step_same hh hi hdel hn hj1 hpos1 hbef⟩
  · simp only [hsg, Bool.false_eq_true, ↓reduceIte]
    have hne : ni ≠ i := by rintro rfl; exact hsg (sameGroup_self _ _ _)
    by_cases hE : t.ctrl ni = ctrlEmpty
    · simp only [hE, ↓reduceIte]
      exact .inl ⟨by simp, hinv.step_empty hh hi hdel hni hE hn hj0 hpos hbef⟩
    · simp only [hE, ↓reduceIte]
      have hD : t.ctrl ni = ctrlDeleted := by
        rcases hinv.shape.ctrlOk ni hni with h | h | h
        · exact absurd h hE
        · exact h
        · exact absurd h hnf
      exact .inr ⟨by simp, hinv.step_swap hh hi hdel hni hD hne hn hj0 hpos hbef⟩

/-- **The work on a bucket**, with fuel above the `DELETED` count: the invariant past it. -/
theorem Inv.place (hh : ∀ k, hash k < 2 ^ 64) :
    ∀ fuel (t : RawTable K V), Inv hash m t i → t.mask < 2 ^ 64 → i ≤ t.mask →
      t.count (some ctrlDeleted) < fuel → Inv hash m (RawTable.place hash t i fuel) (i + 1)
  | 0, _, _, _, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, t, hinv, hB, hi, hf => by
    rw [RawTable.place]
    by_cases hdel : t.ctrl i = ctrlDeleted
    · simp only [hdel, ↓reduceIte]
      rcases hinv.placeStep hh hB hi hdel with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
      · simp only [h1, ↓reduceIte]; exact h2
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]
        have hm := placeStep_mask (hash := hash) t i
        exact Inv.place hh fuel (RawTable.placeStep hash t i).1 h2 (by rw [hm]; exact hB)
          (by rw [hm]; exact hi) (by omega)
    · simp only [hdel, ↓reduceIte]
      exact hinv.succ fun _ ↦ hdel

/-- **The loop over the buckets**: the invariant at the end. -/
theorem Inv.rehashLoop (hh : ∀ k, hash k < 2 ^ 64) :
    ∀ n (t : RawTable K V) i, Inv hash m t i → t.mask < 2 ^ 64 → i + n = t.mask + 1 →
      Inv hash m (RawTable.rehashLoop hash t i n) (t.mask + 1)
  | 0, t, i, hinv, _, hn => by simp only [RawTable.rehashLoop]; rw [← hn, Nat.add_zero]; exact hinv
  | n + 1, t, i, hinv, hB, hn => by
    simp only [RawTable.rehashLoop]
    have hm := place_mask (hash := hash) i (t.mask + 2) t
    have := Inv.rehashLoop hh n _ (i + 1)
      (hinv.place hh (t.mask + 2) t hB (by omega) (by have := count_le t (some ctrlDeleted); omega))
      (by rw [hm]; exact hB) (by rw [hm]; omega)
    rwa [hm] at this

/-- **`rehash_in_place` holds the map**, on the path the code takes it (the items and one more at
most half the capacity), with room for one more entry. -/
theorem Rep.rehashInPlace (hr : t.Rep hash m) (hh : ∀ k, hash k < 2 ^ 64) (hB : t.mask < 2 ^ 64)
    (hpath : t.items + 1 ≤ capOf t.mask / 2) :
    (RawTable.rehashInPlace hash t).Rep hash m ∧ 1 ≤ (RawTable.rehashInPlace hash t).growth ∧
      (RawTable.rehashInPlace hash t).mask = t.mask ∧
      (RawTable.rehashInPlace hash t).items = t.items := by
  have h3 : 3 ≤ t.mask := by
    rcases hr.small with h | h
    · rw [h] at hpath; simp [capOf] at hpath
    · exact h
  have hcap : t.items ≤ capOf t.mask := by have := Nat.div_le_self (capOf t.mask) 2; omega
  set T1 := RawTable.rehashLoop hash t.prepare 0 (t.mask + 1) with hT1
  have hm : T1.mask = t.mask := rehashLoop_mask (hash := hash) _ _ _
  have hit : T1.items = t.items := rehashLoop_items (hash := hash) _ _ _
  have hloop : Inv hash m T1 (T1.mask + 1) := by
    rw [hm]
    exact Inv.rehashLoop hh (t.mask + 1) t.prepare 0 hr.inv_prepare hB
      (by show 0 + (t.mask + 1) = t.mask + 1; omega)
  have hrep := hloop.rep (by rw [hm]; exact h3) (by rw [hm, hit]; exact hcap)
  have e : RawTable.rehashInPlace hash t = { T1 with growth := capOf T1.mask - T1.items } := by
    show { T1 with growth := capOf t.mask - t.items } = _
    rw [hm, hit]
  rw [e]
  refine ⟨hrep, ?_, hm, hit⟩
  show 1 ≤ capOf T1.mask - T1.items
  rw [hm, hit]
  have := Nat.div_le_self (capOf t.mask) 2
  omega

end RawTable

end

#guard_axioms RawTable.rep_fresh
#guard_axioms RawTable.insertFrom_rep
#guard_axioms RawTable.Rep.rehashInPlace

end ProverAsm.Runtime.HashTable
