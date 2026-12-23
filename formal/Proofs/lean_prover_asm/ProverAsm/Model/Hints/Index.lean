module

public import Common.FieldLaws
import Mathlib.Data.Nat.ModEq

/-!
# `cpu::hints`'s `Index`: exponents by their g-power

The model of `Index` in `crates/prover/lean_vm_core/src/cpu/hints.rs`: an open-addressing table
of `(key, exponent)` slots with linear probing, a key `0` marking an empty slot, and a byte of tag
bits per home slot that lets most lookups of an absent key stop after one read.

The model follows the Rust step by step: `home` (the multiplicative mix, the slot mask, the tag
bit), `find` (the tag test, then the probe), `insert` (the growth to twice the slots when the
table would pass half full, re-inserting every key, then the probe to the first empty slot). Two
departures, neither observable:

- the probe loops of `find` and `insert` are bounded by the number of slots (`probe`, `vacant`), where
  the Rust loops until it meets the key or an empty slot; a table at most half full (`WF.load`)
  meets one within that many probes;
- the growth re-inserts by `place`, the probe without the growth check, where the Rust calls
  `insert`, whose growth check cannot fire there (the keys re-inserted fill at most half the new
  slots).

`slots.trailing_zeros()` is `Nat.log2` of the number of slots, which is a power of two.

The table's contract (`find_eq_some_iff`, `mem_insert`, `WF.insert`): on a well-formed table
(`WF`), `find x` is the exponent stored with key `x` (`Mem`), and `insert` adds one entry.
-/

namespace ProverAsm.Model.Hints

open LeanVM.Parameters

@[expose] public section

/-! ## The model -/

/-- `Index`: the slots, `(0, 0)` when empty; the tag bits by home slot; the number of keys. -/
structure Index where
  slots : Array (K × Nat)
  tags : Array UInt8
  len : Nat

/-- `Index::new`: sixteen empty slots. -/
def Index.new : Index := ⟨Array.replicate 16 (0, 0), Array.replicate 16 0, 0⟩

/-- The mix of `Index::home`: bits `32` to `63` of the lane's wrapping product by
`0x9E37_79B9_7F4A_7C15`. -/
def mix (x : K) : Nat := ((x.lane * 0x9E3779B97F4A7C15) >>> 32).toNat

/-- `Index::home` in a table of `n` slots: the home slot of `x` and its tag bit. -/
def home (n : Nat) (x : K) : Nat × UInt8 :=
  let m := mix x
  (m &&& (n - 1), (1 : UInt8) <<< ((m >>> Nat.log2 n) &&& 7).toUInt8)

/-- `Index::find`'s loop from slot `i`, for at most `fuel` slots. -/
def Index.probe (t : Index) (x : K) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    let e := t.slots[i]!
    if e.1 = 0 then none
    else if e.1 = x then some e.2
    else t.probe x fuel ((i + 1) &&& (t.slots.size - 1))

/-- `Index::find`: the tag test at the home slot, then the probe from it. -/
def Index.find (t : Index) (x : K) : Option Nat :=
  let h := home t.slots.size x
  if t.tags[h.1]! &&& h.2 = 0 then none else t.probe x t.slots.size h.1

/-- `Index::insert`'s probe from slot `i` for an empty slot, for at most `fuel` slots. -/
def Index.vacant (slots : Array (K × Nat)) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    if slots[i]!.1 = 0 then i else Index.vacant slots fuel ((i + 1) &&& (slots.size - 1))

/-- `Index::insert` after its growth check: set the tag bit, store `(x, k)` in the first empty
slot from the home slot. -/
def Index.place (t : Index) (x : K) (k : Nat) : Index :=
  let h := home t.slots.size x
  let tags := t.tags.modify h.1 (· ||| h.2)
  ⟨t.slots.set! (Index.vacant t.slots t.slots.size h.1) (x, k), tags, t.len + 1⟩

/-- `Index::insert`: add `x = g^k`, which is not in the index yet; first, if the table would pass
half full, twice the slots with every key re-inserted. -/
def Index.insert (t : Index) (x : K) (k : Nat) : Index :=
  let t := if t.slots.size < 2 * (t.len + 1) then
      let n := 2 * t.slots.size
      (t.slots.filter fun e ↦ e.1 != 0).foldl (fun t e ↦ t.place e.1 e.2)
        ⟨Array.replicate n (0, 0), Array.replicate n 0, 0⟩
    else t
  t.place x k

/-! ## The contract -/

/-- `t` holds the entry `(x, k)`: a nonzero key in some slot. -/
def Index.Mem (t : Index) (x : K) (k : Nat) : Prop := x ≠ 0 ∧ ∃ i : Nat, t.slots[i]? = some (x, k)

/-- A well-formed table: a power of two of slots (at least two), a tag byte per slot, the count
of keys, at most half full, no key twice, and each key's tag bit set at its home slot and every
slot from its home slot to its own full. -/
structure Index.WF (t : Index) : Prop where
  pow : ∃ e, 0 < e ∧ t.slots.size = 2 ^ e
  tags : t.tags.size = t.slots.size
  len : t.len = t.slots.countP fun e ↦ e.1 != 0
  load : 2 * t.len ≤ t.slots.size
  inj : ∀ (i j : Nat) (x : K) (a b : Nat), t.slots[i]? = some (x, a) → t.slots[j]? = some (x, b) → x ≠ 0 → i = j
  chain : ∀ (i : Nat) (x : K) (a : Nat), t.slots[i]? = some (x, a) → x ≠ 0 →
    t.tags[(home t.slots.size x).1]! &&& (home t.slots.size x).2 ≠ 0 ∧
    ∃ d < t.slots.size, ((home t.slots.size x).1 + d) % t.slots.size = i ∧
      ∀ e < d, (t.slots[((home t.slots.size x).1 + e) % t.slots.size]!).1 ≠ 0

/-! ### Arithmetic of the slot indices -/

/-- An index with a default is the option's value or the default. -/
theorem getElem!_eq_getD {α : Type} [Inhabited α] (a : Array α) (i : Nat) :
    a[i]! = a[i]?.getD default := by
  rw [getElem!_def]; cases a[i]? <;> rfl

private theorem default_fst : (default : K × Nat).1 = 0 := rfl

/-- A slot whose key is nonzero is in bounds. -/
private theorem getElem?_of_fst_ne_zero {a : Array (K × Nat)} {i : Nat} (h : (a[i]!).1 ≠ 0) :
    a[i]? = some a[i]! := by
  rw [getElem!_eq_getD] at h ⊢
  cases hi : a[i]? with
  | none => rw [hi] at h; exact absurd default_fst h
  | some e => rfl

/-- An index in bounds is the element there. -/
theorem getElem!_of_getElem? {α : Type} [Inhabited α] {a : Array α} {i : Nat} {e : α}
    (h : a[i]? = some e) : a[i]! = e := by
  rw [getElem!_eq_getD, h]; rfl

private theorem and_pred_eq_mod {n m : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) :
    m &&& (n - 1) = m % n := by
  obtain ⟨e, -, rfl⟩ := hn
  exact Nat.and_two_pow_sub_one_eq_mod m e

private theorem pos_of_pow {n : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) : 2 ≤ n := by
  obtain ⟨e, he, rfl⟩ := hn
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he

/-- The home slot is a slot. -/
private theorem home_lt {n : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) (x : K) : (home n x).1 < n := by
  show mix x &&& (n - 1) < n
  rw [and_pred_eq_mod hn]
  exact Nat.mod_lt _ (by have := pos_of_pow hn; omega)

/-- The probe's step: the slot after `(h + d) % n` is `(h + (d + 1)) % n`. -/
private theorem next_slot {n : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) (h d : Nat) :
    ((h + d) % n + 1) &&& (n - 1) = (h + (d + 1)) % n := by
  rw [and_pred_eq_mod hn, Nat.mod_add_mod, Nat.add_assoc]

/-- Offsets below `n` from one slot reach distinct slots. -/
private theorem offset_inj {n h d d' : Nat} (hd : d < n) (hd' : d' < n)
    (he : (h + d) % n = (h + d') % n) : d = d' := by
  have := Nat.ModEq.add_left_cancel' h he
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at this

/-- Every slot is an offset below `n` from any home slot. -/
private theorem exists_offset {n : Nat} (hn : 0 < n) (h : Nat) {j : Nat} (hj : j < n) :
    ∃ d < n, (h + d) % n = j := by
  refine ⟨(j + (n - h % n)) % n, Nat.mod_lt _ hn, ?_⟩
  have hr := Nat.mod_lt h hn
  have hdiv := Nat.mod_add_div h n
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : h + (j + (n - h % n)) = j + n * (h / n + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    generalize n * (h / n) = q at hdiv
    omega
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]

/-! ### `find` -/

/-- What the probe finds is stored. -/
private theorem mem_of_probe {t : Index} {x : K} {k : Nat} :
    ∀ fuel i, t.probe x fuel i = some k → t.Mem x k
  | 0, _, h => by simp only [Index.probe, reduceCtorEq] at h
  | fuel + 1, i, h => by
    simp only [Index.probe] at h
    by_cases h0 : (t.slots[i]!).1 = 0
    · rw [ite_eq_left h0] at h; cases h
    · rw [ite_eq_right h0] at h
      by_cases hx : (t.slots[i]!).1 = x
      · rw [ite_eq_left hx] at h
        cases h
        refine ⟨hx ▸ h0, i, ?_⟩
        rw [getElem?_of_fst_ne_zero h0, ← hx]
      · rw [ite_eq_right hx] at h
        exact mem_of_probe fuel _ h

/-- The probe from `h + d` finds a key stored at `h + D` when every slot between is full. -/
private theorem probe_of_chain {t : Index} (hwf : t.WF) {x : K} {k : Nat} (hx : x ≠ 0)
    {h D : Nat} (hD : D < t.slots.size)
    (hat : t.slots[(h + D) % t.slots.size]? = some (x, k))
    (hfull : ∀ e < D, (t.slots[(h + e) % t.slots.size]!).1 ≠ 0) :
    ∀ fuel d, d ≤ D → D < d + fuel → t.probe x fuel ((h + d) % t.slots.size) = some k
  | 0, d, hd, hf => by omega
  | fuel + 1, d, hd, hf => by
    rw [Index.probe]
    rcases Nat.eq_or_lt_of_le hd with rfl | hlt
    · rw [getElem!_of_getElem? hat]
      simp [hx]
    · have h0 := hfull d hlt
      have hne : (t.slots[(h + d) % t.slots.size]!).1 ≠ x := by
        intro he
        have hi := getElem?_of_fst_ne_zero h0
        rw [← Prod.mk.eta (p := t.slots[(h + d) % t.slots.size]!), he] at hi
        have := offset_inj (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt hD)) hD
          (hwf.inj _ _ _ _ _ hi hat hx)
        omega
      simp only [h0, hne, ↓reduceIte]
      rw [next_slot hwf.pow]
      exact probe_of_chain hwf hx hD hat hfull fuel (d + 1) hlt (by omega)

/-- **`find` is the table's content.** -/
theorem Index.find_eq_some_iff {t : Index} (hwf : t.WF) {x : K} {k : Nat} :
    t.find x = some k ↔ t.Mem x k := by
  constructor
  · intro h
    simp only [Index.find] at h
    split at h
    · cases h
    · exact mem_of_probe _ _ h
  · rintro ⟨hx, i, hi⟩
    obtain ⟨htag, D, hD, hDi, hfull⟩ := hwf.chain i x k hi hx
    simp only [Index.find, htag, ↓reduceIte]
    have := probe_of_chain hwf hx hD (hDi ▸ hi) hfull t.slots.size 0 (Nat.zero_le _) (by omega)
    rwa [Nat.add_zero, Nat.mod_eq_of_lt (home_lt hwf.pow x)] at this

/-- `find` of a key not stored is `none`. -/
theorem Index.find_eq_none_iff {t : Index} (hwf : t.WF) {x : K} :
    t.find x = none ↔ ∀ k, ¬ t.Mem x k := by
  rw [Option.eq_none_iff_forall_ne_some]
  exact forall_congr' fun k ↦ not_congr (find_eq_some_iff hwf)

/-! ### `place` -/

/-- The probe for an empty slot stops at the first one from `h + d`. -/
private theorem vacant_spec {s : Array (K × Nat)} (hn : ∃ e, 0 < e ∧ s.size = 2 ^ e) {h D : Nat}
    (hD : (s[(h + D) % s.size]!).1 = 0) :
    ∀ fuel d, d ≤ D → D < d + fuel → ∃ D', d ≤ D' ∧ D' ≤ D ∧
      Index.vacant s fuel ((h + d) % s.size) = (h + D') % s.size ∧
      (s[(h + D') % s.size]!).1 = 0 ∧ ∀ e, d ≤ e → e < D' → (s[(h + e) % s.size]!).1 ≠ 0
  | 0, d, hd, hf => by omega
  | fuel + 1, d, hd, hf => by
    rw [Index.vacant]
    by_cases h0 : (s[(h + d) % s.size]!).1 = 0
    · rw [ite_eq_left h0]
      exact ⟨d, le_rfl, hd, rfl, h0, fun e h1 h2 ↦ absurd h1 (by omega)⟩
    · rw [ite_eq_right h0, next_slot hn]
      have hlt : d < D := Nat.lt_of_le_of_ne hd fun he ↦ h0 (he ▸ hD)
      obtain ⟨D', h1, h2, h3, h4, h5⟩ := vacant_spec hn hD fuel (d + 1) hlt (by omega)
      refine ⟨D', by omega, h2, h3, h4, fun e he1 he2 ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le he1 with rfl | he
      · exact h0
      · exact h5 e he he2

/-- The table's well-formedness but for its load. -/
private structure Index.Shape (t : Index) : Prop where
  pow : ∃ e, 0 < e ∧ t.slots.size = 2 ^ e
  tags : t.tags.size = t.slots.size
  len : t.len = t.slots.countP fun e ↦ e.1 != 0
  inj : ∀ (i j : Nat) (x : K) (a b : Nat), t.slots[i]? = some (x, a) → t.slots[j]? = some (x, b) → x ≠ 0 → i = j
  chain : ∀ (i : Nat) (x : K) (a : Nat), t.slots[i]? = some (x, a) → x ≠ 0 →
    t.tags[(home t.slots.size x).1]! &&& (home t.slots.size x).2 ≠ 0 ∧
    ∃ d < t.slots.size, ((home t.slots.size x).1 + d) % t.slots.size = i ∧
      ∀ e < d, (t.slots[((home t.slots.size x).1 + e) % t.slots.size]!).1 ≠ 0

private theorem Index.WF.shape {t : Index} (h : t.WF) : t.Shape :=
  ⟨h.pow, h.tags, h.len, h.inj, h.chain⟩

/-- A table with fewer keys than slots has an empty slot. -/
private theorem exists_empty {s : Array (K × Nat)} (h : s.countP (fun e ↦ e.1 != 0) < s.size) :
    ∃ j < s.size, (s[j]!).1 = 0 := by
  by_contra hne
  refine absurd (Array.countP_eq_size.mpr fun a ha ↦ ?_) (Nat.ne_of_lt h)
  obtain ⟨j, hj⟩ := Array.mem_iff_getElem?.mp ha
  have hjs : j < s.size := by
    by_contra hjs; rw [Array.getElem?_eq_none (by omega)] at hj; cases hj
  rw [bne_iff_ne]
  intro h0
  exact hne ⟨j, hjs, by rw [getElem!_of_getElem? hj]; exact h0⟩

private theorem tag_ne_zero (n : Nat) (x : K) : (home n x).2 ≠ 0 := by
  show (1 : UInt8) <<< _ ≠ 0
  generalize ((mix x >>> Nat.log2 n) &&& 7).toUInt8 = s
  revert s; decide

private theorem or_and_ne_zero {a b c : UInt8} (h : a &&& c ≠ 0) : (a ||| b) &&& c ≠ 0 := by
  intro hz
  apply h
  rw [← UInt8.toBitVec_inj] at hz ⊢
  rw [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.and_or_distrib_right, UInt8.toBitVec_zero,
    BitVec.or_eq_zero_iff] at hz
  rw [UInt8.toBitVec_and, UInt8.toBitVec_zero]
  exact hz.1

private theorem or_and_self_ne_zero {a b : UInt8} (h : b ≠ 0) : (a ||| b) &&& b ≠ 0 := by
  intro hz
  apply h
  rw [← UInt8.toBitVec_inj] at hz ⊢
  rw [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.and_or_distrib_right, BitVec.and_self,
    UInt8.toBitVec_zero, BitVec.or_eq_zero_iff] at hz
  rw [UInt8.toBitVec_zero]
  exact hz.2

/-- **`place` adds one entry**, at the first empty slot from the key's home slot. -/
private theorem Index.Shape.place {t : Index} (hs : t.Shape) (hlen : t.len < t.slots.size)
    {x : K} (hx : x ≠ 0) (hnew : ∀ k, ¬ t.Mem x k) (k : Nat) :
    (t.place x k).Shape ∧ (t.place x k).len = t.len + 1 ∧
      ∀ y j, (t.place x k).Mem y j ↔ t.Mem y j ∨ (y = x ∧ j = k) := by
  have hn2 := pos_of_pow hs.pow
  set h := (home t.slots.size x).1 with hh
  have hhl : h < t.slots.size := home_lt hs.pow x
  -- The empty slot `place` fills: `p = (h + D) % t.slots.size`.
  obtain ⟨j, hj, hj0⟩ := exists_empty (hs.len ▸ hlen)
  obtain ⟨D₀, hD₀, hD₀j⟩ := exists_offset (by omega) h hj
  obtain ⟨D, -, hDD₀, hvac, hD0, hfull⟩ :=
    vacant_spec hs.pow (hD₀j ▸ hj0) t.slots.size 0 (Nat.zero_le _) (by omega)
  have hDn : D < t.slots.size := by omega
  set p := (h + D) % t.slots.size with hp
  have hpn : p < t.slots.size := Nat.mod_lt _ (by omega)
  have hvac' : Index.vacant t.slots t.slots.size h = p := by
    rw [← hvac, Nat.add_zero, Nat.mod_eq_of_lt hhl]
  have hslots : (t.place x k).slots = t.slots.set! p (x, k) := by
    simp only [Index.place]; rw [← hh, hvac']
  have htags : (t.place x k).tags = t.tags.modify h (· ||| (home t.slots.size x).2) := rfl
  have hsize : (t.place x k).slots.size = t.slots.size := by
    rw [hslots, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  -- The new slots: `(x, k)` at `p`, the old ones elsewhere.
  have hget : ∀ i, (t.place x k).slots[i]? = if i = p then some (x, k) else t.slots[i]? := by
    intro i
    rw [hslots, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases hi : i = p
    · subst hi; simp [hpn]
    · simp [Ne.symm hi, hi]
  have hget! : ∀ i, i ≠ p → ((t.place x k).slots[i]!) = t.slots[i]! := by
    intro i hi; rw [getElem!_eq_getD, getElem!_eq_getD, hget, ite_eq_right hi]
  have hp0 : ∀ a : K × Nat, t.slots[p]? = some (a.1, a.2) → a.1 = 0 := by
    intro a ha; rw [getElem!_of_getElem? ha] at hD0; exact hD0
  -- The entries.
  have hmem : ∀ y j, (t.place x k).Mem y j ↔ t.Mem y j ∨ (y = x ∧ j = k) := by
    intro y j
    constructor
    · rintro ⟨hy, i, hi⟩
      rw [hget] at hi
      split_ifs at hi with hip
      · cases hi; exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl ⟨hy, i, hi⟩
    · rintro (⟨hy, i, hi⟩ | ⟨rfl, rfl⟩)
      · have hip : i ≠ p := by rintro rfl; exact hy (hp0 (y, j) hi)
        exact ⟨hy, i, by rw [hget, ite_eq_right hip]; exact hi⟩
      · exact ⟨hx, p, by rw [hget, ite_eq_left rfl]⟩
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, rfl, hmem⟩
  · rw [hsize]; exact hs.pow
  · rw [htags, Array.size_modify, hsize]; exact hs.tags
  · show t.len + 1 = _
    rw [hslots, Array.set!_eq_setIfInBounds]
    simp only [Array.setIfInBounds, hpn, ↓reduceDIte]
    rw [Array.countP_set, ← hs.len]
    have : (t.slots[p]'hpn).1 = 0 := by
      rw [← getElem!_of_getElem? (Array.getElem?_eq_getElem hpn)]; exact hD0
    simp [this, hx]
  · intro i i' y a b hi hi' hy
    rw [hget] at hi hi'
    split_ifs at hi hi' with h1 h2 h2
    · rw [h1, h2]
    · cases hi; exact absurd ⟨hy, i', hi'⟩ (hnew b)
    · cases hi'; exact absurd ⟨hy, i, hi⟩ (hnew a)
    · exact hs.inj i i' y a b hi hi' hy
  · intro i y a hi hy
    rw [hsize]
    rw [hget] at hi
    split_ifs at hi with hip
    · -- The new key: its tag set, the slots before it full and kept.
      cases hi
      refine ⟨?_, D, hDn, hip.symm, fun e he ↦ ?_⟩
      · rw [htags, getElem!_eq_getD, Array.getElem?_modify, ite_eq_left rfl,
          Array.getElem?_eq_getElem (by rw [hs.tags]; exact hhl), Option.map_some, Option.getD_some]
        exact or_and_self_ne_zero (tag_ne_zero t.slots.size _)
      · have hne : (h + e) % t.slots.size ≠ p := fun he' ↦ by
          have := offset_inj (by omega) hDn he'; omega
        rw [hget! _ hne]
        exact hfull e (Nat.zero_le _) he
    · -- An old key: its tag bit kept, its chain of full slots kept.
      obtain ⟨htag, d, hd, hdi, hful⟩ := hs.chain i y a hi hy
      refine ⟨?_, d, hd, hdi, fun e he ↦ ?_⟩
      · rw [htags, getElem!_eq_getD, Array.getElem?_modify]
        rw [getElem!_eq_getD] at htag
        by_cases heq : h = (home t.slots.size y).1
        · rw [ite_eq_left heq]
          cases hti : t.tags[(home t.slots.size y).1]? with
          | none =>
            simp only [hti, Option.getD_none] at htag
            exact absurd UInt8.zero_and htag
          | some v =>
            rw [hti] at htag
            rw [Option.map_some, Option.getD_some]
            exact or_and_ne_zero htag
        · rw [ite_eq_right heq]; exact htag
      · by_cases hep : ((home t.slots.size y).1 + e) % t.slots.size = p
        · rw [hep, getElem!_eq_getD, hget, ite_eq_left rfl]; exact hx
        · rw [hget! _ hep]; exact hful e he

/-! ### `insert` -/

/-- Folding `place` over entries with distinct nonzero keys, none stored yet, adds them. -/
private theorem shape_foldl_place : ∀ (l : List (K × Nat)) (acc : Index), acc.Shape →
    acc.len + l.length ≤ acc.slots.size →
    (∀ e ∈ l, e.1 ≠ 0) → l.Pairwise (fun a b ↦ a.1 ≠ b.1) →
    (∀ y j, acc.Mem y j → ∀ e ∈ l, e.1 ≠ y) →
    let r := l.foldl (fun t e ↦ t.place e.1 e.2) acc
    r.Shape ∧ r.slots.size = acc.slots.size ∧ r.len = acc.len + l.length ∧
      ∀ y j, r.Mem y j ↔ acc.Mem y j ∨ (y, j) ∈ l
  | [], acc, hs, _, _, _, _ => by simp [hs]
  | a :: l, acc, hs, hlen, hnz, hpw, hfresh => by
    simp only [List.foldl_cons]
    obtain ⟨hs', hlen', hmem'⟩ := hs.place (by simp at hlen; omega) (hnz a (by simp))
      (fun k hk ↦ hfresh _ _ hk a (by simp) rfl) a.2
    have hsz : (acc.place a.1 a.2).slots.size = acc.slots.size := by
      simp only [Index.place, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    obtain ⟨r1, r2, r3, r4⟩ := shape_foldl_place l (acc.place a.1 a.2) hs'
      (by rw [hlen', hsz]; simp at hlen; omega) (fun e he ↦ hnz e (by simp [he]))
      (List.pairwise_cons.mp hpw).2 (by
        intro y j hm e he
        rcases (hmem' y j).mp hm with hm | ⟨rfl, -⟩
        · exact hfresh y j hm e (by simp [he])
        · exact fun h ↦ (List.pairwise_cons.mp hpw).1 e he h.symm)
    refine ⟨r1, r2.trans hsz, by rw [r3, hlen']; simp; omega, fun y j ↦ ?_⟩
    rw [r4, hmem']
    simp only [List.mem_cons, Prod.ext_iff]
    tauto

/-- The empty table of `n = 2^e` slots. -/
private theorem shape_empty {n : Nat} (hn : ∃ e, 0 < e ∧ n = 2 ^ e) :
    (⟨Array.replicate n (0, 0), Array.replicate n 0, 0⟩ : Index).Shape ∧
      ∀ y j, ¬ (⟨Array.replicate n (0, 0), Array.replicate n 0, 0⟩ : Index).Mem y j := by
  have hnil : ∀ (i : Nat) (y : K) (a : Nat),
      (Array.replicate n ((0 : K), (0 : Nat)))[i]? = some (y, a) → y = 0 := by
    intro i y a h
    rw [Array.getElem?_replicate] at h
    split at h
    · cases h; rfl
    · cases h
  refine ⟨⟨by simpa using hn, by simp, ?_, fun i _ y a _ hi _ hy ↦ absurd (hnil i y a hi) hy,
    fun i y a hi hy ↦ absurd (hnil i y a hi) hy⟩, fun y j ⟨hy, i, hi⟩ ↦ hy (hnil i y j hi)⟩
  simp [Array.countP_replicate]

/-- The stored entries of an array of slots, listed, have distinct keys. -/
private theorem pairwise_entries {s : Array (K × Nat)}
    (hinj : ∀ (i j : Nat) (x : K) (a b : Nat), s[i]? = some (x, a) → s[j]? = some (x, b) → x ≠ 0 → i = j) :
    (s.filter fun e ↦ e.1 != 0).toList.Pairwise (fun a b ↦ a.1 ≠ b.1) := by
  rw [Array.toList_filter]
  have : s.toList.Pairwise (fun a b ↦ a.1 ≠ 0 → b.1 ≠ 0 → a.1 ≠ b.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij ha _ he
    have h1 : s[i]? = some (s.toList[i].1, s.toList[i].2) := by
      rw [Array.getElem?_eq_getElem (by simpa using hi)]; simp
    have h2 : s[j]? = some (s.toList[i].1, s.toList[j].2) := by
      rw [Array.getElem?_eq_getElem (by simpa using hj), he]; simp
    exact absurd (hinj i j _ _ _ h1 h2 ha) (Nat.ne_of_lt hij)
  exact (this.filter _).imp_of_mem fun ha hb h ↦
    h (bne_iff_ne.mp (List.mem_filter.mp ha).2) (bne_iff_ne.mp (List.mem_filter.mp hb).2)

private theorem mem_entries {t : Index} (y : K) (j : Nat) :
    (y, j) ∈ (t.slots.filter fun e ↦ e.1 != 0).toList ↔ t.Mem y j := by
  rw [Array.toList_filter, List.mem_filter, Array.mem_toList_iff, Array.mem_iff_getElem?]
  simp only [bne_iff_ne, ne_eq, Index.Mem]
  tauto

/-- **`insert` adds its entry and keeps the table well formed.** -/
theorem Index.WF.insert {t : Index} (hwf : t.WF) {x : K} (hx : x ≠ 0) (hnew : ∀ k, ¬ t.Mem x k)
    (k : Nat) : (t.insert x k).WF ∧ ∀ y j, (t.insert x k).Mem y j ↔ t.Mem y j ∨ (y = x ∧ j = k) := by
  have hn2 := pos_of_pow hwf.pow
  -- The table `insert` places into: `t`, or its growth, with the same entries and room for one.
  obtain ⟨u, hu, hus, hulen, huload, humem⟩ : ∃ u : Index,
      (if t.slots.size < 2 * (t.len + 1) then
        (t.slots.filter fun e ↦ e.1 != 0).foldl (fun t e ↦ t.place e.1 e.2)
          (⟨Array.replicate (2 * t.slots.size) (0, 0), Array.replicate (2 * t.slots.size) 0, 0⟩ :
            Index)
      else t) = u ∧ u.Shape ∧ u.len = t.len ∧ 2 * (u.len + 1) ≤ u.slots.size ∧
      ∀ y j, u.Mem y j ↔ t.Mem y j := by
    refine ⟨_, rfl, ?_⟩
    split_ifs with hgrow
    · obtain ⟨he, hpow⟩ := hwf.pow
      obtain ⟨hs0, hm0⟩ := shape_empty (n := 2 * t.slots.size) ⟨he + 1, by omega, by
        rw [hpow.2, Nat.pow_succ, Nat.mul_comm]⟩
      have hlen : (t.slots.filter fun e ↦ e.1 != 0).toList.length = t.len := by
        rw [Array.toList_filter, ← List.countP_eq_length_filter, Array.countP_toList, hwf.len]
      rw [← Array.foldl_toList]
      obtain ⟨r1, r2, r3, r4⟩ := shape_foldl_place _ _ hs0
        (by simp only [Array.size_replicate]; rw [hlen]; have := hwf.load; omega)
        (fun e he ↦ by
          rw [Array.toList_filter, List.mem_filter] at he; exact bne_iff_ne.mp he.2)
        (pairwise_entries hwf.inj) (fun y j h ↦ absurd h (hm0 y j))
      refine ⟨r1, by rw [r3, hlen]; exact Nat.zero_add _, ?_, fun y j ↦ ?_⟩
      · rw [r2, r3, hlen]; simp only [Array.size_replicate]; have := hwf.load; omega
      · rw [r4, mem_entries]; exact ⟨fun h ↦ h.resolve_left (hm0 y j), Or.inr⟩
    · exact ⟨hwf.shape, rfl, by omega, fun _ _ ↦ Iff.rfl⟩
  have hplace : t.insert x k = u.place x k := by simp only [Index.insert]; rw [hu]
  obtain ⟨hs', hlen', hmem'⟩ := hus.place (by omega)
    hx (fun j hj ↦ hnew j ((humem x j).mp hj)) k
  have hsz : (u.place x k).slots.size = u.slots.size := by
    simp only [Index.place, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
  rw [hplace]
  refine ⟨⟨hs'.pow, hs'.tags, hs'.len, by rw [hlen', hsz]; omega, hs'.inj, hs'.chain⟩,
    fun y j ↦ by rw [hmem', humem]⟩

/-- `Index::new` is well formed and empty. -/
theorem Index.WF.new : Index.new.WF ∧ ∀ y j, ¬ Index.new.Mem y j := by
  obtain ⟨hs, hm⟩ := shape_empty (n := 16) ⟨4, by decide, rfl⟩
  exact ⟨⟨hs.pow, hs.tags, hs.len, by simp [Index.new], hs.inj, hs.chain⟩, hm⟩

end

end ProverAsm.Model.Hints
