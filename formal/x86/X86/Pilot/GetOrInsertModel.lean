module

public import X86.Pilot.WordMapGet
public import X86.Pilot.GrowAmortized

/-!
# `cpu::hints::WordMap::get_or_insert`'s model

The table as the Rust sees it (`Tbl`: slot `i` empty or a key and its value) and `get_or_insert` on it, the probe as
`slot` runs it (`probeT`, the count as fuel), the rehash as its loop runs (`rehashT`). `view` reads a table from
memory: a slot is 24 bytes, its tag a word (0 or 1, `TagsOk`), its key at 8, its `u32` value at 16. `slot`'s probe
over memory is `probeT` over the view (`probe_view`). `cntT` counts the full slots: a table with fewer than its size
has an empty slot, which ends every probe.
-/

namespace X86.Pilot.GetOrInsert

open X86.Pilot.WordMapSlot (stops probe probe_succ hashOf occ keyAt)

@[expose] public section

/-- A slot: empty, or a key and its value. -/
abbrev Slot := Option (BitVec 64 × BitVec 64)

/-- A table: each slot's contents. -/
abbrev Tbl := Nat → Slot

/-- The probe stops at slot `i`: empty, or the key's. -/
def stopsT (t : Tbl) (key : BitVec 64) (i : Nat) : Bool :=
  match t i with
  | none => true
  | some (k, _) => k == key

/-- The probe from slot `i`, at most `f` slots, over `n` slots. -/
def probeT (t : Tbl) (key : BitVec 64) (n : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f + 1, i => if stopsT t key i then i else probeT t key n f ((i + 1) % n)

/-- `slot(key)` over `n` slots. -/
def slotT (t : Tbl) (n : Nat) (key : BitVec 64) : Nat := probeT t key n n (hashOf key n)

def setT (t : Tbl) (j : Nat) (x : Slot) : Tbl := fun i => if i = j then x else t i

/-- The rehash: the old table's first `i` slots put in a new one of `sz` slots. -/
def rehashT (t : Tbl) (sz : Nat) : Nat → Tbl
  | 0 => fun _ => none
  | i + 1 =>
    match t i with
    | none => rehashT t sz i
    | some (k, v) => setT (rehashT t sz i) (slotT (rehashT t sz i) sz k) (some (k, v))

/-- The full slots among the first `n`. -/
def cntT (t : Tbl) : Nat → Nat
  | 0 => 0
  | n + 1 => cntT t n + if (t n).isSome then 1 else 0

/-- The table grows: more than half full after an insertion. -/
def grows (n len : Nat) : Prop := n < 2 * (len + 1)

instance (n len : Nat) : Decidable (grows n len) := inferInstanceAs (Decidable (_ < _))

/-- The size after a rehash. -/
def newSize (n : Nat) : Nat := max (2 * n) 16

/-- The table and its size after the rehash, if any. -/
def tbl1 (t : Tbl) (n len : Nat) : Tbl := if grows n len then rehashT t (newSize n) n else t
def n1 (n len : Nat) : Nat := if grows n len then newSize n else n

/-- The key's slot in the table after the rehash. -/
def j1 (t : Tbl) (n len : Nat) (key : BitVec 64) : Nat := slotT (tbl1 t n len) (n1 n len) key

/-- The final table: the entry put in its slot if that is empty. -/
def tblOut (t : Tbl) (n len : Nat) (key v : BitVec 64) : Tbl :=
  match tbl1 t n len (j1 t n len key) with
  | some _ => tbl1 t n len
  | none => setT (tbl1 t n len) (j1 t n len key) (some (key, v))

/-- The final length. -/
def lenOut (t : Tbl) (n len : Nat) (key : BitVec 64) : Nat :=
  match tbl1 t n len (j1 t n len key) with
  | some _ => len
  | none => len + 1

/-- The value returned: the slot's, or the one inserted. -/
def valOut (t : Tbl) (n len : Nat) (key v : BitVec 64) : BitVec 64 :=
  match tbl1 t n len (j1 t n len key) with
  | some (_, w) => w
  | none => v

/-! ## Memory -/

def tagAt (d : DataMem) (P : BitVec 64) (i : Nat) : BitVec 64 := word d (P + BitVec.ofNat 64 (24 * i))

/-- The table at `P` in memory. -/
def view (d : DataMem) (P : BitVec 64) : Tbl := fun i =>
  if tagAt d P i = 0 then none
  else some (word d (P + BitVec.ofNat 64 (24 * i + 8)), wordN d (P + BitVec.ofNat 64 (24 * i + 16)) 4)

/-- Every tag of the first `n` slots 0 or 1. -/
def TagsOk (d : DataMem) (P : BitVec 64) (n : Nat) : Prop := ∀ i < n, tagAt d P i = 0 ∨ tagAt d P i = 1

/-! ## Lemmas -/

theorem probeT_succ {t : Tbl} {key : BitVec 64} {n f i : Nat} :
    probeT t key n (f + 1) i = if stopsT t key i then i else probeT t key n f ((i + 1) % n) := rfl

theorem probeT_lt {t : Tbl} {key : BitVec 64} {n : Nat} (hn : 0 < n) : ∀ f i, i < n → probeT t key n f i < n
  | 0, _, hi => hi
  | f + 1, i, hi => by
    rw [probeT_succ]
    split
    · exact hi
    · exact probeT_lt hn f _ (Nat.mod_lt _ hn)

/-- The probe reads only the first `n` slots. -/
theorem probeT_congr {t u : Tbl} {key : BitVec 64} {n : Nat} (hn : 0 < n) (h : ∀ i < n, u i = t i) :
    ∀ f i, i < n → probeT u key n f i = probeT t key n f i
  | 0, _, _ => rfl
  | f + 1, i, hi => by
    rw [probeT_succ, probeT_succ, show stopsT u key i = stopsT t key i by unfold stopsT; rw [h i hi],
      probeT_congr hn h f _ (Nat.mod_lt _ hn)]

theorem slotT_congr {t u : Tbl} {key : BitVec 64} {n : Nat} (hn : n = 2 ^ n.log2) (h0 : 0 < n) (hl : n < 2 ^ 64)
    (h : ∀ i < n, u i = t i) : slotT u n key = slotT t n key :=
  probeT_congr h0 h n _ (WordMapSlot.hash_lt hn h0 hl)

theorem slotT_lt {t : Tbl} {key : BitVec 64} {n : Nat} (hn : n = 2 ^ n.log2) (h0 : 0 < n) (hl : n < 2 ^ 64) :
    slotT t n key < n :=
  probeT_lt h0 n _ (WordMapSlot.hash_lt hn h0 hl)

/-- A stop within `f` slots: the probe ends at a stop. -/
theorem probeT_stops {t : Tbl} {key : BitVec 64} {n : Nat} (hn : 0 < n) :
    ∀ f i, i < n → (∃ j < f, stopsT t key ((i + j) % n) = true) → stopsT t key (probeT t key n f i) = true
  | 0, _, _, ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)
  | f + 1, i, hi, ⟨j, hj, hs⟩ => by
    rw [probeT_succ]
    split
    · assumption
    · rename_i hni
      refine probeT_stops hn f _ (Nat.mod_lt _ hn) ⟨j - 1, ?_, ?_⟩
      · rcases Nat.eq_zero_or_pos j with rfl | hpos
        · rw [Nat.add_zero, Nat.mod_eq_of_lt hi] at hs
          exact absurd hs hni
        · omega
      · rcases Nat.eq_zero_or_pos j with rfl | hpos
        · rw [Nat.add_zero, Nat.mod_eq_of_lt hi] at hs
          exact absurd hs hni
        · rw [Nat.mod_add_mod, show i + 1 + (j - 1) = i + j by omega]
          exact hs

/-- An empty slot among the first `n` is reached from any start. -/
theorem found_of_empty {t : Tbl} {key : BitVec 64} {n : Nat} {h e : Nat} (hh : h < n) (he : e < n)
    (hs : t e = none) : ∃ j < n, stopsT t key ((h + j) % n) = true := by
  refine ⟨(e + n - h) % n, Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.add_mod_mod, show h + (e + n - h) = e + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt he]
  unfold stopsT
  rw [hs]

theorem cntT_le (t : Tbl) : ∀ n, cntT t n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
    have := cntT_le t n
    unfold cntT
    split <;> omega

/-- Fewer full slots than slots: an empty one. -/
theorem exists_empty {t : Tbl} : ∀ {n}, cntT t n < n → ∃ e < n, t e = none
  | 0, h => absurd h (Nat.lt_irrefl _)
  | n + 1, h => by
    unfold cntT at h
    by_cases hs : (t n).isSome
    · simp only [hs, ↓reduceIte] at h
      obtain ⟨e, he, hz⟩ := exists_empty (t := t) (n := n) (by omega)
      exact ⟨e, by omega, hz⟩
    · exact ⟨n, by omega, Option.not_isSome_iff_eq_none.mp hs⟩

theorem cntT_congr {t u : Tbl} : ∀ {n}, (∀ i < n, u i = t i) → cntT u n = cntT t n
  | 0, _ => rfl
  | n + 1, h => by
    unfold cntT
    rw [cntT_congr fun i hi => h i (by omega), h n (by omega)]

theorem cntT_set_le (t : Tbl) (j : Nat) (x : Slot) : ∀ n, cntT (setT t j x) n ≤ cntT t n + 1
  | 0 => Nat.zero_le _
  | n + 1 => by
    have ih := cntT_set_le t j x n
    unfold cntT
    by_cases hj : n = j
    · subst hj
      have : cntT (setT t n x) n = cntT t n := cntT_congr fun i hi => by
        simp only [setT, show i ≠ n by omega, ↓reduceIte]
      split <;> split <;> omega
    · have e : setT t j x n = t n := by simp only [setT, hj, ↓reduceIte]
      rw [e]
      have : cntT (setT t j x) n ≤ cntT t n + 1 := ih
      split <;> omega

/-- The rehash puts at most as many entries as the old table has. -/
theorem cntT_rehash (t : Tbl) (sz : Nat) : ∀ i, cntT (rehashT t sz i) sz ≤ cntT t i
  | 0 => by
    have : cntT (rehashT t sz 0) sz = cntT (fun _ => none) sz := rfl
    rw [this]
    have h0 : ∀ n, cntT (fun _ => (none : Slot)) n = 0 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => unfold cntT; rw [ih]; rfl
    rw [h0]; exact Nat.zero_le _
  | i + 1 => by
    have ih := cntT_rehash t sz i
    rcases h : t i with _ | ⟨k, v⟩
    · simp only [rehashT, cntT, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih
    · have := cntT_set_le (rehashT t sz i) (slotT (rehashT t sz i) sz k) (some (k, v)) sz
      simp only [rehashT, cntT, h, Option.isSome_some, ↓reduceIte]
      omega

/-! ## Memory against the model -/

/-- A tag word that is 0 or 1 has its low four bytes the same. -/
theorem wordN_tag {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) (h : word d a = 0 ∨ word d a = 1) :
    wordN d a 4 = word d a := by
  rcases h with h | h
  · rw [GrowAmortized.wordN4 hm (v := 0) (by decide) h, h]; rfl
  · rw [GrowAmortized.wordN4 hm (v := 1) (by decide) h, h]; rfl

/-- `slot`'s stop is the view's, at a valid tag. -/
theorem stops_view {d : DataMem} {P key : BitVec 64} {i : Nat} (hm : Mapped d (P + BitVec.ofNat 64 (24 * i)) 8)
    (ht : tagAt d P i = 0 ∨ tagAt d P i = 1) : stops d P key i = stopsT (view d P) key i := by
  have hw := wordN_tag hm ht
  unfold stops occ keyAt stopsT view
  unfold tagAt at ht hw ⊢
  rw [hw]
  rcases ht with h | h
  · simp only [h, ↓reduceIte]; rfl
  · have h1 : ((1 : BitVec 64) = 0) = False := by simp
    simp only [h, h1, ↓reduceIte]
    rw [show (!(X86.Sym.low .W32 (1 : BitVec 64) == 1)) = false from rfl, Bool.false_or]

/-- `slot`'s probe is the view's. -/
theorem probe_view {d : DataMem} {P key : BitVec 64} {n : Nat} (hn : 0 < n)
    (h : ∀ i < n, stops d P key i = stopsT (view d P) key i) :
    ∀ f i, i < n → probe d P key n f i = probeT (view d P) key n f i
  | 0, _, _ => rfl
  | f + 1, i, hi => by
    rw [probe_succ, probeT_succ, h i hi, probe_view hn h f _ (Nat.mod_lt _ hn)]

end

end X86.Pilot.GetOrInsert
