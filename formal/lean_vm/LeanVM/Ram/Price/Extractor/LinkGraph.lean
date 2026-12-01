module

public import LeanVM.Ram.Price.Extractor.LinkKit
public import LeanVM.Ram.Extractor.CompiledGraph

open EthLib.Cryptography.Hash.Keccak (State)

/-!
# Compiled prices: the store of the transcript's sponge graph

EthLib's replay of a transcript into the store (`transcriptGraphOn256C`) priced from the code, a
transcript entry at a time, on dictionaries whose store values are bounded (`Vals`).

The result is `transcriptGraphOn256C_price_le`: at most `48400` per entry plus `3700`, for a
transcript of at most `2^128` entries.

Two facts are exported for the later parts of the extractor:

* the store built from the empty dictionary is bounded (`vals_transcriptGraphOn256`);
* a first forward lookup on a bounded store costs at most `14000` (`forward256C_price_le`).
-/

namespace LeanVM.Ram.Price.Ext.Gr

set_option exponentiation.threshold 2048

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Auto LeanVM.Ram.Auto.LeanVM.Ram
open LeanVM.Ram.SpongeStore LeanVM.Ram.Extractor
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.CostMachine (Op limbs)

@[expose] public section

/-- The constructs' prices at `A = 3`, beyond `kit_atoms`. -/
theorem gr_atoms : fetch = 6 ∧ put = 6 ∧ field = 18 ∧ call 0 = 21 ∧ call 5 = 81 ∧ call 6 = 93 ∧
    ctor 3 = 49 ∧ ctor 4 = 61 ∧ closure 0 = 20 ∧ capture 0 = 0 ∧ apply 3 = 87 ∧ A = 3 := by
  and_intros <;> rfl

/-! ## Numbers by their limbs -/

/-- `a ||| b` below `2^(64·k)`: two `xor`s and an `and`. -/
theorem op_or_le {a b k : ℕ} (hk : 1 ≤ k) (ha : a < 2 ^ (64 * k)) (hb : b < 2 ^ (64 * k)) :
    op .bitwiseOr a b ≤ 2 * fetch + 3 * k + put := by
  have hx := Nat.xor_lt_two_pow ha hb
  have hn : a &&& b < 2 ^ (64 * k) := lt_of_le_of_lt (Nat.and_le_left (m := b)) ha
  have := limbs_le hk ha
  have := limbs_le hk hb
  have := limbs_le hk hx
  have := limbs_le hk hn
  have := limbs_le hk (Nat.xor_lt_two_pow hx hn)
  simp only [op, opBody, Op.price, Op.eval]; omega

/-! ## Keys -/

theorem tagKey_succ_lt {t k K : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * K)) :
    tagKey t k + 1 < 2 ^ (64 * (K + 1)) := by
  rw [tagKey_eq ht, show 64 * (K + 1) = 64 * K + 64 by ring, Nat.pow_add]
  have := Nat.two_pow_pos (64 * K)
  have : (k + 1) * 256 ≤ 2 ^ (64 * K) * 256 := Nat.mul_le_mul_right _ hk
  omega

/-- `tagKey t k`, `k` below `2^(64·K)`: the shift, the `or`. -/
theorem tagKey_price_le {t k K : ℕ} (hK : 1 ≤ K) (ht : t < 256) (hk : k < 2 ^ (64 * K)) :
    tagKey.c0.price t k ≤ 65 + 4 * K := by
  have h8 : k <<< 8 < 2 ^ (64 * (K + 1)) := shl_lt hk (by omega)
  have h1 := op_le_lin (o := .shiftLeft) (k := K + 1) (by omega) (lt_pow hk (by omega))
    (lt_pow (show 8 < 2 ^ 64 by norm_num) (by omega)) (.inr (.inl ⟨rfl, h8⟩))
  have h2 := op_or_le (k := K + 1) (by omega) h8 (lt_pow (show t < 2 ^ 64 by omega) (by omega))
  rw [tagKey.c0.price_eq]
  tag_omega [gr_atoms]

theorem dictGet_tag_le {t k K : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * K)) :
    dictGet (tagKey t k) ≤ 22 + 3 * K := by
  have := limbs_le (by omega) (tagKey_succ_lt ht hk)
  unfold dictGet dictCell
  tag_omega [gr_atoms]

theorem dictSet_tag_le {t k K : ℕ} (ht : t < 256) (hk : k < 2 ^ (64 * K)) :
    dictSet (tagKey t k) ≤ 28 + 3 * K := by
  have := limbs_le (by omega) (tagKey_succ_lt ht hk)
  unfold dictSet dictCell
  tag_omega [gr_atoms]

/-! ## States and blocks as numbers -/

theorem packState_lt (s : St) : packState s < 2 ^ 1600 := by
  have h := add_mul_pow_lt (s.1.1 ++ s.1.2) s.2
  rw [packState_eq]
  have h2 := add_mul_pow_lt s.1.1 s.1.2
  have hc := s.2.isLt
  calc s.1.1.toNat + s.1.2.toNat * 2 ^ 256 + s.2.toNat * 2 ^ 1088
      < 2 ^ 1088 + s.2.toNat * 2 ^ 1088 := by omega
    _ = (s.2.toNat + 1) * 2 ^ 1088 := by ring
    _ ≤ 2 ^ 512 * 2 ^ 1088 := Nat.mul_le_mul_right _ hc
    _ = 2 ^ 1600 := by rw [← pow_add]

/-- `packState s`: two shifts, two `or`s on at most `25` limbs. -/
theorem packState_price_le (s : St) : SpongeStore.packState.c0.price s ≤ 400 := by
  have h1 := s.1.1.isLt
  have h2 := s.1.2.isLt
  have h3 := s.2.isLt
  have hs1 : s.1.2.toNat <<< 256 < 2 ^ (64 * 25) := shl_lt h2 (by omega)
  have hs2 : s.2.toNat <<< 1088 < 2 ^ (64 * 25) := shl_lt h3 (by omega)
  have ho1 : s.1.1.toNat ||| s.1.2.toNat <<< 256 < 2 ^ (64 * 25) :=
    Nat.or_lt_two_pow (lt_pow h1 (by omega)) hs1
  have := op_le_lin (o := .shiftLeft) (k := 25) (by omega) (lt_pow h2 (by omega))
    (lt_pow (show 256 < 2 ^ 64 by norm_num) (by omega)) (.inr (.inl ⟨rfl, hs1⟩))
  have := op_le_lin (o := .shiftLeft) (k := 25) (by omega) (lt_pow h3 (by omega))
    (lt_pow (show 1088 < 2 ^ 64 by norm_num) (by omega)) (.inr (.inl ⟨rfl, hs2⟩))
  have := op_or_le (k := 25) (by omega) (lt_pow h1 (by omega)) hs1
  have := op_or_le (k := 25) (by omega) ho1 hs2
  rw [SpongeStore.packState.c0.price_eq]
  tag_omega [gr_atoms]

/-! ## The store's values

A price reads the store's values, so the bounds take them bounded (`Vals d m`): every value of the
store's tables at most `2^1600 + m`. A transcript entry writes a packed state or block plus one,
or a value it read plus one, so the replay keeps the bound, `m` growing by one an entry. -/

open EthLib.Base EthLib.Cryptography.Sponge
open EthLib.Cryptography.Sponge.MapGraph (Key Val NodeData Hits)

/-- **The store's values**: each of the store's tables at most `2^1600 + m`. -/
def Vals (d : Dict) (m : ℕ) : Prop := ∀ t k, t < 10 → d.get (tagKey t k) ≤ 2 ^ 1600 + m

variable {d : Dict} {m : ℕ}

theorem vals_empty (m : ℕ) : Vals Dict.empty m := fun _ _ _ ↦ by
  rw [Dict.get_empty]; exact Nat.zero_le _

theorem Vals.mono (h : Vals d m) {m' : ℕ} (hm : m ≤ m') : Vals d m' :=
  fun t k ht ↦ (h t k ht).trans (by omega)

/-- A value of the store's table set within the bound. -/
theorem Vals.set (h : Vals d m) {t k v : ℕ} (ht : t < 10) (hv : v ≤ 2 ^ 1600 + m) :
    Vals (d.set (tagKey t k) v) m := fun t' k' ht' ↦ by
  rw [get_set_tagKey d (by omega) (by omega)]
  split_ifs
  · exact hv
  · exact h t' k' ht'

/-- A value of the store, below `2^(64·26)` while `m < 2^129`. -/
theorem Vals.lt (h : Vals d m) (hm : m < 2 ^ 129) {t : ℕ} (ht : t < 10) (k : ℕ) :
    d.get (tagKey t k) < 2 ^ (64 * 26) := by
  have := h t k ht
  omega

/-- The number a value of the store's key is written as. -/
def enc : (k : GKey) → Val k → ℕ
  | .input _, _ | .output _, _ => 1
  | .newest _, w => w + 1
  | .node _, v => max (packState v.state + 1) (max v.depth
      (max (encParent v.parent) (encBlock v.parent)))
  | .size, n => n + 1
  | .forward _, y => packState y + 1
  | .index _, h => encHits h + 1

theorem packBlock_lt (B : BitVec 256 × BitVec 832) : packBlock B < 2 ^ 1088 := by
  have h := add_mul_pow_lt B.1 B.2
  rw [packBlock, or_shiftLeft B.1.isLt]
  exact h

/-- **A key of the store set** to a value written within the bound. -/
theorem Vals.insert (h : Vals d m) (k : GKey) (v : Val k) (hv : enc k v ≤ 2 ^ 1600 + m) :
    Vals (DMap.insert d k v) m := by
  change Vals (dictInsert d k v) m
  cases k with
  | input x => exact h.set (by decide) (by simp only [enc] at hv; omega)
  | output y => exact h.set (by decide) (by simp only [enc] at hv; omega)
  | newest c => exact h.set (by decide) (by simpa only [enc] using hv)
  | node w =>
    simp only [enc] at hv
    simp only [dictInsert]
    refine (((h.set ?_ ?_).set ?_ ?_).set ?_ ?_).set ?_ ?_ <;> (tag_unfold; omega)
  | size => exact h.set (by decide) (by simpa only [enc] using hv)
  | forward x => exact h.set (by decide) (by simpa only [enc] using hv)
  | index k => exact h.set (by decide) (by simpa only [enc] using hv)

/-- The node read back from the store: its depth and parent within the bound. -/
theorem Vals.node (h : Vals d m) {w : ℕ} {v : NodeData (BitVec 256) (BitVec 832) (BitVec 512)}
    (hw : DMap.get? d (Key.node w : GKey) = some v) :
    v.depth ≤ 2 ^ 1600 + m ∧ encParent v.parent ≤ 2 ^ 1600 + m := by
  change dictGet? d (.node w) = some v at hw
  simp only [dictGet?] at hw
  split_ifs at hw
  cases hw
  refine ⟨h tagNodeDepth w (by decide), ?_⟩
  have := h tagNodeParent w (by decide)
  simp only [decParent]
  split_ifs <;> simp only [encParent] <;> omega

/-- The newest node read back from the store, its number plus one within the bound. -/
theorem Vals.newest (h : Vals d m) {c : BitVec 512} {w : ℕ}
    (hw : DMap.get? d (Key.newest c : GKey) = some w) : w + 1 ≤ 2 ^ 1600 + m := by
  change dictGet? d (.newest c) = some w at hw
  simp only [dictGet?] at hw
  split_ifs at hw with h0
  cases hw
  have := h tagNewest c.toNat (by decide)
  omega

/-- The store's size, read from its table. -/
theorem size_eq (d : Dict) : MapGraph.size (M := Dict) (I := Vector UInt8 32 × ℕ) d =
    if d.get (tagKey 7 0) = 0 then 0 else d.get (tagKey 7 0) - 1 := by
  unfold MapGraph.size
  change (dictGet? d .size).getD 0 = _
  simp only [dictGet?]
  split_ifs <;> rfl

/-- The store's size plus one within the bound. -/
theorem Vals.size (h : Vals d m) : MapGraph.size (M := Dict) (I := Vector UInt8 32 × ℕ) d + 1 ≤
    2 ^ 1600 + m := by
  rw [size_eq]
  have := h 7 0 (by omega)
  have hP : 1 ≤ 2 ^ 1600 := Nat.one_le_two_pow
  generalize 2 ^ 1600 = P at *
  split_ifs <;> omega

/-! ## Prices of the store's accessors -/

/-- `unpackState n`, `n` below `2^(64·26)`: three shifts and masks of at most `26` limbs. -/
theorem unpackState_price_le {n : ℕ} (hn : n < 2 ^ (64 * 26)) :
    SpongeStore.unpackState.c0.price n ≤ 340 := by
  have h1 : 2 ^ 256 - 1 < 2 ^ (64 * 26) := by norm_num
  have h2 : 2 ^ 832 - 1 < 2 ^ (64 * 26) := by norm_num
  have h3 : 2 ^ 512 - 1 < 2 ^ (64 * 26) := by norm_num
  have h4 : 256 < 2 ^ (64 * 26) := by norm_num
  have h5 : 1088 < 2 ^ (64 * 26) := by norm_num
  have hs1 : n >>> 256 < 2 ^ (64 * 26) := (Nat.shiftRight_le n _).trans_lt hn
  have hs2 : n >>> 1088 < 2 ^ (64 * 26) := (Nat.shiftRight_le n _).trans_lt hn
  have := op_le_lin (o := .bitwiseAnd) (k := 26) (by omega) hn h1 (by simp)
  have := op_le_lin (o := .shiftRight) (k := 26) (by omega) hn h4 (by simp)
  have := op_le_lin (o := .bitwiseAnd) (k := 26) (by omega) hs1 h2 (by simp)
  have := op_le_lin (o := .shiftRight) (k := 26) (by omega) hn h5 (by simp)
  have := op_le_lin (o := .bitwiseAnd) (k := 26) (by omega) hs2 h3 (by simp)
  rw [SpongeStore.unpackState.c0.price_eq]
  tag_omega [gr_atoms]

/-- `unpackBlock n`, `n` below `2^(64·26)`: a shift and two masks. -/
theorem unpackBlock_price_le {n : ℕ} (hn : n < 2 ^ (64 * 26)) :
    SpongeStore.unpackBlock.c0.price n ≤ 220 := by
  have h1 : 2 ^ 256 - 1 < 2 ^ (64 * 26) := by norm_num
  have h2 : 2 ^ 832 - 1 < 2 ^ (64 * 26) := by norm_num
  have h4 : 256 < 2 ^ (64 * 26) := by norm_num
  have hs1 : n >>> 256 < 2 ^ (64 * 26) := (Nat.shiftRight_le n _).trans_lt hn
  have := op_le_lin (o := .bitwiseAnd) (k := 26) (by omega) hn h1 (by simp)
  have := op_le_lin (o := .shiftRight) (k := 26) (by omega) hn h4 (by simp)
  have := op_le_lin (o := .bitwiseAnd) (k := 26) (by omega) hs1 h2 (by simp)
  rw [SpongeStore.unpackBlock.c0.price_eq]
  tag_omega [gr_atoms]

/-- `packBlock B`: a shift and an `or` on at most `17` limbs. -/
theorem packBlock_price_le (B : BitVec 256 × BitVec 832) :
    SpongeStore.packBlock.c0.price B ≤ 200 := by
  have h1 := B.1.isLt
  have h2 := B.2.isLt
  have hs : B.2.toNat <<< 256 < 2 ^ (64 * 17) := shl_lt h2 (by omega)
  have := op_le_lin (o := .shiftLeft) (k := 17) (by omega) (lt_pow h2 (by omega))
    (lt_pow (show 256 < 2 ^ 64 by norm_num) (by omega)) (.inr (.inl ⟨rfl, hs⟩))
  have := op_or_le (k := 17) (by omega) (lt_pow h1 (by omega)) hs
  rw [SpongeStore.packBlock.c0.price_eq]
  tag_omega [gr_atoms]

/-- `decParent p B`, `p` and `B` below `2^(64·26)`. -/
theorem decParent_price_le {p B : ℕ} (hp : p < 2 ^ (64 * 26)) (hB : B < 2 ^ (64 * 26)) :
    SpongeStore.decParent.c0.price p B ≤ 460 := by
  have := op_eq_le (k := 26) (a := p) (b := 0) (by omega) hp (by positivity)
  have := op_le_lin (o := .truncatedSubtract) (k := 26) (a := p) (b := 1) (by omega) hp
    (by norm_num) (by simp)
  have := unpackBlock_price_le hB
  rw [SpongeStore.decParent.c0.price_eq]
  split_ifs <;> tag_omega [gr_atoms]

/-- `encParent a`, its value below `2^(64·26)`. -/
theorem encParent_price_le (a : Option (ℕ × BitVec 256 × BitVec 832))
    (h : encParent a < 2 ^ (64 * 26)) : SpongeStore.encParent.c0.price a ≤ 200 := by
  rw [SpongeStore.encParent.c0.price_eq]
  rcases a with _ | ⟨p, B⟩
  · dsimp only
    tag_omega [gr_atoms]
  · simp only [encParent] at h
    have := op_le_lin (o := .add) (k := 26) (a := p) (b := 1) (by omega)
      (by omega) (by norm_num) (.inl ⟨rfl, h⟩)
    dsimp only
    tag_omega [gr_atoms]

/-- `encBlock a`. -/
theorem encBlock_price_le (a : Option (ℕ × BitVec 256 × BitVec 832)) :
    SpongeStore.encBlock.c0.price a ≤ 360 := by
  rw [SpongeStore.encBlock.c0.price_eq]
  rcases a with _ | ⟨p, B⟩
  · dsimp only
    tag_omega [gr_atoms]
  · have := packBlock_price_le B
    dsimp only
    tag_omega [gr_atoms]

/-- A `none`-or-`some` match costing at most `c` at each branch. -/
theorem option_casesOn_le {α : Type} (o : Option α) (f : α → ℕ) {c : ℕ} (h : ∀ a, f a ≤ c) :
    Option.casesOn o 0 f ≤ c := by
  cases o <;> simp [h]

/-- `nodeAt d w`, `w` below `2^(64·26)`, on a store with bounded values. -/
theorem nodeAt_price_le (h : Vals d m) (hm : m < 2 ^ 129) {w : ℕ} (hw : w < 2 ^ (64 * 26)) :
    MapGraph.nodeAt.c0.price d w ≤ 2600 := by
  have t3 := tagKey_price_le (K := 26) (t := 3) (by omega) (by omega) hw
  have t4 := tagKey_price_le (K := 26) (t := 4) (by omega) (by omega) hw
  have t5 := tagKey_price_le (K := 26) (t := 5) (by omega) (by omega) hw
  have t6 := tagKey_price_le (K := 26) (t := 6) (by omega) (by omega) hw
  have g3 := dictGet_tag_le (K := 26) (t := 3) (by omega) hw
  have g4 := dictGet_tag_le (K := 26) (t := 4) (by omega) hw
  have g5 := dictGet_tag_le (K := 26) (t := 5) (by omega) hw
  have g6 := dictGet_tag_le (K := 26) (t := 6) (by omega) hw
  have v3 := h.lt hm (t := 3) (by omega) w
  have v5 := h.lt hm (t := 5) (by omega) w
  have v6 := h.lt hm (t := 6) (by omega) w
  have e := op_eq_le (k := 26) (a := d.get (tagKey 3 w)) (b := 0) (by omega) v3 (by positivity)
  have sb := op_le_lin (o := .truncatedSubtract) (k := 26) (a := d.get (tagKey 3 w)) (b := 1)
    (by omega) v3 (by norm_num) (by simp)
  have u := unpackState_price_le (n := d.get (tagKey 3 w) - 1) (by omega)
  have dp := decParent_price_le v5 v6
  rw [MapGraph.nodeAt.c0.price_eq]
  have := option_casesOn_le (DMap.get? d (MapGraph.Key.node w : GKey))
    (fun _ => ctor 2 + ctor 1 + fields 1) (c := 100) (fun _ ↦ by tag_omega [gr_atoms])
  split_ifs
  · tag_omega [gr_atoms]
  · tag_omega [gr_atoms]

/-- A `none`-or-`some` match costing at most `c` at the branch taken. -/
theorem option_casesOn_le' {α : Type} (o : Option α) (f : α → ℕ) {c : ℕ}
    (h : ∀ a, o = some a → f a ≤ c) : Option.casesOn o 0 f ≤ c := by
  cases o with
  | none => exact Nat.zero_le _
  | some a => exact h a rfl

/-- A `none`-or-`some` match, as `dsimp` leaves it, costing at most `c` at the branch taken. -/
theorem option_rec_le' {α : Type} (o : Option α) (f : α → ℕ) {c : ℕ}
    (h : ∀ a, o = some a → f a ≤ c) : Option.rec (motive := fun _ => ℕ) 0 f o ≤ c := by
  cases o with
  | none => exact Nat.zero_le _
  | some a => exact h a rfl

/-- `newestAt d c`, on a store with bounded values. -/
theorem newestAt_price_le (h : Vals d m) (hm : m < 2 ^ 129) (c : BitVec 512) :
    MapGraph.newestAt.c0.price d c ≤ 3200 := by
  have hc : c.toNat < 2 ^ (64 * 8) := by have := c.isLt; simpa using this
  have t2 := tagKey_price_le (K := 8) (t := 2) (by omega) (by omega) hc
  have g2 := dictGet_tag_le (K := 8) (t := 2) (by omega) hc
  have v2 := h.lt hm (t := 2) (by omega) c.toNat
  have e := op_eq_le (k := 26) (a := d.get (tagKey 2 c.toNat)) (b := 0) (by omega) v2
    (by positivity)
  have sb := op_le_lin (o := .truncatedSubtract) (k := 26) (a := d.get (tagKey 2 c.toNat))
    (b := 1) (by omega) v2 (by norm_num) (by simp)
  rw [MapGraph.newestAt.c0.price_eq]
  have := option_casesOn_le' (DMap.get? d (MapGraph.Key.newest c : GKey))
    (fun w => MapGraph.nodeAt.c0.price d w + call 2 + fields 1) (c := 2700) (fun w hw ↦ by
      have := h.newest hw
      have := nodeAt_price_le h hm (w := w) (by omega)
      tag_omega [gr_atoms])
  split_ifs
  · tag_omega [gr_atoms]
  · tag_omega [gr_atoms]

/-- A `none`-or-`some` match costing at most `c` at the branch taken, the `none` one too. -/
theorem option_casesOn_le2 {α : Type} (o : Option α) (n : ℕ) (f : α → ℕ) {c : ℕ} (hn : n ≤ c)
    (h : ∀ a, o = some a → f a ≤ c) : Option.casesOn o n f ≤ c := by
  cases o with
  | none => exact hn
  | some a => exact h a rfl

/-- `addPair d x y`: two states packed, two keys set. -/
theorem addPair_price_le (d : Dict) (x y : SpongeState (BitVec 256) (BitVec 832) (BitVec 512)) :
    MapGraph.addPair.c0.price d x y ≤ 1600 := by
  have hx : tagKey 0 (SpongeStore.packState x) + 1 < 2 ^ (64 * 26) :=
    tagKey_succ_lt (K := 25) (by omega) (by simpa using packState_lt x)
  have hy := tagKey_succ_lt (K := 25) (t := 1) (by omega) (by simpa using packState_lt y)
  have a1 := tagKey_price_le (K := 25) (t := 0) (by omega) (by omega) (by simpa using packState_lt x)
  have a2 := tagKey_price_le (K := 25) (t := 1) (by omega) (by omega) (by simpa using packState_lt y)
  have s1 := dictSet_tag_le (K := 25) (t := 0) (by omega) (by simpa using packState_lt x)
  have s2 := dictSet_tag_le (K := 25) (t := 1) (by omega) (by simpa using packState_lt y)
  have p1 := packState_price_le x
  have p2 := packState_price_le y
  rw [MapGraph.addPair.c0.price_eq]
  tag_omega [gr_atoms]

/-- `indexKey k`, the length below `2^(64·26)`: a shift and an `or` on at most `30` limbs. -/
theorem indexKey_price_le (k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ)
    (hk : k.2 < 2 ^ (64 * 26)) : SpongeStore.indexKey.c0.price k ≤ 260 := by
  have hb : Lang.bytesNat k.1 < 2 ^ (64 * 30) := by
    have := Lang.bytesNat_lt k.1
    exact lt_pow this (by decide)
  have hs : k.2 <<< 256 < 2 ^ (64 * 30) := shl_lt hk (by norm_num)
  have := op_le_lin (o := .shiftLeft) (k := 30) (by omega) (lt_pow hk (by omega))
    (lt_pow (show 256 < 2 ^ 64 by norm_num) (by omega)) (.inr (.inl ⟨rfl, hs⟩))
  have := op_or_le (k := 30) (by omega) hb hs
  rw [SpongeStore.indexKey.c0.price_eq]
  tag_omega [gr_atoms]

/-- The index key, below `2^(64·30)`. -/
theorem indexKey_lt (k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ)
    (hk : k.2 < 2 ^ (64 * 26)) : SpongeStore.indexKey k < 2 ^ (64 * 30) := by
  have hb : Lang.bytesNat k.1 < 2 ^ (64 * 30) := by
    have := Lang.bytesNat_lt k.1
    exact lt_pow this (by decide)
  exact Nat.or_lt_two_pow hb (shl_lt hk (by norm_num))

/-- `encHits a`, its value below `2^(64·26)`. -/
theorem encHits_price_le (a : MapGraph.Hits) (h : encHits a < 2 ^ (64 * 26)) :
    SpongeStore.encHits.c0.price a ≤ 120 := by
  rw [SpongeStore.encHits.c0.price_eq]
  cases a with
  | one w =>
    simp only [encHits] at h
    have := op_le_lin (o := .add) (k := 26) (a := w) (b := 1) (by omega)
      (by omega) (by norm_num) (.inl ⟨rfl, h⟩)
    dsimp only
    tag_omega [gr_atoms]
  | many =>
    dsimp only
    tag_omega [gr_atoms]

/-- `decHits n`, `n` below `2^(64·26)`. -/
theorem decHits_price_le {n : ℕ} (hn : n < 2 ^ (64 * 26)) :
    SpongeStore.decHits.c0.price n ≤ 180 := by
  have := op_eq_le (k := 26) (a := n) (b := 0) (by omega) hn (by positivity)
  have := op_le_lin (o := .truncatedSubtract) (k := 26) (a := n) (b := 1) (by omega) hn
    (by norm_num) (by simp)
  rw [SpongeStore.decHits.c0.price_eq]
  split_ifs <;> tag_omega [gr_atoms]

/-- `addKey d k w`, on a store with bounded values and a node `w` with `w + 2` below `2^(64·26)`. -/
theorem addKey_price_le (h : Vals d m) (hm : m < 2 ^ 129)
    (k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ)
    (hk : k.2 < 2 ^ (64 * 26)) {w : ℕ} (hw : w + 2 < 2 ^ (64 * 26)) :
    MapGraph.addKey.c0.price d k w ≤ 2100 := by
  have hl := indexKey_lt k hk
  have ik := indexKey_price_le k hk
  have t9 := tagKey_price_le (K := 30) (t := 9) (by omega) (by omega) hl
  have g9 := dictGet_tag_le (K := 30) (t := 9) (by omega) hl
  have s9 := dictSet_tag_le (K := 30) (t := 9) (by omega) hl
  have v9 := h.lt hm (t := 9) (by omega) (SpongeStore.indexKey k)
  have e := op_eq_le (k := 26) (a := d.get (tagKey 9 (SpongeStore.indexKey k))) (b := 0)
    (by omega) v9 (by positivity)
  have sb := op_le_lin (o := .truncatedSubtract) (k := 26)
    (a := d.get (tagKey 9 (SpongeStore.indexKey k))) (b := 1) (by omega) v9 (by norm_num)
    (by simp)
  have dh := decHits_price_le (n := d.get (tagKey 9 (SpongeStore.indexKey k)) - 1) (by omega)
  have eh1 := encHits_price_le (MapGraph.Hits.one w) (by simp only [encHits]; omega)
  have eh2 := encHits_price_le MapGraph.Hits.many (by simp [encHits])
  have a1 := op_le_lin (o := .add) (k := 26) (a := encHits (MapGraph.Hits.one w)) (b := 1)
    (by omega) (by simp only [encHits]; omega) (by norm_num)
    (.inl ⟨rfl, by simp only [encHits]; omega⟩)
  have a2 := op_le_lin (o := .add) (k := 26) (a := encHits MapGraph.Hits.many) (b := 1)
    (by omega) (by simp [encHits]) (by norm_num)
    (.inl ⟨rfl, by simp [encHits]⟩)
  rw [MapGraph.addKey.c0.price_eq]
  have := option_casesOn_le2 (DMap.get? d (MapGraph.Key.index k : GKey))
    (SpongeStore.indexKey.c0.price k + call 1 + tagKey.c0.price 9 (SpongeStore.indexKey k) +
      call 2 + ctor 1 + SpongeStore.encHits.c0.price (MapGraph.Hits.one w) + call 1 +
      op .add (SpongeStore.encHits (MapGraph.Hits.one w)) 1 + dictSet (tagKey 9 (SpongeStore.indexKey k)))
    (fun _ => SpongeStore.indexKey.c0.price k + call 1 + tagKey.c0.price 9 (SpongeStore.indexKey k) +
      call 2 + SpongeStore.encHits.c0.price MapGraph.Hits.many + call 1 +
      op .add (SpongeStore.encHits MapGraph.Hits.many) 1 + dictSet (tagKey 9 (SpongeStore.indexKey k)) +
      fields 1) (c := 880) (by tag_omega [gr_atoms]) (fun _ _ ↦ by tag_omega [gr_atoms])
  split_ifs
  · tag_omega [gr_atoms]
  · tag_omega [gr_atoms]

/-- A packed state plus one is below `2^(64·26)`. -/
theorem packState_lt26 (s : St) : packState s + 1 < 2 ^ (64 * 26) := by
  have := packState_lt s
  have : (2 : ℕ) ^ 1600 + 1 < 2 ^ (64 * 26) := by norm_num
  omega

/-- `observe d x y`: the forward answer read, then set if new. -/
theorem observe_price_le (h : Vals d m) (hm : m < 2 ^ 129)
    (x y : SpongeState (BitVec 256) (BitVec 832) (BitVec 512)) :
    MapGraph.observe.c0.price d x y ≤ 3200 := by
  have hx : SpongeStore.packState x < 2 ^ (64 * 25) := by simpa using packState_lt x
  have hy : SpongeStore.packState y < 2 ^ (64 * 25) := by simpa using packState_lt y
  have p1 := packState_price_le x
  have p2 := packState_price_le y
  have t8 := tagKey_price_le (K := 25) (t := 8) (by omega) (by omega) hx
  have g8 := dictGet_tag_le (K := 25) (t := 8) (by omega) hx
  have s8 := dictSet_tag_le (K := 25) (t := 8) (by omega) hx
  have v8 := h.lt hm (t := 8) (by omega) (SpongeStore.packState x)
  have e := op_eq_le (k := 26) (a := d.get (tagKey 8 (SpongeStore.packState x))) (b := 0)
    (by omega) v8 (by positivity)
  have sb := op_le_lin (o := .truncatedSubtract) (k := 26)
    (a := d.get (tagKey 8 (SpongeStore.packState x))) (b := 1) (by omega) v8 (by norm_num)
    (by simp)
  have u := unpackState_price_le (n := d.get (tagKey 8 (SpongeStore.packState x)) - 1) (by omega)
  have a1 := op_le_lin (o := .add) (k := 26) (a := SpongeStore.packState y) (b := 1)
    (by omega) (by have := packState_lt26 y; omega) (by norm_num) (.inl ⟨rfl, packState_lt26 y⟩)
  rw [MapGraph.observe.c0.price_eq]
  have := option_casesOn_le (DMap.get? d (MapGraph.Key.forward x : GKey))
    (fun _ => fields 1) (c := 12) (fun _ ↦ by tag_omega [gr_atoms])
  split_ifs <;> tag_omega [gr_atoms]

/-- `initOn d iv`: the root node written, its capacity's newest, the size. -/
theorem initOn_price_le (d : Dict) (iv : SpongeState (BitVec 256) (BitVec 832) (BitVec 512)) :
    MapGraph.initOn.c0.price d iv ≤ 3000 := by
  have hc : iv.2.toNat < 2 ^ (64 * 8) := by have := iv.2.isLt; simpa using this
  have h0 : (0 : ℕ) < 2 ^ (64 * 1) := by positivity
  have t3 := tagKey_price_le (K := 1) (t := 3) (by omega) (by omega) h0
  have t4 := tagKey_price_le (K := 1) (t := 4) (by omega) (by omega) h0
  have t5 := tagKey_price_le (K := 1) (t := 5) (by omega) (by omega) h0
  have t6 := tagKey_price_le (K := 1) (t := 6) (by omega) (by omega) h0
  have t7 := tagKey_price_le (K := 1) (t := 7) (by omega) (by omega) h0
  have t2 := tagKey_price_le (K := 8) (t := 2) (by omega) (by omega) hc
  have s3 := dictSet_tag_le (K := 1) (t := 3) (by omega) h0
  have s4 := dictSet_tag_le (K := 1) (t := 4) (by omega) h0
  have s5 := dictSet_tag_le (K := 1) (t := 5) (by omega) h0
  have s6 := dictSet_tag_le (K := 1) (t := 6) (by omega) h0
  have s7 := dictSet_tag_le (K := 1) (t := 7) (by omega) h0
  have s2 := dictSet_tag_le (K := 8) (t := 2) (by omega) hc
  have p1 := packState_price_le iv
  have a1 := op_le_lin (o := .add) (k := 26) (a := SpongeStore.packState iv) (b := 1)
    (by omega) (by have := packState_lt26 iv; omega) (by norm_num) (.inl ⟨rfl, packState_lt26 iv⟩)
  have a2 := op_le_word (o := .add) (a := 0) (b := 1) (by decide) (by decide)
  have a3 := op_le_word (o := .add) (a := 1) (b := 1) (by decide) (by decide)
  have e1 := encParent_price_le none (by simp [encParent])
  have e2 := encBlock_price_le none
  rw [MapGraph.initOn.c0.price_eq]
  dsimp only
  tag_omega [gr_atoms]

/-! ## `Nat.log2` of a number of at most `17` limbs -/

/-- The halvings of `log2Below` on a number below `2^(64·17)`, from width `2 ^ k`, `k ≤ 11`. -/
theorem log2Below_price_le_big {n : ℕ} (hn : n < 2 ^ (64 * 17)) : ∀ k, k ≤ 11 →
    LeanVM.Ram.Lang.Rewrite.log2Below.c0.price k n ≤ 450 * k + 120
  | 0, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.log2Below.c0.price_eq]
    simp only [Nat.rec_zero]
    tag_omega [gr_atoms]
  | k + 1, hk => by
    have hpk : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hp17 : 2 ^ k < 2 ^ (64 * 17) := lt_pow hpk (by omega)
    have hs : n >>> 2 ^ k < 2 ^ (64 * 17) := (Nat.shiftRight_le n _).trans_lt hn
    have := op_eq0_le_word (a := k + 1) (by omega)
    have := op_le_word (o := .truncatedSubtract) (a := k + 1) (b := 1) (by omega) (by decide)
    have := op_shl_one_le_word (k := k) (by omega)
    have := op_le_lin (o := .shiftRight) (k := 17) (a := n) (b := 2 ^ k) (by omega) hn hp17
      (by simp)
    have := op_eq_le (k := 17) (a := n >>> 2 ^ k) (b := 0) (by omega) hs (by positivity)
    have := op_le_word (o := .add) hpk ((log2Below_lt k (n >>> 2 ^ k)).trans hpk)
    have ih₁ := log2Below_price_le_big hn k (by omega)
    have ih₂ := log2Below_price_le_big hs k (by omega)
    rw [LeanVM.Ram.Lang.Rewrite.log2Below.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split <;> tag_omega [gr_atoms]

/-- The width search of `log2Width` on a number below `2 ^ 2 ^ t`, `t ≤ 11`, of at most `17`
limbs, from `k ≤ t`. -/
theorem log2Width_price_le_big {t m : ℕ} (ht : t ≤ 11) (hm : m < 2 ^ 2 ^ t)
    (hm17 : m < 2 ^ (64 * 17)) :
    ∀ fuel k, k ≤ t → fuel < 2 ^ (64 * 17) →
      LeanVM.Ram.Lang.Rewrite.log2Width.c0.price m k fuel ≤ 380 * (t + 1 - k) + 120
  | 0, k, hk, _ => by
    have := op_eq0_le_word (a := 0) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.log2Width.c0.price_eq]
    simp only [Nat.rec_zero]
    tag_omega [gr_atoms]
  | fuel + 1, k, hk, hf => by
    have hpk : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
    have hp17 : 2 ^ k < 2 ^ (64 * 17) := lt_pow hpk (by omega)
    have hs : m >>> 2 ^ k < 2 ^ (64 * 17) := (Nat.shiftRight_le m _).trans_lt hm17
    have := op_eq_le (k := 17) (a := fuel + 1) (b := 0) (by omega) hf (by positivity)
    have := op_le_lin (o := .truncatedSubtract) (k := 17) (a := fuel + 1) (b := 1) (by omega) hf
      (by norm_num) (by simp)
    have := op_shl_one_le_word (k := k) (by omega)
    have := op_le_lin (o := .shiftRight) (k := 17) (a := m) (b := 2 ^ k) (by omega) hm17 hp17
      (by simp)
    have := op_eq_le (k := 17) (a := m >>> 2 ^ k) (b := 0) (by omega) hs (by positivity)
    have := op_le_word (o := .add) (a := k) (b := 1) (by omega) (by decide)
    rw [LeanVM.Ram.Lang.Rewrite.log2Width.c0.price_eq]
    simp only [Nat.lt_add_one, ↓reduceIte]
    split
    · tag_omega [gr_atoms]
    · rename_i h
      have : k < t := by
        by_contra hkt
        have ht : k = t := by omega
        subst ht
        exact h (by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hm)
      have ih := log2Width_price_le_big ht hm hm17 fuel (k + 1) (by omega) (by omega)
      tag_omega [gr_atoms]

/-- **`Nat.log2` of a number below `2^(64·17)`**, as the compiler runs it. -/
theorem log2Fast_price_le_big {m : ℕ} (hm : m < 2 ^ (64 * 17)) :
    LeanVM.Ram.Lang.Rewrite.log2Width.c0.price m 0 m + call 3 +
      LeanVM.Ram.Lang.Rewrite.log2Below.c0.price (LeanVM.Ram.Lang.Rewrite.log2Width m 0 m) m +
      call 2 ≤ 9900 := by
  have hm11 : m < 2 ^ 2 ^ 11 := lt_pow hm (by norm_num)
  have h1 := log2Width_price_le_big (t := 11) le_rfl hm11 hm m 0 (by omega) hm
  have h3 := log2Width_le hm11 m 0 (by omega)
  have h2 := log2Below_price_le_big hm _ (h3.trans le_rfl)
  tag_omega [gr_atoms]

/-! ## The key of a node -/

open EthLib.Cryptography.Hash.Keccak (blockNat blockNat_lt RATE_256)

/-- `blockNat B`: a shift and an `or` on at most `17` limbs. -/
theorem blockNat_price_le (B : BitVec 256 × BitVec 832) :
    EthLib.Cryptography.Hash.Keccak.blockNat.c0.price B ≤ 220 := by
  have h1 := B.1.isLt
  have h2 := B.2.isLt
  have hs : B.2.toNat <<< 256 < 2 ^ (64 * 17) := shl_lt h2 (by omega)
  have := op_le_lin (o := .shiftLeft) (k := 17) (by omega) (lt_pow h2 (by omega))
    (lt_pow (show 256 < 2 ^ 64 by norm_num) (by omega)) (.inr (.inl ⟨rfl, hs⟩))
  have := op_or_le (k := 17) (by omega) hs (lt_pow h1 (by omega))
  rw [EthLib.Cryptography.Hash.Keccak.blockNat.c0.price_eq]
  tag_omega [gr_atoms]

/-- `Nat.testBit m 1087`, `m` below `2^(64·17)`. -/
theorem testBit_price_le {m : ℕ} (hm : m < 2 ^ (64 * 17)) : Nat.testBit.c0.price m 1087 ≤ 160 := by
  have h1 : m >>> 1087 < 2 ^ 1 := shr_lt (a := 1) (s := 1087) (lt_pow hm (by norm_num))
  have h2 : 1 &&& m >>> 1087 < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_right (lt_pow h1 (by omega))
  have := op_le_lin (o := .shiftRight) (k := 17) (a := m) (b := 1087) (by omega) hm
    (by norm_num) (by simp)
  have := op_le_word (o := .bitwiseAnd) (a := 1) (b := m >>> 1087) (by norm_num)
    (lt_pow h1 (by omega))
  have := op_eq0_le_word (a := 1 &&& m >>> 1087) h2
  rw [Nat.testBit.c0.price_eq]
  tag_omega [gr_atoms]

/-- `key256C depth y B`, `depth` below `2^1610`: the block's number, its top bit, two `log2`s. -/
theorem key256C_price_le {depth : ℕ} (hd : depth < 2 ^ 1610) (y : EthLib.Cryptography.Hash.Keccak.SpongeState256)
    (B : BitVec 256 × BitVec 832) : key256C.price depth y B ≤ 21000 := by
  have hB : blockNat B < 2 ^ (64 * 17) := lt_pow (blockNat_lt B) (by norm_num)
  have hr : blockNat B - 2 ^ 1087 < 2 ^ (64 * 17) := lt_of_le_of_lt (Nat.sub_le _ _) hB
  have hd26 : depth < 2 ^ (64 * 26) := lt_pow hd (by norm_num)
  have hlog : (blockNat B - 2 ^ 1087).log2 < 2 ^ 64 := by
    by_cases h0 : blockNat B - 2 ^ 1087 = 0
    · rw [h0]; norm_num [Nat.log2]
    · exact ((show _ < 64 * 17 from (Nat.log2_lt h0).2 hr)).trans (by norm_num)
  have b1 := blockNat_price_le B
  have b2 := testBit_price_le hB
  have b3 := log2Fast_price_le_big hr
  have b4 := op_le_lin (o := .shiftLeft) (k := 17) (a := 1) (b := 1087) (by omega)
    (by norm_num) (by norm_num) (.inr (.inl ⟨rfl, by norm_num⟩))
  have b5 := op_le_lin (o := .truncatedSubtract) (k := 17) (a := blockNat B) (b := 2 ^ 1087)
    (by omega) hB (by norm_num) (by simp)
  have b6 := op_eq_le (k := 17) (a := blockNat B - 2 ^ 1087) (b := 0) (by omega) hr
    (by positivity)
  have b7 := op_le_word (o := .modulo) (a := (blockNat B - 2 ^ 1087).log2) (b := 8) hlog
    (by norm_num)
  have b8 := op_eq0_le_word (a := (blockNat B - 2 ^ 1087).log2 % 8)
    (lt_of_le_of_lt (Nat.mod_le _ _) hlog)
  have b9 := op_le_lin (o := .truncatedSubtract) (k := 26) (a := depth) (b := 1) (by omega)
    hd26 (by norm_num) (by simp)
  have h136 : RATE_256 = 136 := rfl
  have hm : RATE_256 * (depth - 1) < 2 ^ (64 * 27) := by
    rw [h136]
    have : 136 * (depth - 1) < 136 * 2 ^ 1610 := by omega
    have : (136 : ℕ) * 2 ^ 1610 ≤ 2 ^ (64 * 27) := by norm_num
    omega
  have b10 := op_mul_le (k := 27) (a := RATE_256) (b := depth - 1) (by omega) (by rw [h136]; norm_num)
    (lt_pow (lt_of_le_of_lt (Nat.sub_le _ _) hd26) (by norm_num)) hm
  have b11 := op_le_word (o := .divide) (a := (blockNat B - 2 ^ 1087).log2) (b := 8) hlog
    (by norm_num)
  have b12 := op_le_lin (o := .add) (k := 27) (a := RATE_256 * (depth - 1))
    (b := (blockNat B - 2 ^ 1087).log2 / 8) (by omega) hm
    (lt_pow (lt_of_le_of_lt (Nat.div_le_self _ _) hlog) (by norm_num))
    (.inl ⟨rfl, by
      have : (blockNat B - 2 ^ 1087).log2 / 8 < 2 ^ 64 :=
        lt_of_le_of_lt (Nat.div_le_self _ _) hlog
      have : (2 : ℕ) ^ 64 + 2 ^ (64 * 27 - 8) ≤ 2 ^ (64 * 27) := by norm_num
      have : RATE_256 * (depth - 1) ≤ 2 ^ (64 * 27 - 8) := by
        rw [h136]
        have : 136 * (depth - 1) < 136 * 2 ^ 1610 := by omega
        have : (136 : ℕ) * 2 ^ 1610 ≤ 2 ^ (64 * 27 - 8) := by norm_num
        omega
      omega⟩)
  rw [key256C.price_eq]
  split_ifs <;> tag_omega [gr_atoms]

/-! ## The store's size and the block to a node -/

/-- `rateXor a b`: two `xor`s of at most `13` limbs. -/
theorem rateXor_price_le (a b : BitVec 256 × BitVec 832) :
    EthLib.Cryptography.Sponge.rateXor.c0.price a b ≤ 250 := by
  have h1 := op_le_lin (o := .bitwiseXor) (k := 4) (a := a.1.toNat) (b := b.1.toNat) (by omega)
    (by have := a.1.isLt; simpa using this) (by have := b.1.isLt; simpa using this) (by simp)
  have h2 := op_le_lin (o := .bitwiseXor) (k := 13) (a := a.2.toNat) (b := b.2.toNat) (by omega)
    (by have := a.2.isLt; simpa using this) (by have := b.2.isLt; simpa using this) (by simp)
  rw [EthLib.Cryptography.Sponge.rateXor.c0.price_eq]
  tag_omega [gr_atoms]

/-- `blockTo s x`. -/
theorem blockTo_price_le (s x : SpongeState (BitVec 256) (BitVec 832) (BitVec 512)) :
    EthLib.Cryptography.Sponge.blockTo.c0.price s x ≤ 400 := by
  have := rateXor_price_le s.1 x.1
  rw [EthLib.Cryptography.Sponge.blockTo.c0.price_eq]
  tag_omega [gr_atoms]

/-- `MapGraph.size d`, on a store with bounded values. -/
theorem size_price_le (h : Vals d m) (hm : m < 2 ^ 129) :
    MapGraph.size.c0.price d ≤ 520 := by
  have h0 : (0 : ℕ) < 2 ^ (64 * 1) := by positivity
  have t7 := tagKey_price_le (K := 1) (t := 7) (by omega) (by omega) h0
  have g7 := dictGet_tag_le (K := 1) (t := 7) (by omega) h0
  have v7 := h.lt hm (t := 7) (by omega) 0
  have e := op_eq_le (k := 26) (a := d.get (tagKey 7 0)) (b := 0) (by omega) v7
    (by positivity)
  have sb := op_le_lin (o := .truncatedSubtract) (k := 26) (a := d.get (tagKey 7 0)) (b := 1)
    (by omega) v7 (by norm_num) (by simp)
  rw [MapGraph.size.c0.price_eq]
  have := option_casesOn_le (DMap.get? d (MapGraph.Key.size : GKey))
    (fun _ => fields 1) (c := 12) (fun _ ↦ by tag_omega [gr_atoms])
  split_ifs <;> tag_omega [gr_atoms]

/-! ## The store's values after a step -/

theorem one_le_bound (m : ℕ) : 1 ≤ 2 ^ 1600 + m :=
  le_add_right Nat.one_le_two_pow

/-- A pair added keeps the bound. -/
theorem Vals.addPair (h : Vals d m) (x y : SpongeState (BitVec 256) (BitVec 832) (BitVec 512)) :
    Vals (MapGraph.addPair d x y) m := by
  unfold MapGraph.addPair
  exact (h.insert (.input x) () (by simpa [enc] using one_le_bound m)).insert (.output y) () (by simpa [enc] using one_le_bound m)

/-- A node counted under a key keeps the bound. -/
theorem Vals.addKey (h : Vals d m) (k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ)
    {w : ℕ} (hw : w + 2 ≤ 2 ^ 1600 + m) : Vals (MapGraph.addKey d k w) m := by
  unfold MapGraph.addKey
  split
  · exact h.insert (.index k) (MapGraph.Hits.one w) (by simp only [enc, encHits]; omega)
  · exact h.insert (.index k) MapGraph.Hits.many (by simpa [enc, encHits] using one_le_bound m)

/-- The store of a rooted pair before its key is counted: the bound grows by one. -/
theorem Vals.rooted (h : Vals d m) (x y : SpongeState (BitVec 256) (BitVec 832) (BitVec 512))
    (v : ℕ × MapGraph.NodeData (BitVec 256) (BitVec 832) (BitVec 512))
    (hv1 : v.1 + 1 ≤ 2 ^ 1600 + m) (hv2 : v.2.depth ≤ 2 ^ 1600 + m) :
    Vals (DMap.insert (DMap.insert (DMap.insert (MapGraph.addPair d x y)
      (MapGraph.Key.node (MapGraph.size (M := Dict)
        (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d))
      (⟨y, v.2.depth + 1, some (v.1, blockTo v.2.state x)⟩ :
        NodeData (BitVec 256) (BitVec 832) (BitVec 512)))
      (MapGraph.Key.newest y.2)
      (MapGraph.size (M := Dict)
        (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d))
      MapGraph.Key.size
      (MapGraph.size (M := Dict)
        (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d + 1)) (m + 1) := by
  have hs : MapGraph.size (M := Dict)
      (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d + 1 ≤
      2 ^ 1600 + m := h.size
  have hy := packState_lt y
  have hB := packBlock_lt (blockTo v.2.state x)
  have h1 := (h.mono (Nat.le_succ m)).addPair x y
  have h2 := h1.insert (MapGraph.Key.node (MapGraph.size (M := Dict)
      (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d))
    (⟨y, v.2.depth + 1, some (v.1, blockTo v.2.state x)⟩ :
      NodeData (BitVec 256) (BitVec 832) (BitVec 512)) (by
      simp only [enc, encParent, encBlock]
      have hP : 1 ≤ 2 ^ 1600 := Nat.one_le_two_pow
      have hQ : 2 ^ 1088 ≤ 2 ^ 1600 := Nat.pow_le_pow_right (by omega) (by omega)
      generalize 2 ^ 1600 = P at *
      omega)
  have h3 := h2.insert (MapGraph.Key.newest y.2) (MapGraph.size (M := Dict)
    (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d)
    (by simp only [enc]; omega)
  exact h3.insert MapGraph.Key.size (MapGraph.size (M := Dict)
    (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d + 1)
    (by simp only [enc]; omega)

/-- **A rooted pair** adds a node, so the bound grows by one. -/
theorem vals_addRooted (key : MapGraph.KeyFn (BitVec 256) (BitVec 832) (BitVec 512)
      (Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ))
    (h : Vals d m) (x y : SpongeState (BitVec 256) (BitVec 832) (BitVec 512))
    (v : ℕ × MapGraph.NodeData (BitVec 256) (BitVec 832) (BitVec 512))
    (hv1 : v.1 + 1 ≤ 2 ^ 1600 + m) (hv2 : v.2.depth ≤ 2 ^ 1600 + m) :
    Vals (MapGraph.addRooted key d x y v) (m + 1) := by
  have hs : MapGraph.size (M := Dict)
      (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d + 1 ≤
      2 ^ 1600 + m := h.size
  have h4 := h.rooted x y v hv1 hv2
  unfold MapGraph.addRooted
  dsimp only
  split
  · exact h4.addKey _ (by omega)
  · exact h4

/-- **A rooted pair's price**, the key function costing at most `P` and keying below `2^(64·26)`. -/
theorem addRooted_price_le (key : MapGraph.KeyFn (BitVec 256) (BitVec 832) (BitVec 512)
      (Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ))
    (pkey : ℕ → SpongeState (BitVec 256) (BitVec 832) (BitVec 512) → BitVec 256 × BitVec 832 → ℕ)
    {P : ℕ} (h : Vals d m) (hm : m + 1 < 2 ^ 129)
    (x y : SpongeState (BitVec 256) (BitVec 832) (BitVec 512))
    (v : ℕ × MapGraph.NodeData (BitVec 256) (BitVec 832) (BitVec 512))
    (hv1 : v.1 + 1 ≤ 2 ^ 1600 + m) (hv2 : v.2.depth ≤ 2 ^ 1600 + m)
    (hp : pkey (v.2.depth + 1) y (blockTo v.2.state x) ≤ P)
    (hk : ∀ k, key (v.2.depth + 1) y (blockTo v.2.state x) = some k → k.2 < 2 ^ (64 * 26)) :
    MapGraph.addRooted.c0.price key pkey d x y v ≤ P + 10500 := by
  set n := MapGraph.size (M := Dict)
    (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d with hn
  have hs : n + 1 ≤ 2 ^ 1600 + m := h.size
  have hn26 : n + 2 < 2 ^ (64 * 26) := by
    have : (2 : ℕ) ^ 1600 + 2 ^ 129 + 1 < 2 ^ (64 * 26) := by norm_num
    omega
  have hd26 : v.2.depth + 1 < 2 ^ (64 * 26) := by
    have : (2 : ℕ) ^ 1600 + 2 ^ 129 + 1 < 2 ^ (64 * 26) := by norm_num
    omega
  have hc : y.2.toNat < 2 ^ (64 * 8) := by have := y.2.isLt; simpa using this
  have h0 : (0 : ℕ) < 2 ^ (64 * 1) := by positivity
  have hn' : n < 2 ^ (64 * 26) := by omega
  have z1 := size_price_le (m := m) h (by omega)
  have z2 := blockTo_price_le v.2.state x
  have z3 := addPair_price_le d x y
  have t3 := tagKey_price_le (K := 26) (t := 3) (by omega) (by omega) hn'
  have t4 := tagKey_price_le (K := 26) (t := 4) (by omega) (by omega) hn'
  have t5 := tagKey_price_le (K := 26) (t := 5) (by omega) (by omega) hn'
  have t6 := tagKey_price_le (K := 26) (t := 6) (by omega) (by omega) hn'
  have s3 := dictSet_tag_le (K := 26) (t := 3) (by omega) hn'
  have s4 := dictSet_tag_le (K := 26) (t := 4) (by omega) hn'
  have s5 := dictSet_tag_le (K := 26) (t := 5) (by omega) hn'
  have s6 := dictSet_tag_le (K := 26) (t := 6) (by omega) hn'
  have t2 := tagKey_price_le (K := 8) (t := 2) (by omega) (by omega) hc
  have s2 := dictSet_tag_le (K := 8) (t := 2) (by omega) hc
  have t7 := tagKey_price_le (K := 1) (t := 7) (by omega) (by omega) h0
  have s7 := dictSet_tag_le (K := 1) (t := 7) (by omega) h0
  have a1 := op_le_lin (o := .add) (k := 26) (a := v.2.depth) (b := 1) (by omega)
    (by omega) (by norm_num) (.inl ⟨rfl, hd26⟩)
  have a2 := op_le_lin (o := .add) (k := 26) (a := SpongeStore.packState y) (b := 1) (by omega)
    (by have := packState_lt26 y; omega) (by norm_num) (.inl ⟨rfl, packState_lt26 y⟩)
  have a3 := op_le_lin (o := .add) (k := 26) (a := n) (b := 1) (by omega)
    hn' (by norm_num) (.inl ⟨rfl, by omega⟩)
  have a4 := op_le_lin (o := .add) (k := 26) (a := n + 1) (b := 1) (by omega)
    (by omega) (by norm_num) (.inl ⟨rfl, by omega⟩)
  have p1 := packState_price_le y
  have e1 := encParent_price_le (some (v.1, blockTo v.2.state x)) (by
    simp only [encParent]
    have : (2 : ℕ) ^ 1600 + 2 ^ 129 + 1 < 2 ^ (64 * 26) := by norm_num
    omega)
  have e2 := encBlock_price_le (some (v.1, blockTo v.2.state x))
  have hr := h.rooted x y v hv1 hv2
  rw [MapGraph.addRooted.c0.price_eq]
  dsimp only
  rw [← hn]
  have hadd : ∀ k, key (v.2.depth + 1) y (blockTo v.2.state x) = some k →
      MapGraph.addKey.c0.price (DMap.insert (DMap.insert (DMap.insert
      (MapGraph.addPair d x y) (MapGraph.Key.node n)
      (⟨y, v.2.depth + 1, some (v.1, blockTo v.2.state x)⟩ :
        NodeData (BitVec 256) (BitVec 832) (BitVec 512))) (MapGraph.Key.newest y.2) n)
      MapGraph.Key.size (n + 1)) k n ≤ 2100 := fun k hkk ↦
    addKey_price_le hr hm k (hk k hkk) (w := n) (by omega)
  have := option_rec_le' (key (v.2.depth + 1) y (blockTo v.2.state x))
    (fun val => MapGraph.addKey.c0.price (DMap.insert (DMap.insert (DMap.insert
      (MapGraph.addPair d x y) (MapGraph.Key.node n)
      (⟨y, v.2.depth + 1, some (v.1, blockTo v.2.state x)⟩ :
        NodeData (BitVec 256) (BitVec 832) (BitVec 512))) (MapGraph.Key.newest y.2) n)
      MapGraph.Key.size (n + 1)) val n + call 3 + fields 1) (c := 2300) (fun k hkk ↦ by
    have := hadd k hkk
    tag_omega [gr_atoms])
  tag_omega [gr_atoms]

/-! ## The step -/

open EthLib.Cryptography.Hash.Keccak (key256 SpongeState256)

/-- A key of a node at a depth below `2^1610` has its length below `2^(64·26)`. -/
theorem key256_snd_lt {depth : ℕ} (hd : depth < 2 ^ 1610) (y : SpongeState256)
    (B : BitVec 256 × BitVec 832) (k : Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ)
    (hk : key256 depth y B = some k) : k.2 < 2 ^ (64 * 26) := by
  unfold key256 at hk
  dsimp only at hk
  split_ifs at hk with h1 h2
  cases hk
  have hr : blockNat B - 2 ^ 1087 < 2 ^ 1088 := lt_of_le_of_lt (Nat.sub_le _ _) (blockNat_lt B)
  have hl : (blockNat B - 2 ^ 1087).log2 < 1088 := by
    by_cases h0 : blockNat B - 2 ^ 1087 = 0
    · rw [h0]; norm_num [Nat.log2]
    · exact (Nat.log2_lt h0).2 hr
  have h136 : RATE_256 = 136 := rfl
  show RATE_256 * (depth - 1) + (blockNat B - 2 ^ 1087).log2 / 8 < 2 ^ (64 * 26)
  rw [h136]
  have : (136 : ℕ) * 2 ^ 1610 + 136 ≤ 2 ^ (64 * 26) := by norm_num
  have : 136 * (depth - 1) < 136 * 2 ^ 1610 := by omega
  omega

/-- The newest node read back: its number plus one and its depth within the bound. -/
theorem Vals.newestAt (h : Vals d m) {c : BitVec 512}
    {v : ℕ × NodeData (BitVec 256) (BitVec 832) (BitVec 512)}
    (hv : MapGraph.newestAt (M := Dict) (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d c = some v) :
    v.1 + 1 ≤ 2 ^ 1600 + m ∧ v.2.depth ≤ 2 ^ 1600 + m := by
  unfold MapGraph.newestAt at hv
  split at hv
  · rename_i w hw
    unfold MapGraph.nodeAt at hv
    split at hv
    · rename_i nd hnd
      cases hv
      exact ⟨h.newest hw, (h.node hnd).1⟩
    · cases hv
  · cases hv

open EthLib.Cryptography.Sponge (SpongeGraph PermEntry)

/-- The step of a forward query `x` with its answer `y`. -/
theorem step_fwd_price_le (h : Vals d m) (hm : m + 1 < 2 ^ 129) (x y : SpongeState256) :
    SpongeGraph.step.c0.price d (.inl x, y) ≤ 40000 := by
  have hx : SpongeStore.packState x < 2 ^ (64 * 25) := by simpa using packState_lt x
  have p1 := packState_price_le x
  have t0 := tagKey_price_le (K := 25) (t := 0) (by omega) (by omega) hx
  have g0 := dictGet_tag_le (K := 25) (t := 0) (by omega) hx
  have v0 := h.lt (by omega) (t := 0) (by omega) (SpongeStore.packState x)
  have e := op_eq_le (k := 26) (a := d.get (tagKey 0 (SpongeStore.packState x))) (b := 0)
    (by omega) v0 (by positivity)
  have no := newestAt_price_le h (by omega) x.2
  have ap := addPair_price_le d x y
  rw [SpongeGraph.step.c0.price_eq]
  dsimp only
  simp only [MapGraph.graph]
  have hf := option_rec_le' (DMap.get? d (MapGraph.Key.input x : GKey)) (fun _ => fields 1)
    (c := 12) (fun _ _ ↦ by tag_omega [gr_atoms])
  by_cases hin : DMap.contains d (MapGraph.Key.input x : GKey) = true
  · have ob := observe_price_le h (by omega) x y
    simp only [hin, ↓reduceIte]
    split_ifs <;> tag_omega [gr_atoms]
  · simp only [hin, Bool.false_eq_true, ↓reduceIte]
    rcases hnn : MapGraph.newestAt (M := Dict)
      (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d x.2 with _ | v
    · have ob := observe_price_le (h.addPair x y) (by omega) x y
      dsimp only
      split_ifs <;> tag_omega [gr_atoms]
    · obtain ⟨hv1, hv2⟩ := h.newestAt hnn
      have hd : v.2.depth + 1 < 2 ^ 1610 := by
        have : (2 : ℕ) ^ 1600 + 2 ^ 129 + 1 < 2 ^ 1610 := by norm_num
        omega
      have hp : (fun (depth : ℕ) (y : SpongeState256) (B : BitVec 256 × BitVec 832) ↦
          SpongeGraph.step.c0.lam0.price depth y B + capture 0)
          (v.2.depth + 1) y (blockTo v.2.state x) ≤ 21100 := by
        have := key256C_price_le hd y (blockTo v.2.state x)
        dsimp only
        rw [SpongeGraph.step.c0.lam0.price_eq]
        tag_omega [gr_atoms]
      have ar := addRooted_price_le key256
        (fun (depth : ℕ) (y : SpongeState256) (B : BitVec 256 × BitVec 832) ↦
          SpongeGraph.step.c0.lam0.price depth y B + capture 0) h hm x y v hv1 hv2 hp
        (fun k hk ↦ key256_snd_lt hd y _ k hk)
      have ob := observe_price_le (vals_addRooted key256 h x y v hv1 hv2) hm x y
      dsimp only
      split_ifs <;> tag_omega [gr_atoms]

/-- The step of an inverse query `y` with its answer `x`. -/
theorem step_inv_price_le (h : Vals d m) (hm : m < 2 ^ 129) (y x : SpongeState256) :
    SpongeGraph.step.c0.price d (.inr y, x) ≤ 4000 := by
  have hy : SpongeStore.packState y < 2 ^ (64 * 25) := by simpa using packState_lt y
  have p1 := packState_price_le y
  have t1 := tagKey_price_le (K := 25) (t := 1) (by omega) (by omega) hy
  have g1 := dictGet_tag_le (K := 25) (t := 1) (by omega) hy
  have v1 := h.lt hm (t := 1) (by omega) (SpongeStore.packState y)
  have e := op_eq_le (k := 26) (a := d.get (tagKey 1 (SpongeStore.packState y))) (b := 0)
    (by omega) v1 (by positivity)
  have ap := addPair_price_le d x y
  rw [SpongeGraph.step.c0.price_eq]
  dsimp only
  simp only [MapGraph.graph]
  have hf := option_rec_le' (DMap.get? d (MapGraph.Key.output y : GKey)) (fun _ => fields 1)
    (c := 12) (fun _ _ ↦ by tag_omega [gr_atoms])
  by_cases hc : DMap.contains d (MapGraph.Key.output y : GKey) = true <;>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> tag_omega [gr_atoms]

/-- **The step's price**: at most `40000`, on a store with bounded values. -/
theorem step_price_le (h : Vals d m) (hm : m + 1 < 2 ^ 129) (e : PermEntry SpongeState256) :
    SpongeGraph.step.c0.price d e ≤ 40000 := by
  rcases e with ⟨x | y, z⟩
  · exact step_fwd_price_le h hm x z
  · exact (step_inv_price_le h (by omega) y z).trans (by norm_num)

/-- An observed answer keeps the bound. -/
theorem Vals.observe (h : Vals d m) (x y : SpongeState256) :
    Vals (MapGraph.observe d x y) m := by
  unfold MapGraph.observe
  simp only [DMap.insertIfNew]
  split
  · exact h
  · refine h.insert (.forward x) y ?_
    have := packState_lt y
    simp only [enc]
    omega

/-- **The step keeps the bound**, growing it by one. -/
theorem vals_step (h : Vals d m) (e : PermEntry SpongeState256) :
    Vals ((MapGraph.graph key256).step d e) (m + 1) := by
  have h1 := h.mono (Nat.le_succ m)
  rcases e with ⟨x | y, z⟩
  · simp only [SpongeGraph.step, MapGraph.graph]
    refine Vals.observe ?_ x z
    by_cases hc : DMap.contains d (MapGraph.Key.input x : GKey) = true
    · simp only [hc, ↓reduceIte]
      exact h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rcases hnn : MapGraph.newestAt (M := Dict)
        (I := Vector UInt8 EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256 × ℕ) d x.2 with _ | v
      · exact h1.addPair x z
      · obtain ⟨hv1, hv2⟩ := h.newestAt hnn
        exact vals_addRooted key256 h x z v hv1 hv2
  · simp only [SpongeGraph.step, MapGraph.graph]
    by_cases hc : DMap.contains d (MapGraph.Key.output y : GKey) = true
    · simp only [hc, ↓reduceIte]
      exact h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact h1.addPair _ _

/-! ## The state's conversion -/

open EthLib.Cryptography.Hash.Keccak (lanesBits4 lanesBits8 lanesBits13)

/-- A shift then an `or` on at most `K` limbs. -/
theorem shlor_le {x y s a K : ℕ} (hK : 1 ≤ K) (hx : x < 2 ^ a) (hs : a + s ≤ 64 * K)
    (hs64 : s < 2 ^ (64 * K)) (hy : y < 2 ^ (64 * K)) :
    op .shiftLeft x s + op .bitwiseOr (x <<< s) y ≤ 4 * 6 + 4 * K + 2 * 6 := by
  have hl := shl_lt hx hs
  have h1 := op_le_lin (o := .shiftLeft) (k := K) hK (lt_pow hx (by omega)) hs64
    (.inr (.inl ⟨rfl, hl⟩))
  have h2 := op_or_le (k := K) hK hl hy
  tag_omega [gr_atoms]

/-- `lanesBits4`: three shifts and `or`s on at most `4` limbs. -/
theorem lanesBits4_price_le (a0 a1 a2 a3 : UInt64) : EthLib.Cryptography.Hash.Keccak.lanesBits4.c0.price a0 a1 a2 a3 ≤ 170 := by
  have h3 := a3.toBitVec.isLt
  have h2 := a2.toBitVec.isLt
  have h1 := a1.toBitVec.isLt
  have h0 := a0.toBitVec.isLt
  have c1 := shlor_le (x := a3.toBitVec.toNat) (y := a2.toBitVec.toNat) (s := 64) (a := 64) (K := 2)
    (by omega) h3 (by omega) (by norm_num) (lt_pow h2 (by omega))
  have c2 := shlor_le (x := (a3.toBitVec ++ a2.toBitVec).toNat) (y := a1.toBitVec.toNat) (s := 64)
    (a := 64 + 64) (K := 3) (by omega) (BitVec.isLt _) (by omega) (by norm_num)
    (lt_pow h1 (by omega))
  have c3 := shlor_le (x := (a3.toBitVec ++ a2.toBitVec ++ a1.toBitVec).toNat)
    (y := a0.toBitVec.toNat) (s := 64) (a := 64 + 64 + 64) (K := 4) (by omega) (BitVec.isLt _)
    (by omega) (by norm_num) (lt_pow h0 (by omega))
  rw [EthLib.Cryptography.Hash.Keccak.lanesBits4.c0.price_eq]
  tag_omega [gr_atoms]

/-- More constructs' prices at `A = 3`. -/
theorem gr_atoms2 : arrGet = 41 ∧ call 4 = 69 ∧ call 8 = 117 ∧ call 13 = 177 ∧ closure 1 = 32 ∧
    capture 1 = 17 ∧ call 1 = 33 ∧ call 3 = 57 := by
  and_intros <;> rfl

/-- `lanesBits8`. -/
theorem lanesBits8_price_le (a0 a1 a2 a3 a4 a5 a6 a7 : UInt64) :
    EthLib.Cryptography.Hash.Keccak.lanesBits8.c0.price a0 a1 a2 a3 a4 a5 a6 a7 ≤ 580 := by
  have p1 := lanesBits4_price_le a4 a5 a6 a7
  have p2 := lanesBits4_price_le a0 a1 a2 a3
  have c := shlor_le (x := (lanesBits4 a4 a5 a6 a7).toNat) (y := (lanesBits4 a0 a1 a2 a3).toNat)
    (s := 256) (a := 256) (K := 8) (by omega) (BitVec.isLt _) (by omega) (by norm_num)
    (lt_pow (BitVec.isLt _) (by omega))
  rw [EthLib.Cryptography.Hash.Keccak.lanesBits8.c0.price_eq]
  tag_omega [gr_atoms, gr_atoms2]

/-- `lanesBits13`. -/
theorem lanesBits13_price_le (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : UInt64) :
    EthLib.Cryptography.Hash.Keccak.lanesBits13.c0.price a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
      a12 ≤ 1120 := by
  have p1 := lanesBits4_price_le a8 a9 a10 a11
  have p2 := lanesBits8_price_le a0 a1 a2 a3 a4 a5 a6 a7
  have c1 := shlor_le (x := a12.toBitVec.toNat) (y := (lanesBits4 a8 a9 a10 a11).toNat)
    (s := 256) (a := 64) (K := 5) (by omega) a12.toBitVec.isLt (by omega) (by norm_num)
    (lt_pow (BitVec.isLt _) (by omega))
  have c2 := shlor_le (x := (a12.toBitVec ++ lanesBits4 a8 a9 a10 a11).toNat)
    (y := (lanesBits8 a0 a1 a2 a3 a4 a5 a6 a7).toNat) (s := 512) (a := 64 + 256) (K := 13)
    (by omega) (BitVec.isLt _) (by omega) (by norm_num) (lt_pow (BitVec.isLt _) (by omega))
  rw [EthLib.Cryptography.Hash.Keccak.lanesBits13.c0.price_eq]
  tag_omega [gr_atoms, gr_atoms2]

/-- `toSpongeState`: the lanes read, then packed. -/
theorem toSpongeState_price_le (S : EthLib.Cryptography.Hash.Keccak.State) :
    EthLib.Cryptography.Hash.Keccak.toSpongeState.c0.price S ≤ 3400 := by
  have p1 := lanesBits4_price_le S.a0 S.a1 S.a2 S.a3
  have p2 := lanesBits13_price_le S.a4 S.a5 S.a6 S.a7 S.a8 S.a9 S.a10 S.a11 S.a12 S.a13 S.a14
    S.a15 S.a16
  have p3 := lanesBits8_price_le S.a17 S.a18 S.a19 S.a20 S.a21 S.a22 S.a23 S.a24
  rw [EthLib.Cryptography.Hash.Keccak.toSpongeState.c0.price_eq]
  tag_omega [gr_atoms, gr_atoms2]

/-- The conversion of one entry: its two states read as sponge states. -/
theorem lam0_price_le (e : PermEntry EthLib.Cryptography.Hash.Keccak.State) :
    transcriptGraphOn256C.lam0.price e ≤ 7900 := by
  have p := toSpongeState_price_le
  rw [transcriptGraphOn256C.lam0.price_eq, PermEntry.map.c0.price_eq, Prod.map.c0.price_eq]
  rcases e with ⟨x | y, z⟩ <;> dsimp only <;>
    simp only [PermEntry.map.c0.lam0.price_eq, Sum.map.c0.price_eq,
      transcriptGraphOn256C.lam0.lam0.price_eq]
  · have := p x
    have := p z
    tag_omega [gr_atoms, gr_atoms2]
  · have := p y
    have := p z
    tag_omega [gr_atoms, gr_atoms2]

/-! ## The replay -/

/-- **The run's price**: at most `40170` an entry, on a store with bounded values. -/
theorem run_price_le : ∀ (a : List (PermEntry SpongeState256)) {d : Dict} {m : ℕ}, Vals d m →
    m + a.length < 2 ^ 129 → SpongeGraph.run.c0.price d a ≤ a.length * 40170 + 60
  | [], d, m, _, _ => by
    rw [SpongeGraph.run.c0.price_eq]
    simp only [List.length_nil]
    tag_omega
  | e :: t, d, m, h, hm => by
    have hs := step_price_le h (by simp only [List.length_cons] at hm; omega) e
    have ih := run_price_le t (vals_step h e) (by simp only [List.length_cons] at hm; omega)
    rw [SpongeGraph.run.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    tag_omega [gr_atoms]

/-- The root written keeps the bound. -/
theorem vals_initOn (iv : SpongeState256) (m : ℕ) :
    Vals (MapGraph.initOn (Dict.empty : Dict) iv) m := by
  have hy := packState_lt iv
  unfold MapGraph.initOn
  have h0 := vals_empty m
  have h1 := h0.insert (MapGraph.Key.node 0)
    (⟨iv, 0, none⟩ : NodeData (BitVec 256) (BitVec 832) (BitVec 512)) (by
      simp only [enc, encParent, encBlock]
      omega)
  have h2 := h1.insert (MapGraph.Key.newest iv.2) (0 : ℕ) (by simp only [enc]; omega)
  exact h2.insert MapGraph.Key.size (1 : ℕ) (by simp only [enc]; omega)

/-- The run keeps the bound, growing it by the length of the log. -/
theorem vals_run : ∀ (a : List (PermEntry SpongeState256)) {d : Dict} {m : ℕ}, Vals d m →
    Vals (SpongeGraph.run (MapGraph.graph key256) d a) (m + a.length)
  | [], d, m, h => by simpa [SpongeGraph.run] using h
  | e :: t, d, m, h => by
    have := vals_run t (vals_step h e)
    rw [show m + (e :: t).length = m + 1 + t.length by simp only [List.length_cons]; omega]
    exact this

/-- **The store of a transcript is bounded**: after its replay, `Vals` holds with the length of the
transcript. -/
theorem vals_transcriptGraphOn256 (T : List (PermEntry EthLib.Cryptography.Hash.Keccak.State)) :
    Vals (EthLib.Cryptography.Hash.Keccak.transcriptGraphOn256 (Dict.empty : Dict) T) T.length := by
  unfold EthLib.Cryptography.Hash.Keccak.transcriptGraphOn256
  have := vals_run (T.map (PermEntry.map EthLib.Cryptography.Hash.Keccak.spongeEquiv))
    (vals_initOn ((0, 0), 0) 0)
  simpa only [List.length_map, Nat.zero_add] using this

/-- **The replay of a transcript into the store**: at most `48400` per entry plus `3700`. -/
theorem transcriptGraphOn256C_price_le (T : List (PermEntry EthLib.Cryptography.Hash.Keccak.State))
    (hT : T.length ≤ 2 ^ 128) :
    transcriptGraphOn256C.price Dict.empty T ≤ 48400 * T.length + 3700 := by
  have h1 : 2 ^ 256 - 1 < 2 ^ (64 * 13) := by norm_num
  have h2 : 2 ^ 832 - 1 < 2 ^ (64 * 13) := by norm_num
  have h3 : 2 ^ 512 - 1 < 2 ^ (64 * 13) := by norm_num
  have a1 := op_le_lin (o := .bitwiseAnd) (k := 13) (a := nat_lit 0) (b := 2 ^ 256 - 1) (by omega)
    (by norm_num) h1 (by simp)
  have a2 := op_le_lin (o := .bitwiseAnd) (k := 13) (a := nat_lit 0) (b := 2 ^ 832 - 1) (by omega)
    (by norm_num) h2 (by simp)
  have a3 := op_le_lin (o := .bitwiseAnd) (k := 13) (a := nat_lit 0) (b := 2 ^ 512 - 1) (by omega)
    (by norm_num) h3 (by simp)
  have ini := initOn_price_le (Dict.empty : Dict) ((0, 0), 0)
  have mp := map_le (EthLib.Cryptography.Sponge.PermEntry.map
      (EthLib.Cryptography.Hash.Keccak.spongeEquiv))
    (fun a ↦ transcriptGraphOn256C.lam0.price a + capture 0) (c := 7764) T (fun e _ ↦ by
      have := lam0_price_le e
      have : capture cap = 136 := rfl
      have : capture 0 = 0 := rfl
      omega)
  have rn := run_price_le (T.map (PermEntry.map EthLib.Cryptography.Hash.Keccak.spongeEquiv))
    (vals_initOn ((0, 0), 0) 0) (by
      have : (2 : ℕ) ^ 128 < 2 ^ 129 := by norm_num
      simp only [List.length_map]
      omega)
  have hl : loop T.length 7764 = T.length * 8203 + 249 := by
    unfold loop
    rw [show step = 439 from rfl, show stop = 249 from rfl]
  rw [transcriptGraphOn256C.price_eq]
  simp only [List.length_map] at rn
  tag_omega [gr_atoms]

/-- `forward d x`: the forward answer read. -/
theorem forward_price_le (h : Vals d m) (hm : m < 2 ^ 129)
    (x : SpongeState (BitVec 256) (BitVec 832) (BitVec 512)) :
    MapGraph.forward.c0.price d x ≤ 1500 := by
  have hx : SpongeStore.packState x < 2 ^ (64 * 25) := by simpa using packState_lt x
  have p1 := packState_price_le x
  have t8 := tagKey_price_le (K := 25) (t := 8) (by omega) (by omega) hx
  have g8 := dictGet_tag_le (K := 25) (t := 8) (by omega) hx
  have v8 := h.lt hm (t := 8) (by omega) (SpongeStore.packState x)
  have e := op_eq_le (k := 26) (a := d.get (tagKey 8 (SpongeStore.packState x))) (b := 0)
    (by omega) v8 (by positivity)
  have sb := op_le_lin (o := .truncatedSubtract) (k := 26)
    (a := d.get (tagKey 8 (SpongeStore.packState x))) (b := 1) (by omega) v8 (by norm_num)
    (by simp)
  have u := unpackState_price_le (n := d.get (tagKey 8 (SpongeStore.packState x)) - 1) (by omega)
  rw [MapGraph.forward.c0.price_eq]
  split_ifs <;> tag_omega [gr_atoms]

/-- `laneOfBits`, on at most `832` bits and a lane below `13`: a product, a shift and a mask. -/
theorem laneOfBits_price_le {n : ℕ} (hn : n ≤ 832) (v : BitVec n) {i : ℕ} (hi : i < 13) :
    EthLib.Cryptography.Hash.Keccak.laneOfBits.c0.price v i ≤ 160 := by
  have hv : v.toNat < 2 ^ (64 * 13) := lt_pow v.isLt (by omega)
  have hs : v.toNat >>> (64 * i) < 2 ^ (64 * 13) := (Nat.shiftRight_le _ _).trans_lt hv
  have h1 : 2 ^ 64 - 1 < 2 ^ (64 * 13) := by norm_num
  have h2 : 64 * i < 2 ^ (64 * 13) := lt_of_lt_of_le (by omega : 64 * i < 2 ^ 10)
    (Nat.pow_le_pow_right (by omega) (by omega))
  have m1 := op_mul_le (k := 13) (a := 64) (b := i) (by omega) (by norm_num)
    (lt_of_lt_of_le (by omega : i < 2 ^ 10) (Nat.pow_le_pow_right (by omega) (by omega)))
    (lt_of_lt_of_le (by omega : 64 * i < 2 ^ 10) (Nat.pow_le_pow_right (by omega) (by omega)))
  have m2 := op_le_lin (o := .shiftRight) (k := 13) (by omega) hv h2 (by simp)
  have m3 := op_le_lin (o := .bitwiseAnd) (k := 13) (by omega) hs h1 (by simp)
  rw [EthLib.Cryptography.Hash.Keccak.laneOfBits.c0.price_eq]
  tag_omega [gr_atoms]

/-- `ofSpongeState`: its `25` lanes cut out. -/
theorem ofSpongeState_price_le (v : SpongeState256) :
    EthLib.Cryptography.Hash.Keccak.ofSpongeState.c0.price v ≤ 8000 := by
  have := laneOfBits_price_le (by norm_num : 256 ≤ 832) v.1.1 (i := 0) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 256 ≤ 832) v.1.1 (i := 1) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 256 ≤ 832) v.1.1 (i := 2) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 256 ≤ 832) v.1.1 (i := 3) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 0) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 1) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 2) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 3) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 4) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 5) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 6) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 7) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 8) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 9) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 10) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 11) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 832 ≤ 832) v.1.2 (i := 12) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 512 ≤ 832) v.2 (i := 0) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 512 ≤ 832) v.2 (i := 1) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 512 ≤ 832) v.2 (i := 2) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 512 ≤ 832) v.2 (i := 3) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 512 ≤ 832) v.2 (i := 4) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 512 ≤ 832) v.2 (i := 5) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 512 ≤ 832) v.2 (i := 6) (by norm_num)
  have := laneOfBits_price_le (by norm_num : 512 ≤ 832) v.2 (i := 7) (by norm_num)
  have ha : arrOfList 25 = 659 := rfl
  rw [EthLib.Cryptography.Hash.Keccak.ofSpongeState.c0.price_eq]
  tag_omega [gr_atoms, gr_atoms2]

/-- **A first forward lookup**: at most `14000`, on a store with bounded values. -/
theorem forward256C_price_le (h : Vals d m) (hm : m < 2 ^ 129)
    (x : EthLib.Cryptography.Hash.Keccak.State) :
    forward256C.price d x ≤ 14000 := by
  have a := toSpongeState_price_le x
  have b := forward_price_le h hm (EthLib.Cryptography.Hash.Keccak.spongeEquiv x)
  rw [forward256C.price_eq]
  have := option_casesOn_le (MapGraph.forward d (EthLib.Cryptography.Hash.Keccak.spongeEquiv x))
    (fun val ↦ EthLib.Cryptography.Hash.Keccak.ofSpongeState.c0.price val + call 1 + ctor 1 +
      fields 1) (c := 8100) (fun val ↦ by
      have := ofSpongeState_price_le val
      tag_omega [gr_atoms])
  tag_omega [gr_atoms]

end

end LeanVM.Ram.Price.Ext.Gr
