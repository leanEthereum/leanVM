/-
  LeanVM.Protocol.Keccak.Words

  A `K` word as the sum of its bits times the powers `x^z`: the reading of the first claim's
  weights `x^z` (`crates/verifier/src/keccak.rs`) and of the committed words' bit slices; a word
  of bit windows (`wordOf`) as a sum of its windows' bits; weights added along a fold.
-/

module

public import LeanVM.Protocol.Keccak.Linear
import LeanVM.Parameters.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Words and their bits

`K = GF(2^64)` is a 64-bit lane whose bit `z` is the coefficient of `x^z`, and its addition is
XOR. Hence a word is the sum of its bits times the powers of `x`, the powers
being the words `K.ofBits (2^z)` (`word_eq_sum`); lifted to `E`, the verifier's `E(1 << z)`
(`eOfNat (2^z)`) are those powers (`ofK_ofLane`).

A word of windows (`wordOf`, `Statement/Verifier/Layout.lean`) is the XOR of its windows, each
`len` bits of a slot placed at `toBit`: when every window fits in one word (`WinFits`), its value
is the sum of those bits weighed `x^(toBit + z)` (`ofK_wordOf`). The verifier's word weights are
arrays built by additions along a fold; the weighted sum of such an array against any table is the
sum of each addition's share (`foldl_sum`, `sum_run_fold`).
-/

namespace LeanVM.Protocol.KeccakGkr

open LeanVM.Parameters LeanVM.Protocol.Verifier Finset

@[expose] public section

theorem toBitVec_add (a b : K) : (a + b).toBitVec = a.toBitVec ^^^ b.toBitVec := rfl

theorem toBitVec_sum_getLsbD (bv : BitVec 64) :
    ∀ n, n ≤ 64 → ∀ i < 64,
      (∑ z ∈ range n, (if bv.getLsbD z then K.ofBits (2 ^ z) else 0)).toBitVec.getLsbD i =
        (decide (i < n) && bv.getLsbD i)
  | 0, _, i, _ => by simp
  | n + 1, hn, i, hi => by
    rw [Finset.sum_range_succ, toBitVec_add, BitVec.getLsbD_xor,
      toBitVec_sum_getLsbD bv n (by omega) i hi]
    have hpow : (K.ofBits (2 ^ n)).toBitVec.getLsbD i = decide (n = i) := by
      rw [K.toBitVec_ofBits, BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      simp [hi]
    by_cases hb : bv.getLsbD n
    · rw [ite_eq_left hb, hpow]
      by_cases hin : n = i
      · subst hin; simp [hb]
      · have : (i < n + 1) = (i < n) := by apply propext; omega
        simp [hin, this]
    · rw [ite_eq_right hb]
      by_cases hin : n = i
      · subst hin; simp [hb]
      · have : (i < n + 1) = (i < n) := by apply propext; omega
        simp [this]

/-- **A word is the sum of its bits times the powers of `x`.** -/
theorem word_eq_sum (bv : BitVec 64) :
    K.ofBitVec bv = ∑ z ∈ range 64, (if bv.getLsbD z then K.ofBits (2 ^ z) else 0) := by
  refine K.ext (BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_)
  rw [toBitVec_sum_getLsbD bv 64 le_rfl i hi]
  simp [hi]

/-- A 64-bit lane in `E`: its bits times `K(1 << z)` (`keccak.rs`). -/
theorem ofK_ofLane (w : UInt64) :
    ofK (K.ofLane w) = ∑ z ∈ range 64, bitE (w.toBitVec.getLsbD z) * eOfNat (2 ^ z) := by
  rw [show K.ofLane w = K.ofBitVec w.toBitVec from rfl, word_eq_sum,
    show ofK = algebraMap K E from rfl, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  cases w.toBitVec.getLsbD z <;> simp [eOfNat, bitE]

theorem eOfNat_one : eOfNat 1 = 1 := by
  rw [eOfNat, show K.ofBits 1 = 1 from rfl, show ofK = algebraMap K E from rfl, map_one]

theorem ofLane_lane (a : K) : K.ofLane (K.lane a) = a := rfl

/-! ## Words of windows -/

/-- A window reads and writes inside one 64-bit word. -/
def WinFits (w : Window) : Prop :=
  w.fromBit < 64 ∧ w.toBit < 64 ∧ w.fromBit + w.len ≤ 64 ∧ w.toBit + w.len ≤ 64

instance (w : Window) : Decidable (WinFits w) := inferInstanceAs (Decidable (_ ∧ _))

theorem mask_getLsbD {l : ℕ} (hl : l < 64) (k : ℕ) :
    (((1 : UInt64) <<< l.toUInt64) - 1).toBitVec.getLsbD k = decide (k < l) := by
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have h2 : 2 ^ l < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hl
  have hm : (((1 : UInt64) <<< l.toUInt64) - 1).toNat = 2 ^ l - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rw [UInt64.toNat_shiftLeft]
      simp only [UInt64.toNat_one]
      simp [Nat.mod_eq_of_lt hl, Nat.one_shiftLeft]
      omega
    · rw [UInt64.le_iff_toNat_le, UInt64.toNat_shiftLeft]
      simp [Nat.mod_eq_of_lt hl, Nat.one_shiftLeft]
      omega
  rw [BitVec.getLsbD, UInt64.toNat_toBitVec, hm, Nat.testBit_two_pow_sub_one]

theorem getLsbD_shiftRight (s : UInt64) {n : ℕ} (hn : n < 64) (i : ℕ) :
    (s >>> n.toUInt64).toBitVec.getLsbD i = s.toBitVec.getLsbD (n + i) := by
  rw [UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq']
  simp [Nat.mod_eq_of_lt hn]

theorem getLsbD_shiftLeft (s : UInt64) {n : ℕ} (hn : n < 64) {i : ℕ} (hi : i < 64) :
    (s <<< n.toUInt64).toBitVec.getLsbD i = (decide (n ≤ i) && s.toBitVec.getLsbD (i - n)) := by
  rw [UInt64.toBitVec_shiftLeft, BitVec.shiftLeft_eq']
  simp [Nat.mod_eq_of_lt hn, hi]
  by_cases h : n ≤ i
  · simp [h, BitVec.getLsbD_eq_getElem (show i - n < 64 by omega), show ¬ i < n by omega]
  · simp [h, show i < n by omega]

theorem getLsbD_window (s : UInt64) {f l t i : ℕ} (hf : f < 64) (ht : t < 64) (hfl : f + l ≤ 64)
    (hi : i < 64) :
    ((if l < 64 then (s >>> f.toUInt64) &&& (((1 : UInt64) <<< l.toUInt64) - 1)
        else s >>> f.toUInt64) <<< t.toUInt64).toBitVec.getLsbD i =
      (decide (t ≤ i) && decide (i - t < l) && s.toBitVec.getLsbD (f + (i - t))) := by
  rw [getLsbD_shiftLeft _ ht hi]
  split_ifs with hl
  · rw [UInt64.toBitVec_and, BitVec.getLsbD_and, getLsbD_shiftRight _ hf, mask_getLsbD hl]
    cases decide (t ≤ i) <;> cases decide (i - t < l) <;> simp [Bool.and_comm]
  · rw [getLsbD_shiftRight _ hf]
    have : decide (i - t < l) = true := by simp; omega
    rw [this, Bool.and_true]

/-- **A window's bits as a sum**: `len` bits of `s` from `fromBit`, weighed at `x^(toBit + z)`. -/
theorem ofK_window (s : UInt64) (w : Window) (hw : WinFits w) :
    ofK (K.ofLane ((if w.len < 64 then (s >>> w.fromBit.toUInt64) &&&
        (((1 : UInt64) <<< w.len.toUInt64) - 1) else s >>> w.fromBit.toUInt64) <<<
          w.toBit.toUInt64)) =
      ∑ z ∈ range w.len, bitE (s.toBitVec.getLsbD (w.fromBit + z)) * eOfNat (2 ^ (w.toBit + z)) := by
  obtain ⟨hf, ht, hfl, htl⟩ := hw
  rw [ofK_ofLane, show (range 64 : Finset ℕ) = range (w.toBit + (w.len + (64 - w.toBit - w.len)))
    by congr 1; omega, Finset.sum_range_add, Finset.sum_range_add]
  have z1 : ∑ i ∈ range w.toBit, bitE ((((if w.len < 64 then (s >>> w.fromBit.toUInt64) &&&
      (((1 : UInt64) <<< w.len.toUInt64) - 1) else s >>> w.fromBit.toUInt64) <<<
        w.toBit.toUInt64)).toBitVec.getLsbD i) * eOfNat (2 ^ i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      rw [getLsbD_window s hf ht hfl (by omega)]
      simp [show ¬ w.toBit ≤ i by omega, bitE]
  have z3 : ∑ i ∈ range (64 - w.toBit - w.len), bitE ((((if w.len < 64 then
      (s >>> w.fromBit.toUInt64) &&& (((1 : UInt64) <<< w.len.toUInt64) - 1)
        else s >>> w.fromBit.toUInt64) <<< w.toBit.toUInt64)).toBitVec.getLsbD
          (w.toBit + (w.len + i))) * eOfNat (2 ^ (w.toBit + (w.len + i))) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' := Finset.mem_range.1 hi
      rw [getLsbD_window s hf ht hfl (by omega)]
      simp [bitE]
  rw [z1, z3, zero_add, add_zero]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hz' := Finset.mem_range.1 hz
  rw [getLsbD_window s hf ht hfl (by omega)]
  simp [show w.toBit + z - w.toBit = z by omega, hz']

theorem ofLane_xor (a b : UInt64) : K.ofLane (a ^^^ b) = K.ofLane a + K.ofLane b := rfl

/-- **A word of windows as a sum** of its windows' bits, each weighed at its place. -/
theorem ofK_wordOf (ws : List Window) (slots : ℕ → UInt64) (hw : ∀ w ∈ ws, WinFits w) :
    ofK (K.ofLane (wordOf ws slots)) = (ws.map fun w ↦ ∑ z ∈ range w.len,
      bitE ((slots w.slot).toBitVec.getLsbD (w.fromBit + z)) * eOfNat (2 ^ (w.toBit + z))).sum := by
  unfold wordOf
  suffices ∀ (ws : List Window) (acc : UInt64), (∀ w ∈ ws, WinFits w) →
      ofK (K.ofLane (ws.foldl (fun acc w ↦ acc ^^^ ((if w.len < 64 then
        (slots w.slot >>> w.fromBit.toUInt64) &&& (((1 : UInt64) <<< w.len.toUInt64) - 1)
          else slots w.slot >>> w.fromBit.toUInt64) <<< w.toBit.toUInt64)) acc)) =
        ofK (K.ofLane acc) + (ws.map fun w ↦ ∑ z ∈ range w.len,
          bitE ((slots w.slot).toBitVec.getLsbD (w.fromBit + z)) *
            eOfNat (2 ^ (w.toBit + z))).sum by
    rw [this ws 0 hw]
    simp [show K.ofLane 0 = 0 from rfl, show ofK 0 = 0 from rfl]
  intro ws
  induction ws with
  | nil => intro acc _; simp
  | cons w ws ih =>
    intro acc hw
    rw [List.foldl_cons, ih _ fun w' hw' ↦ hw w' (List.mem_cons_of_mem _ hw'), ofLane_xor,
      show ofK = algebraMap K E from rfl, map_add, ← show ofK = algebraMap K E from rfl,
      ofK_window _ w (hw w List.mem_cons_self), List.map_cons, List.sum_cons, add_assoc]

/-! ## Weights added along a fold -/

theorem getD_modify_add (acc : Array E) (i : ℕ) {j : ℕ} (hj : j < acc.size) (v : E) :
    (acc.modify i (· + v)).getD j 0 = acc.getD j 0 + if i = j then v else 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases h : i = j <;> simp [h, hj]

/-- Adding `v` at `i < N` adds `v · b i` to the weighted sum. -/
theorem sum_modify_add (acc : Array E) {N : ℕ} (hs : acc.size = N) {i : ℕ} (hi : i < N) (v : E)
    (b : ℕ → E) :
    ∑ j ∈ range N, (acc.modify i (· + v)).getD j 0 * b j =
      ∑ j ∈ range N, acc.getD j 0 * b j + v * b i := by
  rw [Finset.sum_congr rfl fun j hj ↦ by
    rw [getD_modify_add acc i (hs ▸ Finset.mem_range.1 hj) v, add_mul],
    Finset.sum_add_distrib]
  congr 1
  simp [Finset.sum_ite_eq, hi]

/-- **A fold of additions** adds each step's share to the weighted sum. -/
theorem foldl_sum {α : Type} (N : ℕ) (b : ℕ → E) (F : Array E → α → Array E) (c : α → E) :
    ∀ (L : List α) (acc : Array E), acc.size = N →
      (∀ a ∈ L, ∀ acc : Array E, acc.size = N → (F acc a).size = N ∧
        ∑ j ∈ range N, (F acc a).getD j 0 * b j = ∑ j ∈ range N, acc.getD j 0 * b j + c a) →
      (L.foldl F acc).size = N ∧ ∑ j ∈ range N, (L.foldl F acc).getD j 0 * b j =
        ∑ j ∈ range N, acc.getD j 0 * b j + (L.map c).sum
  | [], acc, hs, _ => ⟨hs, by simp⟩
  | a :: L, acc, hs, hF => by
    obtain ⟨hs', he⟩ := hF a List.mem_cons_self acc hs
    obtain ⟨h1, h2⟩ := foldl_sum N b F c L (F acc a) hs' fun a' ha' ↦ hF a' (List.mem_cons_of_mem _ ha')
    refine ⟨h1, ?_⟩
    rw [List.foldl_cons, h2, he, List.map_cons, List.sum_cons, add_assoc]

theorem sum_map_range (f : ℕ → E) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n, Finset.sum_range_succ]
    simp

/-- One window's additions: bit `z` of the run at `base + z`. -/
theorem sum_run_fold (b : ℕ → E) {N : ℕ} (acc : Array E) (hs : acc.size = N) (base len : ℕ)
    (hb : base + len ≤ N) (v : ℕ → E) :
    ((List.range len).foldl (fun acc z ↦ acc.modify (base + z) (· + v z)) acc).size = N ∧
      ∑ j ∈ range N, ((List.range len).foldl (fun acc z ↦ acc.modify (base + z) (· + v z)) acc).getD
          j 0 * b j =
        ∑ j ∈ range N, acc.getD j 0 * b j + ∑ z ∈ range len, v z * b (base + z) := by
  rw [← sum_map_range]
  exact foldl_sum N b _ _ _ _ hs fun z hz acc hs ↦
    ⟨by rw [Array.size_modify, hs], sum_modify_add acc hs (by have := List.mem_range.1 hz; omega) _ _⟩

theorem sum_toList_getD (arr : Array E) (N : ℕ) (b : ℕ → E) :
    ∑ j ∈ range N, arr.toList.getD j 0 * b j = ∑ j ∈ range N, arr.getD j 0 * b j := by
  simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]


end
end LeanVM.Protocol.KeccakGkr
