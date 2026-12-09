/-
  LeanVM.Guest.B1.Sig.SphincsMdBits

  The FORS leaves' bits where `H_msg`'s digest holds them: the constants `verify_lean_sphincs`
  adds to the digest's cells (`sp_md_bits` in `lean_ethereum.py`), their accumulators, and the
  leaves and index bytes they fix.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.Value.Bits
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Tower
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The digest's bits, window by window

Each FORS leaf is two windows of five bits, the low one `w = 0` its bits `0..4`, the high one its
bits `5..9`. The leaf's bits run most significant first from digest bit `10 c` (`base_2b`), so bit
`i` of window `w` of leaf `c` is the digest's bit `spMdPi c w i = 10 c + 9 - 5 w - i` read most
significant first, its number's bit `spMdPos` of that. `spMdBits c w k q` (`SphincsRef`) is what
the guest adds to the digest's cell `q` for that window at the value `k`: `k`'s bits at their
places in the cell (`spMdBits_spec`, checked for every window and value).

The accumulators (`acc q s`) chain those constants by `XOR` in the field (`spAcc_cellNat`), so
the cells the digest reads are the windows' sums (`spAccN_56`), which fix each bit of the digest's
first 280 bits to one window's bit (`testBit_spAcc`): a digest whose cells are those sums has the
windows' values as its FORS leaves (`spForsLeafN_of_acc`), and the index bytes past them in the
third cell are its bytes 35 to 38 (`spByte_of_acc`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Cells as numbers -/

theorem spKToNat_add (a b : K) : kToNat (a + b) = kToNat a ^^^ kToNat b := by
  have ha := kToNat_lt a
  have hb := kToNat_lt b
  rw [← ofBits_kToNat a, ← ofBits_kToNat b, ← K.ofBits_xor, kToNat_ofBits, kToNat_ofBits,
    kToNat_ofBits, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  exact Nat.mod_eq_of_lt (Nat.xor_lt_two_pow ha hb)

theorem spXor4 (A B a b : ℕ) : (A ^^^ B) ^^^ (a ^^^ b) = (A ^^^ a) ^^^ (B ^^^ b) := by
  calc (A ^^^ B) ^^^ (a ^^^ b) = A ^^^ (B ^^^ (a ^^^ b)) := Nat.xor_assoc _ _ _
    _ = A ^^^ ((B ^^^ a) ^^^ b) := by rw [Nat.xor_assoc B]
    _ = A ^^^ ((a ^^^ B) ^^^ b) := by rw [Nat.xor_comm B a]
    _ = A ^^^ (a ^^^ (B ^^^ b)) := by rw [Nat.xor_assoc a]
    _ = (A ^^^ a) ^^^ (B ^^^ b) := (Nat.xor_assoc _ _ _).symm

/-- **A sum of cells is their numbers' `XOR`.** -/
theorem spCellNat_add (x y : E) : cellNat (x + y) = cellNat x ^^^ cellNat y := by
  have hx := kToNat_lt (x.limb 0)
  have hy := kToNat_lt (y.limb 0)
  have e : ∀ a0 a1 : ℕ, a0 < 2 ^ 64 → a0 + 2 ^ 64 * a1 = (a1 <<< 64) ^^^ a0 := fun a0 a1 h => by
    rw [Nat.shiftLeft_eq, mul_comm a1, two_pow_mul_xor h, add_comm]
  rw [cellNat, cellNat, cellNat, limb_add, limb_add, spKToNat_add, spKToNat_add,
    e _ _ (Nat.xor_lt_two_pow hx hy), e _ _ hx, e _ _ hy, Nat.shiftLeft_xor_distrib, spXor4]

theorem spCellNat_word {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    cellNat (word a b) = a + 2 ^ 64 * b := by
  rw [word, cellNat, ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits, kToNat_ofBits, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb]

theorem cellNat_spWordN {n : ℕ} (h : n < 2 ^ 128) : cellNat (spWordN n) = n := by
  rw [spWordN, spCellNat_word (Nat.mod_lt _ (by norm_num)) (by omega)]
  omega

theorem cellNat_zero : cellNat (0 : E) = 0 := by
  rw [← word_zero, spCellNat_word (by norm_num) (by norm_num)]
  norm_num

/-! ## The guest's constants -/

/-- The bit of the digest's number that is its bit `p` read most significant first: bit
`7 - p % 8` of byte `p / 8`. -/
def spMdPos (p : Nat) : Nat := 8 * (p / 8) + (7 - p % 8)

/-- The digest's bit, read most significant first, of bit `i` of window `w` of leaf `c`. -/
def spMdPi (c w i : Nat) : Nat := 10 * c + 9 - 5 * w - i

/-- The `XOR` of numbers. -/
def xorL (l : List Nat) : Nat := l.foldr (· ^^^ ·) 0

/-- Bit `i` of `k` at its place in digest cell `q`, if the cell holds it. -/
def spMdTerm (c w k i q : Nat) : Nat :=
  if spMdPos (spMdPi c w i) / 128 = q then k / 2 ^ i % 2 * 2 ^ (spMdPos (spMdPi c w i) % 128)
  else 0

/-- What digest cell `q` holds of window `w` of leaf `c` at value `k`: its bits at their places. -/
def spMdSpec (c w k q : Nat) : Nat := xorL ((List.range 5).map fun i => spMdTerm c w k i q)

/-- **The guest's constants place each window's bits**: for every leaf, window, value and cell. -/
theorem spMdBits_spec :
    ∀ c < 28, ∀ w < 2, ∀ k < 32, ∀ q < 3, spMdBits c w k q = spMdSpec c w k q := by
  decide +kernel

/-- Untouched windows add nothing to a cell: the guest's constants vanish there. -/
theorem spMdBits_untouched :
    ∀ c < 28, ∀ w < 2, ∀ k < 32, ∀ q < 3, spTouch q (2 * c + w) = false → spMdBits c w k q = 0 := by
  decide +kernel

/-! ## The bits of an `XOR` -/

theorem xorL_append (a b : List ℕ) : xorL (a ++ b) = xorL a ^^^ xorL b := by
  induction a with
  | nil => simp [xorL]
  | cons x a ih => simp only [List.cons_append, xorL, List.foldr_cons] at ih ⊢; rw [ih, Nat.xor_assoc]

theorem testBit_xorL_map {α : Type} (l : List α) (f : α → Nat) (r : Nat) :
    (xorL (l.map f)).testBit r = l.foldr (fun t b => (f t).testBit r ^^ b) false := by
  induction l with
  | nil => simp [xorL]
  | cons a l ih =>
    rw [List.map_cons, xorL, List.foldr_cons, Nat.testBit_xor, ← xorL, ih, List.foldr_cons]

/-- An `XOR` of bits of which at most `t0`'s may be set. -/
theorem foldr_xor_unique {α : Type} [DecidableEq α] (l : List α) (hl : l.Nodup) (g : α → Bool)
    (t0 : α) (h : ∀ t ∈ l, t ≠ t0 → g t = false) :
    l.foldr (fun t b => g t ^^ b) false = (decide (t0 ∈ l) && g t0) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
    rw [List.foldr_cons, ih hl' fun t ht hne => h t (List.mem_cons_of_mem a ht) hne]
    by_cases hat : a = t0
    · subst hat
      simp [ha]
    · rw [h a List.mem_cons_self hat]
      simp [Ne.symm hat]

/-! ## Each bit's window -/

/-- Bit `r < 128` of a window's cell `q`: its bit `i` if the window's bit `i` sits there. -/
theorem testBit_spMdSpec (c w k q : Nat) {r : Nat} (hr : r < 128) :
    (spMdSpec c w k q).testBit r = (List.range 5).foldr
      (fun i b => (decide (spMdPos (spMdPi c w i) = 128 * q + r) && k.testBit i) ^^ b) false := by
  rw [spMdSpec, testBit_xorL_map]
  congr 1
  funext i b
  congr 1
  unfold spMdTerm
  generalize spMdPos (spMdPi c w i) = P
  by_cases hq : P / 128 = q
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hq), Nat.testBit_mul_two_pow]
    have hb : k / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases he : P % 128 ≤ r
    · by_cases her : P % 128 = r
      · have : P = 128 * q + r := by omega
        rw [decide_eq_true he, decide_eq_true this, her, Nat.sub_self, Nat.testBit_zero,
          Nat.testBit, Nat.shiftRight_eq_div_pow]
        simp only [Bool.true_and, Nat.one_and_eq_mod_two, Nat.mod_two_bne_zero]
        rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ i) with h0 | h1 <;> simp [*]
      · have : P ≠ 128 * q + r := by omega
        rw [decide_eq_false this, Bool.false_and, decide_eq_true he, Bool.true_and,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hb (Nat.one_lt_two_pow (by omega)))]
    · have : P ≠ 128 * q + r := by omega
      rw [decide_eq_false he, decide_eq_false this]
      simp
  · have : P ≠ 128 * q + r := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hq), decide_eq_false this, Nat.zero_testBit]
    simp

/-- The digest cells' sums of the windows' constants: cell `q` of the windows of the values
`kf c w`. -/
def spAcc (kf : Nat → Nat → Nat) (q : Nat) : Nat :=
  xorL ((List.range 28).map fun c => xorL ((List.range 2).map fun w => spMdSpec c w (kf c w) q))

/-- The window bit that sits at the digest number's bit `b`: leaf `spOwnC`, window `spOwnW`, bit
`spOwnI`. -/
def spOwnC (b : Nat) : Nat := spMdPos b / 10

def spOwnW (b : Nat) : Nat := (9 - spMdPos b % 10) / 5

def spOwnI (b : Nat) : Nat := (9 - spMdPos b % 10) % 5

theorem spMdPi_eq_iff {c w i c' w' i' : Nat} (hw : w < 2) (hi : i < 5) (hw' : w' < 2)
    (hi' : i' < 5) (h : spMdPos (spMdPi c w i) = spMdPos (spMdPi c' w' i')) :
    c = c' ∧ w = w' ∧ i = i' := by
  unfold spMdPos spMdPi at h
  omega

theorem spMdPi_own (b : Nat) :
    spMdPi (spOwnC b) (spOwnW b) (spOwnI b) = spMdPos b := by
  unfold spMdPi spOwnC spOwnW spOwnI
  omega

theorem spMdPos_spMdPos (b : Nat) : spMdPos (spMdPos b) = b := by
  unfold spMdPos
  omega

/-- **Each bit of a digest cell's sum is one window's**: bit `r` of cell `q` is bit `spOwnI` of
the value of window `spOwnW` of leaf `spOwnC`, of the digest number's bit `128 q + r`, if that
leaf is one of the `28`. -/
theorem testBit_spAcc (kf : Nat → Nat → Nat) (q : Nat) {r : Nat} (hr : r < 128) :
    (spAcc kf q).testBit r = (decide (spOwnC (128 * q + r) < 28) &&
      (kf (spOwnC (128 * q + r)) (spOwnW (128 * q + r))).testBit (spOwnI (128 * q + r))) := by
  generalize hb : 128 * q + r = b
  have hw0 : spOwnW b < 2 := by unfold spOwnW; omega
  have hi0 : spOwnI b < 5 := by unfold spOwnI; omega
  have hown := spMdPi_own b
  have li : ∀ c w, w < 2 → (spMdSpec c w (kf c w) q).testBit r =
      (decide (spMdPos (spMdPi c w (spOwnI b)) = b) && (kf c w).testBit (spOwnI b)) := by
    intro c w hw
    rw [testBit_spMdSpec _ _ _ _ hr, hb, foldr_xor_unique _ List.nodup_range _ (spOwnI b)]
    · simp [hi0]
    · intro i hi hne
      have hi5 : i < 5 := List.mem_range.mp hi
      by_cases he : spMdPos (spMdPi c w i) = b
      · exfalso
        have := spMdPi_eq_iff hw hi5 hw0 hi0 (he.trans (by rw [hown, spMdPos_spMdPos]))
        exact hne this.2.2
      · simp [he]
  have lw : ∀ c, (xorL ((List.range 2).map fun w => spMdSpec c w (kf c w) q)).testBit r =
      (decide (spMdPos (spMdPi c (spOwnW b) (spOwnI b)) = b) &&
        (kf c (spOwnW b)).testBit (spOwnI b)) := by
    intro c
    rw [testBit_xorL_map, foldr_xor_unique _ List.nodup_range _ (spOwnW b)]
    · rw [li c _ hw0]; simp [hw0]
    · intro w hw hne
      have hw2 : w < 2 := List.mem_range.mp hw
      rw [li c w hw2]
      by_cases he : spMdPos (spMdPi c w (spOwnI b)) = b
      · exfalso
        have := spMdPi_eq_iff hw2 hi0 hw0 hi0 (he.trans (by rw [hown, spMdPos_spMdPos]))
        exact hne this.2.1
      · simp [he]
  rw [spAcc, testBit_xorL_map, foldr_xor_unique _ List.nodup_range _ (spOwnC b)]
  · rw [lw, hown, spMdPos_spMdPos]
    simp
  · intro c hc hne
    rw [lw c]
    by_cases he : spMdPos (spMdPi c (spOwnW b) (spOwnI b)) = b
    · exfalso
      have := spMdPi_eq_iff hw0 hi0 hw0 hi0 (he.trans (by rw [hown, spMdPos_spMdPos]))
      exact hne this.1
    · simp [he]

/-! ## The digest the cells spell -/

theorem xorL_lt {l : List Nat} {n : Nat} (h : ∀ x ∈ l, x < 2 ^ n) : xorL l < 2 ^ n := by
  induction l with
  | nil => exact Nat.two_pow_pos n
  | cons a l ih =>
    exact Nat.xor_lt_two_pow (h a List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem spMdSpec_lt (c w k q : Nat) : spMdSpec c w k q < 2 ^ 128 := by
  refine xorL_lt fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  unfold spMdTerm
  split
  · have h1 : k / 2 ^ i % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have h2 : 2 ^ (spMdPos (spMdPi c w i) % 128) ≤ 2 ^ 127 :=
      Nat.pow_le_pow_right (by decide) (by omega)
    calc k / 2 ^ i % 2 * 2 ^ (spMdPos (spMdPi c w i) % 128) ≤ 1 * 2 ^ 127 :=
          Nat.mul_le_mul h1 h2
      _ < 2 ^ 128 := by decide
  · exact Nat.two_pow_pos _

theorem spAcc_lt (kf : Nat → Nat → Nat) (q : Nat) : spAcc kf q < 2 ^ 128 :=
  xorL_lt fun _ hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hx
    exact xorL_lt fun _ hy => by
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
      exact spMdSpec_lt _ _ _ _

/-- The third cell's sum holds bits of no leaf from bit `24` up. -/
theorem spAcc_two_lt (kf : Nat → Nat → Nat) : spAcc kf 2 < 2 ^ 24 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases h : i < 128
  · rw [testBit_spAcc kf 2 h]
    have : ¬ spOwnC (128 * 2 + i) < 28 := by unfold spOwnC spMdPos; omega
    simp [this]
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (spAcc_lt kf 2)
      (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The index's bytes the guest adds to the third cell: the bottom layer's at bit `48`, then the
layers above it eight bits lower each, the top byte at bit `24`. -/
def spIdxN (kb : Nat → Nat) : Nat :=
  2 ^ 48 * kb 0 ^^^ (2 ^ 40 * kb 1 ^^^ (2 ^ 32 * kb 2 ^^^ 2 ^ 24 * kb 3))

theorem spIdxN_eq (kb : Nat → Nat) (hkb : ∀ l < 4, kb l < 256) :
    spIdxN kb = 2 ^ 24 * (kb 3 + 2 ^ 8 * kb 2 + 2 ^ 16 * kb 1 + 2 ^ 24 * kb 0) := by
  have h0 := hkb 0 (by omega)
  have h1 := hkb 1 (by omega)
  have h2 := hkb 2 (by omega)
  have h3 := hkb 3 (by omega)
  rw [spIdxN, two_pow_mul_xor (s := 32) (r := 2 ^ 24 * kb 3) (by omega),
    two_pow_mul_xor (s := 40) (r := 2 ^ 32 * kb 2 + 2 ^ 24 * kb 3) (by omega),
    two_pow_mul_xor (s := 48) (by omega)]
  ring

/-- The digest's number from the windows' sums and the index's bytes: the first two cells and the
third's low seven bytes. -/
def spDigestN (kf : Nat → Nat → Nat) (kb : Nat → Nat) : Nat :=
  spAcc kf 0 + 2 ^ 128 * spAcc kf 1 + 2 ^ 256 * ((spAcc kf 2 ^^^ spIdxN kb) % 2 ^ 56)

theorem spDigestN_eq (kf : Nat → Nat → Nat) (kb : Nat → Nat) (hkb : ∀ l < 4, kb l < 256) :
    spDigestN kf kb = spAcc kf 0 + 2 ^ 128 * spAcc kf 1 +
      2 ^ 256 * (spAcc kf 2 + 2 ^ 24 * (kb 3 + 2 ^ 8 * kb 2 + 2 ^ 16 * kb 1 + 2 ^ 24 * kb 0)) := by
  have h0 := hkb 0 (by omega)
  have h1 := hkb 1 (by omega)
  have h2 := hkb 2 (by omega)
  have h3 := hkb 3 (by omega)
  have ha := spAcc_two_lt kf
  rw [spDigestN, spIdxN_eq kb hkb, Nat.xor_comm, two_pow_mul_xor ha, Nat.mod_eq_of_lt (by omega)]
  ring_nf

/-- A bit of the digest's first 280: its window's, of the cell it sits in. -/
theorem testBit_spT (kf : Nat → Nat → Nat) (Y : Nat) {b : Nat} (hb : b < 280) :
    (spAcc kf 0 + 2 ^ 128 * spAcc kf 1 + 2 ^ 256 * (spAcc kf 2 + 2 ^ 24 * Y)).testBit b =
      (spAcc kf (b / 128)).testBit (b % 128) := by
  have e : spAcc kf 0 + 2 ^ 128 * spAcc kf 1 + 2 ^ 256 * (spAcc kf 2 + 2 ^ 24 * Y) =
      2 ^ 128 * (2 ^ 128 * (2 ^ 24 * Y + spAcc kf 2) + spAcc kf 1) + spAcc kf 0 := by ring
  rw [e, Nat.testBit_two_pow_mul_add _ (spAcc_lt kf 0)]
  split
  · rw [show b / 128 = 0 by omega, show b % 128 = b by omega]
  · rw [Nat.testBit_two_pow_mul_add _ (spAcc_lt kf 1)]
    split
    · rw [show b / 128 = 1 by omega, show b % 128 = b - 128 by omega]
    · rw [Nat.testBit_two_pow_mul_add _ (spAcc_two_lt kf)]
      split
      · rw [show b / 128 = 2 by omega, show b % 128 = b - 128 - 128 by omega]
      · omega

/-- FORS tree `c`'s leaf in the number `T`: the digest's bits `10 c, ..., 10 c + 9` read most
significant first. -/
def spForsLeafN (T c : Nat) : Nat := bitsVal (fun j => T.testBit (spMdPos (10 * c + 9 - j))) 10

theorem spForsLeafN_lt (T c : Nat) : spForsLeafN T c < 2 ^ 10 := bitsVal_lt _ _

/-- **Each FORS leaf is its windows' values**, the low window's the low five bits. -/
theorem spForsLeafN_of_acc (kf : Nat → Nat → Nat) (hk : ∀ c < 28, ∀ w < 2, kf c w < 32) (Y : Nat)
    {c : Nat} (hc : c < 28) :
    spForsLeafN (spAcc kf 0 + 2 ^ 128 * spAcc kf 1 + 2 ^ 256 * (spAcc kf 2 + 2 ^ 24 * Y)) c =
      kf c 0 + 32 * kf c 1 := by
  have hl : kf c 0 + 32 * kf c 1 < 2 ^ 10 := by
    have := hk c hc 0 (by omega); have := hk c hc 1 (by omega); omega
  rw [spForsLeafN, ← bitsVal_testBit hl]
  apply bitsVal_congr
  intro j hj
  have hb : spMdPos (10 * c + 9 - j) < 280 := by unfold spMdPos; omega
  rw [testBit_spT kf Y hb, testBit_spAcc kf _ (Nat.mod_lt _ (by decide)),
    show 128 * (spMdPos (10 * c + 9 - j) / 128) + spMdPos (10 * c + 9 - j) % 128 =
      spMdPos (10 * c + 9 - j) by omega]
  have oc : spOwnC (spMdPos (10 * c + 9 - j)) = c := by
    unfold spOwnC; rw [spMdPos_spMdPos]; omega
  have ow : spOwnW (spMdPos (10 * c + 9 - j)) = j / 5 := by
    unfold spOwnW; rw [spMdPos_spMdPos]; omega
  have oi : spOwnI (spMdPos (10 * c + 9 - j)) = j % 5 := by
    unfold spOwnI; rw [spMdPos_spMdPos]; omega
  rw [oc, ow, oi, decide_eq_true hc, Bool.true_and, show 32 * kf c 1 = 2 ^ 5 * kf c 1 from rfl,
    Nat.add_comm, Nat.testBit_two_pow_mul_add _ (hk c hc 0 (by omega))]
  by_cases h5 : j < 5
  · simp only [h5, ite_true, show j / 5 = 0 by omega, Nat.mod_eq_of_lt h5]
  · simp only [h5, ite_false, show j / 5 = 1 by omega, show j % 5 = j - 5 by omega]

/-- Byte `k` of the number `T`, little endian. -/
def spByte (T k : Nat) : Nat := T / 2 ^ (8 * k) % 2 ^ 8

/-- **The index's bytes**: bytes 35 to 38 of the digest are the top window's, then the layers'
from the top down. -/
theorem spByte_of_acc (kf : Nat → Nat → Nat) (kb : Nat → Nat) (hkb : ∀ l < 4, kb l < 256) :
    let T := spAcc kf 0 + 2 ^ 128 * spAcc kf 1 +
      2 ^ 256 * (spAcc kf 2 + 2 ^ 24 * (kb 3 + 2 ^ 8 * kb 2 + 2 ^ 16 * kb 1 + 2 ^ 24 * kb 0))
    spByte T 35 = kb 3 ∧ spByte T 36 = kb 2 ∧ spByte T 37 = kb 1 ∧ spByte T 38 = kb 0 := by
  intro T
  have h0 := hkb 0 (by omega)
  have h1 := hkb 1 (by omega)
  have h2 := hkb 2 (by omega)
  have h3 := hkb 3 (by omega)
  have a0 := spAcc_lt kf 0
  have a1 := spAcc_lt kf 1
  have a2 := spAcc_two_lt kf
  simp only [spByte, T]
  omega

/-! ## The accumulators -/

/-- The constant step `s < 2 SP_FORS_TREES` adds to digest cell `q`: FORS tree `s / 2`'s window
`s % 2` at its arm `kf`. -/
def spCst (kf : ℕ → ℕ → ℕ) (s q : ℕ) : ℕ := spMdBits (s / 2) (s % 2) (kf (s / 2) (s % 2)) q

/-- Step `s`'s commands hold: each accumulator it touches takes the one before plus its
constant. -/
def spAccOk (ρ : SphName → E) (kf : ℕ → ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ q, spTouch q s = true → ρ (.acc q s) = (spAddC (spAccBefore q s) (spCst kf s q)).eval ρ

/-- Digest cell `q`'s sum after the steps below `n`. -/
def spAccN (kf : ℕ → ℕ → ℕ) (q n : ℕ) : ℕ :=
  xorL ((List.range n).map fun s => if spTouch q s then spCst kf s q else 0)

theorem spAccN_succ (kf : ℕ → ℕ → ℕ) (q n : ℕ) :
    spAccN kf q (n + 1) = spAccN kf q n ^^^ (if spTouch q n then spCst kf n q else 0) := by
  rw [spAccN, List.range_succ, List.map_append, xorL_append, ← spAccN]
  simp [xorL]

theorem spAccN_skip (kf : ℕ → ℕ → ℕ) (q a : ℕ) :
    ∀ b, a ≤ b → (∀ t < b, a ≤ t → spTouch q t = false) → spAccN kf q b = spAccN kf q a
  | 0, h, _ => by rw [show a = 0 by omega]
  | b + 1, h, hs => by
    rcases Nat.lt_or_ge a (b + 1) with hab | hab
    · rw [spAccN_succ, hs b (by omega) (by omega),
        spAccN_skip kf q a b (by omega) fun t ht h' => hs t (by omega) h']
      simp
    · rw [show a = b + 1 by omega]

theorem spPrevStep_spec (q : ℕ) : ∀ s,
    (∀ s', spPrevStep q s = some s' → s' < s ∧ spTouch q s' = true ∧
      ∀ t < s, s' < t → spTouch q t = false) ∧
    (spPrevStep q s = none → ∀ t < s, spTouch q t = false)
  | 0 => ⟨fun _ h => by simp [spPrevStep] at h, fun _ t ht => by omega⟩
  | s + 1 => by
    obtain ⟨ih1, ih2⟩ := spPrevStep_spec q s
    simp only [spPrevStep]
    by_cases hs : spTouch q s = true
    · simp only [hs, ↓reduceIte, Option.some.injEq, reduceCtorEq, false_imp_iff, and_true]
      rintro s' rfl
      exact ⟨by omega, hs, fun t ht h' => by omega⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun s' h => ?_, fun h t ht => ?_⟩
      · obtain ⟨a, b, c⟩ := ih1 s' h
        refine ⟨by omega, b, fun t ht h' => ?_⟩
        rcases Nat.lt_or_ge t s with h1 | h1
        · exact c t h1 h'
        · rw [show t = s by omega]; simpa using hs
      · rcases Nat.lt_or_ge t s with h1 | h1
        · exact ih2 h t h1
        · rw [show t = s by omega]; simpa using hs

/-- `acc + v` as the compiler writes it is the sum. -/
theorem eval_spAddC {ρ : SphName → E} {a : Tm SphName} (ha : ∀ w, a = .const w → w = 0) (v : ℕ) :
    (spAddC a v).eval ρ = a.eval ρ + spWordN v := by
  unfold spAddC
  by_cases v0 : v = 0
  · subst v0
    simp only [↓reduceIte, spWordN, Nat.zero_mod, Nat.zero_div, word_zero, add_zero]
  · simp only [v0, ↓reduceIte]
    rcases a with x | w | ⟨a, b⟩ | ⟨a, b⟩
    · rfl
    · show spWordN v = w + spWordN v
      rw [ha w rfl, zero_add]
    · rfl
    · rfl

theorem spAccBefore_constZero (q s : ℕ) : ∀ w, spAccBefore q s = .const w → w = 0 := by
  intro w h
  unfold spAccBefore at h
  split at h <;> simp_all

/-- **An accumulator's cell before step `s` is the sum of the constants so far**, each step below
`s` holding. -/
theorem spAccBefore_cellNat {ρ : SphName → E} {kf : ℕ → ℕ → ℕ} {S : ℕ}
    (hok : ∀ s < S, spAccOk ρ kf s) (hlt : ∀ s < S, ∀ q < 3, spCst kf s q < 2 ^ 128) :
    ∀ s ≤ S, ∀ q < 3, cellNat ((spAccBefore q s).eval ρ) = spAccN kf q s := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs q hq3
    obtain ⟨h1, h2⟩ := spPrevStep_spec q s
    unfold spAccBefore
    rcases hp : spPrevStep q s with _ | s'
    · rw [spAccN_skip kf q 0 s (Nat.zero_le _) fun t ht _ => h2 hp t ht]
      simp [Tm.eval, cellNat_zero, spAccN, xorL]
    · obtain ⟨a, b, c⟩ := h1 s' hp
      simp only [Tm.eval]
      rw [hok s' (by omega) q b, eval_spAddC (spAccBefore_constZero q s'), spCellNat_add,
        ih s' a (by omega) q hq3, cellNat_spWordN (hlt s' (by omega) q hq3),
        spAccN_skip kf q (s' + 1) s (by omega) fun t ht h' => c t ht (by omega), spAccN_succ]
      simp only [b, ↓reduceIte]

theorem xorL_range_pairs (h : ℕ → ℕ) : ∀ n,
    xorL ((List.range (2 * n)).map h) =
      xorL ((List.range n).map fun c => xorL ((List.range 2).map fun w => h (2 * c + w)))
  | 0 => rfl
  | n + 1 => by
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, List.range_succ (n := 2 * n + 1),
      List.range_succ (n := 2 * n), List.map_append, List.map_append, xorL_append, xorL_append,
      xorL_range_pairs h n, List.range_succ (n := n), List.map_append, xorL_append, Nat.xor_assoc]
    simp [xorL, List.range_succ]

/-- **The FORS windows' sums**: after the `2 SP_FORS_TREES` steps, a cell is the leaves' bits. -/
theorem spAccN_56 {kf : ℕ → ℕ → ℕ} (hk : ∀ c < 28, ∀ w < 2, kf c w < 32) {q : ℕ} (hq : q < 3) :
    spAccN kf q 56 = spAcc (fun c w => kf c w) q := by
  rw [spAccN, show 56 = 2 * 28 from rfl, xorL_range_pairs, spAcc]
  congr 1
  apply List.map_congr_left
  intro c hc
  have hc' : c < 28 := List.mem_range.mp hc
  congr 1
  apply List.map_congr_left
  intro w hw
  have hw' : w < 2 := List.mem_range.mp hw
  have e1 : (2 * c + w) / 2 = c := by omega
  have e2 : (2 * c + w) % 2 = w := by omega
  simp only [spCst, e1, e2]
  rw [← spMdBits_spec c hc' w hw' _ (hk c hc' w hw') q hq]
  split
  · rfl
  · rename_i h
    exact (spMdBits_untouched c hc' w hw' _ (hk c hc' w hw') q hq (by simpa using h)).symm

theorem spCst_lt {kf : ℕ → ℕ → ℕ} (hk : ∀ c < 28, ∀ w < 2, kf c w < 32) {s q : ℕ} (hs : s < 56)
    (hq : q < 3) : spCst kf s q < 2 ^ 128 := by
  unfold spCst
  rw [spMdBits_spec _ (by omega) _ (by omega) _ (hk _ (by omega) _ (by omega)) q hq]
  exact spMdSpec_lt _ _ _ _

/-- **The cells before the top step**: each the windows' sum. -/
theorem spAccBefore_top {ρ : SphName → E} {kf : ℕ → ℕ → ℕ} (hok : ∀ s < 56, spAccOk ρ kf s)
    (hk : ∀ c < 28, ∀ w < 2, kf c w < 32) {q : ℕ} (hq : q < 3) :
    cellNat ((spAccBefore q spTopStep).eval ρ) = spAcc kf q := by
  show cellNat ((spAccBefore q 56).eval ρ) = _
  rw [spAccBefore_cellNat hok (fun s hs q hq => spCst_lt hk hs hq) 56 le_rfl q hq, spAccN_56 hk hq]

/-! ## The dispatches -/

variable {rd : Reader} {ρ : SphName → E}

/-- **A dispatch on `n ≤ 256` arms takes the arm `logG` of its word.** -/
theorem sp_arm {c : Tm SphName} {n : ℕ} (hn : n ≤ 256) {f : ℕ → List (Cmd SphName)}
    (h : (Cmd.match_ c ((List.range n).map f)).Sat rd ρ) :
    logG (c.eval ρ) n < n ∧ c.eval ρ = gen ^ logG (c.eval ρ) n ∧
      Cmd.SatList rd ρ (f (logG (c.eval ρ) n)) := by
  simp only [Cmd.Sat] at h
  obtain ⟨i, hi, e, hs⟩ := (Cmd.satArms_iff 0 _).mp h
  simp only [List.length_map, List.length_range] at hi
  rw [zero_add, ← gen_pow_eq_ofK] at e
  have ha : logG (c.eval ρ) n = i := logG_eq hi (by omega) (by rw [e, gen_pow_eq_ofK])
  rw [ha]
  exact ⟨hi, e, by simpa using hs⟩

/-- **FORS tree `ch`'s dispatches**: the windows' arms, below `SP_FORS_ARMS`, and the arms'
commands. -/
theorem spForsTree_arms {ch : ℕ} (h : Cmd.SatList rd ρ (spForsTree ch)) :
    spFw ρ (2 * ch) < spArms ∧ ρ (.fw (2 * ch)) = gen ^ spFw ρ (2 * ch) ∧
      Cmd.SatList rd ρ (spForsLow ch (spFw ρ (2 * ch))) ∧
      spFw ρ (2 * ch + 1) < spArms ∧ ρ (.fw (2 * ch + 1)) = gen ^ spFw ρ (2 * ch + 1) ∧
      Cmd.SatList rd ρ (spForsHigh ch (spFw ρ (2 * ch + 1))) := by
  simp only [spForsTree, Cmd.satList_cons] at h
  obtain ⟨h0, h1, -⟩ := h
  obtain ⟨a0, e0, s0⟩ := sp_arm (by decide) h0
  obtain ⟨a1, e1, s1⟩ := sp_arm (by decide) h1
  exact ⟨a0, e0, s0, a1, e1, s1⟩

/-- The touched cells of a FORS window's step are the digest's three. -/
theorem spTouch_lt {q s : ℕ} (hs : s < 56) (h : spTouch q s = true) : q < 3 := by
  have hc : ∀ s < 56, spCellOf (s / 2) + 1 < 3 ∨ (spCellOf (s / 2) < 3 ∧ spCrosses (s / 2) = false) := by
    decide
  rcases hc s hs with h1 | ⟨h1, h2⟩
  · simp only [spTouch, show s < 2 * spTrees by simp only [spTrees]; omega, ↓reduceIte,
      Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
    omega
  · simp only [spTouch, show s < 2 * spTrees by simp only [spTrees]; omega, ↓reduceIte,
      Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, h2] at h
    simp at h
    omega

/-- **A window's arm makes its step's accumulators**: step `s` at the arm `kf (s / 2) (s % 2)`. -/
theorem spAccOk_of_cmds {kf : ℕ → ℕ → ℕ} {s : ℕ} (hs : s < 56)
    (h : Cmd.SatList rd ρ (spAccCmds s (kf (s / 2) (s % 2)))) : spAccOk ρ kf s := by
  intro q hq
  have hq3 := spTouch_lt hs hq
  unfold spAccCmds at h
  have key : ∀ l : List ℕ, Cmd.SatList rd ρ (l.filterMap fun q =>
      if spTouch q s then some (spAccCmd q s (spMdBits (s / 2) (s % 2) (kf (s / 2) (s % 2)) q))
      else none) → q ∈ l → (spAccCmd q s (spMdBits (s / 2) (s % 2) (kf (s / 2) (s % 2)) q)).Sat rd ρ := by
    intro l
    induction l with
    | nil => intro _ hm; simp at hm
    | cons a l ih =>
      intro hl hm
      rw [List.filterMap_cons] at hl
      rcases List.mem_cons.mp hm with rfl | hm
      · simp only [hq, ↓reduceIte, Cmd.satList_cons] at hl
        exact hl.1
      · split at hl
        · exact ih hl hm
        · exact ih (Cmd.satList_cons.mp hl).2 hm
  exact key _ h (List.mem_range.mpr hq3)

/-- **The low window's arm's accumulators.** -/
theorem spForsLow_acc {ch k : ℕ} (h : Cmd.SatList rd ρ (spForsLow ch k)) :
    Cmd.SatList rd ρ (spAccCmds (2 * ch) k) := by
  simp only [spForsLow, Cmd.satList_cons, Cmd.satList_append] at h
  exact h.2

/-- **The high window's arm**: `fh[ch]` pinned to the arm, and its accumulators. -/
theorem spForsHigh_acc {ch h : ℕ} (hs : Cmd.SatList rd ρ (spForsHigh ch h)) :
    ρ (.fh ch) = word h 0 ∧ Cmd.SatList rd ρ (spAccCmds (2 * ch + 1) h) := by
  simp only [spForsHigh, Cmd.satList_append, Cmd.satList_cons] at hs
  exact ⟨hs.2.1, hs.2.2⟩

/-- The arms' values, tree `c`'s window `w`. -/
noncomputable def spKf (ρ : SphName → E) (c w : ℕ) : ℕ := spFw ρ (2 * c + w)

/-- **The FORS trees' windows make their accumulators**, every step below the top's. -/
theorem spAccOk_trees (h : ∀ ch < spTrees, Cmd.SatList rd ρ (spForsTree ch)) :
    (∀ c < 28, ∀ w < 2, spKf ρ c w < 32) ∧ ∀ s < 56, spAccOk ρ (spKf ρ) s := by
  refine ⟨fun c hc w hw => ?_, fun s hs => ?_⟩
  · obtain ⟨a0, -, -, a1, -, -⟩ := spForsTree_arms (h c hc)
    unfold spKf
    interval_cases w
    · exact a0
    · exact a1
  · apply spAccOk_of_cmds (rd := rd) hs
    have e : 2 * (s / 2) + s % 2 = s := Nat.div_add_mod s 2
    have hk : spKf ρ (s / 2) (s % 2) = spFw ρ s := by unfold spKf; rw [e]
    rw [hk]
    obtain ⟨-, -, s0, -, -, s1⟩ := spForsTree_arms (h (s / 2) (by simp only [spTrees]; omega))
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
    · have es : 2 * (s / 2) = s := by omega
      have := spForsLow_acc s0
      rw [es] at this
      exact this
    · have es : 2 * (s / 2) + 1 = s := by omega
      have := (spForsHigh_acc s1).2
      rw [es] at this
      exact this

end
end LeanVM.Guest.B1.Sig
