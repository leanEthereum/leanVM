/-
  LeanVM.Guest.B1.Sig.SphincsMdBits

  The digest's bits the check's dispatches spell: the constants `verify_lean_sphincs` adds to the
  digest's two cells (`sp_md_bits`, the windows' bytes), their accumulators, and the index and the
  FORS leaf indices the digest's first 24 bytes give.
-/

module

public import LeanVM.Guest.B1.Sig.SpIndex
public import LeanVM.Guest.B1.Sig.SpRows
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Guest.Value.Tower
import LeanVM.Parameters.Field
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The digest's bits

Read the digest's first 24 bytes as one big-endian number `T` (`Sphincs.OverPermutation.toNat`). It is 37 fields
(`spE`, `spN`): FORS tree `ch`'s low half (step `2 ch`) and its high half (step `2 ch + 1`), five bits
each, from `T`'s bit `32` up, then the index windows' bytes and bits below them. Step `s`'s
dispatch adds to digest cell `q` the constant `spCst s k q` of its value `k`: its value's bits at
their places in the cell (`spPlace`, `spCst_place`, checked for every step, value and cell). The
accumulators chain those constants (`sp_acc_chain`), so the digest's cells are the constants' sums
(`sp_digest_cells`), and each field of `T` is its step's value (`sp_field`): the FORS leaf indices
are the trees' two halves, `32 h + b`, and the index the windows' (`sp_md_cells`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak (cellBytes)

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

/-! ## `XOR` of numbers -/

/-- The `XOR` of numbers. -/
def xorL (l : List ℕ) : ℕ := l.foldr (· ^^^ ·) 0

theorem xorL_append (a b : List ℕ) : xorL (a ++ b) = xorL a ^^^ xorL b := by
  induction a with
  | nil => simp [xorL]
  | cons x a ih => simp only [List.cons_append, xorL, List.foldr_cons] at ih ⊢; rw [ih, Nat.xor_assoc]

theorem xorL_range_succ (c : ℕ → ℕ) (n : ℕ) :
    xorL ((List.range (n + 1)).map c) = xorL ((List.range n).map c) ^^^ c n := by
  rw [List.range_succ, List.map_append, xorL_append]
  simp [xorL]

/-- Zeros past `a` add nothing. -/
theorem xorL_range_skip (c : ℕ → ℕ) (a : ℕ) : ∀ m, (∀ j, a ≤ j → j < a + m → c j = 0) →
    xorL ((List.range (a + m)).map c) = xorL ((List.range a).map c)
  | 0, _ => rfl
  | m + 1, h => by
    rw [← Nat.add_assoc, xorL_range_succ, xorL_range_skip c a m (fun j h1 h2 => h j h1 (by omega)),
      h (a + m) (by omega) (by omega), Nat.xor_zero]

theorem testBit_xorL_map {α : Type} (l : List α) (f : α → ℕ) (r : ℕ) :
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

theorem foldr_congr_mem {α β : Type} {l : List α} {f g : α → β → β} {z : β}
    (h : ∀ a ∈ l, ∀ b, f a b = g a b) : l.foldr f z = l.foldr g z := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih fun a' ha' => h a' (List.mem_cons_of_mem a ha'),
      h a List.mem_cons_self]

theorem xorL_lt {l : List ℕ} {n : ℕ} (h : ∀ x ∈ l, x < 2 ^ n) : xorL l < 2 ^ n := by
  induction l with
  | nil => exact Nat.two_pow_pos n
  | cons a l ih =>
    exact Nat.xor_lt_two_pow (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem wordN_add (a b : ℕ) : wordN a + wordN b = wordN (a ^^^ b) := by
  rw [wordN, wordN, wordN, word_add_word, Nat.xor_mod_two_pow]
  congr 1
  simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]

/-- `y` times a word of `K`: the word in the high limb. -/
theorem sp_y_mul_low (t : K) : LeanVM.Guest.word 0 1 * E.ofLimbs t 0 0 = E.ofLimbs 0 t 0 := by
  rw [show LeanVM.Guest.word 0 1 = y from rfl, mul_comm, ofLimbs_mul_y, add_zero]

/-! ## The fields -/

/-- Step `s`'s field of `T`, its low bit: FORS tree `s / 2`'s half `s % 2` for `s < 32`, then the
bottom leaf's byte, the middle leaf, the top leaf's bits `0` to `2`, `3` to `10`, `11` to `18`. -/
def spE (s : ℕ) : ℕ :=
  if s < 32 then 182 - 10 * (s / 2) + 5 * (s % 2)
  else if s = 32 then 0 else if s = 33 then 8 else if s = 34 then 13 else if s = 35 then 16 else 24

/-- Step `s`'s field's width. -/
def spN (s : ℕ) : ℕ := if s < 32 then 5 else if s = 33 then 5 else if s = 34 then 3 else 8

/-- The step whose field holds `T`'s bit `t`. -/
def spOwn (t : ℕ) : ℕ :=
  if t < 8 then 32 else if t < 13 then 33 else if t < 16 then 34 else if t < 24 then 35
  else if t < 32 then 36 else if (t - 32) / 5 % 2 = 0 then 30 - (t - 32) / 5 else 32 - (t - 32) / 5

theorem spOwn_field : ∀ t < 192, spOwn t < 37 ∧ spE (spOwn t) ≤ t ∧ t < spE (spOwn t) + spN (spOwn t) := by
  decide +kernel

theorem spOwn_unique : ∀ s < 37, ∀ t < 192, spE s ≤ t → t < spE s + spN s → spOwn t = s := by
  decide +kernel

theorem spField_fits : ∀ s < 37, spE s + spN s ≤ 192 := by decide +kernel

/-- `T`'s bit `t` in the digest: byte `23 - t / 8`, bit `t % 8`, in cell `spCellQ t` at its bit
`spCellR t`. -/
def spCellQ (t : ℕ) : ℕ := (23 - t / 8) / 16
def spCellR (t : ℕ) : ℕ := 8 * ((23 - t / 8) % 16) + t % 8

/-- The `n` bits of `k` at their places in digest cell `q`, as the field from `T`'s bit `e`. -/
def spPlace (e n k q : ℕ) : ℕ :=
  xorL ((List.range n).map fun i => if spCellQ (e + i) = q then k / 2 ^ i % 2 * 2 ^ spCellR (e + i) else 0)

/-- **Step `s`'s constant in digest cell `q`** at the value `k`, as the check adds it: a FORS half's
`sp_md_bits`, a window's byte at its place in cell `1` (`spLowArm`, `spTopArm`). -/
def spCst (s k q : ℕ) : ℕ :=
  if s < 32 then spMdBits (s / 2) (s % 2) k q
  else if q = 1 then
    k * 2 ^ (if s = 32 then 56 else if s = 33 then 48 else if s = 34 then 53 else if s = 35 then 40 else 32)
  else 0

/-- **The check's constants place each step's bits**: for every step, value and cell. -/
theorem spCst_place : ∀ s < 37, ∀ k < 2 ^ spN s, ∀ q < 2,
    spCst s k q = spPlace (spE s) (spN s) k q ∧ spCst s k q < 2 ^ (128 - 64 * q) := by
  decide +kernel

/-! ## The accumulators -/

/-- Whether step `s` writes digest cell `q`'s accumulator. -/
def spWrites (q s : ℕ) : Bool :=
  if s < 32 then q == spCellOf (s / 2) || (s % 2 == 0 && spCrosses (s / 2) && q == spCellOf (s / 2) + 1)
  else q == 1

theorem spCst_zero : ∀ s < 37, ∀ k < 2 ^ spN s, ∀ q < 2, spWrites q s = false → spCst s k q = 0 := by
  decide +kernel

/-- `spAccLast q s` is the last step before `s` that writes cell `q`. -/
def spLastOk (q s : ℕ) : Bool :=
  match spAccLast q s with
  | none => (List.range s).all fun j => !spWrites q j
  | some s' => decide (s' < s) && spWrites q s' && (List.range' (s' + 1) (s - s' - 1)).all fun j => !spWrites q j

theorem spLastOk_all : ∀ q < 2, ∀ s < 37, spWrites q s = true → spLastOk q s = true := by decide +kernel

/-- **An accumulator is its constants' sum**: when each step writing cell `q` adds its constant
`c s` to the accumulator before it, and the others' constants are zero. -/
theorem sp_acc_chain {q : ℕ} (hq : q < 2) {c : ℕ → ℕ}
    (hA : ∀ s < 37, spWrites q s = true → ρ (.acc q s) = (spAccTerm q s (c s)).eval ρ)
    (hz : ∀ s < 37, spWrites q s = false → c s = 0) :
    ∀ s < 37, spWrites q s = true → ρ (.acc q s) = wordN (xorL ((List.range (s + 1)).map c)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs hw
  have hok := spLastOk_all q hq s hs hw
  rw [hA s hs hw, xorL_range_succ]
  cases hl : spAccLast q s with
  | none =>
    simp only [spLastOk, hl, List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    have h0 := xorL_range_skip c 0 s fun j _ hj => hz j (by omega) (hok j (by omega))
    simp only [Nat.zero_add, List.range_zero, List.map_nil] at h0
    rw [h0]
    simp only [spAccTerm, hl, Tm.eval, xorL, List.foldr_nil, Nat.zero_xor]
  | some s' =>
    simp only [spLastOk, hl, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1,
      Bool.not_eq_eq_eq_not, Bool.not_true] at hok
    obtain ⟨⟨hlt, hw'⟩, hmid⟩ := hok
    have hprev := ih s' hlt (by omega) hw'
    have hskip := xorL_range_skip c (s' + 1) (s - s' - 1) fun j h1 h2 => hz j (by omega) (hmid j ⟨h1, h2⟩)
    rw [show s' + 1 + (s - s' - 1) = s by omega] at hskip
    rw [hskip]
    simp only [spAccTerm, hl]
    split
    · rename_i h0
      rw [h0, Nat.xor_zero]
      exact hprev
    · simp only [Tm.eval]
      rw [hprev, wordN_add]

/-! ## The steps' values -/

/-- Step `s`'s value: a FORS half's arm, a window's arm. -/
noncomputable def spKv (ρ : SphName → E) (s : ℕ) : ℕ := if s < 32 then spFwArm ρ s else spWinArm ρ (s - 32)

/-- The reference commands' parts. -/
theorem sp_ref_parts (hs : Cmd.SatList rd ρ sphincsRef) :
    Cmd.SatList rd ρ spPrologue ∧ (∀ ch < spTrees, Cmd.SatList rd ρ (spForsTree ch)) ∧
      Cmd.SatList rd ρ spForsKey ∧ Cmd.SatList rd ρ spLayers ∧ Cmd.SatList rd ρ spDigest := by
  simp only [sphincsRef, Cmd.satList_append, Cmd.satList_unroll] at hs
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hs
  exact ⟨h1, fun ch hch => h2 ch (Nat.zero_le _) hch, h3, h4, h5⟩

/-- **A FORS tree's dispatches**: their arms, the low half's rows and accumulators, the high half's
rows and pins, and its accumulator. -/
theorem sp_fors_arms {ch : ℕ} (h : Cmd.SatList rd ρ (spForsTree ch)) :
    spFwArm ρ (2 * ch) < 32 ∧ spFwArm ρ (2 * ch + 1) < 32 ∧
      Cmd.SatList rd ρ (spForsLow ch (spFwArm ρ (2 * ch))) ∧
      Cmd.SatList rd ρ (spForsHigh ch (spFwArm ρ (2 * ch + 1))) ∧
      ρ (.acc (spCellOf ch) (2 * ch)) =
        (spAccTerm (spCellOf ch) (2 * ch) (spMdBits ch 0 (spFwArm ρ (2 * ch)) (spCellOf ch))).eval ρ ∧
      (spCrosses ch = true → ρ (.acc (spCellOf ch + 1) (2 * ch)) =
        (spAccTerm (spCellOf ch + 1) (2 * ch) (spMdBits ch 0 (spFwArm ρ (2 * ch)) (spCellOf ch + 1))).eval ρ) ∧
      ρ (.acc (spCellOf ch) (2 * ch + 1)) =
        (spAccTerm (spCellOf ch) (2 * ch + 1) (spMdBits ch 1 (spFwArm ρ (2 * ch + 1)) (spCellOf ch))).eval ρ := by
  simp only [spForsTree, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  obtain ⟨hlo, hl⟩ := sp_match_arm (by decide) h.1
  obtain ⟨hho, hh⟩ := sp_match_arm (by decide) h.2
  simp only [spForsLowArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at hl
  simp only [spForsHighArm, spAccEq, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true,
    Cmd.Sat, Tm.eval] at hh
  refine ⟨hlo, hho, hl.1.1, hh.1, hl.1.2, fun hc => ?_, hh.2⟩
  have h2 := hl.2
  rw [ite_eq_left hc] at h2
  simp only [Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at h2
  exact h2

/-- **The accumulators' equations**: each step writing a cell adds its constant at its value. -/
theorem sp_acc_eqs (hs : Cmd.SatList rd ρ sphincsRef) :
    (∀ s < 37, spKv ρ s < 2 ^ spN s) ∧ ∀ s < 37, ∀ q < 2, spWrites q s = true →
      ρ (.acc q s) = (spAccTerm q s (spCst s (spKv ρ s) q)).eval ρ := by
  obtain ⟨-, htrees, -, hlay, -⟩ := sp_ref_parts hs
  obtain ⟨hl, ht⟩ := sp_layers_arms hlay
  constructor
  · intro s hs
    by_cases h32 : s < 32
    · have := (sp_fors_arms (htrees (s / 2) (by show s / 2 < 16; omega)))
      rcases Nat.mod_two_eq_zero_or_one s with h | h
      · have e : 2 * (s / 2) = s := by omega
        rw [e] at this
        simp only [spKv, h32, ↓reduceIte, spN]
        exact this.1
      · have e : 2 * (s / 2) + 1 = s := by omega
        rw [e] at this
        simp only [spKv, h32, ↓reduceIte, spN]
        exact this.2.1
    · simp only [spKv, h32, ↓reduceIte, spN]
      have a0 : spWinArm ρ 0 < 256 := (hl 0 (by omega)).1
      have a1 : spWinArm ρ 1 < 32 := (hl 1 (by omega)).1
      have a2 : spWinArm ρ 2 < 8 := (ht 0 (by omega)).1
      have a3 : spWinArm ρ 3 < 256 := (ht 1 (by omega)).1
      have a4 : spWinArm ρ 4 < 256 := (ht 2 (by omega)).1
      interval_cases s <;> simp <;> assumption
  · intro s hs q hq hw
    by_cases h32 : s < 32
    · obtain ⟨ch, w, hw2, rfl⟩ : ∃ ch w, w < 2 ∧ s = 2 * ch + w :=
        ⟨s / 2, s % 2, Nat.mod_lt _ (by omega), (Nat.div_add_mod s 2).symm⟩
      have A := sp_fors_arms (htrees ch (show ch < 16 by omega))
      have e1 : (2 * ch + w) / 2 = ch := by omega
      have e2 : (2 * ch + w) % 2 = w := by omega
      simp only [spWrites, h32, ↓reduceIte, e1, e2] at hw
      simp only [spCst, spKv, h32, ↓reduceIte, e1, e2]
      interval_cases w
      · simp only [Nat.add_zero] at hw ⊢
        simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hw
        rcases hw with rfl | ⟨hc, rfl⟩
        · exact A.2.2.2.2.1
        · exact A.2.2.2.2.2.1 hc
      · have hq' : q = spCellOf ch := by simpa using hw
        subst hq'
        exact A.2.2.2.2.2.2
    · simp only [spWrites, h32, ↓reduceIte, beq_iff_eq] at hw
      subst hw
      simp only [spCst, spKv, h32, ↓reduceIte]
      have l0 := (spLowArm_eqs (hl 0 (by omega)).2).2.2
      have l1 := (spLowArm_eqs (hl 1 (by omega)).2).2.2
      have t0 := (spTopArm_eqs (ht 0 (by omega)).2).2.2
      have t1 := (spTopArm_eqs (ht 1 (by omega)).2).2.2
      have t2 := (spTopArm_eqs (ht 2 (by omega)).2).2.2
      interval_cases s
      · simpa using l0
      · simpa using l1
      · simpa [spTopAt] using t0
      · simpa [spTopAt] using t1
      · simpa [spTopAt] using t2

/-! ## The digest's cells -/

/-- Digest cell `q`'s sum of the steps' constants. -/
noncomputable def spCellN (ρ : SphName → E) (q : ℕ) : ℕ :=
  xorL ((List.range 37).map fun s => spCst s (spKv ρ s) q)

theorem spCellN_lt (hk : ∀ s < 37, spKv ρ s < 2 ^ spN s) {q : ℕ} (hq : q < 2) :
    spCellN ρ q < 2 ^ (128 - 64 * q) :=
  xorL_lt fun x hx => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    have hs := List.mem_range.mp hs
    exact (spCst_place s hs _ (hk s hs) q hq).2

theorem spWrites_late : ∀ j < 37, 26 ≤ j → spWrites 0 j = false := by decide +kernel

/-- **The digest's cells are the constants' sums**: `d[0]` the first cell's, `d[1]`'s low limb the
second's (its high limb the hinted `junk`). -/
theorem sp_digest_cells (hs : Cmd.SatList rd ρ sphincsRef) :
    ρ (.d 0) = wordN (spCellN ρ 0) ∧ (ρ (.d 1)).limb 0 = K.ofBits (spCellN ρ 1) := by
  obtain ⟨hk, hA⟩ := sp_acc_eqs hs
  obtain ⟨-, -, -, -, hdig⟩ := sp_ref_parts hs
  simp only [spDigest, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at hdig
  obtain ⟨⟨hj, -⟩, hd0, hd1⟩ := hdig
  have hz : ∀ q < 2, ∀ s < 37, spWrites q s = false → spCst s (spKv ρ s) q = 0 :=
    fun q hq s hs hw => spCst_zero s hs _ (hk s hs) q hq hw
  have c0 := sp_acc_chain (q := 0) (by omega) (hA · · 0 (by omega)) (hz 0 (by omega)) 25 (by omega) rfl
  have c1 := sp_acc_chain (q := 1) (by omega) (hA · · 1 (by omega)) (hz 1 (by omega)) 36 (by omega) rfl
  have e0 : spCellN ρ 0 = xorL ((List.range (25 + 1)).map fun s => spCst s (spKv ρ s) 0) := by
    rw [spCellN, show (37 : ℕ) = 26 + 11 from rfl]
    exact xorL_range_skip _ 26 11 fun j h1 h2 => hz 0 (by omega) j (by omega) (spWrites_late j (by omega) h1)
  refine ⟨by rw [hd0, c0, e0], ?_⟩
  have hN1 : spCellN ρ 1 < 2 ^ 64 := spCellN_lt hk (q := 1) (by omega)
  obtain ⟨a, ha⟩ := (isInK_iff _).mp hj
  have hy : yW = word 0 1 := rfl
  rw [hd1, c1, ← spCellN, ha, hy, mul_comm, show ofK a = E.ofLimbs a 0 0 from rfl, sp_y_mul_low, limb_add,
    wordN, word, ofLimbs_limb0, ofLimbs_limb0, add_zero, Nat.mod_eq_of_lt hN1]

/-! ## From the cells to `T` -/

/-- Byte `j` of a `K` word, bit `b`: the word's bit `8 j + b`. -/
theorem testBit_kbyte (a : K) {j b : ℕ} (hj : j < 8) (hb : b < 8) :
    ((K.toBytes a).getD j 0).toNat.testBit b = (kToNat a).testBit (8 * j + b) := by
  rw [K.toBytes, wordBytes_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some, byteOf_toNat _ _ hj, show (256 : ℕ) = 2 ^ 8 from rfl,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true hb, Bool.true_and, Nat.add_comm]
  rfl

/-- Byte `k < 24` of two cells' bytes, bit `b`. -/
theorem testBit_cellsByte (x z : E) {k b : ℕ} (hk : k < 24) (hb : b < 8) :
    (((cellBytes x) ++ (cellBytes z)).getD k 0).toNat.testBit b =
      if k < 8 then (kToNat (x.limb 0)).testBit (8 * k + b)
      else if k < 16 then (kToNat (x.limb 1)).testBit (8 * (k - 8) + b)
      else (kToNat (z.limb 0)).testBit (8 * (k - 16) + b) := by
  have l8 : ∀ a : K, (K.toBytes a).length = 8 := fun a => by simp [K.toBytes, wordBytes_eq_map]
  have l16 : ∀ y : E, (cellBytes y).length = 16 := fun y => by simp [cellBytes, l8]
  by_cases h16 : k < 16
  · rw [List.getD_append _ _ _ _ (by rw [l16]; exact h16), cellBytes]
    by_cases h8 : k < 8
    · rw [List.getD_append _ _ _ _ (by rw [l8]; exact h8), testBit_kbyte _ h8 hb, ite_eq_left h8]
    · rw [List.getD_append_right _ _ _ _ (by rw [l8]; omega), l8, testBit_kbyte _ (by omega) hb,
        ite_eq_right h8, ite_eq_left h16]
  · rw [List.getD_append_right _ _ _ _ (by rw [l16]; omega), l16, cellBytes,
      List.getD_append _ _ _ _ (by rw [l8]; omega), testBit_kbyte _ (by omega) hb, ite_eq_right (by omega),
      ite_eq_right h16]

/-- `T`'s bit `t < 192`: bit `t % 8` of the digest's byte `23 - t / 8`. -/
theorem testBit_toNat24 (D : List UInt8) (hD : 24 ≤ D.length) {t : ℕ} (ht : t < 192) :
    (Sphincs.OverPermutation.toNat (D.take 24)).testBit t = (D.getD (23 - t / 8) 0).toNat.testBit (t % 8) := by
  have hl : (D.take 24).length = 24 := by simp; omega
  have hk : 23 - t / 8 < (D.take 24).length := by rw [hl]; omega
  have e := toNat_div_mod (D.take 24) hk
  rw [hl, show 24 - 1 - (23 - t / 8) = t / 8 by omega, List.getElem_take] at e
  rw [List.getD_eq_getElem _ _ (by omega), ← e, show (256 : ℕ) = 2 ^ 8 from rfl,
    show (2 ^ 8) ^ (t / 8) = 2 ^ (8 * (t / 8)) by rw [← pow_mul], Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, decide_eq_true (Nat.mod_lt _ (by omega)), Bool.true_and]
  congr 1
  omega

/-- **`T`'s bit `t` is its cell's**: bit `spCellR t` of cell `spCellQ t`'s sum. -/
theorem sp_T_bit (hs : Cmd.SatList rd ρ sphincsRef) {t : ℕ} (ht : t < 192) :
    (Sphincs.OverPermutation.toNat (((cellBytes (ρ (.d 0))) ++ (cellBytes (ρ (.d 1)))).take 24)).testBit t =
      (spCellN ρ (spCellQ t)).testBit (spCellR t) := by
  obtain ⟨hk, -⟩ := sp_acc_eqs hs
  obtain ⟨h0, h1⟩ := sp_digest_cells hs
  have hN0 : spCellN ρ 0 < 2 ^ 128 := spCellN_lt hk (q := 0) (by omega)
  have hN1 : spCellN ρ 1 < 2 ^ 64 := spCellN_lt hk (q := 1) (by omega)
  rw [testBit_toNat24 _ (by simp [cellBytes, K.toBytes, wordBytes_eq_map]) ht,
    testBit_cellsByte _ _ (by omega) (Nat.mod_lt _ (by omega)), h0, h1]
  simp only [wordN, word, ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits, Nat.mod_mod, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.mod_eq_of_lt hN1]
  unfold spCellQ spCellR
  split_ifs <;> first
    | (rw [show (23 - t / 8) / 16 = 0 by omega, decide_eq_true (by omega), Bool.true_and]; congr 1; omega)
    | (rw [show (23 - t / 8) / 16 = 1 by omega]; congr 1; omega)

/-! ## The cells' bits -/

/-- A term of `spPlace` at bit `spCellR t` of cell `spCellQ t`: `k`'s bit `i` exactly at `e + i = t`. -/
theorem testBit_placeTerm {e i k t : ℕ} (hei : e + i < 192) (ht : t < 192) :
    (if spCellQ (e + i) = spCellQ t then k / 2 ^ i % 2 * 2 ^ spCellR (e + i) else 0).testBit (spCellR t) =
      (decide (e + i = t) && k.testBit i) := by
  by_cases he : e + i = t
  · subst he
    rw [ite_eq_left rfl, Nat.testBit_mul_two_pow, Nat.sub_self, decide_eq_true le_rfl, Bool.true_and,
      show k / 2 ^ i % 2 = k / 2 ^ i % 2 ^ 1 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow,
      Nat.zero_add]
    simp
  · rw [decide_eq_false he, Bool.false_and]
    split
    · rename_i hq
      rw [Nat.testBit_mul_two_pow]
      by_cases hr : spCellR (e + i) ≤ spCellR t
      · rw [decide_eq_true hr, Bool.true_and]
        have hne : spCellR t - spCellR (e + i) ≠ 0 := by
          unfold spCellQ at hq; unfold spCellR at hr ⊢; omega
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.mod_lt (k / 2 ^ i) (show 2 > 0 by decide))
          (show 2 ^ 1 ≤ 2 ^ (spCellR t - spCellR (e + i)) from
            Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr hne)))
      · rw [decide_eq_false hr, Bool.false_and]
    · exact Nat.zero_testBit _

/-- **A field's place**: at `T`'s bit `t`, the field from `e` holds its value's bit `t - e`. -/
theorem testBit_spPlace {e n k t : ℕ} (hen : e + n ≤ 192) (ht : t < 192) :
    (spPlace e n k (spCellQ t)).testBit (spCellR t) = (decide (e ≤ t ∧ t < e + n) && k.testBit (t - e)) := by
  rw [spPlace, testBit_xorL_map]
  rw [foldr_congr_mem (g := fun i b => (decide (e + i = t) && k.testBit i) ^^ b)
    (fun i hi b => by rw [testBit_placeTerm (by have := List.mem_range.mp hi; omega) ht])]
  rw [foldr_xor_unique _ List.nodup_range _ (t - e) (fun i _ hne => by
    rw [decide_eq_false (by omega), Bool.false_and])]
  by_cases h : e ≤ t ∧ t < e + n
  · rw [decide_eq_true (List.mem_range.mpr (by omega)), decide_eq_true (by omega), decide_eq_true h]
    simp
  · rw [decide_eq_false h, Bool.false_and]
    by_cases h' : t - e < n
    · rw [decide_eq_true (List.mem_range.mpr h'), decide_eq_false (by omega)]; simp
    · rw [decide_eq_false (fun hm => h' (List.mem_range.mp hm))]; simp

/-- **A cell's bit is its field's**: bit `spCellR t` of cell `spCellQ t` is the owning step's value's
bit. -/
theorem sp_cellN_bit (hk : ∀ s < 37, spKv ρ s < 2 ^ spN s) {t : ℕ} (ht : t < 192) :
    (spCellN ρ (spCellQ t)).testBit (spCellR t) = (spKv ρ (spOwn t)).testBit (t - spE (spOwn t)) := by
  have hq : spCellQ t < 2 := by unfold spCellQ; omega
  have e : spCellN ρ (spCellQ t) =
      xorL ((List.range 37).map fun s => spPlace (spE s) (spN s) (spKv ρ s) (spCellQ t)) := by
    rw [spCellN]
    congr 1
    exact List.map_congr_left fun s hs => (spCst_place s (List.mem_range.mp hs) _
      (hk s (List.mem_range.mp hs)) _ hq).1
  obtain ⟨ho, hlo, hhi⟩ := spOwn_field t ht
  rw [e, testBit_xorL_map,
    foldr_congr_mem (g := fun s b => (decide (spE s ≤ t ∧ t < spE s + spN s) && (spKv ρ s).testBit (t - spE s)) ^^ b)
      (fun s hs b => by rw [testBit_spPlace (spField_fits s (List.mem_range.mp hs)) ht]),
    foldr_xor_unique _ List.nodup_range _ (spOwn t) (fun s hs hne => by
      rw [decide_eq_false (fun h => hne (spOwn_unique s (List.mem_range.mp hs) t ht h.1 h.2).symm), Bool.false_and]),
    decide_eq_true (List.mem_range.mpr ho), decide_eq_true ⟨hlo, hhi⟩]
  simp

/-- **Each field of `T` is its step's value.** -/
theorem sp_field (hs : Cmd.SatList rd ρ sphincsRef) {s : ℕ} (hs37 : s < 37) :
    Sphincs.OverPermutation.toNat (((cellBytes (ρ (.d 0))) ++ (cellBytes (ρ (.d 1)))).take 24) / 2 ^ spE s % 2 ^ spN s = spKv ρ s := by
  have hk := (sp_acc_eqs hs).1
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hj : j < spN s
  · have hfit := spField_fits s hs37
    have ht : j + spE s < 192 := by omega
    have ho := spOwn_unique s hs37 _ ht (by omega) (by omega)
    rw [decide_eq_true hj, Bool.true_and, sp_T_bit hs ht, sp_cellN_bit hk ht, ho]
    congr 1; omega
  · rw [decide_eq_false hj, Bool.false_and, Nat.testBit_lt_two_pow (lt_of_lt_of_le (hk s hs37)
      (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## The index and the FORS leaves -/

/-- The FORS leaf indices the dispatches spell: tree `c`'s high half's arm at `32`, its low half's. -/
noncomputable def spIndicesOf (ρ : SphName → E) : List ℕ :=
  (List.range spTrees).map fun c => 32 * spFwArm ρ (2 * c + 1) + spFwArm ρ (2 * c)

/-- What `Sphincs.OverPermutation.messageDigest` reads off its digest `d`: the index, the FORS leaf indices. -/
def spMdOf (d : HashSig.HashInput) : ℕ × List ℕ :=
  (Sphincs.OverPermutation.toNat ((d.drop 20).take 3) % 2 ^ 23 * 2 ^ 5 + (d.getD 23 0).toNat % 2 ^ 5,
    (List.range Sphincs.forsTreeCount).map fun c =>
      Sphincs.OverPermutation.toNat (d.take 20) / 2 ^ (160 - Sphincs.forsTreeHeight * (c + 1)) % 2 ^ Sphincs.forsTreeHeight)

theorem messageDigest_eq (π : KeccakState → KeccakState) (R P root msg : HashSig.HashInput) :
    Id.run (Sphincs.OverPermutation.messageDigest (m := Id) π R P root msg) =
      spMdOf (Id.run (Sphincs.OverPermutation.keccak (m := Id) π (Sphincs.OverPermutation.messageDigestInput R P root msg))) := rfl

/-- **The digest's cells give the windows' index and the FORS trees' leaves.** -/
theorem sp_md_cells (hs : Cmd.SatList rd ρ sphincsRef) :
    spMdOf ((cellBytes (ρ (.d 0))) ++ (cellBytes (ρ (.d 1)))) = (spIndexOf ρ, spIndicesOf ρ) := by
  generalize hD : (cellBytes (ρ (.d 0))) ++ (cellBytes (ρ (.d 1))) = D
  have hlen : D.length = 32 := by rw [← hD]; simp [cellBytes, K.toBytes, wordBytes_eq_map]
  have hf := fun s (h : s < 37) => hD ▸ sp_field hs h
  generalize hT : Sphincs.OverPermutation.toNat (D.take 24) = T at hf
  -- `T` from its parts
  have hsplit : D.take 24 = D.take 20 ++ ((D.drop 20).take 3 ++ [D.getD 23 0]) := by
    rw [show (24 : ℕ) = 20 + (3 + 1) from rfl, List.take_add, List.take_add, List.drop_drop,
      List.take_one_drop_eq_of_lt_length (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  have hb3 := toNat_lt ((D.drop 20).take 3)
  have hl3 : ((D.drop 20).take 3).length = 3 := by simp; omega
  have hd23 := (D.getD 23 0).toNat_lt
  have hT' : T = Sphincs.OverPermutation.toNat (D.take 20) * 2 ^ 32 + (Sphincs.OverPermutation.toNat ((D.drop 20).take 3) * 256 +
      (D.getD 23 0).toNat) := by
    rw [← hT, hsplit, toNat_append, toNat_append]
    simp [Sphincs.OverPermutation.toNat, hl3]
  rw [hl3] at hb3
  have hk := (sp_acc_eqs hs).1
  unfold spMdOf
  refine Prod.ext ?_ ?_
  · have f32 := hf 32 (by omega)
    have f33 := hf 33 (by omega)
    have f34 := hf 34 (by omega)
    have f35 := hf 35 (by omega)
    have f36 := hf 36 (by omega)
    simp only [spE, spN, spKv] at f32 f33 f34 f35 f36
    norm_num at f32 f33 f34 f35 f36
    show _ = spIndexOf ρ
    unfold spIndexOf
    omega
  · show _ = spIndicesOf ρ
    unfold spIndicesOf
    refine List.map_congr_left fun c hc => ?_
    have hc : c < 16 := List.mem_range.mp hc
    have fl := hf (2 * c) (by omega)
    have fh := hf (2 * c + 1) (by omega)
    have el : spE (2 * c) = 182 - 10 * c := by unfold spE; rw [ite_eq_left (by omega)]; omega
    have eh : spE (2 * c + 1) = 182 - 10 * c + 5 := by unfold spE; rw [ite_eq_left (by omega)]; omega
    have nl : spN (2 * c) = 5 := by unfold spN; rw [ite_eq_left (by omega)]
    have nh : spN (2 * c + 1) = 5 := by unfold spN; rw [ite_eq_left (by omega)]
    have kl : spKv ρ (2 * c) = spFwArm ρ (2 * c) := by unfold spKv; rw [ite_eq_left (by omega)]
    have kh : spKv ρ (2 * c + 1) = spFwArm ρ (2 * c + 1) := by unfold spKv; rw [ite_eq_left (by omega)]
    rw [el, nl, kl] at fl
    rw [eh, nh, kh, pow_add, ← Nat.div_div_eq_div_mul] at fh
    have e : Sphincs.OverPermutation.toNat (D.take 20) / 2 ^ (160 - Sphincs.forsTreeHeight * (c + 1)) =
        T / 2 ^ (182 - 10 * c) := by
      rw [show 182 - 10 * c = 32 + (160 - Sphincs.forsTreeHeight * (c + 1)) by
        simp only [Sphincs.forsTreeHeight]; omega, pow_add, ← Nat.div_div_eq_div_mul, hT']
      congr 1
      omega
    rw [e, show Sphincs.forsTreeHeight = 10 from rfl]
    generalize T / 2 ^ (182 - 10 * c) = X at fl fh
    omega

end
end LeanVM.Guest.B1.Sig
