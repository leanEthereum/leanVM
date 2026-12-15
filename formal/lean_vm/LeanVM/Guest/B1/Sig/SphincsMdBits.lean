/-
  LeanVM.Guest.B1.Sig.SphincsMdBits

  The digest's bits the check's dispatches spell: the constants `verify_lean_sphincs` adds to the
  digest's two cells (`sp_md_bits`, the windows' bytes), their accumulators, the hinted bits no
  window reads, and the index and the FORS leaf indices the digest's first 27 bytes give.
-/

module

public import LeanVM.Guest.B1.Sig.SpIndex
public import LeanVM.Guest.B1.Sig.IfaceBase
public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Semantics.KeccakBytes
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.CoreLemmas
import LeanVM.Parameters.Field
import LeanVM.Parameters.Generator
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The digest's bits

The digest's first 27 bytes, as one big-endian number `T` (`Sphincs.toNat`), are 39 fields
(`spE`, `spN` of `SpDigestBits`): FORS tree `ch`'s low half (step `2 ch`) and its high half
(step `2 ch + 1`), then the bottom leaf (step `34`), the middle leaf (step `35`) and the top leaf's
three windows (steps `36` to `38`). Step `s`'s dispatch adds to digest cell `q` the constant
`spCst s k q` of its value `k`; the accumulators chain those constants (`sp_acc_chain`), so the
digest's first cell is the constants' sum and its second the sum with the hinted bits no window
reads, the loads `tabs[junk[j]]` (`sp_digest_cells`). Those bits do not touch the fields
(`sp_field_nat`), so the FORS leaf indices are the trees' two halves, `32 high + low`, and the index
the windows' (`sp_md_cells`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak (cellBytes)

@[expose] public section

variable {rd : Reader} {ρ : SphName → E}

theorem wordN_add (a b : ℕ) : wordN a + wordN b = wordN (a ^^^ b) := by
  rw [wordN, wordN, wordN, spw_add, Nat.xor_mod_two_pow]
  congr 1
  simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]

/-! ## The reference commands' parts -/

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

/-! ## The accumulators -/

/-- `spAccLast q s` is the last step before `s` that writes cell `q`. -/
def spLastOk (q s : ℕ) : Bool :=
  match spAccLast q s with
  | none => (List.range s).all fun j => !spWrites q j
  | some s' => decide (s' < s) && spWrites q s' && (List.range' (s' + 1) (s - s' - 1)).all fun j => !spWrites q j

theorem spLastOk_all : ∀ q < 2, ∀ s < 39, spWrites q s = true → spLastOk q s = true := by decide +kernel

theorem spWrites_late : ∀ j < 39, 26 ≤ j → spWrites 0 j = false := by decide +kernel

theorem spCrosses_eq : ∀ ch < 17, spCrosses ch = ((10 * ch + 9) / 128 != 10 * ch / 128) := by decide

/-- **An accumulator is its constants' sum**: when each step writing cell `q` adds its constant
`c s` to the accumulator before it, and the others' constants are zero. -/
theorem sp_acc_chain {q : ℕ} (hq : q < 2) {c : ℕ → ℕ}
    (hA : ∀ s < 39, spWrites q s = true → ρ (.acc q s) = (spAccTerm q s (c s)).eval ρ)
    (hz : ∀ s < 39, spWrites q s = false → c s = 0) :
    ∀ s < 39, spWrites q s = true → ρ (.acc q s) = wordN (xorL ((List.range (s + 1)).map c)) := by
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

/-- A late step's accumulator term in cell `1`: the accumulator before plus the constant. -/
theorem spAccTerm_late {s v : ℕ} (hs : 27 ≤ s) :
    (spAccTerm 1 s v).eval ρ = ρ (.acc 1 (s - 1)) + wordN v := by
  have e : spAccLast 1 s = some (s - 1) := by
    unfold spAccLast
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold spAccTerm
  rw [e]
  by_cases hv : v = 0
  · subst hv
    simp only [↓reduceIte, Tm.eval]
    rw [show wordN 0 = 0 from rfl, add_zero]
  · simp only [hv, ↓reduceIte, Tm.eval]

/-! ## The steps' values -/

/-- **Every step's value is below its field's width.** -/
theorem sp_kv_lt (hs : Cmd.SatList rd ρ sphincsRef) : ∀ s < 39, spKv ρ s < 2 ^ spN s := by
  obtain ⟨-, htrees, -, hlay, -⟩ := sp_ref_parts hs
  obtain ⟨hl, ht⟩ := sp_layers_arms hlay
  intro s hs
  by_cases h34 : s < 34
  · have A := sp_fors_arms (htrees (s / 2) (by show s / 2 < 17; omega))
    rcases Nat.mod_two_eq_zero_or_one s with h | h
    · rw [show s = 2 * (s / 2) by omega]
      simp only [spKv, spN, show 2 * (s / 2) < 34 by omega, ↓reduceIte]
      exact A.1
    · rw [show s = 2 * (s / 2) + 1 by omega]
      simp only [spKv, spN, show 2 * (s / 2) + 1 < 34 by omega, ↓reduceIte]
      exact A.2.1
  · have a0 : spWinArm ρ 0 < 32 := (hl 0 (by omega)).1
    have a1 : spWinArm ρ 1 < 32 := (hl 1 (by omega)).1
    have a2 : spWinArm ρ 2 < 128 := (ht 0 (by omega)).1
    have a3 : spWinArm ρ 3 < 128 := (ht 1 (by omega)).1
    have a4 : spWinArm ρ 4 < 64 := (ht 2 (by omega)).1
    simp only [spKv, spN, h34, ↓reduceIte]
    interval_cases s <;> simp <;> assumption

/-- **The accumulators' equations**: each step writing a cell adds its constant at its value. -/
theorem sp_acc_eqs (hs : Cmd.SatList rd ρ sphincsRef) :
    ∀ s < 39, ∀ q < 2, spWrites q s = true →
      ρ (.acc q s) = (spAccTerm q s (spCst s (spKv ρ s) q)).eval ρ := by
  obtain ⟨-, htrees, -, hlay, -⟩ := sp_ref_parts hs
  obtain ⟨hl, ht⟩ := sp_layers_arms hlay
  intro s hs q hq hw
  by_cases h34 : s < 34
  · obtain ⟨ch, w, hw2, rfl⟩ : ∃ ch w, w < 2 ∧ s = 2 * ch + w :=
      ⟨s / 2, s % 2, Nat.mod_lt _ (by omega), (Nat.div_add_mod s 2).symm⟩
    have A := sp_fors_arms (htrees ch (show ch < 17 by omega))
    have e1 : (2 * ch + w) / 2 = ch := by omega
    have e2 : (2 * ch + w) % 2 = w := by omega
    have hc : ch < 17 := by omega
    have hX := spCrosses_eq ch hc
    simp only [spWrites, h34, ↓reduceIte, e1, e2] at hw
    simp only [spCst, spKv, h34, ↓reduceIte, e1, e2]
    interval_cases w
    · simp only [Nat.add_zero] at hw ⊢
      simp only [beq_self_eq_true, Bool.true_and, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hw
      rcases hw with rfl | ⟨hc', rfl⟩
      · exact A.2.2.2.2.1
      · exact A.2.2.2.2.2.1 (by rw [hX]; exact hc')
    · have hq' : q = spCellOf ch := by
        have : q = 10 * ch / 128 := by simpa using hw
        exact this
      subst hq'
      exact A.2.2.2.2.2.2
  · simp only [spWrites, h34, ↓reduceIte, beq_iff_eq] at hw
    subst hw
    simp only [spCst, spKv, h34, ↓reduceIte]
    have l0 := (spLowArm_eqs (hl 0 (by omega)).2).2.2
    have l1 := (spLowArm_eqs (hl 1 (by omega)).2).2.2
    have t0 := spTopArm_eqs (ht 0 (by omega)).2
    have t1 := spTopArm_eqs (ht 1 (by omega)).2
    have t2 := spTopArm_eqs (ht 2 (by omega)).2
    interval_cases s
    · simpa using l0
    · simpa using l1
    · rw [spAccTerm_late (by omega)]
      simpa [spTopLo, spTopN] using t0.2
    · rw [spAccTerm_late (by omega)]
      simpa [spTopLo, spTopN] using t1.2
    · rw [spAccTerm_late (by omega)]
      simpa [spTopLo, spTopN] using t2.2

/-! ## The hinted bits -/

theorem spBound64_eq : bound64W = ofK (addressOfIndex 63) := by decide +kernel
theorem spBound128_eq : bound128W = ofK (addressOfIndex 127) := by decide +kernel
theorem spBound8_eq : bound8W = ofK (addressOfIndex 7) := by decide +kernel
theorem spBound256_eq : bound256W = ofK (addressOfIndex 255) := by decide +kernel

/-- **A range check below `n ≤ 256`** on a memory image: `x` is `g` to its exponent, below `n`. -/
theorem sp_range_sound {rd : Reader} (hr : ImageReader rd) {x y t1 t2 : E} {n : ℕ} (hn1 : 1 ≤ n)
    (hn : n ≤ 256) (h1 : LoadHolds rd x 0 t1) (hk : ofK (addressOfIndex (n - 1)) = x * y)
    (h2 : LoadHolds rd y 0 t2) : logG x n < n ∧ x = ofK (addressOfIndex (logG x n)) := by
  obtain ⟨κ, -, h32, L, rfl⟩ := hr
  have h64 : κ < 64 := by omega
  have hp : 2 ^ κ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) h32
  obtain ⟨hx, r1⟩ := h1
  obtain ⟨hy, r2⟩ := h2
  rw [addressOfIndex, pow_zero, mul_one] at r1 r2
  obtain ⟨i, hi, -⟩ := (read_some_iff h64 L _ _).mp r1
  obtain ⟨j, hj, -⟩ := (read_some_iff h64 L _ _).mp r2
  have ex : x = ofK (addressOfIndex i) := by rw [eq_ofK_limb hx, hi]
  have ey : y = ofK (addressOfIndex j) := by rw [eq_ofK_limb hy, hj]
  rw [ex, ey, ← ofK_mul, addressOfIndex, addressOfIndex, ← pow_add] at hk
  have hij := gpow_injOn (by have := i.isLt; have := j.isLt; simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (ofK_injective hk).symm
  have hlt : (i : ℕ) < n := by omega
  rw [ex, logG_eq hlt (by omega) rfl]
  exact ⟨hlt, rfl⟩

/-- **The window table's word at `g^e`** is `e`'s. -/
theorem sp_byteBits_read {rd : Reader} {bb : E} (hb : ByteBits rd bb) {e : ℕ} (he : e < 256) {d : E}
    (h : LoadHolds rd (bb * ofK (addressOfIndex e)) 0 d) : d = word e 0 := by
  obtain ⟨hbk, hr⟩ := hb e he
  obtain ⟨-, hd⟩ := h
  have hl : (bb * ofK (addressOfIndex e)).limb 0 = bb.limb 0 * addressOfIndex e := by
    have hb0 := eq_ofK_limb hbk
    calc (bb * ofK (addressOfIndex e)).limb 0 = (ofK (bb.limb 0) * ofK (addressOfIndex e)).limb 0 := by
          rw [← hb0]
      _ = _ := by rw [← ofK_mul]; simp
  rw [hl, show addressOfIndex 0 = 1 from pow_zero g, mul_one] at hd
  exact Option.some.inj (hd.symm.trans hr)

/-- **A hinted byte below `n ≤ 256` through the window table**: its range check and its read give
the word of its exponent. -/
theorem sp_byte_n {X : Type} {rd : Reader} {ρ : X → E} (hr : ImageReader rd)
    {x y t1 t2 d bb : Tm X} (hb : ByteBits rd (bb.eval ρ)) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ 256)
    {bw : E} (hbw : bw = ofK (addressOfIndex (n - 1)))
    (h1 : (Cmd.range x y t1 t2 (.const bw)).Sat rd ρ) (h2 : (Cmd.load d (.mul bb x) 0).Sat rd ρ) :
    logG (x.eval ρ) n < n ∧ d.eval ρ = word (logG (x.eval ρ) n) 0 := by
  obtain ⟨a, b, c⟩ := h1
  simp only [Tm.eval, hbw] at b
  obtain ⟨hlt, hx⟩ := sp_range_sound hr hn1 hn a b c
  refine ⟨hlt, sp_byteBits_read hb (by omega) ?_⟩
  rw [← hx]
  exact h2

/-- `junk[0]`'s `range_row`: a word of `K` below `2^32`. -/
theorem sp_junk0 (h : Cmd.SatList rd ρ spRangeRows) : ∃ n < 2 ^ 32, ρ (.junk 0) = word n 0 := by
  simp only [spRangeRows, Cmd.satList_cons, Cmd.satList_nil, and_true] at h
  obtain ⟨-, -, -, h3⟩ := h
  obtain ⟨ht, ⟨-, -, -, hu⟩, -⟩ := (valRow_iff (thFlags_val 0)).mp h3.2.2
  exact slotTail_word hu (ht 16)

/-- **The hinted bits**: `junk[0]` is a word of `K` below `2^32` and the loads `tmp[1..4]` read the
bytes `junk[1..4]` spell, below `256`, `64`, `128`, `8`. -/
theorem sp_junks (hs : Cmd.SatList rd ρ sphincsRef) (hr : ImageReader rd) (hb : ByteBits rd (ρ .bb)) :
    ∃ j1 j2 j3 j4 n0, j1 < 256 ∧ j2 < 64 ∧ j3 < 128 ∧ j4 < 8 ∧ n0 < 2 ^ 32 ∧
      ρ (.tmp 1) = word j1 0 ∧ ρ (.tmp 2) = word j2 0 ∧ ρ (.tmp 3) = word j3 0 ∧
      ρ (.tmp 4) = word j4 0 ∧ ρ (.junk 0) = word n0 0 := by
  obtain ⟨hpro, -, -, -, hdig⟩ := sp_ref_parts hs
  simp only [spPrologue, Cmd.satList_append, Cmd.satList_unroll, Cmd.satList_cons, Cmd.satList_nil,
    and_true] at hpro
  obtain ⟨⟨⟨⟨⟨⟨-, hrows⟩, hjr⟩, -⟩, -⟩, -⟩, -⟩ := hpro
  simp only [spJunkRanges, Cmd.satList_cons, Cmd.satList_nil, and_true] at hjr
  obtain ⟨r1, r2, r3, r4⟩ := hjr
  simp only [spDigest, spJunkByte, Cmd.satList_cons, Cmd.satList_nil, and_true] at hdig
  obtain ⟨-, l2, l3, l4, l1, -⟩ := hdig
  have hb' : ByteBits rd ((sv .bb).eval ρ) := hb
  obtain ⟨n1, e1⟩ := sp_byte_n (n := 256) hr hb' (by omega) le_rfl spBound256_eq r1 l1
  obtain ⟨n2, e2⟩ := sp_byte_n (n := 64) hr hb' (by omega) (by omega) spBound64_eq r2 l2
  obtain ⟨n3, e3⟩ := sp_byte_n (n := 128) hr hb' (by omega) (by omega) spBound128_eq r3 l3
  obtain ⟨n4, e4⟩ := sp_byte_n (n := 8) hr hb' (by omega) (by omega) spBound8_eq r4 l4
  obtain ⟨n0, h0, e0⟩ := sp_junk0 hrows
  exact ⟨_, _, _, _, n0, n1, n2, n3, n4, h0, e1, e2, e3, e4, e0⟩

/-! ## The digest's cells -/

theorem sp_wordN_split (lo hi : ℕ) (h : lo < 2 ^ 64) : wordN (2 ^ 64 * hi + lo) = word lo hi := by
  unfold wordN
  congr 1 <;> omega

theorem testBit_shift_false {a w n p : ℕ} (ha : a < 2 ^ w) (h : p < n ∨ n + w ≤ p) :
    (2 ^ n * a).testBit p = false := by
  rw [Nat.testBit_two_pow_mul]
  rcases h with h | h
  · rw [decide_eq_false (by omega), Bool.false_and]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.and_false]

/-- The fields use none of the bits the hinted loads fill: they are bits `0` to `4`, `8` to `32` and
`46` up of `T`. -/
theorem spUsed : ∀ s < 39, ∀ t < 216, spE s ≤ t → t < spE s + spN s →
    t < 5 ∨ (8 ≤ t ∧ t < 33) ∨ 46 ≤ t := by
  have h : ((List.range 39).all fun s => (List.range 216).all fun t =>
      !(decide (spE s ≤ t) && decide (t < spE s + spN s)) ||
        decide (t < 5 ∨ (8 ≤ t ∧ t < 33) ∨ 46 ≤ t)) = true := by decide +kernel
  intro s hs t ht h1 h2
  have h' := List.all_eq_true.mp (List.all_eq_true.mp h s (List.mem_range.mpr hs)) t
    (List.mem_range.mpr ht)
  simpa [h1, h2] using h'

/-- **The digest's cells**: the first is the constants' sum, the second the sum with the hinted bits
`J`, which no field of `T` reads (`sp_field_nat`'s hypothesis). -/
theorem sp_digest_cells (hs : Cmd.SatList rd ρ sphincsRef) (hr : ImageReader rd)
    (hb : ByteBits rd (ρ .bb)) :
    ∃ J : ℕ → ℕ, (∀ s < 39, ∀ t < 216, spE s ≤ t → t < spE s + spN s →
        (J (spCellQ t)).testBit (spCellR t) = false) ∧
      ρ (.d 0) = wordN (spCellN (spKv ρ) J 0) ∧ ρ (.d 1) = wordN (spCellN (spKv ρ) J 1) := by
  have hk := sp_kv_lt hs
  have hA := sp_acc_eqs hs
  obtain ⟨j1, j2, j3, j4, n0, b1, b2, b3, b4, b0, e1, e2, e3, e4, e0⟩ := sp_junks hs hr hb
  obtain ⟨-, -, -, -, hdig⟩ := sp_ref_parts hs
  simp only [spDigest, spJunkByte, Cmd.satList_cons, Cmd.satList_nil, and_true, Cmd.Sat, Tm.eval] at hdig
  obtain ⟨hd0, -, -, -, -, hd1⟩ := hdig
  have hz : ∀ q < 2, ∀ s < 39, spWrites q s = false → spCst s (spKv ρ s) q = 0 :=
    fun q hq s hs hw => spCst_zero s hs _ (hk s hs) q hq hw
  have c0 := sp_acc_chain (q := 0) (by omega) (hA · · 0 (by omega)) (hz 0 (by omega)) 25 (by omega) rfl
  have c1 := sp_acc_chain (q := 1) (by omega) (hA · · 1 (by omega)) (hz 1 (by omega)) 38 (by omega) rfl
  -- the hinted bits
  set jlo : ℕ := 2 ^ 40 * j2 ^^^ 2 ^ 49 * j3 with hjlo
  set jhi : ℕ := (2 ^ 21 * j4 ^^^ 2 ^ 24 * n0) ^^^ 2 ^ 56 * j1 with hjhi
  have hlo : jlo < 2 ^ 64 :=
    Nat.xor_lt_two_pow (by omega) (by omega)
  refine ⟨fun q => if q = 1 then 2 ^ 64 * jhi + jlo else 0, ?_, ?_, ?_⟩
  · intro s hs t ht h1 h2
    have hu := spUsed s hs t ht h1 h2
    by_cases hq : spCellQ t = 1
    · simp only [hq, ↓reduceIte]
      have hp : spCellR t < 40 ∨ (46 ≤ spCellR t ∧ spCellR t < 49) ∨ (56 ≤ spCellR t ∧ spCellR t < 85) := by
        unfold spCellQ at hq
        unfold spCellR
        omega
      rw [Nat.testBit_two_pow_mul_add jhi hlo]
      have a2 : j2 < 2 ^ 6 := by omega
      have a3 : j3 < 2 ^ 7 := by omega
      have a4 : j4 < 2 ^ 3 := by omega
      have a0 : n0 < 2 ^ 32 := b0
      have a1 : j1 < 2 ^ 8 := by omega
      by_cases hp64 : spCellR t < 64
      · rw [ite_eq_left hp64, hjlo, Nat.testBit_xor, testBit_shift_false a2 (by omega),
          testBit_shift_false a3 (by omega)]
        rfl
      · rw [ite_eq_right hp64, hjhi, Nat.testBit_xor, Nat.testBit_xor, testBit_shift_false a4 (by omega),
          testBit_shift_false a0 (by omega), testBit_shift_false a1 (by omega)]
        rfl
    · simp only [hq, ↓reduceIte, Nat.zero_testBit]
  · rw [hd0, c0, spCellN, show (if 0 = 1 then 2 ^ 64 * jhi + jlo else 0) = 0 by simp, Nat.xor_zero,
      ← xorL_range_skip _ 26 13 fun j h1 h2 => hz 0 (by omega) j (by omega) (spWrites_late j (by omega) h1)]
  · have m2 : word j2 0 * word (2 ^ 40) 0 = word (2 ^ 40 * j2) 0 := by
      rw [mul_comm]; exact spw_two_pow_mul (by omega)
    have m3 : word j3 0 * word (2 ^ 49) 0 = word (2 ^ 49 * j3) 0 := by
      rw [mul_comm]; exact spw_two_pow_mul (by omega)
    have m4 : word j4 0 * word (2 ^ 21) 0 = word (2 ^ 21 * j4) 0 := by
      rw [mul_comm]; exact spw_two_pow_mul (by omega)
    have m0 : word n0 0 * word (2 ^ 24) 0 = word (2 ^ 24 * n0) 0 := by
      rw [mul_comm]; exact spw_two_pow_mul (by omega)
    have m1 : word j1 0 * word (2 ^ 56) 0 = word (2 ^ 56 * j1) 0 := by
      rw [mul_comm]; exact spw_two_pow_mul (by omega)
    rw [hd1, c1, e1, e2, e3, e4, e0, m2, m3, m4, m0, m1, spw_add3, spy_mul, spCellN]
    simp only [Nat.reduceAdd, ↓reduceIte]
    rw [← wordN_add, sp_wordN_split jlo jhi hlo, add_assoc, add_assoc, spw_add, spw_add]
    simp only [Nat.xor_zero, Nat.zero_xor]
    rfl

/-! ## From the cells to the index and the FORS leaves -/

/-- Byte `t < 16` of a word: its limb `t / 8`'s byte `t mod 8`. -/
def spEB (w : E) (t : ℕ) : UInt8 := byteOf (w.limb (if t < 8 then 0 else 1)).lane (t % 8)

theorem spEB_wordN (n : ℕ) {t : ℕ} (ht : t < 16) : spEB (wordN n) t = UInt8.ofNat (n / 256 ^ t) := by
  apply UInt8.toNat_inj.mp
  unfold spEB
  rw [byteOf_toNat _ _ (Nat.mod_lt _ (by norm_num)), UInt8.toNat_ofNat']
  simp only [wordN, word]
  interval_cases t <;> simp <;> omega

theorem spU8 (N k : ℕ) : UInt8.ofNat (N / 256 ^ k) = UInt8.ofNat (N / 2 ^ (8 * k) % 256) := by
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mod_mod, show (256 : ℕ) ^ k = 2 ^ (8 * k) by
    rw [pow_mul]; norm_num]

/-- **The two cells of numbers spell the digest's bytes**. -/
theorem cellBytes_wordN_pair (N0 N1 : ℕ) :
    (cellBytes (wordN N0)) ++ (cellBytes (wordN N1)) = spDigestBytes N0 N1 := by
  have hc : ∀ w : E, cellBytes w = (List.range 16).map (spEB w) := fun w => rfl
  rw [hc, hc]
  rw [show spDigestBytes N0 N1 = (List.range 32).map (fun k =>
    UInt8.ofNat ((if k < 16 then N0 else N1) / 2 ^ (8 * (k % 16)) % 256)) from rfl]
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  by_cases hk : k < 16
  · rw [List.getElem_append_left (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range]
    rw [spEB_wordN _ hk, ite_eq_left hk, Nat.mod_eq_of_lt hk]
    exact spU8 N0 k
  · have h1' : k < 32 := by simpa using h2
    rw [List.getElem_append_right (by simpa using hk)]
    simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [spEB_wordN _ (by omega), ite_eq_right hk, show k % 16 = k - 16 by omega]
    exact spU8 N1 (k - 16)

/-- **The digest's cells give the windows' index and the FORS trees' leaves.** -/
theorem sp_md_cells (hs : Cmd.SatList rd ρ sphincsRef) (hr : ImageReader rd)
    (hb : ByteBits rd (ρ .bb)) :
    spMdOf ((cellBytes (ρ (.d 0))) ++ (cellBytes (ρ (.d 1)))) = (spIndexOf ρ, spIndicesOf ρ) := by
  obtain ⟨J, hJ, h0, h1⟩ := sp_digest_cells hs hr hb
  rw [h0, h1, cellBytes_wordN_pair, spIndicesOf_eq]
  exact sp_md_nat (sp_kv_lt hs) hJ _ _ rfl rfl

end
end LeanVM.Guest.B1.Sig
