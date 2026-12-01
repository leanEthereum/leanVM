module

public import X86Bridge.PinChildReplayRel
public import X86.Pilot.NewCall0CHs

/-!
# C2, sizes: `layout::sizes` in the x86 model is `formal/`'s

`NewCall0CModel.sizes bl lm rows` (`none` off its checks) and `Replay.sizes` (the Rust's error off them) agree on the
six announced row counts (`sizes_agr`): both fail, or both return the same `log_memory`, `log_bytecode - BUS_BITS`,
`stack_log` and heights, the Keccak table's height being `formal/`'s `keccak.log_steps` (`SzRel`). The model's
`log2_ceil` is `formal/`'s below `2 ^ 128` (`lc_eq`), its power-of-two test `log2_strict`'s (`log2Strict_x`).
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.FvEntry.Replay

/-! ## `log2_strict` and `log2_ceil` -/

theorem testBit_top {m k : ℕ} (h1 : 2 ^ k ≤ m) (h2 : m < 2 ^ (k + 1)) : m.testBit k = true := by
  have hd : m / 2 ^ k = 1 := by
    rw [Nat.pow_succ] at h2
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, hd]
  rfl

theorem log2Strict_two_pow (n : ℕ) : log2Strict (2 ^ n) = some n := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hand : 2 ^ n &&& (2 ^ n - 1) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
    simp only [Nat.zero_testBit, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    by_cases h : n = i <;> simp [h]
  have hbl : bitLength (2 ^ n) = n + 1 := by
    simp [bitLength, Nat.log2_two_pow]
  simp [log2Strict, hpos, hand, hbl]

/-- **`log2_strict` is the model's test**: a nonzero power of two's `log2`, else nothing. -/
theorem log2Strict_x (n : ℕ) :
    log2Strict n = if n ≠ 0 ∧ 2 ^ Nat.log2 n = n then some (Nat.log2 n) else none := by
  by_cases h : n ≠ 0 ∧ 2 ^ Nat.log2 n = n
  · rw [ite_eq_left h]
    have e := log2Strict_two_pow (Nat.log2 n)
    rwa [h.2] at e
  · rw [ite_eq_right h]
    unfold log2Strict
    refine ite_eq_right fun ⟨hp, hand⟩ => h ⟨by omega, ?_⟩
    have hl := Nat.log2_self_le (show n ≠ 0 by omega)
    have hu := Nat.lt_log2_self (n := n)
    refine Nat.le_antisymm hl (Nat.not_lt.mp fun hlt => ?_)
    have t1 := testBit_top hl hu
    have t2 := testBit_top (m := n - 1) (k := Nat.log2 n) (by omega) (by omega)
    have t3 : (n &&& (n - 1)).testBit (Nat.log2 n) = true := by rw [Nat.testBit_and, t1, t2]; rfl
    rw [hand, Nat.zero_testBit] at t3
    exact Bool.false_ne_true t3

/-- **The model's `log2_ceil` is `formal/`'s** below `2 ^ 128`. -/
theorem lc_eq {v : ℕ} (hv : v ≤ 2 ^ 128) : X86.Pilot.NewCall0CModel.lc v = log2Ceil v := by
  unfold X86.Pilot.NewCall0CModel.lc X86.Pilot.RVKc.log2Ceil X86.Pilot.RVKc.bitLen log2Ceil bitLength
  rw [X86.Pilot.NewCall0CCuts.bitLenF_eq 128 (v - 1) (by omega)]

theorem log2Ceil_le {x k : ℕ} (h : x ≤ 2 ^ k) : log2Ceil x ≤ k := by
  unfold log2Ceil bitLength
  split
  · exact Nat.zero_le _
  · rename_i h0
    exact Nat.succ_le_of_lt ((Nat.log2_lt h0).mpr (by omega))

/-! ## `sizes` -/

/-- **The model's sizes are `formal/`'s**: `log_memory`, `log_bytecode`, `stack_log`, the heights, and the Keccak
table's height `formal/`'s `keccak.log_steps`. -/
structure SzRel (s : X86.Pilot.NewCall0CModel.Sz) (sz : Sizes) : Prop where
  lm : s.lm = sz.logMemory
  lb : s.lb = sz.logBytecode
  sl : s.sl = sz.stackLog
  hs : s.hs = sz.tableLogHeights
  ks : sz.keccakLogSteps = s.hs.getD 5 0

theorem stackedWidths_eq : stackedWidths = [13, 13, 7, 14, 14, 28] := by decide +kernel

theorem tableLogFloors_eq : tableLogFloors = [0, 0, 0, 0, 0, 9] := by decide +kernel

theorem qkeccakSlotBits_eq : qkeccakSlotBits = 6 := by decide +kernel

/-- **C2, `layout::sizes`**: on the six announced row counts, the model and `formal/` agree. -/
theorem sizes_agr (bl lm r0 r1 r2 r3 r4 r5 : ℕ) :
    Agr (fun s sz => SzRel s sz ∧ s.lm = lm) (X86.Pilot.NewCall0CModel.sizes bl lm [r0, r1, r2, r3, r4, r5])
      (LeanVM.FvEntry.Replay.sizes bl lm [r0, r1, r2, r3, r4, r5]) := by
  unfold X86.Pilot.NewCall0CModel.sizes LeanVM.FvEntry.Replay.sizes
  rw [log2Strict_x]
  by_cases hp : bl ≠ 0 ∧ 2 ^ Nat.log2 bl = bl
  · rw [ite_eq_right (not_not_intro hp), ite_eq_left hp]
    simp only [busBits, Nat.reduceAdd]
    by_cases hr : 1 ≤ lm ∧ lm ≤ 30 ∧ ([r0, r1, r2, r3, r4, r5].all fun x => decide (x ≤ 2 ^ 30)) = true ∧
        4 ≤ bl.log2 ∧ bl.log2 ≤ 34
    · rw [ite_eq_right (not_not_intro hr)]
      simp only [hr, and_self, ↓reduceIte]
      obtain ⟨_, _, hall, _, hl34⟩ := hr
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hall
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := hall
      have lt : ∀ {r : ℕ}, r ≤ 2 ^ 30 → X86.Pilot.NewCall0CModel.lc r = log2Ceil r ∧ log2Ceil r ≤ 30 :=
        fun hr => ⟨lc_eq (Nat.le_trans hr (Nat.pow_le_pow_right (by decide) (by decide))), log2Ceil_le hr⟩
      obtain ⟨e0, l0⟩ := lt b0
      obtain ⟨e1, l1⟩ := lt b1
      obtain ⟨e2, l2⟩ := lt b2
      obtain ⟨e3, l3⟩ := lt b3
      obtain ⟨e4, l4⟩ := lt b4
      obtain ⟨e5, l5⟩ := lt b5
      simp only [X86.Pilot.NewCall0CModel.floors, X86.Pilot.NewCall0CModel.stackedW, tableLogFloors_eq,
        stackedWidths_eq, qkeccakSlotBits_eq, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
        List.zipWith_cons_cons, List.zipWith_nil_left, e0, e1, e2, e3, e4, e5]
      refine ⟨⟨rfl, rfl, ?_, rfl, rfl⟩, rfl⟩
      show max 16 (X86.Pilot.NewCall0CModel.lc _) = max 16 (log2Ceil _)
      have p : ∀ {a : ℕ}, a ≤ 30 → 2 ^ a ≤ 2 ^ 30 := fun h => Nat.pow_le_pow_right (by decide) h
      have q0 := p (show max (log2Ceil r0) 0 ≤ 30 by omega)
      have q1 := p (show max (log2Ceil r1) 0 ≤ 30 by omega)
      have q2 := p (show max (log2Ceil r2) 0 ≤ 30 by omega)
      have q3 := p (show max (log2Ceil r3) 0 ≤ 30 by omega)
      have q4 := p (show max (log2Ceil r4) 0 ≤ 30 by omega)
      have q5 := p (show max (log2Ceil r5) 9 ≤ 30 by omega)
      have qm := p (show lm ≤ 30 by omega)
      have qb := p (show bl.log2 - 4 ≤ 30 by omega)
      have q6 : 2 ^ (max (log2Ceil r5) 9 + 6) ≤ 2 ^ 36 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [lc_eq]
      · rfl
      · simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons, List.sum_nil]
        omega
    · rw [ite_eq_left (show ¬ _ from hr)]
      simp only [hr, ↓reduceIte]
      trivial
  · simp only [hp, not_false_eq_true, ↓reduceIte]
    trivial

end X86Bridge.Pin

end
