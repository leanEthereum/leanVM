module

public import NativeVm.Math.Keccak.Facts

/-!
# The first Keccak claim and the word-window loops
-/

@[expose] public section

namespace NativeVm.Math.Keccak

open NativeVm.Model LeanVM.Parameters LeanVM.Protocol.Verifier

theorem windowPrefix_succ (row : Array EW) (base outBit n : Nat) (scale : EW) :
    windowPrefix row base outBit (n + 1) scale =
      (windowPrefix row base outBit n scale).modify (base + n)
        (· + scale * EW.ofNat (2 ^ (outBit + n))) := by
  simp only [windowPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem addWindows_append (row : Array EW) (a b : List Window) (base : Window → Nat)
    (scale : Window → EW) :
    addWindows row (a ++ b) base scale = addWindows (addWindows row a base scale) b base scale :=
  List.foldl_append

theorem wordsPrefix_succ (row : Array EW) (n : Nat) (windows : Nat → List Window)
    (base : Window → Nat) (scale : Nat → Window → EW) :
    wordsPrefix row (n + 1) windows base scale =
      addWindows (wordsPrefix row n windows base scale) (windows n) base (scale n) := by
  simp only [wordsPrefix, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem windowPrefix_size (row : Array EW) (base outBit n : Nat) (scale : EW) :
    (windowPrefix row base outBit n scale).size = row.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [windowPrefix_succ, Array.size_modify, ih]

theorem addWindows_size (row : Array EW) (windows : List Window) (base : Window → Nat)
    (scale : Window → EW) : (addWindows row windows base scale).size = row.size := by
  induction windows generalizing row with
  | nil => rfl
  | cons win wins ih =>
    rw [addWindows, List.foldl_cons]
    exact (ih _).trans (windowPrefix_size ..)

theorem wordsPrefix_size (row : Array EW) (n : Nat) (windows : Nat → List Window)
    (base : Window → Nat) (scale : Nat → Window → EW) :
    (wordsPrefix row n windows base scale).size = row.size := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wordsPrefix_succ, addWindows_size, ih]

theorem windowPrefix_getD (row : Array EW) (base outBit n : Nat) (scale : EW) {i : Nat}
    (hi : i < row.size) :
    (windowPrefix row base outBit n scale).getD i 0 =
      if base ≤ i ∧ i < base + n then row.getD i 0 + scale * EW.ofNat (2 ^ (outBit + (i - base)))
      else row.getD i 0 := by
  induction n with
  | zero =>
    have hn : ¬ (base ≤ i ∧ i < base + 0) := by omega
    simp only [hn, ↓reduceIte]
    rfl
  | succ n ih =>
    rw [windowPrefix_succ]
    by_cases h : base + n = i
    · have hrow : i < (windowPrefix row base outBit n scale).size := by
        rwa [windowPrefix_size]
      have hentry : ((windowPrefix row base outBit n scale).modify (base + n)
          (· + scale * EW.ofNat (2 ^ (outBit + n)))).getD i 0 =
          (windowPrefix row base outBit n scale).getD i 0 + scale * EW.ofNat (2 ^ (outBit + n)) := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem_modify_self, h, hrow]
      have hn : ¬ (base ≤ i ∧ i < base + n) := by omega
      have hn' : base ≤ i ∧ i < base + (n + 1) := by omega
      rw [hentry, ih, ite_eq_right hn, ite_eq_left hn', show i - base = n by omega]
    · have hentry : ((windowPrefix row base outBit n scale).modify (base + n)
          (· + scale * EW.ofNat (2 ^ (outBit + n)))).getD i 0 =
          (windowPrefix row base outBit n scale).getD i 0 := by
        simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, h]
      have htest : (base ≤ i ∧ i < base + n) ↔ (base ≤ i ∧ i < base + (n + 1)) := by omega
      rw [hentry, ih]
      by_cases hp : base ≤ i ∧ i < base + n
      · rw [ite_eq_left hp, ite_eq_left (htest.mp hp)]
      · rw [ite_eq_right hp, ite_eq_right (mt htest.mpr hp)]

theorem outputWindows_fit :
    ∀ w < keccakOutputWords, ∀ win ∈ outputWordWindows w,
      win.slot < 25 ∧ win.fromBit + win.len ≤ 64 ∧ win.toBit + win.len ≤ 64 := by
  decide +kernel

theorem inputWindows_fit :
    ∀ v < keccakInputWords, ∀ win ∈ inputWordWindows v,
      win.slot < 64 ∧ win.fromBit + win.len ≤ 64 ∧ win.toBit + win.len ≤ 64 := by
  decide +kernel

/-- The small monomials used by `add_window` fit in a word. -/
theorem ofK_shift_eq_ofNat {z : Nat} (hz : z < 64) :
    EW.ofK ((1 : UInt64) <<< z.toUInt64) = EW.ofNat (2 ^ z) := by
  have h : (1 : UInt64) <<< z.toUInt64 = (2 ^ z).toUInt64 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (show z < 2 ^ 64 by omega), Nat.mod_eq_of_lt hz]
    simp [Nat.shiftLeft_eq]
  rw [h]
  rfl

theorem keccakOutputWeights_wordsPrefix (words : Array EW) :
    Model.keccakOutputWeights words =
      wordsPrefix (Array.replicate keccakBits 0) keccakOutputWords outputWordWindows
        (fun win ↦ 64 * win.slot + win.fromBit) (fun w _ ↦ words.getD w 0) := rfl

theorem keccakInputSliceWeights_wordsPrefix (rho slots : Array EW) :
    Model.keccakInputSliceWeights rho slots =
      wordsPrefix (Array.replicate 64 0) keccakInputWords inputWordWindows (·.fromBit)
        (fun v win ↦ rho.getD v 0 * slots.getD win.slot 0) := rfl

theorem keccakOutputWeights_size (words : Array EW) :
    (Model.keccakOutputWeights words).size = 1600 := by
  rw [keccakOutputWeights_wordsPrefix, wordsPrefix_size, Array.size_replicate]
  rfl

theorem keccakInputSliceWeights_size (rho slots : Array EW) :
    (Model.keccakInputSliceWeights rho slots).size = 64 := by
  rw [keccakInputSliceWeights_wordsPrefix, wordsPrefix_size, Array.size_replicate]

theorem kfc_weights (inst segment : Array EW) (output : Array EW × EW) (committed : EW) :
    (keccakFirstClaim inst segment output committed).weights = output.1 := rfl

theorem kfc_value (inst segment : Array EW) (output : Array EW × EW) (committed : EW) :
    (keccakFirstClaim inst segment output committed).value =
      committed + (eqKernel segment).getD (keccakSegments - 1) 0 * output.2 := rfl

theorem kfc_point (inst segment : Array EW) (output : Array EW × EW) (committed : EW) :
    (keccakFirstClaim inst segment output committed).point = inst.extract 4 inst.size ++ segment := rfl

theorem kfc_point_size (inst segment : Array EW) (output : Array EW × EW) (committed : EW) :
    (keccakFirstClaim inst segment output committed).point.size = inst.size - 4 + segment.size := by
  rw [kfc_point, Array.size_append, Array.size_extract, Nat.min_self]

end NativeVm.Math.Keccak
