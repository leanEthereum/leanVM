module

public import NativeRustcVmArm.KeccakGkr.KeccakOpen.Exec
public import NativeRustcVmArm.KeccakGkr.Common
public import NativeRustcVm.KeccakGkr.Open

namespace NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows

open NativeRustcArm NativeRustcArm.Sym NativeVm.Model NativeRustcVm
open NativeRustcVm.KeccakGkr (off)
open NativeVm.Math.Keccak LeanVM.Protocol.Verifier

@[expose] public section

abbrev firstWin (v : Nat) : Window := (inputWordWindows v).getD 0 default
abbrev secondWin (v : Nat) : Window := (inputWordWindows v).getD 1 default
/-- The input words whose run of value bytes meets two lanes, so has a second window: the value
words of bytes `42…49`, `50…57`, `62…69`, `70…77` and `78…81` (`shapes`). -/
abbrev splitWord (v : Nat) : Prop := v ∈ [15, 16, 18, 19, 20]
abbrev recordAddr [Labels] (v : Nat) : BitVec 64 := off inputWindowsAddr (64 * v)

abbrev scale (gamma : EW) (iw weights : Array EW) (v : Nat) (win : Window) : EW :=
  (gamma * iw.getD v 0) * weights.getD win.slot 0

abbrev wordPrefix (gamma : EW) (iw weights row : Array EW) (v : Nat) : Array EW :=
  wordsPrefix row v inputWordWindows (·.fromBit) (scale gamma iw weights)

abbrev window (row : Array EW) (win : Window) (factor : EW) : Array EW :=
  windowPrefix row win.fromBit win.toBit win.len factor

end

public section

theorem wordCount : keccakInputWords = 27 := rfl

private theorem shapes : ∀ v : Fin 27,
    inputWordWindows v = if splitWord v then [firstWin v, secondWin v] else [firstWin v] := by
  native_decide

theorem first_fits {v : Nat} (hv : v < 27) :
    (firstWin v).slot < 64 ∧ 0 < (firstWin v).len ∧
      (firstWin v).fromBit + (firstWin v).len ≤ 64 ∧ (firstWin v).toBit + (firstWin v).len ≤ 64 := by
  have h : ∀ v : Fin 27, (firstWin v).slot < 64 ∧ 0 < (firstWin v).len ∧
      (firstWin v).fromBit + (firstWin v).len ≤ 64 ∧ (firstWin v).toBit + (firstWin v).len ≤ 64 := by
    native_decide
  exact h ⟨v, hv⟩

theorem second_fits {v : Nat} (hv : v < 27) (hs : splitWord v) :
    (secondWin v).slot < 64 ∧ 0 < (secondWin v).len ∧ (secondWin v).fromBit = 0 ∧
      (secondWin v).toBit + (secondWin v).len ≤ 64 := by
  have h : ∀ v : Fin 27, splitWord v → (secondWin v).slot < 64 ∧ 0 < (secondWin v).len ∧
      (secondWin v).fromBit = 0 ∧ (secondWin v).toBit + (secondWin v).len ≤ 64 := by native_decide
  exact h ⟨v, hv⟩ hs

theorem prefix_succ (gamma : EW) (iw weights row : Array EW) {v : Nat} (hv : v < 27) :
    wordPrefix gamma iw weights row (v + 1) =
      let lo := window (wordPrefix gamma iw weights row v) (firstWin v) (scale gamma iw weights v (firstWin v))
      if splitWord v then window lo (secondWin v) (scale gamma iw weights v (secondWin v)) else lo := by
  have hshape : inputWordWindows v = _ := shapes ⟨v, hv⟩
  rw [wordPrefix, wordsPrefix_succ, hshape]
  split <;> rfl

private def record (v : Nat) : List UInt64 :=
  Data.windowWords (firstWin v) ++ Data.windowWords (secondWin v)

private theorem tableWords : Data.keccakInputWindows.length = 216 := by native_decide

theorem tableBytes : (Data.Item.bytes .keccakInputWindows).length = 1728 := by native_decide

private theorem record_exact : ∀ (v : Fin 27) (j : Fin 8),
    Data.keccakInputWindows.getD (8 * v.val + j.val) 0 = (record v).getD j 0 := by
  native_decide

private theorem record_word [Labels] {d : DataMem} {v j : Nat} (hv : v < 27) (hj : j < 8)
    (h : NativeRustcVm.BytesAt d inputWindowsAddr (Data.Item.bytes .keccakInputWindows)) :
    WordAt d (off (recordAddr v) (8 * j)) ((record v).getD j 0) := by
  have hj' : 8 * v + j < Data.keccakInputWindows.length := by rw [tableWords]; omega
  have hw : WordsAt d inputWindowsAddr Data.keccakInputWindows := h
  have he := hw.getElem hj'
  have heq := record_exact ⟨v, hv⟩ ⟨j, hj⟩
  change Data.keccakInputWindows.getD (8 * v + j) 0 = _ at heq
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at heq
  rw [heq] at he
  rwa [show 8 * (8 * v + j) = 64 * v + 8 * j by omega, ← addr_add_add] at he

/-- The first window descriptor's four words. -/
theorem record_first [Labels] {d : DataMem} {v : Nat} (hv : v < 27)
    (h : NativeRustcVm.BytesAt d inputWindowsAddr (Data.Item.bytes .keccakInputWindows)) :
    WordAt d (recordAddr v) (firstWin v).slot.toUInt64 ∧
    WordAt d (off (recordAddr v) 8) (firstWin v).fromBit.toUInt64 ∧
    WordAt d (off (recordAddr v) 16) (firstWin v).len.toUInt64 ∧
    WordAt d (off (recordAddr v) 24) (firstWin v).toBit.toUInt64 :=
  ⟨by simpa only [Nat.mul_zero, off, addr_add_zero, record, Data.windowWords, List.cons_append,
      List.getD_cons_zero] using record_word hv (j := 0) (by native_decide) h,
    record_word hv (j := 1) (by native_decide) h, record_word hv (j := 2) (by native_decide) h,
    record_word hv (j := 3) (by native_decide) h⟩

/-- The second descriptor is read only for the two words that straddle lanes. -/
theorem record_second [Labels] {d : DataMem} {v : Nat} (hv : v < 27)
    (h : NativeRustcVm.BytesAt d inputWindowsAddr (Data.Item.bytes .keccakInputWindows)) :
    WordAt d (off (recordAddr v) 32) (secondWin v).slot.toUInt64 ∧
    WordAt d (off (recordAddr v) 48) (secondWin v).len.toUInt64 ∧
    WordAt d (off (recordAddr v) 56) (secondWin v).toBit.toUInt64 :=
  ⟨record_word hv (j := 4) (by native_decide) h, record_word hv (j := 6) (by native_decide) h,
    record_word hv (j := 7) (by native_decide) h⟩

/-- The words without a second window are the set bits of rustc's mask `0x7E27FFF`. -/
theorem mask_second {v : Nat} (hv : v < 27) :
    (BitVec.setWidth 32 ((132284415#64).ushiftRight ((BitVec.ofNat 64 v).toNat % RegWidth.W64.bits))).getLsbD 0 =
      true ↔ ¬ splitWord v := by
  have h : ∀ v : Fin 27,
      (BitVec.setWidth 32 ((132284415#64).ushiftRight ((BitVec.ofNat 64 v.val).toNat % RegWidth.W64.bits))).getLsbD 0 =
        true ↔ ¬ splitWord v := by
    native_decide
  exact h ⟨v, hv⟩

end

end NativeRustcVmArm.KeccakGkr.KeccakOpen.Windows
