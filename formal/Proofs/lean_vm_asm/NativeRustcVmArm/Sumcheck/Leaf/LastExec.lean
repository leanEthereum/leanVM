module

public import NativeRustcVmArm.Sumcheck.Leaf.Lane
public meta import NativeRustcVmArm.Sumcheck.Leaf.Lane

/-! Certificates for the unrolled last rate block. A step tests the word, loads it or
produces zero, then goes to the next XOR. The test following a lane's XOR is the next
lane's test, so its certificate records the previous lane's store. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings

@[expose] public section

structure Block where
  code : List Directive
  pos : Nat

structure LastCode where
  test : Block
  check : Block
  read : Block
  zero : Block
  join : Block
  zeroLabel : Label
  joinLabel : Label

/-- The gate, range check, unaligned read, zero, and continuation of each lane. -/
def lastCode (i : Fin 17) : LastCode :=
  (#[
    ⟨⟨b13, b13Offset⟩, ⟨b14, b14Offset⟩, ⟨b15, b15Offset⟩, ⟨b16, b16Offset⟩, ⟨b17, b17Offset⟩, label_12, label_13⟩,
    ⟨⟨b17, b17Offset⟩, ⟨b18, b18Offset⟩, ⟨b19, b19Offset⟩, ⟨b20, b20Offset⟩, ⟨b21, b21Offset⟩, label_16, label_17⟩,
    ⟨⟨b21, b21Offset⟩, ⟨b22, b22Offset⟩, ⟨b23, b23Offset⟩, ⟨b24, b24Offset⟩, ⟨b25, b25Offset⟩, label_20, label_21⟩,
    ⟨⟨b25, b25Offset⟩, ⟨b26, b26Offset⟩, ⟨b27, b27Offset⟩, ⟨b28, b28Offset⟩, ⟨b29, b29Offset⟩, label_24, label_25⟩,
    ⟨⟨b29, b29Offset⟩, ⟨b30, b30Offset⟩, ⟨b31, b31Offset⟩, ⟨b32, b32Offset⟩, ⟨b33, b33Offset⟩, label_28, label_29⟩,
    ⟨⟨b33, b33Offset⟩, ⟨b34, b34Offset⟩, ⟨b35, b35Offset⟩, ⟨b36, b36Offset⟩, ⟨b37, b37Offset⟩, label_32, label_33⟩,
    ⟨⟨b37, b37Offset⟩, ⟨b38, b38Offset⟩, ⟨b39, b39Offset⟩, ⟨b40, b40Offset⟩, ⟨b41, b41Offset⟩, label_36, label_37⟩,
    ⟨⟨b41, b41Offset⟩, ⟨b42, b42Offset⟩, ⟨b43, b43Offset⟩, ⟨b44, b44Offset⟩, ⟨b45, b45Offset⟩, label_40, label_41⟩,
    ⟨⟨b45, b45Offset⟩, ⟨b46, b46Offset⟩, ⟨b47, b47Offset⟩, ⟨b48, b48Offset⟩, ⟨b49, b49Offset⟩, label_44, label_45⟩,
    ⟨⟨b49, b49Offset⟩, ⟨b50, b50Offset⟩, ⟨b51, b51Offset⟩, ⟨b52, b52Offset⟩, ⟨b53, b53Offset⟩, label_48, label_49⟩,
    ⟨⟨b53, b53Offset⟩, ⟨b54, b54Offset⟩, ⟨b55, b55Offset⟩, ⟨b56, b56Offset⟩, ⟨b57, b57Offset⟩, label_52, label_53⟩,
    ⟨⟨b57, b57Offset⟩, ⟨b58, b58Offset⟩, ⟨b59, b59Offset⟩, ⟨b60, b60Offset⟩, ⟨b61, b61Offset⟩, label_56, label_57⟩,
    ⟨⟨b61, b61Offset⟩, ⟨b62, b62Offset⟩, ⟨b63, b63Offset⟩, ⟨b64, b64Offset⟩, ⟨b65, b65Offset⟩, label_60, label_61⟩,
    ⟨⟨b65, b65Offset⟩, ⟨b66, b66Offset⟩, ⟨b67, b67Offset⟩, ⟨b68, b68Offset⟩, ⟨b69, b69Offset⟩, label_64, label_65⟩,
    ⟨⟨b69, b69Offset⟩, ⟨b70, b70Offset⟩, ⟨b71, b71Offset⟩, ⟨b72, b72Offset⟩, ⟨b73, b73Offset⟩, label_68, label_69⟩,
    ⟨⟨b73, b73Offset⟩, ⟨b74, b74Offset⟩, ⟨b75, b75Offset⟩, ⟨b76, b76Offset⟩, ⟨b77, b77Offset⟩, label_72, label_73⟩,
    ⟨⟨b77, b77Offset⟩, ⟨b78, b78Offset⟩, ⟨b79, b79Offset⟩, ⟨b80, b80Offset⟩, ⟨b81, b81Offset⟩, label_76, label_77⟩
  ] : Array LastCode)[i.val]'(by simp)

def lastIndex (i : Nat) : Sym := if i = 0 then .reg .X25 else .bin .add .W64 (.reg .X25) (.lit i)
def lastDelta (i : Nat) : Sym := .un (.ubfm 61 60) .W64
  (if i = 0 then .bin .sub .W64 (.reg .X25) (.reg .X24) else .reg .X10)
def lastAddr : Sym := .bin .add .W64 (.reg .X8) (.reg .X9)
def lastValueReg (i : Nat) : XReg := if i = 16 then .X8 else .X9
def lastKept : List XReg := [.X20, .X21, .X24, .X25, .X26, .X29]

structure LastCert (i : Fin 17) : Prop where
  test : exec (lastCode i).test.code frameS = some (after (lastCode i).test.code frameS,
    .cond (skipWord (lastIndex i.val)) (lastCode i).zeroLabel)
  check : exec (lastCode i).check.code frameS = some (after (lastCode i).check.code frameS,
    .cond (skipOffset (lastDelta i.val)) (lastCode i).zeroLabel)
  read : exec (lastCode i).read.code (reader lastAddr) = some
    (after (lastCode i).read.code (reader lastAddr), .jump (lastCode i).joinLabel)
  zero : exec (lastCode i).zero.code frameS = some (after (lastCode i).zero.code frameS, .fall)
  afterTest : (lastCode i).test.pos + (lastCode i).test.code.length = (lastCode i).check.pos
  afterCheck : (lastCode i).check.pos + (lastCode i).check.code.length = (lastCode i).read.pos
  afterZero : (lastCode i).zero.pos + (lastCode i).zero.code.length = (lastCode i).join.pos
  testOk : MidOk slots (after (lastCode i).test.code frameS) = true
  testKeep : Keep (after (lastCode i).test.code frameS) lastKept
  testStart : (after (lastCode i).test.code frameS).reg .X8 =
    some (if i.val = 0 then .bin .add .W64 (.reg .X23) (.reg .X9) else .reg .X8)
  testDelta : i.val ≠ 0 → (after (lastCode i).test.code frameS).reg .X10 =
    some (.bin .sub .W64 (lastIndex i.val) (.reg .X24))
  testMem0 : i.val = 0 → (after (lastCode i).test.code frameS).mem = []
  testStore : i.val ≠ 0 → ∀ t < 8, findWrite 0 (56 + 8 * (i.val - 1) + t)
    (after (lastCode i).test.code frameS).mem = some (laneValue (i.val - 1) (.reg .X9), t)
  testMem : i.val ≠ 0 → ∀ w ∈ (after (lastCode i).test.code frameS).mem,
    w.r = 0 ∧ 56 + 8 * (i.val - 1) ≤ w.off ∧ w.off + w.n ≤ 56 + 8 * (i.val - 1) + 8
  checkOk : MidOk slots (after (lastCode i).check.code frameS) = true
  checkKeep : Keep (after (lastCode i).check.code frameS) (.X8 :: lastKept)
  checkMem : (after (lastCode i).check.code frameS).mem = []
  checkX9 : (after (lastCode i).check.code frameS).reg .X9 = some (lastDelta i.val)
  readKeep : Keep (after (lastCode i).read.code (reader lastAddr))
    (if i.val = 16 then lastKept else .X8 :: lastKept)
  readMem : (after (lastCode i).read.code (reader lastAddr)).mem = []
  readFrame : keeps (reader lastAddr) (after (lastCode i).read.code (reader lastAddr)) = true
  readWord : (after (lastCode i).read.code (reader lastAddr)).reg (lastValueReg i.val) = some (le8 0 0)
  zeroOk : MidOk slots (after (lastCode i).zero.code frameS) = true
  zeroKeep : Keep (after (lastCode i).zero.code frameS)
    (if i.val = 16 then lastKept else .X8 :: lastKept)
  zeroMem : (after (lastCode i).zero.code frameS).mem = []
  zeroWord : (after (lastCode i).zero.code frameS).reg (lastValueReg i.val) = some (.lit 0)

end

public section

/-- The executor checks the same contract against each of the 17 compiled lane paths. -/
theorem lastCert (i : Fin 17) : LastCert i := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> constructor <;> native_decide +revert

/-- The four blocks and two targets of a lane are in the placed function. -/
theorem lastPlaced (i : Fin 17) :
    (lastCode i).test.code.IsInfixAt code (lastCode i).test.pos ∧
    (lastCode i).check.code.IsInfixAt code (lastCode i).check.pos ∧
    (lastCode i).read.code.IsInfixAt code (lastCode i).read.pos ∧
    (lastCode i).zero.code.IsInfixAt code (lastCode i).zero.pos ∧
    NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code[(lastCode i).zero.pos]? =
      some (⸨dir| ❰(lastCode i).zeroLabel❱: ⸩) ∧
    NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code[(lastCode i).join.pos]? =
      some (⸨dir| ❰(lastCode i).joinLabel❱: ⸩) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · exact ⟨b13_in_code, b14_in_code, b15_in_code, b16_in_code, label_12_at, label_13_at⟩
  · exact ⟨b17_in_code, b18_in_code, b19_in_code, b20_in_code, label_16_at, label_17_at⟩
  · exact ⟨b21_in_code, b22_in_code, b23_in_code, b24_in_code, label_20_at, label_21_at⟩
  · exact ⟨b25_in_code, b26_in_code, b27_in_code, b28_in_code, label_24_at, label_25_at⟩
  · exact ⟨b29_in_code, b30_in_code, b31_in_code, b32_in_code, label_28_at, label_29_at⟩
  · exact ⟨b33_in_code, b34_in_code, b35_in_code, b36_in_code, label_32_at, label_33_at⟩
  · exact ⟨b37_in_code, b38_in_code, b39_in_code, b40_in_code, label_36_at, label_37_at⟩
  · exact ⟨b41_in_code, b42_in_code, b43_in_code, b44_in_code, label_40_at, label_41_at⟩
  · exact ⟨b45_in_code, b46_in_code, b47_in_code, b48_in_code, label_44_at, label_45_at⟩
  · exact ⟨b49_in_code, b50_in_code, b51_in_code, b52_in_code, label_48_at, label_49_at⟩
  · exact ⟨b53_in_code, b54_in_code, b55_in_code, b56_in_code, label_52_at, label_53_at⟩
  · exact ⟨b57_in_code, b58_in_code, b59_in_code, b60_in_code, label_56_at, label_57_at⟩
  · exact ⟨b61_in_code, b62_in_code, b63_in_code, b64_in_code, label_60_at, label_61_at⟩
  · exact ⟨b65_in_code, b66_in_code, b67_in_code, b68_in_code, label_64_at, label_65_at⟩
  · exact ⟨b69_in_code, b70_in_code, b71_in_code, b72_in_code, label_68_at, label_69_at⟩
  · exact ⟨b73_in_code, b74_in_code, b75_in_code, b76_in_code, label_72_at, label_73_at⟩
  · exact ⟨b77_in_code, b78_in_code, b79_in_code, b80_in_code, label_76_at, label_77_at⟩

/-- Consecutive certificates meet at the next gate, or the final XOR. -/
theorem lastNext (i : Fin 17) (h : i.val < 16) :
    (lastCode i).join.pos = (lastCode ⟨i.val + 1, by omega⟩).test.pos := by
  obtain ⟨i, hi⟩ := i
  change i < 16 at h
  interval_cases i <;> rfl

theorem lastNonempty (i : Fin 17) :
    (lastCode i).test.code ≠ [] ∧ (lastCode i).check.code ≠ [] ∧
      (lastCode i).read.code ≠ [] ∧ (lastCode i).zero.code ≠ [] := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> native_decide +revert

theorem lastFinal : (lastCode ⟨16, by decide⟩).join.pos = b81Offset := rfl

theorem exit_b81 : exec b81 frameS = some (after b81 frameS,
    .jump NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_148) := by
  native_decide

theorem ok_b81 : MidOk slots (after b81 frameS) = true ∧
    (∀ w ∈ (after b81 frameS).mem, w.r = 0 ∧ 184 ≤ w.off ∧ w.off + w.n ≤ 192) ∧
    (∀ t < 8, findWrite 0 (184 + t) (after b81 frameS).mem = some (laneValue 16 (.reg .X8), t)) ∧
    Keep (after b81 frameS) lastKept := by native_decide

end
end NativeRustcVmArm.Sumcheck.Leaf
