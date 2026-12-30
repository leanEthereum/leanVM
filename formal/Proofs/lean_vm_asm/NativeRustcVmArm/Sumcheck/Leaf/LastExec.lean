module

public import NativeRustcVmArm.Sumcheck.Leaf.Lane

/-! Certificates for the unrolled last rate block. A lane checks its word's offset, reads the word and
XORs it into the lane, or XORs zero; then it tests the next lane's index against the leaf's words. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings

@[expose] public section

structure Block where
  code : List Directive
  pos : Nat

def lastCheck (i : Fin 17) : Block :=
  (#[
    ⟨b14, b14Offset⟩,
    ⟨b18, b18Offset⟩,
    ⟨b22, b22Offset⟩,
    ⟨b26, b26Offset⟩,
    ⟨b30, b30Offset⟩,
    ⟨b34, b34Offset⟩,
    ⟨b38, b38Offset⟩,
    ⟨b42, b42Offset⟩,
    ⟨b46, b46Offset⟩,
    ⟨b50, b50Offset⟩,
    ⟨b54, b54Offset⟩,
    ⟨b58, b58Offset⟩,
    ⟨b62, b62Offset⟩,
    ⟨b66, b66Offset⟩,
    ⟨b70, b70Offset⟩,
    ⟨b74, b74Offset⟩,
    ⟨b78, b78Offset⟩
  ] : Array Block)[i.val]'(by simp)

def lastZero (i : Fin 17) : Block :=
  (#[
    ⟨b17, b17Offset⟩,
    ⟨b21, b21Offset⟩,
    ⟨b25, b25Offset⟩,
    ⟨b29, b29Offset⟩,
    ⟨b33, b33Offset⟩,
    ⟨b37, b37Offset⟩,
    ⟨b41, b41Offset⟩,
    ⟨b45, b45Offset⟩,
    ⟨b49, b49Offset⟩,
    ⟨b53, b53Offset⟩,
    ⟨b57, b57Offset⟩,
    ⟨b61, b61Offset⟩,
    ⟨b65, b65Offset⟩,
    ⟨b69, b69Offset⟩,
    ⟨b73, b73Offset⟩,
    ⟨b77, b77Offset⟩,
    ⟨b80, b80Offset⟩
  ] : Array Block)[i.val]'(by simp)

def lastRead (i : Fin 16) : Block :=
  (#[
    ⟨b15, b15Offset⟩,
    ⟨b19, b19Offset⟩,
    ⟨b23, b23Offset⟩,
    ⟨b27, b27Offset⟩,
    ⟨b31, b31Offset⟩,
    ⟨b35, b35Offset⟩,
    ⟨b39, b39Offset⟩,
    ⟨b43, b43Offset⟩,
    ⟨b47, b47Offset⟩,
    ⟨b51, b51Offset⟩,
    ⟨b55, b55Offset⟩,
    ⟨b59, b59Offset⟩,
    ⟨b63, b63Offset⟩,
    ⟨b67, b67Offset⟩,
    ⟨b71, b71Offset⟩,
    ⟨b75, b75Offset⟩
  ] : Array Block)[i.val]'(by simp)

def lastJump (i : Fin 16) : Block :=
  (#[
    ⟨b16, b16Offset⟩,
    ⟨b20, b20Offset⟩,
    ⟨b24, b24Offset⟩,
    ⟨b28, b28Offset⟩,
    ⟨b32, b32Offset⟩,
    ⟨b36, b36Offset⟩,
    ⟨b40, b40Offset⟩,
    ⟨b44, b44Offset⟩,
    ⟨b48, b48Offset⟩,
    ⟨b52, b52Offset⟩,
    ⟨b56, b56Offset⟩,
    ⟨b60, b60Offset⟩,
    ⟨b64, b64Offset⟩,
    ⟨b68, b68Offset⟩,
    ⟨b72, b72Offset⟩,
    ⟨b76, b76Offset⟩
  ] : Array Block)[i.val]'(by simp)

def lastCheckLabel (i : Fin 17) : Label :=
  (#[
    label_13,
    label_13,
    label_16,
    label_19,
    label_22,
    label_25,
    label_28,
    label_31,
    label_34,
    label_37,
    label_40,
    label_43,
    label_46,
    label_49,
    label_52,
    label_55,
    label_58
  ] : Array Label)[i.val]'(by simp)

def lastZeroLabel (i : Fin 17) : Label :=
  (#[
    label_12,
    label_15,
    label_18,
    label_21,
    label_24,
    label_27,
    label_30,
    label_33,
    label_36,
    label_39,
    label_42,
    label_45,
    label_48,
    label_51,
    label_54,
    label_57,
    label_60
  ] : Array Label)[i.val]'(by simp)

abbrev next (i : Fin 16) : Fin 17 := ⟨i.val + 1, by omega⟩

/-- The next lane's word is one of the leaf's. -/
def nextIn (j : Nat) : SBool := .cmp .ult .W64 (.bin .add .W64 (.reg .X24) (.lit (j + 1 : Nat))) (.reg .X21)
/-- A lane's byte offset in the leaf, from its index. -/
def lastOffset (j : Nat) : Sym := .un (.ubfm 61 60) .W64 (.reg (if j = 0 then .X24 else .X10))
def lastAddr : Sym := .bin .add .W64 (.reg .X8) (.reg .X9)
def lastKept : List XReg := [.X8, .X19, .X20, .X21, .X24, .X25]

def lastReadExit (i : Fin 16) : Exit :=
  if i.val = 0 then .cond (nextIn 0) (lastCheckLabel (next i))
  else .cond (nextIn i.val).not (lastZeroLabel (next i))

def lastJumpLabel (i : Fin 16) : Label :=
  if i.val = 0 then lastZeroLabel (next i) else lastCheckLabel (next i)

structure LastCert (i : Fin 16) : Prop where
  check : exec (lastCheck i.castSucc).code frameS = some (after (lastCheck i.castSucc).code frameS,
    .cond (skipOffset (lastOffset i.val)) (lastZeroLabel i.castSucc))
  read : exec (lastRead i).code (laneReader lastAddr 0) = some
    (after (lastRead i).code (laneReader lastAddr 0), lastReadExit i)
  jump : exec (lastJump i).code frameS = some (after (lastJump i).code frameS, .jump (lastJumpLabel i))
  zero : exec (lastZero i.castSucc).code frameS = some (after (lastZero i.castSucc).code frameS,
    .cond (nextIn i.val).not (lastZeroLabel (next i)))
  afterCheck : (lastCheck i.castSucc).pos + (lastCheck i.castSucc).code.length = (lastRead i).pos
  afterRead : (lastRead i).pos + (lastRead i).code.length = (lastJump i).pos
  afterZero : (lastZero i.castSucc).pos + (lastZero i.castSucc).code.length = (lastCheck (next i)).pos
  checkOk : MidOk slots (after (lastCheck i.castSucc).code frameS) = true
  checkKeep : Keep (after (lastCheck i.castSucc).code frameS) lastKept
  checkMem : (after (lastCheck i.castSucc).code frameS).mem = []
  checkX9 : (after (lastCheck i.castSucc).code frameS).reg .X9 = some (lastOffset i.val)
  readOk : MidOk slots (after (lastRead i).code (laneReader lastAddr 0)) = true
  readKeep : Keep (after (lastRead i).code (laneReader lastAddr 0)) lastKept
  readWrites : ∀ w ∈ (after (lastRead i).code (laneReader lastAddr 0)).mem,
    w.r = 0 ∧ 40 + 8 * i.val ≤ w.off ∧ w.off + w.n ≤ 40 + 8 * i.val + 8
  readStore : ∀ t < 8, findWrite 0 (40 + 8 * i.val + t)
    (after (lastRead i).code (laneReader lastAddr 0)).mem = some (laneValue i.val (le8 1 0), t)
  readX10 : (after (lastRead i).code (laneReader lastAddr 0)).reg .X10 =
    some (.bin .add .W64 (.reg .X24) (.lit (i.val + 1 : Nat)))
  jumpOk : MidOk slots (after (lastJump i).code frameS) = true
  jumpKeep : Keep (after (lastJump i).code frameS) (.X10 :: lastKept)
  jumpMem : (after (lastJump i).code frameS).mem = []
  zeroOk : MidOk slots (after (lastZero i.castSucc).code frameS) = true
  zeroKeep : Keep (after (lastZero i.castSucc).code frameS) lastKept
  zeroWrites : ∀ w ∈ (after (lastZero i.castSucc).code frameS).mem,
    w.r = 0 ∧ 40 + 8 * i.val ≤ w.off ∧ w.off + w.n ≤ 40 + 8 * i.val + 8
  zeroStore : ∀ t < 8, findWrite 0 (40 + 8 * i.val + t)
    (after (lastZero i.castSucc).code frameS).mem = some (.load 0 (40 + 8 * i.val) 8, t)
  zeroX10 : (after (lastZero i.castSucc).code frameS).reg .X10 =
    some (.bin .add .W64 (.reg .X24) (.lit (i.val + 1 : Nat)))

end

public section

/-- The executor checks the same contract against each of the 16 compiled lane paths. -/
theorem lastCert (i : Fin 16) : LastCert i := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> constructor <;> decide +kernel +revert

/-- The blocks of a lane are in the placed function. -/
theorem lastPlaced (i : Fin 16) :
    (lastCheck i.castSucc).code.IsInfixAt code (lastCheck i.castSucc).pos ∧
    (lastRead i).code.IsInfixAt code (lastRead i).pos ∧
    (lastJump i).code.IsInfixAt code (lastJump i).pos ∧
    (lastZero i.castSucc).code.IsInfixAt code (lastZero i.castSucc).pos := by
  obtain ⟨i, hi⟩ := i
  interval_cases i

  · exact ⟨b14_in_code, b15_in_code, b16_in_code, b17_in_code⟩
  · exact ⟨b18_in_code, b19_in_code, b20_in_code, b21_in_code⟩
  · exact ⟨b22_in_code, b23_in_code, b24_in_code, b25_in_code⟩
  · exact ⟨b26_in_code, b27_in_code, b28_in_code, b29_in_code⟩
  · exact ⟨b30_in_code, b31_in_code, b32_in_code, b33_in_code⟩
  · exact ⟨b34_in_code, b35_in_code, b36_in_code, b37_in_code⟩
  · exact ⟨b38_in_code, b39_in_code, b40_in_code, b41_in_code⟩
  · exact ⟨b42_in_code, b43_in_code, b44_in_code, b45_in_code⟩
  · exact ⟨b46_in_code, b47_in_code, b48_in_code, b49_in_code⟩
  · exact ⟨b50_in_code, b51_in_code, b52_in_code, b53_in_code⟩
  · exact ⟨b54_in_code, b55_in_code, b56_in_code, b57_in_code⟩
  · exact ⟨b58_in_code, b59_in_code, b60_in_code, b61_in_code⟩
  · exact ⟨b62_in_code, b63_in_code, b64_in_code, b65_in_code⟩
  · exact ⟨b66_in_code, b67_in_code, b68_in_code, b69_in_code⟩
  · exact ⟨b70_in_code, b71_in_code, b72_in_code, b73_in_code⟩
  · exact ⟨b74_in_code, b75_in_code, b76_in_code, b77_in_code⟩


/-- A lane's targets are the next lane's blocks. -/
theorem lastCheckAt (i : Fin 16) :
    NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code[(lastCheck (next i)).pos]? =
      some (⸨dir| ❰lastCheckLabel (next i)❱: ⸩) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i

  · exact label_13_at
  · exact label_16_at
  · exact label_19_at
  · exact label_22_at
  · exact label_25_at
  · exact label_28_at
  · exact label_31_at
  · exact label_34_at
  · exact label_37_at
  · exact label_40_at
  · exact label_43_at
  · exact label_46_at
  · exact label_49_at
  · exact label_52_at
  · exact label_55_at
  · exact label_58_at


theorem lastZeroAt (i : Fin 17) :
    NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code[(lastZero i).pos]? =
      some (⸨dir| ❰lastZeroLabel i❱: ⸩) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i

  · exact label_12_at
  · exact label_15_at
  · exact label_18_at
  · exact label_21_at
  · exact label_24_at
  · exact label_27_at
  · exact label_30_at
  · exact label_33_at
  · exact label_36_at
  · exact label_39_at
  · exact label_42_at
  · exact label_45_at
  · exact label_48_at
  · exact label_51_at
  · exact label_54_at
  · exact label_57_at
  · exact label_60_at


theorem lastNonempty (i : Fin 16) :
    (lastCheck i.castSucc).code ≠ [] ∧ (lastRead i).code ≠ [] ∧ (lastJump i).code ≠ [] ∧
      (lastZero i.castSucc).code ≠ [] := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> decide +kernel +revert

/-- The gate of the last block: the leaf's base, and lane `0`'s index against its words. -/
theorem exit_b13 : exec b13 frameS = some (after b13 frameS,
    .cond (SBool.cmp .ult .W64 (.reg .X24) (.reg .X21)).not (lastZeroLabel 0)) := by
  decide +kernel

theorem ok_b13 : MidOk slots (after b13 frameS) = true ∧ (after b13 frameS).mem = [] ∧
    (after b13 frameS).reg .X8 = some (.bin .add .W64 (.reg .X28) (.reg .X9)) ∧
    Keep (after b13 frameS) [.X19, .X20, .X21, .X24, .X25] := by decide +kernel

/-- Lane `16`'s check. -/
theorem exit_b78 : exec b78 frameS = some (after b78 frameS,
    .cond (skipOffset (lastOffset 16)) (lastZeroLabel 16)) := by
  decide +kernel

theorem ok_b78 : MidOk slots (after b78 frameS) = true ∧ (after b78 frameS).mem = [] ∧
    (after b78 frameS).reg .X9 = some (lastOffset 16) ∧ Keep (after b78 frameS) lastKept := by
  decide +kernel

/-- Lane `16`'s read, into `X8`. -/
theorem exit_b79 : exec b79 (biasedReader lastAddr 0) = some (after b79 (biasedReader lastAddr 0),
    .jump NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_61) := by
  decide +kernel

theorem ok_b79 : (after b79 (biasedReader lastAddr 0)).mem = [] ∧
    keeps (biasedReader lastAddr 0) (after b79 (biasedReader lastAddr 0)) = true ∧
    (after b79 (biasedReader lastAddr 0)).reg .X8 = some (le8 0 0) ∧
    Keep (after b79 (biasedReader lastAddr 0)) [.X19, .X20, .X21, .X24, .X25] := by
  decide +kernel

theorem exit_b80 : exec b80 frameS = some (after b80 frameS, .fall) := by decide +kernel

theorem ok_b80 : MidOk slots (after b80 frameS) = true ∧ (after b80 frameS).mem = [] ∧
    (after b80 frameS).reg .X8 = some (.lit 0) ∧
    Keep (after b80 frameS) [.X19, .X20, .X21, .X24, .X25] := by decide +kernel

/-- The last lane's XOR, then the padding. -/
theorem exit_b81 : exec b81 frameS = some (after b81 frameS,
    .jump NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_117) := by
  decide +kernel

theorem ok_b81 : MidOk slots (after b81 frameS) = true ∧
    (∀ w ∈ (after b81 frameS).mem, w.r = 0 ∧ 168 ≤ w.off ∧ w.off + w.n ≤ 176) ∧
    (∀ t < 8, findWrite 0 (168 + t) (after b81 frameS).mem = some (laneValue 16 (.reg .X8), t)) ∧
    Keep (after b81 frameS) [.X19, .X20, .X21] := by decide +kernel

end
end NativeRustcVmArm.Sumcheck.Leaf
