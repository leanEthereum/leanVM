module

public import NativeRustcVmArm.Sumcheck.Leaf.LastExec
public meta import NativeRustcVmArm.Sumcheck.Leaf.Lane
public meta import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings

/-! Certificates for the repeated whole-rate-block lanes. Every word of a whole block is one of the
leaf's, so a lane runs its check, its read and XOR, and the jump to the next lane. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings

@[expose] public section

abbrev fullKept : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

def fullCheck (i : Fin 17) : Block :=
  (#[
    ⟨b87, b87Offset⟩,
    ⟨b91, b91Offset⟩,
    ⟨b95, b95Offset⟩,
    ⟨b99, b99Offset⟩,
    ⟨b103, b103Offset⟩,
    ⟨b107, b107Offset⟩,
    ⟨b111, b111Offset⟩,
    ⟨b115, b115Offset⟩,
    ⟨b119, b119Offset⟩,
    ⟨b123, b123Offset⟩,
    ⟨b127, b127Offset⟩,
    ⟨b131, b131Offset⟩,
    ⟨b135, b135Offset⟩,
    ⟨b139, b139Offset⟩,
    ⟨b143, b143Offset⟩,
    ⟨b147, b147Offset⟩,
    ⟨b151, b151Offset⟩
  ] : Array Block)[i.val]'(by simp)

def fullRead (i : Fin 16) : Block :=
  (#[
    ⟨b88, b88Offset⟩,
    ⟨b92, b92Offset⟩,
    ⟨b96, b96Offset⟩,
    ⟨b100, b100Offset⟩,
    ⟨b104, b104Offset⟩,
    ⟨b108, b108Offset⟩,
    ⟨b112, b112Offset⟩,
    ⟨b116, b116Offset⟩,
    ⟨b120, b120Offset⟩,
    ⟨b124, b124Offset⟩,
    ⟨b128, b128Offset⟩,
    ⟨b132, b132Offset⟩,
    ⟨b136, b136Offset⟩,
    ⟨b140, b140Offset⟩,
    ⟨b144, b144Offset⟩,
    ⟨b148, b148Offset⟩
  ] : Array Block)[i.val]'(by simp)

def fullJump (i : Fin 16) : Block :=
  (#[
    ⟨b89, b89Offset⟩,
    ⟨b93, b93Offset⟩,
    ⟨b97, b97Offset⟩,
    ⟨b101, b101Offset⟩,
    ⟨b105, b105Offset⟩,
    ⟨b109, b109Offset⟩,
    ⟨b113, b113Offset⟩,
    ⟨b117, b117Offset⟩,
    ⟨b121, b121Offset⟩,
    ⟨b125, b125Offset⟩,
    ⟨b129, b129Offset⟩,
    ⟨b133, b133Offset⟩,
    ⟨b137, b137Offset⟩,
    ⟨b141, b141Offset⟩,
    ⟨b145, b145Offset⟩,
    ⟨b149, b149Offset⟩
  ] : Array Block)[i.val]'(by simp)

def fullCheckLabel (i : Fin 17) : Label :=
  (#[
    label_68,
    label_69,
    label_72,
    label_75,
    label_78,
    label_81,
    label_84,
    label_87,
    label_90,
    label_93,
    label_96,
    label_99,
    label_102,
    label_105,
    label_108,
    label_111,
    label_114
  ] : Array Label)[i.val]'(by simp)

def fullZeroLabel (i : Fin 17) : Label :=
  (#[
    label_68,
    label_71,
    label_74,
    label_77,
    label_80,
    label_83,
    label_86,
    label_89,
    label_92,
    label_95,
    label_98,
    label_101,
    label_104,
    label_107,
    label_110,
    label_113,
    label_63
  ] : Array Label)[i.val]'(by simp)

/-- The byte offset of lane `j`'s word, from the block's offset. -/
def fullOffset (j : Nat) : Sym := if j = 0 then .reg .X23 else .bin .add .W64 (.reg .X23) (.lit (8 * j : Nat))
/-- The index of the word after lane `j`'s. -/
def fullIndex (j : Nat) : Sym := if j = 15 then .reg .X29 else .bin .sub .W64 (.reg .X29) (.lit (15 - j : Nat))
def fullAddr : Sym := .bin .add .W64 (.reg .X28) (.reg .X23)

/-- A lane's read ends by testing the next word's index: lane `0` branches to the next lane when the
word is one of the leaf's, the others to its zero path when it is not. -/
def fullReadExit (i : Fin 16) : Exit :=
  if i.val = 0 then .cond (.cmp .ult .W64 (fullIndex 0) (.reg .X21)) (fullCheckLabel (next i))
  else .cond (SBool.cmp .ult .W64 (fullIndex i.val) (.reg .X21)).not (fullZeroLabel (next i))

structure FullCert (i : Fin 16) : Prop where
  check : exec (fullCheck i.castSucc).code frameS = some (after (fullCheck i.castSucc).code frameS,
    .cond (skipOffset (fullOffset i.val)) (fullZeroLabel i.castSucc))
  read : exec (fullRead i).code (laneReader fullAddr (64 - 8 * i.val)) = some
    (after (fullRead i).code (laneReader fullAddr (64 - 8 * i.val)), fullReadExit i)
  jump : i.val ≠ 0 → exec (fullJump i).code frameS = some (after (fullJump i).code frameS,
    .jump (fullCheckLabel (next i)))
  afterCheck : (fullCheck i.castSucc).pos + (fullCheck i.castSucc).code.length = (fullRead i).pos
  afterRead : i.val ≠ 0 → (fullRead i).pos + (fullRead i).code.length = (fullJump i).pos
  checkOk : MidOk slots (after (fullCheck i.castSucc).code frameS) = true
  checkKeep : Keep (after (fullCheck i.castSucc).code frameS) fullKept
  checkMem : (after (fullCheck i.castSucc).code frameS).mem = []
  readOk : MidOk slots (after (fullRead i).code (laneReader fullAddr (64 - 8 * i.val))) = true
  readKeep : Keep (after (fullRead i).code (laneReader fullAddr (64 - 8 * i.val))) fullKept
  readWrites : ∀ w ∈ (after (fullRead i).code (laneReader fullAddr (64 - 8 * i.val))).mem,
    w.r = 0 ∧ 40 + 8 * i.val ≤ w.off ∧ w.off + w.n ≤ 40 + 8 * i.val + 8
  readStore : ∀ t < 8, findWrite 0 (40 + 8 * i.val + t)
    (after (fullRead i).code (laneReader fullAddr (64 - 8 * i.val))).mem = some (laneValue i.val (le8 1 0), t)
  jumpOk : i.val ≠ 0 → MidOk slots (after (fullJump i).code frameS) = true
  jumpKeep : i.val ≠ 0 → Keep (after (fullJump i).code frameS) fullKept
  jumpMem : i.val ≠ 0 → (after (fullJump i).code frameS).mem = []

end

public section

theorem fullCert (i : Fin 16) : FullCert i := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> constructor <;> decide +kernel +revert

theorem fullPlaced (i : Fin 16) :
    (fullCheck i.castSucc).code.IsInfixAt code (fullCheck i.castSucc).pos ∧
    (fullRead i).code.IsInfixAt code (fullRead i).pos ∧
    (fullJump i).code.IsInfixAt code (fullJump i).pos := by
  obtain ⟨i, hi⟩ := i
  interval_cases i

  · exact ⟨b87_in_code, b88_in_code, b89_in_code⟩
  · exact ⟨b91_in_code, b92_in_code, b93_in_code⟩
  · exact ⟨b95_in_code, b96_in_code, b97_in_code⟩
  · exact ⟨b99_in_code, b100_in_code, b101_in_code⟩
  · exact ⟨b103_in_code, b104_in_code, b105_in_code⟩
  · exact ⟨b107_in_code, b108_in_code, b109_in_code⟩
  · exact ⟨b111_in_code, b112_in_code, b113_in_code⟩
  · exact ⟨b115_in_code, b116_in_code, b117_in_code⟩
  · exact ⟨b119_in_code, b120_in_code, b121_in_code⟩
  · exact ⟨b123_in_code, b124_in_code, b125_in_code⟩
  · exact ⟨b127_in_code, b128_in_code, b129_in_code⟩
  · exact ⟨b131_in_code, b132_in_code, b133_in_code⟩
  · exact ⟨b135_in_code, b136_in_code, b137_in_code⟩
  · exact ⟨b139_in_code, b140_in_code, b141_in_code⟩
  · exact ⟨b143_in_code, b144_in_code, b145_in_code⟩
  · exact ⟨b147_in_code, b148_in_code, b149_in_code⟩

theorem fullCheckAt (i : Fin 16) :
    NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code[(fullCheck (next i)).pos]? =
      some (⸨dir| ❰fullCheckLabel (next i)❱: ⸩) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i

  · exact label_69_at
  · exact label_72_at
  · exact label_75_at
  · exact label_78_at
  · exact label_81_at
  · exact label_84_at
  · exact label_87_at
  · exact label_90_at
  · exact label_93_at
  · exact label_96_at
  · exact label_99_at
  · exact label_102_at
  · exact label_105_at
  · exact label_108_at
  · exact label_111_at
  · exact label_114_at

theorem fullNonempty (i : Fin 16) :
    (fullCheck i.castSucc).code ≠ [] ∧ (fullRead i).code ≠ [] ∧ (fullJump i).code ≠ [] := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> decide +kernel +revert

/-- The gate of a whole block: lane `0`'s index against the leaf's words. -/
theorem exit_b86 : exec b86 frameS = some (after b86 frameS,
    .cond (SBool.cmp .ult .W64 (.bin .sub .W64 (.reg .X29) (.lit 16)) (.reg .X21)).not label_68) := by
  decide +kernel

theorem ok_b86 : MidOk slots (after b86 frameS) = true ∧ (after b86 frameS).mem = [] ∧
    Keep (after b86 frameS) fullKept := by decide +kernel

/-- Lane `16`'s check. -/
theorem exit_b151 : exec b151 frameS = some (after b151 frameS,
    .cond (skipOffset (fullOffset 16)) (fullZeroLabel 16)) := by
  decide +kernel

theorem ok_b151 : MidOk slots (after b151 frameS) = true ∧ (after b151 frameS).mem = [] ∧
    Keep (after b151 frameS) fullKept := by decide +kernel

/-- Lane `16`'s read, into `X8`. -/
theorem exit_b152 : exec b152 (biasedReader fullAddr (64 - 8 * 16)) =
    some (after b152 (biasedReader fullAddr (64 - 8 * 16)),
      .jump NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_64) := by
  decide +kernel

theorem ok_b152 : (after b152 (biasedReader fullAddr (64 - 8 * 16))).mem = [] ∧
    keeps (biasedReader fullAddr (64 - 8 * 16)) (after b152 (biasedReader fullAddr (64 - 8 * 16))) = true ∧
    (after b152 (biasedReader fullAddr (64 - 8 * 16))).reg .X8 = some (le8 0 0) ∧
    Keep (after b152 (biasedReader fullAddr (64 - 8 * 16))) fullKept := by
  decide +kernel

/-- The last lane's XOR, then the permutation. -/
theorem exit_b84 : exec b84 frameS = some (after b84 frameS,
    .call NativeRustcVmArm.Vm.KeccakF.entryLabel) := by decide +kernel

theorem ok_b84 : MidOk slots (after b84 frameS) = true ∧ Keep (after b84 frameS) fullKept ∧
    (∀ w ∈ (after b84 frameS).mem, w.r = 0 ∧ 168 ≤ w.off ∧ w.off + w.n ≤ 176) ∧
    (∀ t < 8, findWrite 0 (168 + t) (after b84 frameS).mem = some (laneValue 16 (.reg .X8), t)) ∧
    (after b84 frameS).reg .X0 = some (.ptr 0 40) := by
  decide +kernel

end
end NativeRustcVmArm.Sumcheck.Leaf
