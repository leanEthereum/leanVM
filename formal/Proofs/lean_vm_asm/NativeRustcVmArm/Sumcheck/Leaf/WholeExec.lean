module

public import NativeRustcVmArm.Sumcheck.Leaf.LastExec
public meta import NativeRustcVmArm.Sumcheck.Leaf.Lane
public meta import Bridge.NativeRustcVmArm.Code.Vm.Keccak256WordsOfQueryOpenings

/-! Certificates for the repeated whole-rate-block lanes. At lane 15 the two paths
carry the next comparison in separate blocks; its read is cut before that comparison. -/

namespace NativeRustcVmArm.Sumcheck.Leaf

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Transcript
open NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings

@[expose] public section

abbrev fullKept : List XReg := [.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29]

def fullIndex (i : Nat) : Sym := .bin .sub .W64 (.reg .X20) (.lit (16 - i))
def fullDelta (i : Nat) : Sym :=
  let x := Sym.bin .add .W64 (.reg .X29) (.reg .X23)
  if i = 0 then x else .bin .add .W64 x (.lit (8 * i))
def fullAddr : Sym := .bin .add .W64 (.reg .X19) (.reg .X23)
def fullReader (i : Nat) : SState := biasedReader fullAddr (64 - 8 * i)

/-- The gate, range check, unaligned read, zero, and continuation of lanes 0 through 14. -/
def fullCode (i : Fin 15) : LastCode :=
  (#[
    ⟨⟨b86, b86Offset⟩, ⟨b87, b87Offset⟩, ⟨b88, b88Offset⟩, ⟨b89, b89Offset⟩, ⟨b90, b90Offset⟩, label_84, label_85⟩,
    ⟨⟨b90, b90Offset⟩, ⟨b91, b91Offset⟩, ⟨b92, b92Offset⟩, ⟨b93, b93Offset⟩, ⟨b94, b94Offset⟩, label_88, label_89⟩,
    ⟨⟨b94, b94Offset⟩, ⟨b95, b95Offset⟩, ⟨b96, b96Offset⟩, ⟨b97, b97Offset⟩, ⟨b98, b98Offset⟩, label_92, label_93⟩,
    ⟨⟨b98, b98Offset⟩, ⟨b99, b99Offset⟩, ⟨b100, b100Offset⟩, ⟨b101, b101Offset⟩, ⟨b102, b102Offset⟩, label_96, label_97⟩,
    ⟨⟨b102, b102Offset⟩, ⟨b103, b103Offset⟩, ⟨b104, b104Offset⟩, ⟨b105, b105Offset⟩, ⟨b106, b106Offset⟩, label_100, label_101⟩,
    ⟨⟨b106, b106Offset⟩, ⟨b107, b107Offset⟩, ⟨b108, b108Offset⟩, ⟨b109, b109Offset⟩, ⟨b110, b110Offset⟩, label_104, label_105⟩,
    ⟨⟨b110, b110Offset⟩, ⟨b111, b111Offset⟩, ⟨b112, b112Offset⟩, ⟨b113, b113Offset⟩, ⟨b114, b114Offset⟩, label_108, label_109⟩,
    ⟨⟨b114, b114Offset⟩, ⟨b115, b115Offset⟩, ⟨b116, b116Offset⟩, ⟨b117, b117Offset⟩, ⟨b118, b118Offset⟩, label_112, label_113⟩,
    ⟨⟨b118, b118Offset⟩, ⟨b119, b119Offset⟩, ⟨b120, b120Offset⟩, ⟨b121, b121Offset⟩, ⟨b122, b122Offset⟩, label_116, label_117⟩,
    ⟨⟨b122, b122Offset⟩, ⟨b123, b123Offset⟩, ⟨b124, b124Offset⟩, ⟨b125, b125Offset⟩, ⟨b126, b126Offset⟩, label_120, label_121⟩,
    ⟨⟨b126, b126Offset⟩, ⟨b127, b127Offset⟩, ⟨b128, b128Offset⟩, ⟨b129, b129Offset⟩, ⟨b130, b130Offset⟩, label_124, label_125⟩,
    ⟨⟨b130, b130Offset⟩, ⟨b131, b131Offset⟩, ⟨b132, b132Offset⟩, ⟨b133, b133Offset⟩, ⟨b134, b134Offset⟩, label_128, label_129⟩,
    ⟨⟨b134, b134Offset⟩, ⟨b135, b135Offset⟩, ⟨b136, b136Offset⟩, ⟨b137, b137Offset⟩, ⟨b138, b138Offset⟩, label_132, label_133⟩,
    ⟨⟨b138, b138Offset⟩, ⟨b139, b139Offset⟩, ⟨b140, b140Offset⟩, ⟨b141, b141Offset⟩, ⟨b142, b142Offset⟩, label_136, label_137⟩,
    ⟨⟨b142, b142Offset⟩, ⟨b143, b143Offset⟩, ⟨b144, b144Offset⟩, ⟨b145, b145Offset⟩, ⟨b146, b146Offset⟩, label_140, label_141⟩
  ] : Array LastCode)[i.val]'(by simp)

structure FullCert (i : Fin 15) : Prop where
  test : exec (fullCode i).test.code frameS = some (after (fullCode i).test.code frameS,
    .cond (skipWord (fullIndex i.val)) (fullCode i).zeroLabel)
  check : exec (fullCode i).check.code frameS = some (after (fullCode i).check.code frameS,
    .cond (skipOffset (fullDelta i.val)) (fullCode i).zeroLabel)
  read : exec (fullCode i).read.code (fullReader i.val) = some
    (after (fullCode i).read.code (fullReader i.val), .jump (fullCode i).joinLabel)
  zero : exec (fullCode i).zero.code frameS = some (after (fullCode i).zero.code frameS, .fall)
  afterTest : (fullCode i).test.pos + (fullCode i).test.code.length = (fullCode i).check.pos
  afterCheck : (fullCode i).check.pos + (fullCode i).check.code.length = (fullCode i).read.pos
  afterZero : (fullCode i).zero.pos + (fullCode i).zero.code.length = (fullCode i).join.pos
  testOk : MidOk slots (after (fullCode i).test.code frameS) = true
  testKeep : Keep (after (fullCode i).test.code frameS) fullKept
  testMem0 : i.val = 0 → (after (fullCode i).test.code frameS).mem = []
  testStore : i.val ≠ 0 → ∀ t < 8, findWrite 0 (56 + 8 * (i.val - 1) + t)
    (after (fullCode i).test.code frameS).mem = some (laneValue (i.val - 1) (.reg .X8), t)
  testMem : i.val ≠ 0 → ∀ w ∈ (after (fullCode i).test.code frameS).mem,
    w.r = 0 ∧ 56 + 8 * (i.val - 1) ≤ w.off ∧ w.off + w.n ≤ 56 + 8 * (i.val - 1) + 8
  checkOk : MidOk slots (after (fullCode i).check.code frameS) = true
  checkKeep : Keep (after (fullCode i).check.code frameS) fullKept
  checkMem : (after (fullCode i).check.code frameS).mem = []
  readKeep : Keep (after (fullCode i).read.code (fullReader i.val)) fullKept
  readMem : (after (fullCode i).read.code (fullReader i.val)).mem = []
  readFrame : keeps (fullReader i.val) (after (fullCode i).read.code (fullReader i.val)) = true
  readWord : (after (fullCode i).read.code (fullReader i.val)).reg .X8 = some (le8 0 0)
  zeroOk : MidOk slots (after (fullCode i).zero.code frameS) = true
  zeroKeep : Keep (after (fullCode i).zero.code frameS) fullKept
  zeroMem : (after (fullCode i).zero.code frameS).mem = []
  zeroWord : (after (fullCode i).zero.code frameS).reg .X8 = some (.lit 0)

end

public section

theorem fullCert (i : Fin 15) : FullCert i := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> constructor <;> decide +kernel +revert

theorem fullPlaced (i : Fin 15) :
    (fullCode i).test.code.IsInfixAt code (fullCode i).test.pos ∧
    (fullCode i).check.code.IsInfixAt code (fullCode i).check.pos ∧
    (fullCode i).read.code.IsInfixAt code (fullCode i).read.pos ∧
    (fullCode i).zero.code.IsInfixAt code (fullCode i).zero.pos ∧
    NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code[(fullCode i).zero.pos]? =
      some (⸨dir| ❰(fullCode i).zeroLabel❱: ⸩) ∧
    NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.code[(fullCode i).join.pos]? =
      some (⸨dir| ❰(fullCode i).joinLabel❱: ⸩) := by
  obtain ⟨i, hi⟩ := i
  interval_cases i
  · exact ⟨b86_in_code, b87_in_code, b88_in_code, b89_in_code, label_84_at, label_85_at⟩
  · exact ⟨b90_in_code, b91_in_code, b92_in_code, b93_in_code, label_88_at, label_89_at⟩
  · exact ⟨b94_in_code, b95_in_code, b96_in_code, b97_in_code, label_92_at, label_93_at⟩
  · exact ⟨b98_in_code, b99_in_code, b100_in_code, b101_in_code, label_96_at, label_97_at⟩
  · exact ⟨b102_in_code, b103_in_code, b104_in_code, b105_in_code, label_100_at, label_101_at⟩
  · exact ⟨b106_in_code, b107_in_code, b108_in_code, b109_in_code, label_104_at, label_105_at⟩
  · exact ⟨b110_in_code, b111_in_code, b112_in_code, b113_in_code, label_108_at, label_109_at⟩
  · exact ⟨b114_in_code, b115_in_code, b116_in_code, b117_in_code, label_112_at, label_113_at⟩
  · exact ⟨b118_in_code, b119_in_code, b120_in_code, b121_in_code, label_116_at, label_117_at⟩
  · exact ⟨b122_in_code, b123_in_code, b124_in_code, b125_in_code, label_120_at, label_121_at⟩
  · exact ⟨b126_in_code, b127_in_code, b128_in_code, b129_in_code, label_124_at, label_125_at⟩
  · exact ⟨b130_in_code, b131_in_code, b132_in_code, b133_in_code, label_128_at, label_129_at⟩
  · exact ⟨b134_in_code, b135_in_code, b136_in_code, b137_in_code, label_132_at, label_133_at⟩
  · exact ⟨b138_in_code, b139_in_code, b140_in_code, b141_in_code, label_136_at, label_137_at⟩
  · exact ⟨b142_in_code, b143_in_code, b144_in_code, b145_in_code, label_140_at, label_141_at⟩

theorem fullNext (i : Fin 15) (h : i.val < 14) :
    (fullCode i).join.pos = (fullCode ⟨i.val + 1, by omega⟩).test.pos := by
  obtain ⟨i, hi⟩ := i
  change i < 14 at h
  interval_cases i <;> rfl

theorem fullNonempty (i : Fin 15) :
    (fullCode i).test.code ≠ [] ∧ (fullCode i).check.code ≠ [] ∧
      (fullCode i).read.code ≠ [] ∧ (fullCode i).zero.code ≠ [] := by
  obtain ⟨i, hi⟩ := i
  interval_cases i <;> decide +kernel +revert

end

@[expose] public section

/-- In the nonzero case the lane-15 load and the lane-16 gate share a compiler block. -/
def read15 : List Directive := b148.take 18
def test16 : List Directive := b148.drop 18

def WritesLane (T : SState) (j : Nat) (z : Sym) : Prop :=
  (∀ w ∈ T.mem, w.r = 0 ∧ 56 + 8 * j ≤ w.off ∧ w.off + w.n ≤ 56 + 8 * j + 8) ∧
  (∀ t < 8, findWrite 0 (56 + 8 * j + t) T.mem = some (z, t))

instance (T : SState) (j : Nat) (z : Sym) : Decidable (WritesLane T j z) := by
  unfold WritesLane
  infer_instance

def WholeQuiet (T : SState) : Prop := MidOk slots T = true ∧ Keep T fullKept ∧ T.mem = []

instance (T : SState) : Decidable (WholeQuiet T) := by unfold WholeQuiet; infer_instance

def WholeRead (i : Nat) (T : SState) : Prop :=
  T.mem = [] ∧ keeps (fullReader i) T = true ∧ T.reg .X8 = some (le8 0 0) ∧ Keep T fullKept

instance (i : Nat) (T : SState) : Decidable (WholeRead i T) := by unfold WholeRead; infer_instance

end

public section

theorem exit_b146 : exec b146 frameS = some (after b146 frameS,
    .cond (skipWord (fullIndex 15)) NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_144) := by
  decide +kernel

theorem ok_b146 : MidOk slots (after b146 frameS) = true ∧ Keep (after b146 frameS) fullKept ∧
    WritesLane (after b146 frameS) 14 (laneValue 14 (.reg .X8)) := by decide +kernel

theorem exit_b147 : exec b147 frameS = some (after b147 frameS,
    .cond (skipOffset (fullDelta 15)) NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_144) := by
  decide +kernel

theorem ok_b147 : WholeQuiet (after b147 frameS) := by decide +kernel

theorem read15_split : b148 = read15 ++ test16 := (List.take_append_drop 18 b148).symm

theorem exit_read15 : exec read15 (fullReader 15) = some (after read15 (fullReader 15), .fall) := by
  decide +kernel

theorem ok_read15 : WholeRead 15 (after read15 (fullReader 15)) := by decide +kernel

theorem exit_test16 : exec test16 frameS = some (after test16 frameS,
    .cond (skipWord (.reg .X20)) NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_79) := by
  decide +kernel

theorem ok_test16 : MidOk slots (after test16 frameS) = true ∧ Keep (after test16 frameS) fullKept ∧
    WritesLane (after test16 frameS) 15 (laneValue 15 (.reg .X8)) := by decide +kernel

theorem exit_b149 : exec b149 frameS = some (after b149 frameS,
    .jump NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_145) := by decide +kernel

theorem ok_b149 : WholeQuiet (after b149 frameS) := by decide +kernel

theorem exit_b150 : exec b150 frameS = some (after b150 frameS,
    .cond (skipWord (.reg .X20)) NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_79) := by
  decide +kernel

theorem ok_b150 : MidOk slots (after b150 frameS) = true ∧ Keep (after b150 frameS) fullKept ∧
    WritesLane (after b150 frameS) 15 (.load 0 176 8) := by decide +kernel

theorem exit_b151 : exec b151 frameS = some (after b151 frameS,
    .cond (skipOffset (fullDelta 16)) NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_79) := by
  decide +kernel

theorem ok_b151 : WholeQuiet (after b151 frameS) := by decide +kernel

theorem exit_b152 : exec b152 (fullReader 16) = some (after b152 (fullReader 16),
    .jump NativeRustcVmArm.Vm.Keccak256WordsOfQueryOpenings.label_80) := by decide +kernel

theorem ok_b152 : WholeRead 16 (after b152 (fullReader 16)) := by decide +kernel

theorem exit_b83 : exec b83 frameS = some (after b83 frameS, .fall) := by decide +kernel

theorem ok_b83 : WholeQuiet (after b83 frameS) ∧ (after b83 frameS).reg .X8 = some (.lit 0) := by
  decide +kernel

theorem exit_b84 : exec b84 frameS = some (after b84 frameS,
    .call NativeRustcVmArm.Vm.KeccakF.entryLabel) := by decide +kernel

theorem ok_b84 : MidOk slots (after b84 frameS) = true ∧ Keep (after b84 frameS) fullKept ∧
    WritesLane (after b84 frameS) 16 (laneValue 16 (.reg .X8)) ∧ (after b84 frameS).reg .X0 = some (.ptr 0 56) := by
  decide +kernel

end
end NativeRustcVmArm.Sumcheck.Leaf
