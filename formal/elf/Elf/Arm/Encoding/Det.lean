module

public import Elf.Arm.Encoding

/-!
# A word encodes at most one instruction

`Encodes.det`: if `Encodes pc w i` and `Encodes pc w j` then `i = j`. Two constructors of `Encodes`
differ in a fixed bit of the word, and one constructor gives its operands as functions of the
word's fields, or by codes that are injective.
-/

namespace NativeRustcArm.Encoding

private theorem condCode_inj {a b : CondCode} : condCode a = condCode b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem shiftCode_inj {a b : ShiftType} : shiftCode a = shiftCode b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem immShiftCode_inj {a b : ImmShift} : immShiftCode a = immShiftCode b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem movShiftCode_inj {W : RegWidth} {a b : MovShift W} :
    movShiftCode a = movShiftCode b ↔ a = b := by
  cases a <;> cases b <;> simp [movShiftCode]

private theorem extendCode_inj {a b : ExtendType} : extendCode a = extendCode b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem extAmountCode_inj {a b : ExtendAmount} :
    extAmountCode a = extAmountCode b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem memExtendCode_inj {a b : MemExtendType} :
    memExtendCode a = memExtendCode b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem memAmountCode_inj {a b : MemExtendAmount} :
    memAmountCode a = memAmountCode b ↔ a = b := by
  cases a <;> cases b <;> decide

private theorem pairModeCode_inj {a b : Option Index} :
    pairModeCode a = pairModeCode b ↔ a = b := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
/-- **Determinism.** A word at an address encodes at most one instruction. -/
public theorem Encodes.det {pc : Nat} {w : UInt32} {i j : Instr} (h1 : Encodes pc w i)
    (h2 : Encodes pc w j) : i = j := by
  cases h1 <;> cases h2 <;> first
    | rfl
    | (exfalso
       simp only [fld, Nat.reduceSub, Nat.reduceAdd, Nat.reducePow] at *
       omega)
    | (simp_all only [condCode_inj, shiftCode_inj, immShiftCode_inj, movShiftCode_inj,
        extendCode_inj, extAmountCode_inj, memExtendCode_inj, memAmountCode_inj, pairModeCode_inj,
        LogicalImm] <;> (subst_vars; rfl))

end NativeRustcArm.Encoding
