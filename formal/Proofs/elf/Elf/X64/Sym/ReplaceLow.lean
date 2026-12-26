module

public import Elf.X64.Sym.Basic

/-!
# The low byte of a byte merged in

`BitVec.replaceLow` (the `.merge` of a byte, as `mov %al`, `sete %al` write it): its low byte is the byte
merged in.
-/

namespace NativeRustcX64.Sym

public section

/-- The low byte of a byte merged in. -/
theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) : BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

end

end NativeRustcX64.Sym
