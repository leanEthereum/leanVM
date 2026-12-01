module

public import X86.Pilot.PolyEval
public import X86.Pilot.FieldMul
public import X86.Cfg.TacKit

/-!
# `multilinear::poly_eval`'s contract for the verification-stabilized binary

`poly_eval(coeffs, point)`: Horner's rule over the coefficients, constant first, each step `lanes::x86::mul` (now a
call) and an addition. The meaning is `PolyEval`'s (`PolyEval.polyEval`, `coeffs`, `point`), the table `G_SPILL` the
one `mul` reads (`FieldMul.tableAddr`). The function pushes seven registers and calls `mul`: it writes the 64 bytes
below its return address (`W`), which `Pre` maps and `Post` names as the only bytes written.
-/

namespace X86.Auto.PE

open X86 X86.Sym X86.Cfg X86.Pilot X86.Model

@[expose] public section

section
variable [XHostV]

/-- `mul`'s table. -/
abbrev tab : BitVec 64 := FieldMul.tableAddr

/-- The coefficients' count and address. -/
def nOf (m : MachineData) : Nat := (reg m .rsi).toNat
def baseOf (m : MachineData) : BitVec 64 := reg m .rdi

/-- The stack the function and `mul` write: 64 bytes below the return address. -/
def W (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 64

/-- The precondition: `n ≥ 1` coefficients, mapped; the stack from `W` to the return address, mapped; `mul`'s table,
mapped and 16-byte aligned; the three apart, none wrapping around. -/
structure Pre (m : MachineData) : Prop where
  n1 : 1 ≤ nOf m
  nLt : 16 * nOf m < 2 ^ 64
  cMap : Mapped m.dmem (baseOf m) (16 * nOf m)
  cNw : NoWrap (baseOf m) (16 * nOf m)
  wMap : Mapped m.dmem (W m) 72
  wNw : NoWrap (W m) 72
  cW : Apart (baseOf m) (16 * nOf m) (W m) 72
  tMap : Mapped m.dmem tab 16
  tNw : NoWrap tab 16
  tAl : tab.toNat % 2 ^ 4 = 0
  tW : Apart tab 16 (W m) 72
  tC : Apart tab 16 (baseOf m) (16 * nOf m)

/-- The accumulator once the coefficients from `j` are read. -/
def acc (m : MachineData) (j : Nat) : V :=
  PolyEval.polyEval (word128 m.dmem tab) ((PolyEval.coeffs m).drop j) (PolyEval.point m)

/-- Coefficient `t`'s address. -/
def cA (m : MachineData) (t : Nat) : BitVec 64 := baseOf m + BitVec.ofNat 64 (16 * t)

/-- The postcondition: RAX and RDX the halves of `poly_eval(coeffs, point)`; every byte but `W`'s 64 kept; the
callee-saved registers kept. -/
def Post (m m' : MachineData) : Prop :=
  reg m' .rax = (acc m 0).extractLsb' 0 64 ∧ reg m' .rdx = (acc m 0).extractLsb' 64 64 ∧
    SameOutside m.dmem m'.dmem (InRange (W m) 64) ∧ Saved m m'

def Ret (m : MachineData) (st : MachineState) : Prop :=
  st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Post m st.data

/-- One step of Horner's rule. -/
theorem acc_pred (m : MachineData) {j : Nat} (h1 : 1 ≤ j) (hj : j ≤ nOf m) :
    acc m (j - 1) = mulF128 (word128 m.dmem tab) (acc m j) (PolyEval.point m) ^^^ word128 m.dmem (cA m (j - 1)) := by
  have hl : j - 1 < (PolyEval.coeffs m).length := by simp [PolyEval.coeffs, nOf] at *; omega
  unfold acc
  rw [List.drop_eq_getElem_cons hl, show j - 1 + 1 = j by omega]
  simp [PolyEval.polyEval, PolyEval.coeffs, cA, baseOf]

/-- `16 n` does not wrap. -/
theorem n16 {m : MachineData} (hpre : Pre m) : (m.regs.get64 .rsi * 16#64).toNat = 16 * nOf m := by
  have := hpre.nLt
  unfold nOf at *
  rw [BitVec.toNat_mul]
  simp only [reg, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod] at *
  omega

/-- Nothing read yet: zero. -/
theorem acc_n (m : MachineData) : acc m (nOf m) = 0 := by
  unfold acc
  rw [List.drop_of_length_le (by simp [PolyEval.coeffs, nOf])]
  rfl

/-- `PolyEval.Post` from `Post`, the two copies of `G_SPILL` agreeing (both hold its bytes in the image). -/
theorem post_old {m m' : MachineData} (h : Post m m') (ht : word128 m.dmem tab = word128 m.dmem PolyEval.tableAddr) :
    PolyEval.Post m m' := by
  unfold Post acc at h
  rw [ht] at h
  exact ⟨h.1, h.2.1⟩

omit [XHostV] in
theorem lo_xor (a b : V) : (a ^^^ b).extractLsb' 0 64 = a.extractLsb' 0 64 ^^^ b.extractLsb' 0 64 :=
  BitVec.extractLsb'_xor
omit [XHostV] in
theorem hi_xor (a b : V) : (a ^^^ b).extractLsb' 64 64 = a.extractLsb' 64 64 ^^^ b.extractLsb' 64 64 :=
  BitVec.extractLsb'_xor

omit [XHostV] in
theorem w128_lo (d : DataMem) (a : BitVec 64) : (word128 d a).extractLsb' 0 64 = word d a :=
  BitVec.extractLsb'_append64_lo _ _
omit [XHostV] in
theorem w128_hi (d : DataMem) (a : BitVec 64) : (word128 d a).extractLsb' 64 64 = word d (a + BitVec.ofNat 64 8) :=
  BitVec.extractLsb'_append64_hi _ _

end

end

end X86.Auto.PE
