module

public import Bridge.FieldAsm.Statement.Common
public import Bridge.FieldAsm.Code.Arm
public import Bridge.Elf.Arm.Host

/-!
# Statements for the AArch64 field fragments

Each statement is a fragment contract: from its inputs, the fragment ends holding the product.

Nothing changes outside the registers it lists.

`Runs` quantifies over every place the fragment sits in the host program.

So one proof covers every site where `asm!` inlines it.

The end theorem is `FieldAsm.Arm.theorems_hold : Theorems`, in `Proofs/field_asm/FieldAsm/Arm.lean`.
-/

@[expose] public section

namespace FieldAsm.Statement.Arm

open LeanVM.Parameters NativeRustcArm

/-- Vector register `r`. -/
def vreg (s : MachineData) (r : VReg) : BitVec 128 := s.vregs.get r

/-- `x^64 = x^4 + x^3 + x + 1` in both doublewords. -/
def modulus : BitVec 128 := 0x1B#64 ++ 0x1B#64

/-- `s'` equals `s` but for the vector registers in `writes`. -/
def Keeps (writes : List VReg) (s s' : MachineData) : Prop :=
  s'.regs = s.regs ∧ s'.status = s.status ∧ s'.dmem = s.dmem ∧ ∀ r ∉ writes, s'.vregs.get r = s.vregs.get r

/-- Wherever `code` sits in the host, it runs from `s` to its end into a state satisfying `Q`, with no fault. -/
def Runs [Host] (code : Program) (s : MachineData) (Q : MachineData → Prop) : Prop :=
  ∀ k, code.IsInfixAt Host.prog k →
    Eventually (step1 Host.exe) (fun st => st.pc = Host.addrOf (k + code.length) ∧ Q st.data) ⟨s, Host.addrOf k⟩

/-- The `E` product: `v0 = [x0, x1]`, `v1 = [x2, x2]`, `v2 = [y0, y1]`, `v3 = [y2, y2]`. -/
def EMul (code : Program) (writes : List VReg) : Prop :=
  ∀ [Host] (x y : E) (s : MachineData),
    vreg s .V0 = pair x.c0 x.c1 → vreg s .V1 = pair x.c2 x.c2 →
    vreg s .V2 = pair y.c0 y.c1 → vreg s .V3 = pair y.c2 y.c2 → vreg s .V4 = modulus →
    Runs code s fun s' ↦
      vreg s' .V0 = pair (x * y).c0 (x * y).c1 ∧ low (vreg s' .V1) = bits (x * y).c2 ∧ Keeps writes s s'

/-- The `E` square: `v0 = [x0, x1]`, `low v1 = x2`. -/
def ESquare (code : Program) (writes : List VReg) : Prop :=
  ∀ [Host] (x : E) (s : MachineData),
    vreg s .V0 = pair x.c0 x.c1 → low (vreg s .V1) = bits x.c2 → vreg s .V4 = modulus →
    Runs code s fun s' ↦
      vreg s' .V0 = pair (x * x).c0 (x * x).c1 ∧ low (vreg s' .V1) = bits (x * x).c2 ∧ Keeps writes s s'

/-- The product of `x : E` by `k : K`: `v0 = [x0, x1]`, `low v1 = x2`, `v2 = [k, k]`. -/
def EMulK (code : Program) (writes : List VReg) : Prop :=
  ∀ [Host] (x : E) (k : K) (s : MachineData),
    vreg s .V0 = pair x.c0 x.c1 → low (vreg s .V1) = bits x.c2 → vreg s .V2 = pair k k → vreg s .V4 = modulus →
    Runs code s fun s' ↦
      vreg s' .V0 = pair (x * ofK k).c0 (x * ofK k).c1 ∧ low (vreg s' .V1) = bits (x * ofK k).c2 ∧
        Keeps writes s s'

/-- The `K` product: `low v0 = a`, `low v1 = b`. -/
def KMul (code : Program) (writes : List VReg) : Prop :=
  ∀ [Host] (a b : K) (s : MachineData),
    low (vreg s .V0) = bits a → low (vreg s .V1) = bits b → vreg s .V2 = modulus →
    Runs code s fun s' ↦ low (vreg s' .V0) = bits (a * b) ∧ Keeps writes s s'

/-- The registers the `E` product writes. -/
abbrev eMulWrites : List VReg := [.V0, .V1, .V5, .V6, .V7, .V16, .V17, .V18, .V19, .V20, .V21, .V22, .V23, .V24,
  .V25, .V26, .V27, .V28]

/-- The registers the square and the product by `K` write. -/
abbrev eNarrowWrites : List VReg := [.V0, .V1, .V5, .V6, .V7, .V23, .V24, .V25, .V26, .V27, .V28]

/-- The registers the `K` product writes. -/
abbrev kMulWrites : List VReg := [.V0, .V3, .V4, .V5]

/-- Every AArch64 field fragment meets its contract. -/
structure Theorems : Prop where
  eMulNeonSha3 : EMul Code.Arm.eMulNeonSha3 eMulWrites
  eMulNeon : EMul Code.Arm.eMulNeon eMulWrites
  eSquareNeonSha3 : ESquare Code.Arm.eSquareNeonSha3 eNarrowWrites
  eSquareNeon : ESquare Code.Arm.eSquareNeon eNarrowWrites
  eMulKNeonSha3 : EMulK Code.Arm.eMulKNeonSha3 eNarrowWrites
  eMulKNeon : EMulK Code.Arm.eMulKNeon eNarrowWrites
  kMulNeonSha3 : KMul Code.Arm.kMulNeonSha3 kMulWrites
  kMulNeon : KMul Code.Arm.kMulNeon kMulWrites

end FieldAsm.Statement.Arm
