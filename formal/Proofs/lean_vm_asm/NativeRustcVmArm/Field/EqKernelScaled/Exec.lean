module

public import NativeRustcVmArm.Arrays.Common
public import Bridge.NativeRustcVmArm.Code.Vm.FieldEqKernelScaled

/-! Symbolic checks for the 128-byte frame, the five scaled levels, and the two pair ABIs. -/

namespace NativeRustcVmArm.Field.EqKernelScaled

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.FieldEqKernelScaled NativeRustcVmArm.Arrays

@[expose] public section

/-- The saved registers follow the three-limb result slot at frame offset 8. -/
def slots : List (Nat × XReg) :=
  [(32, .X29), (40, .X30), (48, .X28), (56, .X27), (64, .X26), (72, .X25), (80, .X24),
    (88, .X23), (96, .X22), (104, .X21), (112, .X20), (120, .X19)]

def entS : SState := init [(128, true)] (.ptr 0 128)
def midS : SState := init [(128, true)] (.ptr 0 0)
def knownS (known : List (XReg × Sym)) : SState := init [(128, true)] (.ptr 0 0) known
def hdS (P : XReg) : SState := init [(128, true), (24, false)] (.ptr 0 0) [(P, .ptr 1 0)]
def tlS (P Q : XReg) : SState :=
  init [(128, true), (24, false), (24, false)] (.ptr 0 0) [(P, .ptr 1 0), (Q, .ptr 2 0)]

def hdOk (P : XReg) (S : SState) : Bool :=
  S.reg .X0 == some (.ptr 0 8) && S.reg .X1 == some (.reg .X20) &&
    S.reg .X2 == some (.ptr 1 0) && S.mem.isEmpty && S.sp == .ptr 0 0 &&
    calleeRegs.all fun r ↦ if r == P then S.reg r == some (.ptr 1 0) else S.reg r == some (.reg r)

/-- A product limb from the return slot. -/
def productWord (o : Nat) : Sym := .load 0 (8 + o) 8

/-- A low limb after adding the product. -/
def lowWord (o : Nat) : Sym := .bin .eor .W64 (productWord o) (.load 1 o 8)

def tlOk (P Q C : XReg) (S : SState) : Bool :=
  S.sp == .ptr 0 0 && S.reg P == some (.ptr 1 24) && S.reg Q == some (.ptr 2 24) &&
    S.reg C == some (.bin .sub .W64 (.reg C) (.lit 1)) &&
    (calleeRegs.all fun r ↦ r == P || r == Q || r == C || S.reg r == some (.reg r)) &&
    S.mem.all (fun w ↦ (w.r == 1 || w.r == 2) && w.off + w.n ≤ 24) &&
    ([0, 8, 16] : List Nat).all fun o ↦ (List.range 8).all fun i ↦
      findWrite 2 (o + i) S.mem == some (productWord o, i) &&
      findWrite 1 (o + i) S.mem == some (lowWord o, i)

end

end NativeRustcVmArm.Field.EqKernelScaled
