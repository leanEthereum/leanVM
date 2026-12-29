module

public import NativeRustcVmX64.Basic
public import NativeRustcVmX64.Spec.Field
public import NativeRustcVm.Arrays.Read
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW32Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW36Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW63Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW67Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.IndexMleFrom.Names
public import Bridge.NativeRustcVmX64.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PaddingWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Powers.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ProdE.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SelectorPoint.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumE.Names

/-!
# The contracts of `field.rs`'s array functions and `Buf::extend` on x86-64

The x86-64 ABI passes each slice in two registers (base, length). The element type `EW`
occupies 24 bytes. An `EW` result is written at the initial RDI, shifting the other
arguments one position to the right. Input `EW` values are passed by pointer. The
regions must be mapped, non-wrapping and disjoint from the function's stack and return
address. Writable regions are also disjoint from the inputs.

`eq_kernel` returns its optional count in RAX (tag) and RDX (count); `Buf::extend`
returns its success flag in AL.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model
open NativeRustcVm (ewsOf ewOf wordOf bufEWOf BufEWAt EWAt EWsAt)

@[expose] public section

/-! ## Stacks -/

/-- `sum_e` uses no stack. -/
def sumEStack : Nat := 0
/-- Depth through the callees, including the pushed return address. -/
def prodEStack : Nat := 112 + ewMulStack
def dotStack : Nat := 96 + ewMulStack
def powersStack : Nat := 112 + ewMulStack
def eqEvalStack : Nat := 160 + ewMulStack
def eqKernelStack : Nat := 112 + ewMulStack
def polyEvalStack : Nat := 96 + ewMulStack
def indexMleFromStack : Nat := 112 + max ewMulStack ewSquareStack
def paddingWeightStack : Nat := 192 + ewMulStack
/-- The existing `selector_point` contract reserves 16 bytes; raw `bt` uses no stack. -/
def selectorPointStack : Nat := 16
def eqEvalFnStack : Nat := 160 + ewMulStack
def mleStack : Nat := 1760 + ewMulStack
/-- `Buf<EW, N>::extend` pushes RBX. -/
def bufEWExtendStack : Nat := 8

/-! ## Arguments -/

/-- An extension-field element from its three limb words, in increasing address order. -/
def ewArg (c0 c1 c2 : BitVec 64) : EW := ⟨.ofBitVec c0, .ofBitVec c1, .ofBitVec c2⟩

/-- The `n` bytes from `a` are data memory and do not wrap around. -/
def Readable (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n

/-- The `n` bytes from `a` are apart from the `s` bytes of stack below RSP and the return address
at RSP. -/
def OffStack (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop :=
  Apart a n (stackBelow m s) (s + 8)

/-- The `n` cubic extension-field elements at `a`. -/
def slice (m : MachineData) (a n : BitVec 64) : Array EW :=
  (ewsOf m.dmem a n.toNat).toArray

/-- A readable slice of `n` elements from `a`, apart from the stack and return address. -/
def SliceOk (m : MachineData) (a n : BitVec 64) (s : Nat) : Prop :=
  Readable m a (24 * n.toNat) ∧ OffStack m a (24 * n.toNat) s

/-- A writable extension-field result, passed at RDI. -/
def EWResultOk (m : MachineData) (s : Nat) : Prop :=
  Readable m (reg m .rdi) 24 ∧ OffStack m (reg m .rdi) 24 s

/-- The result does not alias a slice of extension-field elements. -/
def EWResultApart (m : MachineData) (a n : BitVec 64) : Prop :=
  Apart (reg m .rdi) 24 a (24 * n.toNat)

/-- Memory changes only in the `s` bytes below RSP and the `n` bytes from `a`. -/
def Changes (m m' : MachineData) (s : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  SameOutside m.dmem m'.dmem (fun p ↦ InRange a n p ∨ InRange (stackBelow m s) s p)

/-! ## Contracts -/

/-- `sum_e`'s precondition: `len ≤ 16`. -/
def SumEPre (m : MachineData) : Prop :=
  StackOk m sumEStack ∧ (reg m .rdx).toNat ≤ 16 ∧
    SliceOk m (reg m .rsi) (reg m .rdx) sumEStack ∧ EWResultOk m sumEStack ∧
    EWResultApart m (reg m .rsi) (reg m .rdx)

/-- `sum_e`'s postcondition. -/
def SumEPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (sumE (slice m (reg m .rsi) (reg m .rdx))) ∧
    Changes m m' sumEStack (reg m .rdi) 24 ∧ Saved m m'

/-- `prod_e`'s precondition: `2 ≤ len ≤ 4`. -/
def ProdEPre (m : MachineData) : Prop :=
  StackOk m prodEStack ∧ 2 ≤ (reg m .rdx).toNat ∧ (reg m .rdx).toNat ≤ 4 ∧
    SliceOk m (reg m .rsi) (reg m .rdx) prodEStack ∧ EWResultOk m prodEStack ∧
    EWResultApart m (reg m .rsi) (reg m .rdx)

/-- `prod_e`'s postcondition. -/
def ProdEPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (prodE (slice m (reg m .rsi) (reg m .rdx))) ∧
    Changes m m' prodEStack (reg m .rdi) 24 ∧ Saved m m'

/-- `dot`'s precondition: neither slice empty (rustc's code reads at least one element). -/
def DotPre (m : MachineData) : Prop :=
  StackOk m dotStack ∧ SliceOk m (reg m .rsi) (reg m .rdx) dotStack ∧
    SliceOk m (reg m .rcx) (reg m .r8) dotStack ∧ EWResultOk m dotStack ∧
    EWResultApart m (reg m .rsi) (reg m .rdx) ∧ EWResultApart m (reg m .rcx) (reg m .r8) ∧
    0 < min (reg m .rdx).toNat (reg m .r8).toNat

/-- `dot`'s postcondition. -/
def DotPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (dot (slice m (reg m .rsi) (reg m .rdx))
      (slice m (reg m .rcx) (reg m .r8))) ∧
    Changes m m' dotStack (reg m .rdi) 24 ∧ Saved m m'

/-- `powers`'s precondition. -/
def PowersPre (m : MachineData) : Prop :=
  StackOk m powersStack ∧ SliceOk m (reg m .rsi) (reg m .rdx) powersStack ∧
    EWResultOk m powersStack ∧ EWResultApart m (reg m .rsi) (reg m .rdx)

/-- `powers`'s postcondition. -/
def PowersPost (m m' : MachineData) : Prop :=
  EWsAt m'.dmem (reg m .rsi)
      (powers (ewOf m.dmem (reg m .rdi)) (reg m .rdx).toNat).toList ∧
    Changes m m' powersStack (reg m .rsi) (24 * (reg m .rdx).toNat) ∧ Saved m m'

/-- `eq_eval`'s precondition. -/
def EqEvalPre (m : MachineData) : Prop :=
  StackOk m eqEvalStack ∧ SliceOk m (reg m .rsi) (reg m .rdx) eqEvalStack ∧
    SliceOk m (reg m .rcx) (reg m .r8) eqEvalStack ∧ EWResultOk m eqEvalStack ∧
    EWResultApart m (reg m .rsi) (reg m .rdx) ∧ EWResultApart m (reg m .rcx) (reg m .r8)

/-- `eq_eval`'s postcondition. -/
def EqEvalPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (eqEval (slice m (reg m .rsi) (reg m .rdx))
      (slice m (reg m .rcx) (reg m .r8))) ∧
    Changes m m' eqEvalStack (reg m .rdi) 24 ∧ Saved m m'

/-- `eq_kernel`'s precondition: `|point| < 64`, `out` apart from `point`. -/
def EqKernelPre (m : MachineData) : Prop :=
  StackOk m eqKernelStack ∧ (reg m .rsi).toNat < 64 ∧
    SliceOk m (reg m .rdi) (reg m .rsi) eqKernelStack ∧
    SliceOk m (reg m .rdx) (reg m .rcx) eqKernelStack ∧
    Apart (reg m .rdi) (24 * (reg m .rsi).toNat) (reg m .rdx) (24 * (reg m .rcx).toNat)

/-- `eq_kernel`'s postcondition. -/
def EqKernelPost (m m' : MachineData) : Prop :=
  (if 2 ^ (reg m .rsi).toNat ≤ (reg m .rcx).toNat then
      reg m' .rax = 1#64 ∧ (reg m' .rdx).toNat = 2 ^ (reg m .rsi).toNat ∧
        EWsAt m'.dmem (reg m .rdx) (eqKernel (slice m (reg m .rdi) (reg m .rsi))).toList
    else reg m' .rax = 0#64) ∧
    Changes m m' eqKernelStack (reg m .rdx) (24 * (reg m .rcx).toNat) ∧ Saved m m'

/-- `poly_eval`'s precondition: at least one coefficient. -/
def PolyEvalPre (m : MachineData) : Prop :=
  StackOk m polyEvalStack ∧ 1 ≤ (reg m .rdx).toNat ∧
    SliceOk m (reg m .rsi) (reg m .rdx) polyEvalStack ∧
    Readable m (reg m .rcx) 24 ∧ OffStack m (reg m .rcx) 24 polyEvalStack ∧
    EWResultOk m polyEvalStack ∧ EWResultApart m (reg m .rsi) (reg m .rdx) ∧
    Apart (reg m .rdi) 24 (reg m .rcx) 24

/-- `poly_eval`'s postcondition. -/
def PolyEvalPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (polyEval (slice m (reg m .rsi) (reg m .rdx))
      (ewOf m.dmem (reg m .rcx))) ∧
    Changes m m' polyEvalStack (reg m .rdi) 24 ∧ Saved m m'

/-- The output, the writable generator-power slot, and the point are disjoint. -/
def IndexMleFromPre (m : MachineData) : Prop :=
  StackOk m indexMleFromStack ∧ SliceOk m (reg m .rdx) (reg m .rcx) indexMleFromStack ∧
    EWResultOk m indexMleFromStack ∧ EWResultApart m (reg m .rdx) (reg m .rcx) ∧
    Readable m (reg m .rsi) 24 ∧ OffStack m (reg m .rsi) 24 indexMleFromStack ∧
    Apart (reg m .rdi) 24 (reg m .rsi) 24 ∧
    Apart (reg m .rsi) 24 (reg m .rdx) (24 * (reg m .rcx).toNat)

/-- `index_mle_from`'s postcondition. -/
def IndexMleFromPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (indexMleFrom (ewOf m.dmem (reg m .rsi))
      (slice m (reg m .rdx) (reg m .rcx))) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange (reg m .rdi) 24 p ∨
      InRange (reg m .rsi) 24 p ∨ InRange (stackBelow m indexMleFromStack) indexMleFromStack p) ∧
    Saved m m'

/-- `padding_weight`'s precondition: `|point| < 64`. -/
def PaddingWeightPre (m : MachineData) : Prop :=
  StackOk m paddingWeightStack ∧ (reg m .rdx).toNat < 64 ∧
    SliceOk m (reg m .rsi) (reg m .rdx) paddingWeightStack ∧ EWResultOk m paddingWeightStack ∧
    EWResultApart m (reg m .rsi) (reg m .rdx)

/-- `padding_weight`'s postcondition. -/
def PaddingWeightPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (paddingWeight (slice m (reg m .rsi) (reg m .rdx))
      (reg m .rcx).toNat) ∧ Changes m m' paddingWeightStack (reg m .rdi) 24 ∧ Saved m m'

/-- `selector_point`'s precondition. -/
def SelectorPointPre (m : MachineData) : Prop :=
  StackOk m selectorPointStack ∧ SliceOk m (reg m .rsi) (reg m .rdx) selectorPointStack

/-- `selector_point`'s postcondition. -/
def SelectorPointPost (m m' : MachineData) : Prop :=
  EWsAt m'.dmem (reg m .rsi) (selectorPoint (reg m .rdi).toNat (reg m .rdx).toNat).toList ∧
    Changes m m' selectorPointStack (reg m .rsi) (24 * (reg m .rdx).toNat) ∧ Saved m m'

/-- `eq_eval_fn` (`eq_above`'s closure)'s precondition: `min n |right| ≤ 64`. -/
def EqEvalFnOfProgramEvaluatePre (m : MachineData) : Prop :=
  StackOk m eqEvalFnStack ∧ min (reg m .rsi).toNat (reg m .r8).toNat ≤ 64 ∧
    SliceOk m (reg m .rcx) (reg m .r8) eqEvalFnStack ∧ EWResultOk m eqEvalFnStack ∧
    EWResultApart m (reg m .rcx) (reg m .r8)

/-- `eq_eval_fn` (`eq_above`'s closure)'s postcondition. -/
def EqEvalFnOfProgramEvaluatePost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (eqEval (selectorPoint (reg m .rdx).toNat (reg m .rsi).toNat)
      (slice m (reg m .rcx) (reg m .r8))) ∧
    Changes m m' eqEvalFnStack (reg m .rdi) 24 ∧ Saved m m'

/-- `multilinear_eval_by` (`multilinear_eval`'s closure)'s precondition: `n = |mle|`,
`|point| < 64`. -/
def MleOfMultilinearEvalPre (m : MachineData) : Prop :=
  StackOk m mleStack ∧ reg m .rsi = reg m .rcx ∧ (reg m .r9).toNat < 64 ∧
    SliceOk m (reg m .rdx) (reg m .rcx) mleStack ∧ SliceOk m (reg m .r8) (reg m .r9) mleStack ∧
    EWResultOk m mleStack ∧ EWResultApart m (reg m .rdx) (reg m .rcx) ∧
    EWResultApart m (reg m .r8) (reg m .r9)

/-- `multilinear_eval_by` (`multilinear_eval`'s closure)'s postcondition. -/
def MleOfMultilinearEvalPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem (reg m .rdi) (multilinearEval (slice m (reg m .rdx) (reg m .rcx))
      (slice m (reg m .r8) (reg m .r9))) ∧
    Changes m m' mleStack (reg m .rdi) 24 ∧ Saved m m'

/-- `Buf<EW, N>::extend`'s precondition: a valid buffer (count at most `N`) at RDI, the slice
(RSI, RDX) apart from it, both apart from the stack. -/
def BufEWExtendPre (N : Nat) (m : MachineData) : Prop :=
  StackOk m bufEWExtendStack ∧ (wordOf m.dmem (reg m .rdi)).toNat ≤ N ∧
    Readable m (reg m .rdi) (8 + 24 * N) ∧ Readable m (reg m .rsi) (24 * (reg m .rdx).toNat) ∧
    Apart (reg m .rdi) (8 + 24 * N) (reg m .rsi) (24 * (reg m .rdx).toNat) ∧
    OffStack m (reg m .rdi) (8 + 24 * N) bufEWExtendStack ∧
    OffStack m (reg m .rsi) (24 * (reg m .rdx).toNat) bufEWExtendStack

/-- `Buf<EW, N>::extend`'s postcondition. -/
def BufEWExtendPost (N : Nat) (m m' : MachineData) : Prop :=
  (if (wordOf m.dmem (reg m .rdi)).toNat + (reg m .rdx).toNat ≤ N then
      boolRet m' = 1 ∧ BufEWAt m'.dmem (reg m .rdi) N
        (bufEWOf m.dmem (reg m .rdi) ++ (slice m (reg m .rsi) (reg m .rdx)).toList)
    else boolRet m' = 0) ∧
    Changes m m' bufEWExtendStack (reg m .rdi) (8 + 24 * N) ∧ Saved m m'

end

end NativeRustcVmX64
