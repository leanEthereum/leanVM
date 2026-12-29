module

public import Bridge.NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW32Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW36Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW63Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.BufEW67Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqEvalFnOfProgramEvaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmArm.Code.Vm.IndexMleFrom.Names
public import Bridge.NativeRustcVmArm.Code.Vm.MultilinearEvalByOfMultilinearEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PaddingWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Powers.Names
public import Bridge.NativeRustcVmArm.Code.Vm.ProdE.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SelectorPoint.Names
public import Bridge.NativeRustcVmArm.Code.Vm.SumE.Names
public import NativeRustcVmArm.Spec.Field
public import NativeRustcVm.Arrays.Read

/-!
# The contracts of `field.rs`'s array functions and `Buf::extend` on AArch64

A slice argument is a pointer and a length in two registers; its elements are read as
`NativeRustcVm.ewsOf`. An `EW` argument is passed by address, and an `EW` result is written to
the address in X0. Each function uses the stack below SP (`<fn>Stack` bytes, callees included),
its slices are mapped, do not wrap and are apart from that stack (`Readable`, `OffStack`), and
it returns with the callee-saved registers and SP kept (`Saved`), no byte changed outside its
outputs and that stack. The results are the model's (`NativeVm.Model`):

- `sum_e(values)` (X1, X2): `sumE`. rustc specialised the unrolled body to its callers'
  lengths: `len ≤ 16`.
- `prod_e(values)` (X1, X2): `prodE`. rustc specialised the body to lengths `2 ≤ len ≤ 4`.
- `dot(left, right)` (X1–X4): `dot`.
- `powers(base, out)` (`base` X0; `out` X1, X2): `out` holds `powers base |out|`.
- `eq_eval(left, right)` (X1–X4): `eqEval`.
- `eq_kernel(point, out)` (X0–X3): `Some(2^|point|)` (X0 = 1, X1) with `out`'s first `2^|point|`
  elements `eqKernel point`, or `None` (X0 = 0) when `out` is shorter. The shift `1 << |point|` is
  `lsl` (modulo 64): `|point| < 64`.
- `poly_eval(coefficients, point)` (X1, X2; `point` X3): `polyEval`. Its bottom-tested loop needs
  at least one coefficient.
- `index_mle_from(generator, point)` (X1; X2, X3): `indexMleFrom`, updating the generator at X1.
- `padding_weight(point, n)` (X1, X2; X3): `paddingWeight`. The shifts are modulo 64, so
  `|point| < 64`.
- `selector_point(selector, out)` (X0; X1, X2): `out` holds `selectorPoint selector |out|`.
- `eq_eval_fn(n, |k| bit_e(selector, k), right)` (X1–X4; `Program::evaluate`'s closure):
  `eqEval (selectorPoint selector n) right`, with `min n |right| ≤ 64`.
- `multilinear_eval_by(n, |i| mle[i], point)` (X1; `mle` X2, X3; `point` X4, X5):
  `multilinearEval mle point`, with `n = |mle|` and at most five point coordinates.
- `Buf<EW, N>::extend(self, xs)` (X0; X1, X2; `N ∈ {30, 32, 36, 63, 67}`): W0 = 1 (`Some`) and
  the buffer holds its entries then `xs` when they fit, else W0 = 0 (`None`, leaving partial pushes).
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model
open NativeRustcVm (ewsOf ewOf wordOf bufEWOf BufEWAt EWAt EWsAt)

@[expose] public section

/-! ## Symbols -/


/-! ## Stacks -/

/-- The stack `sum_e` uses to save four callee-saved registers. -/
def sumEStack : Nat := 32
/-- The stack `prod_e` uses: its 96-byte frame, `EW::mul`'s included. -/
def prodEStack : Nat := 96 + ewMulStack
/-- The stack `dot` uses. -/
def dotStack : Nat := 96 + ewMulStack
/-- The stack `powers` uses. -/
def powersStack : Nat := 80 + ewMulStack
/-- The stack `eq_eval` uses. -/
def eqEvalStack : Nat := 144 + ewMulStack
/-- The stack `eq_kernel` uses. -/
def eqKernelStack : Nat := 128 + ewMulStack
/-- The stack `poly_eval` uses. -/
def polyEvalStack : Nat := 96 + ewMulStack
/-- The stack `index_mle_from` uses. -/
def indexMleFromStack : Nat := 96 + max ewMulStack ewSquareStack
/-- The stack `padding_weight` uses. -/
def paddingWeightStack : Nat := 192 + ewMulStack
/-- `selector_point` uses no stack. -/
def selectorPointStack : Nat := 0
/-- The stack `eq_eval_fn` uses. -/
def eqEvalFnStack : Nat := 144 + ewMulStack
/-- The stack `multilinear_eval_by` uses: 96 bytes of saved registers and 1632 of locals. -/
def mleStack : Nat := 1728 + ewMulStack
/-- `Buf::extend` uses no stack. -/
def bufExtendStack : Nat := 0

/-! ## Arguments -/

/-- The elements of the slice (`a`, `n`): `n` elements of `E` from `a`. -/
def slice (m : MachineData) (a : UInt64) (n : UInt64) : Array EW :=
  (ewsOf m.dmem a.toBitVec n.toNat).toArray

/-- A readable slice of `n` elements of `E` from `a`, apart from the `s` bytes below SP. -/
def SliceOk (m : MachineData) (a n : UInt64) (s : Nat) : Prop :=
  Readable m a.toBitVec (24 * n.toNat) ∧ OffStack m a.toBitVec (24 * n.toNat) s


/-! ## Contracts -/

/-- `sum_e`'s precondition: at most `16` values. rustc specialised the unrolled body to its
callers' lengths (`mu`, `16` entries; `msg` tails, at most `4`): blocks of four up to `16`, then
the rest one by one from `len & 28`, which is wrong from length `20` on. -/
def SumEPre (m : MachineData) : Prop :=
  StackOk m sumEStack ∧ m.regs.X2.toNat ≤ 16 ∧ SliceOk m m.regs.X1 m.regs.X2 sumEStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 sumEStack

/-- `sum_e`'s postcondition. -/
def SumEPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem m.regs.X0.toBitVec (sumE (slice m m.regs.X1 m.regs.X2)) ∧
    Changes m m' sumEStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `prod_e`'s precondition: `2 ≤ len ≤ 4`. -/
def ProdEPre (m : MachineData) : Prop :=
  StackOk m prodEStack ∧ 2 ≤ m.regs.X2.toNat ∧ m.regs.X2.toNat ≤ 4 ∧
    SliceOk m m.regs.X1 m.regs.X2 prodEStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 prodEStack

/-- `prod_e`'s postcondition. -/
def ProdEPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem m.regs.X0.toBitVec (prodE (slice m m.regs.X1 m.regs.X2)) ∧
    Changes m m' prodEStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `dot`'s precondition: neither slice empty (rustc's code reads at least one element). -/
def DotPre (m : MachineData) : Prop :=
  StackOk m dotStack ∧ SliceOk m m.regs.X1 m.regs.X2 dotStack ∧
    SliceOk m m.regs.X3 m.regs.X4 dotStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 dotStack ∧
    0 < min m.regs.X2.toNat m.regs.X4.toNat

/-- `dot`'s postcondition. -/
def DotPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem m.regs.X0.toBitVec
      (dot (slice m m.regs.X1 m.regs.X2) (slice m m.regs.X3 m.regs.X4)) ∧
    Changes m m' dotStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `powers`'s precondition. -/
def PowersPre (m : MachineData) : Prop :=
  StackOk m powersStack ∧ SliceOk m m.regs.X1 m.regs.X2 powersStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 powersStack ∧
    Apart m.regs.X0.toBitVec 24 m.regs.X1.toBitVec (24 * m.regs.X2.toNat)

/-- `powers`'s postcondition. -/
def PowersPost (m m' : MachineData) : Prop :=
  EWsAt m'.dmem m.regs.X1.toBitVec
      (powers (ewOf m.dmem m.regs.X0.toBitVec) m.regs.X2.toNat).toList ∧
    Changes m m' powersStack m.regs.X1.toBitVec (24 * m.regs.X2.toNat) ∧ Saved m m'

/-- `eq_eval`'s precondition. -/
def EqEvalPre (m : MachineData) : Prop :=
  StackOk m eqEvalStack ∧ SliceOk m m.regs.X1 m.regs.X2 eqEvalStack ∧
    SliceOk m m.regs.X3 m.regs.X4 eqEvalStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 eqEvalStack

/-- `eq_eval`'s postcondition. -/
def EqEvalPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem m.regs.X0.toBitVec
      (eqEval (slice m m.regs.X1 m.regs.X2) (slice m m.regs.X3 m.regs.X4)) ∧
    Changes m m' eqEvalStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `eq_kernel`'s precondition: `|point| < 64`, `out` apart from `point`. -/
def EqKernelPre (m : MachineData) : Prop :=
  StackOk m eqKernelStack ∧ m.regs.X1.toNat < 64 ∧ SliceOk m m.regs.X0 m.regs.X1 eqKernelStack ∧
    SliceOk m m.regs.X2 m.regs.X3 eqKernelStack ∧
    Apart m.regs.X0.toBitVec (24 * m.regs.X1.toNat) m.regs.X2.toBitVec (24 * m.regs.X3.toNat)

/-- `eq_kernel`'s postcondition. -/
def EqKernelPost (m m' : MachineData) : Prop :=
  (if 2 ^ m.regs.X1.toNat ≤ m.regs.X3.toNat then
      m'.regs.X0 = 1 ∧ m'.regs.X1.toNat = 2 ^ m.regs.X1.toNat ∧
        EWsAt m'.dmem m.regs.X2.toBitVec (eqKernel (slice m m.regs.X0 m.regs.X1)).toList
    else m'.regs.X0 = 0) ∧
    Changes m m' eqKernelStack m.regs.X2.toBitVec (24 * m.regs.X3.toNat) ∧ Saved m m'

/-- `poly_eval`'s precondition: at least one coefficient. -/
def PolyEvalPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let a := m.regs.X1.toBitVec; let p := m.regs.X3.toBitVec
  StackOk m polyEvalStack ∧ 1 ≤ m.regs.X2.toNat ∧ SliceOk m m.regs.X1 m.regs.X2 polyEvalStack ∧
    Readable m o 24 ∧ OffStack m o 24 polyEvalStack ∧
    Readable m p 24 ∧ OffStack m p 24 polyEvalStack ∧
    Apart o 24 a (24 * m.regs.X2.toNat) ∧ Apart o 24 p 24

/-- `poly_eval`'s postcondition. -/
def PolyEvalPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem m.regs.X0.toBitVec
      (polyEval (slice m m.regs.X1 m.regs.X2) (ewOf m.dmem m.regs.X3.toBitVec)) ∧
    Changes m m' polyEvalStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `index_mle_from`'s precondition. -/
def IndexMleFromPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let g := m.regs.X1.toBitVec; let ps := m.regs.X2.toBitVec
  StackOk m indexMleFromStack ∧ SliceOk m m.regs.X2 m.regs.X3 indexMleFromStack ∧
    Readable m o 24 ∧ OffStack m o 24 indexMleFromStack ∧
    Readable m g 24 ∧ OffStack m g 24 indexMleFromStack ∧
    Apart o 24 g 24 ∧ Apart o 24 ps (24 * m.regs.X3.toNat) ∧
    Apart g 24 ps (24 * m.regs.X3.toNat)

/-- `index_mle_from`'s postcondition. -/
def IndexMleFromPost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let g := m.regs.X1.toBitVec
  EWAt m'.dmem o (indexMleFrom (ewOf m.dmem g) (slice m m.regs.X2 m.regs.X3)) ∧
    EWAt m'.dmem g (EW.sqIter m.regs.X3.toNat (ewOf m.dmem g)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 24 p ∨ InRange g 24 p ∨
      InRange (stackBelow m indexMleFromStack) indexMleFromStack p) ∧ Saved m m'

/-- `padding_weight`'s precondition: `|point| < 64`. -/
def PaddingWeightPre (m : MachineData) : Prop :=
  StackOk m paddingWeightStack ∧ m.regs.X2.toNat < 64 ∧
    SliceOk m m.regs.X1 m.regs.X2 paddingWeightStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 paddingWeightStack

/-- `padding_weight`'s postcondition. -/
def PaddingWeightPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem m.regs.X0.toBitVec (paddingWeight (slice m m.regs.X1 m.regs.X2) m.regs.X3.toNat) ∧
    Changes m m' paddingWeightStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `selector_point`'s precondition. -/
def SelectorPointPre (m : MachineData) : Prop :=
  Readable m m.regs.X1.toBitVec (24 * m.regs.X2.toNat)

/-- `selector_point`'s postcondition. -/
def SelectorPointPost (m m' : MachineData) : Prop :=
  EWsAt m'.dmem m.regs.X1.toBitVec (selectorPoint m.regs.X0.toNat m.regs.X2.toNat).toList ∧
    Changes m m' selectorPointStack m.regs.X1.toBitVec (24 * m.regs.X2.toNat) ∧ Saved m m'

/-- `eq_eval_fn` (`Program::evaluate`'s closure)'s precondition: `min n |right| ≤ 64`. -/
def EqEvalFnOfProgramEvaluatePre (m : MachineData) : Prop :=
  StackOk m eqEvalFnStack ∧ min m.regs.X1.toNat m.regs.X4.toNat ≤ 64 ∧
    SliceOk m m.regs.X3 m.regs.X4 eqEvalFnStack ∧
    Readable m m.regs.X0.toBitVec 24 ∧ OffStack m m.regs.X0.toBitVec 24 eqEvalFnStack

/-- `eq_eval_fn` (`Program::evaluate`'s closure)'s postcondition. -/
def EqEvalFnOfProgramEvaluatePost (m m' : MachineData) : Prop :=
  EWAt m'.dmem m.regs.X0.toBitVec
      (eqEval (selectorPoint m.regs.X2.toNat m.regs.X1.toNat) (slice m m.regs.X3 m.regs.X4)) ∧
    Changes m m' eqEvalFnStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- The compiler unrolled level reduction through level four, the largest level needed by the
callers. `n` is the input slice length. -/
def MleOfMultilinearEvalPre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  StackOk m mleStack ∧ m.regs.X1 = m.regs.X3 ∧ m.regs.X5.toNat ≤ 5 ∧
    SliceOk m m.regs.X2 m.regs.X3 mleStack ∧ SliceOk m m.regs.X4 m.regs.X5 mleStack ∧
    Readable m o 24 ∧ OffStack m o 24 mleStack ∧
    Apart o 24 m.regs.X2.toBitVec (24 * m.regs.X3.toNat) ∧
    Apart o 24 m.regs.X4.toBitVec (24 * m.regs.X5.toNat)

/-- `multilinear_eval_by` (`multilinear_eval`'s closure)'s postcondition. -/
def MleOfMultilinearEvalPost (m m' : MachineData) : Prop :=
  EWAt m'.dmem m.regs.X0.toBitVec
      (multilinearEval (slice m m.regs.X2 m.regs.X3) (slice m m.regs.X4 m.regs.X5)) ∧
    Changes m m' mleStack m.regs.X0.toBitVec 24 ∧ Saved m m'

/-- `Buf<EW, N>::extend`'s precondition: a valid buffer (count at most `N`) at X0, the slice
(X1, X2) apart from it. -/
def BufEWExtendPre (N : Nat) (m : MachineData) : Prop :=
  (wordOf m.dmem m.regs.X0.toBitVec).toNat ≤ N ∧ Readable m m.regs.X0.toBitVec (8 + 24 * N) ∧
    Readable m m.regs.X1.toBitVec (24 * m.regs.X2.toNat) ∧
    Apart m.regs.X0.toBitVec (8 + 24 * N) m.regs.X1.toBitVec (24 * m.regs.X2.toNat)

/-- `Buf<EW, N>::extend`'s postcondition. -/
def BufEWExtendPost (N : Nat) (m m' : MachineData) : Prop :=
  (if (wordOf m.dmem m.regs.X0.toBitVec).toNat + m.regs.X2.toNat ≤ N then
      m'.regs.X0 = 1 ∧ BufEWAt m'.dmem m.regs.X0.toBitVec N
        (bufEWOf m.dmem m.regs.X0.toBitVec ++ (slice m m.regs.X1 m.regs.X2).toList)
    else m'.regs.X0 = 0) ∧
    Changes m m' bufExtendStack m.regs.X0.toBitVec (8 + 24 * N) ∧ Saved m m'

end

end NativeRustcVmArm
