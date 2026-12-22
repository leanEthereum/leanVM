module

public import Bridge.NativeRustcVmArm.Code.Vm.ColumnWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingClaimWeight.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingCoefficients.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingPsi.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingTarget.Names
public import Bridge.NativeRustcVmArm.Code.Vm.RingWeight.Names
public import NativeRustcVmArm.Spec.Transcript
public import NativeRustcVmArm.Spec.Arrays
public import NativeRustcVm.Ring.Rep
public import NativeVm.Model.Claims

/-!
# The contracts of ring switching and the stack weights on AArch64

`ring_switch.rs`'s functions and `stack.rs`'s weights (`StackWeight.eval`). Each function uses the
stack below SP (`<fn>Stack` bytes, its callees' included; `StackOk` in its precondition) and
returns with the callee-saved registers and SP kept (`Saved`), no byte changed outside its outputs
and that stack. A slice of `E` is a pointer and a length in two registers (`slice`, `SliceOk`);
rustc fixed the lengths of the arrays (`f`, `g`: `8`; `s`, the coefficients: `64`) and passes
only their pointers. An `Option<EW>` result is the 32 bytes at X0 (`OptEWAt`).
The results are the model's (`NativeVm.Model`):

- `ring_psi(out, value, g)` (X0, X1, X2): `ringPsi value g` at `out`, using `value` as scratch.
- `ring_coefficients(f, g, out)` (X0, X1, X2): the 64 elements at `out` become
  `ringCoefficients f g`.
- `ring_target(out, s, f, g)` (X0 to X3): `ringTarget s f g` at `out`.
- `ring_switch(t, s, out)` (X0, X1, X2): the `RingW` at `out` holds the target and the
  coefficients (`NativeRustcVm.Ring.RingWAt`), and the `TState` holds the next state. There is
  no return flag: this function does not reject.
- `ring_weight(out, r, r', coefficients)` (X0; X1, X2; X3, X4; X5): `some (ringWeight r r'
  coefficients)`. rustc dropped the Rust's test `|r| ≤ pointCap` (its only caller passes
  `KeccakOutW`'s point, a `Buf<EW, 36>`): `|r| ≤ 36`.
- `ring_claim_weight(out, p, r, coefficients, x)` (X0; `p` X1, X2; `r` X3, X4; X5; `x` X6, X7):
  `some (StackWeight.eval (.ring p r coefficients) x)`; `|r| ≤ 36` and `|x| ≤ 64` (the shifts of
  `eq_above` are `lsr`; `x` is a point on the stack, `stackLog ≤ 30`).
- `column_weight(out, p, point, stack_log, x)` (X0; `p` X1, X2; `point` X3, X4; X5; `x` X6, X7):
  `StackWeight.eval (.eq (stackPoint p point stackLog)) x` when the stack point fits its
  `pointCap + stackCap = 66` slots, else `none`.
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Ring
open LeanVM.Protocol.Verifier (Placement)

@[expose] public section

/-! ## Symbols -/


/-! ## Stacks -/

/-- The `ring_psi` frame plus the largest of its callees' stacks. -/
def ringPsiStack : Nat := 112 + max ewMulStack ewSquareStack
/-- The `ring_coefficients` frame plus the largest of its callees' stacks. -/
def ringCoefficientsStack : Nat := 288 + max ewMulStack ewSqIterStack
/-- The `ring_target` frame plus the largest of its callees' stacks. -/
def ringTargetStack : Nat :=
  1712 + max (max ringPsiStack polyEvalStack) (max ewSqIterStack ewMulStack)
/-- The `ring_switch` frame plus the largest of its callees' stacks. -/
def ringSwitchStack : Nat :=
  464 + max ringTargetStack (max sampleChallengesStack ringCoefficientsStack)
/-- The `ring_weight` frame plus the largest of its callees' stacks. -/
def ringWeightStack : Nat := 1088 + max ewMulStack ewSquareStack
/-- The `ring_claim_weight` frame plus the largest of its callees' stacks. -/
def ringClaimWeightStack : Nat := 144 + max ringWeightStack eqEvalFnStack
/-- The `column_weight` frame plus the largest of its callees' stacks. -/
def columnWeightStack : Nat := 1632 + eqEvalStack

/-! ## Arguments -/

/-- `RING_MAP_WIDTH`: `f`'s and `g`'s length. -/
def ringWidth : Nat := 8

/-- The `n` elements of `E` from `a` (an array rustc passes by its pointer only). -/
def arr (m : MachineData) (a : UInt64) (n : Nat) : Array EW :=
  (NativeRustcVm.ewsOf m.dmem a.toBitVec n).toArray

/-- A readable array of `n` elements of `E` from `a`, apart from the `s` bytes below SP. -/
def ArrOk (m : MachineData) (a : UInt64) (n s : Nat) : Prop :=
  Readable m a.toBitVec (24 * n) ∧ OffStack m a.toBitVec (24 * n) s

/-- An `Option<EW>` output at `o`, apart from the `s` bytes below SP. -/
def OptOutOk (m : MachineData) (o : UInt64) (s : Nat) : Prop :=
  Readable m o.toBitVec 32 ∧ OffStack m o.toBitVec 32 s

/-- The placement `p` in X1 (`variable_count`), X2 (`index`). -/
def placementArg (m : MachineData) : Placement := ⟨m.regs.X1.toNat, m.regs.X2.toNat⟩

/-! ## `ring_switch.rs` -/

/-- The destination, a mutable copy of `value`, and `g`'s eight elements. -/
def RingPsiPre (m : MachineData) : Prop :=
  StackOk m ringPsiStack ∧ ArrOk m m.regs.X0 1 ringPsiStack ∧
    ArrOk m m.regs.X1 1 ringPsiStack ∧ ArrOk m m.regs.X2 ringWidth ringPsiStack ∧
    Apart m.regs.X1.toBitVec 24 m.regs.X2.toBitVec (24 * ringWidth) ∧
    Apart m.regs.X0.toBitVec 24 m.regs.X1.toBitVec 24

/-- The ring image is returned in memory. The by-value argument's copy is clobbered. -/
def RingPsiPost (m m' : MachineData) : Prop :=
  NativeRustcVm.EWAt m'.dmem m.regs.X0.toBitVec
      (ringPsi (NativeRustcVm.ewOf m.dmem m.regs.X1.toBitVec) (arr m m.regs.X2 ringWidth)) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange m.regs.X0.toBitVec 24 q ∨
      InRange m.regs.X1.toBitVec 24 q ∨ InRange (stackBelow m ringPsiStack) ringPsiStack q) ∧ Saved m m'

/-- `ring_coefficients`'s precondition: `f` (X0) and `g` (X1), 8 elements each, `out` (X2) 64,
apart from them. -/
def RingCoefficientsPre (m : MachineData) : Prop :=
  StackOk m ringCoefficientsStack ∧ ArrOk m m.regs.X0 ringWidth ringCoefficientsStack ∧
    ArrOk m m.regs.X1 ringWidth ringCoefficientsStack ∧
    ArrOk m m.regs.X2 coeffCount ringCoefficientsStack ∧
    Apart m.regs.X2.toBitVec (24 * coeffCount) m.regs.X0.toBitVec (24 * ringWidth) ∧
    Apart m.regs.X2.toBitVec (24 * coeffCount) m.regs.X1.toBitVec (24 * ringWidth)

/-- `ring_coefficients`'s postcondition. -/
def RingCoefficientsPost (m m' : MachineData) : Prop :=
  NativeRustcVm.EWsAt m'.dmem m.regs.X2.toBitVec
      (ringCoefficients (arr m m.regs.X0 ringWidth) (arr m m.regs.X1 ringWidth)).toList ∧
    Changes m m' ringCoefficientsStack m.regs.X2.toBitVec (24 * coeffCount) ∧ Saved m m'

/-- The destination at X0, `s` at X1, `f` at X2 and `g` at X3. -/
def RingTargetPre (m : MachineData) : Prop :=
  StackOk m ringTargetStack ∧ ArrOk m m.regs.X0 1 ringTargetStack ∧
    ArrOk m m.regs.X1 coeffCount ringTargetStack ∧
    ArrOk m m.regs.X2 ringWidth ringTargetStack ∧ ArrOk m m.regs.X3 ringWidth ringTargetStack

/-- `ring_target` stores the model result through X0. -/
def RingTargetPost (m m' : MachineData) : Prop :=
  NativeRustcVm.EWAt m'.dmem m.regs.X0.toBitVec
      (ringTarget (arr m m.regs.X1 coeffCount) (arr m m.regs.X2 ringWidth)
        (arr m m.regs.X3 ringWidth)) ∧
    Changes m m' ringTargetStack m.regs.X0.toBitVec 24 ∧ Saved m m'

section
variable [Kraken.Labels]

/-- `ring_switch`'s precondition: the `TState` at X0 represents `s`; `s`'s 64 slices at X1,
apart from the `TState` and from the `RingW` at X2 (`OutOk`). -/
def RingSwitchPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let sl := m.regs.X1.toBitVec; let o := m.regs.X2.toBitVec
  StackOk m ringSwitchStack ∧ RcAt m ringSwitchStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a ringSwitchStack ∧ OutOk m t a o ringWBytes ringSwitchStack ∧
    ArrOk m m.regs.X1 coeffCount ringSwitchStack ∧ Apart sl (24 * coeffCount) t tstateBytes ∧
    Apart sl (24 * coeffCount) o ringWBytes

/-- Ring switching always produces the model's target, coefficients and transcript. -/
def RingSwitchPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := m.regs.X0.toBitVec; let o := m.regs.X2.toBitVec
  (∃ x s', (ringSwitch (arr m m.regs.X1 coeffCount)).run s = some (x, s') ∧
      RingWAt m'.dmem o x.1 x.2 ∧ TStateAt m'.dmem t a s') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o ringWBytes q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m ringSwitchStack) ringSwitchStack q) ∧ Saved m m'

end

/-! ## `stack.rs`'s weights -/

/-- `ring_weight`'s precondition: `r` (X1, X2; at most `36`), `r'` (X3, X4), the 64
coefficients (X5), the `Option<EW>` at X0. -/
def RingWeightPre (m : MachineData) : Prop :=
  StackOk m ringWeightStack ∧ m.regs.X2.toNat ≤ 36 ∧
    SliceOk m m.regs.X1 m.regs.X2 ringWeightStack ∧
    SliceOk m m.regs.X3 m.regs.X4 ringWeightStack ∧
    ArrOk m m.regs.X5 coeffCount ringWeightStack ∧ OptOutOk m m.regs.X0 ringWeightStack

/-- `ring_weight`'s postcondition. -/
def RingWeightPost (m m' : MachineData) : Prop :=
  OptEWAt m'.dmem m.regs.X0.toBitVec (some (ringWeight (slice m m.regs.X1 m.regs.X2)
      (slice m m.regs.X3 m.regs.X4) (arr m m.regs.X5 coeffCount))) ∧
    Changes m m' ringWeightStack m.regs.X0.toBitVec 32 ∧ Saved m m'

/-- `ring_claim_weight`'s precondition: `r` (X3, X4; at most `36`), the 64 coefficients (X5),
`x` (X6, X7; at most `64`), the `Option<EW>` at X0. -/
def RingClaimWeightPre (m : MachineData) : Prop :=
  StackOk m ringClaimWeightStack ∧ m.regs.X4.toNat ≤ 36 ∧ m.regs.X7.toNat ≤ 64 ∧
    SliceOk m m.regs.X3 m.regs.X4 ringClaimWeightStack ∧
    ArrOk m m.regs.X5 coeffCount ringClaimWeightStack ∧
    SliceOk m m.regs.X6 m.regs.X7 ringClaimWeightStack ∧
    OptOutOk m m.regs.X0 ringClaimWeightStack

/-- `ring_claim_weight`'s postcondition. -/
def RingClaimWeightPost (m m' : MachineData) : Prop :=
  OptEWAt m'.dmem m.regs.X0.toBitVec (some (StackWeight.eval
      (.ring (placementArg m) (slice m m.regs.X3 m.regs.X4) (arr m m.regs.X5 coeffCount))
      (slice m m.regs.X6 m.regs.X7))) ∧
    Changes m m' ringClaimWeightStack m.regs.X0.toBitVec 32 ∧ Saved m m'

/-- `column_weight`'s precondition: `point` (X3, X4; fewer than `64`, as `stack_point` needs), `x`
(X6, X7), the `Option<EW>` at X0. -/
def ColumnWeightPre (m : MachineData) : Prop :=
  StackOk m columnWeightStack ∧ SliceOk m m.regs.X3 m.regs.X4 columnWeightStack ∧
    SliceOk m m.regs.X6 m.regs.X7 columnWeightStack ∧ OptOutOk m m.regs.X0 columnWeightStack ∧
    m.regs.X4.toNat < 64

/-- `column_weight`'s postcondition: `none` when the stack point does not fit its 66 slots. -/
def ColumnWeightPost (m m' : MachineData) : Prop :=
  OptEWAt m'.dmem m.regs.X0.toBitVec
      (if m.regs.X4.toNat + (m.regs.X5.toNat - m.regs.X1.toNat) ≤ 66 then
        some (StackWeight.eval (.eq (stackPoint (placementArg m) (slice m m.regs.X3 m.regs.X4)
          m.regs.X5.toNat)) (slice m m.regs.X6 m.regs.X7))
      else none) ∧
    Changes m m' columnWeightStack m.regs.X0.toBitVec 32 ∧ Saved m m'

end

end NativeRustcVmArm
