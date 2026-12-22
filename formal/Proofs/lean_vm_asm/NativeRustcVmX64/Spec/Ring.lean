module

public import NativeRustcVmX64.Spec.Transcript
public import NativeRustcVmX64.Spec.Arrays
public import Bridge.Elf.X64.Spec.Got
public import NativeRustcVm.Ring.Rep
public import NativeVm.Model.Claims
public import Bridge.NativeRustcVmX64.Code.Vm.ColumnWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingClaimWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingCoefficients.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingPsi.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingSwitch.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingTarget.Names
public import Bridge.NativeRustcVmX64.Code.Vm.RingWeight.Names
public import Bridge.NativeRustcVmX64.Code.Vm.StackPoint.Names

/-!
# The contracts of ring switching and the stack weights on x86-64

The AArch64 contracts (`NativeRustcVmArm.Spec.Ring`) with the System V registers: arguments in
RDI, RSI, RDX, RCX, R8, R9, then on the stack above the return address (`stackArg`, mapped by
`ArgsOk`); an `EW` result through RDI, and an `Option<EW>` as its 8-byte discriminant
and 24-byte value (`OptEWAt`). Each function uses the stack below RSP
(`<fn>Stack` bytes: its pushes, its frame, its callees' return addresses and stacks; `StackOk` also
maps its return address at RSP) and returns with the callee-saved registers kept (and RSP 8 above,
`Spec`), no byte changed outside its outputs and that stack. rustc fixed the lengths of the arrays
(`f`, `g`: `8`; `s`, the coefficients: `64`) and passes only their pointers. The results are the
model's (`NativeVm.Model`):

- `ring_psi(value, g)` (`value` temporary at RSI; `g` RDX): `ringPsi value g` at RDI.
- `ring_coefficients(f, g, out)` (RDI, RSI, RDX): the 64 elements at `out` become
  `ringCoefficients f g`.
- `ring_target(s, f, g)` (RSI, RDX, RCX): `ringTarget s f g` at RDI.
- `ring_switch(t, s, out)` (RDI, RSI, RDX): the `RingW` holds the target and coefficients
  (`NativeRustcVm.Ring.RingWAt`) and the `TState` holds the next state. The compiler
  eliminated the discriminant of the always-successful `Option<()>`.
- `ring_weight(out, r, r', coefficients)` (RDI; RSI, RDX; RCX, R8; R9): `some (ringWeight r r'
  coefficients)`, for `|r| ≤ 36` (AArch64's bound: its only caller passes `KeccakOutW`'s point).
- `ring_claim_weight(out, p, r, coefficients, x)` (RDI; `p` RSI, RDX; `r` RCX, R8; R9; `x` the two
  words on the stack): `some (StackWeight.eval (.ring p r coefficients) x)`, for `|r| ≤ 36` and
  `|x| ≤ 64` (AArch64's bounds).
- `column_weight(out, p, point, stack_log, x)` (RDI; `p` RSI, RDX; `point` RCX, R8; R9; `x` the two
  words on the stack): `StackWeight.eval (.eq (stackPoint p point stackLog)) x` when the stack
  point fits its `pointCap + stackCap = 66` slots, else `none`; `|point| < 64`.
- `stack_point(p, point, stack_log, out)` (`p` RDI, RSI; `point` RDX, RCX; R8; R9, rustc fixed `out`'s
  length to `66`), `column_weight`'s callee: `stackPoint` at `out`, RAX = 1 and its length in RDX,
  or RAX = 0 (`None`) when longer than `66`; `|point| < 64` (the pair-copy loop's `and $62`). Its
  contract belongs with the layout's; it is stated here until the x86-64 layout area has one.
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model NativeRustcVm.Transcript NativeRustcVm.Ring
open NativeRustcVm (ewsOf EWsAt)
open LeanVM.Protocol.Verifier (Placement)

@[expose] public section

/-! ## Stacks -/

/-- The `ring_psi` frame plus its largest callee. -/
def ringPsiStack : Nat := 96 + max ewMulStack ewSquareStack
/-- The `ring_coefficients` frame plus its largest callee (`memcpy` needs no stack). -/
def ringCoefficientsStack : Nat := 304 + max ewMulStack ewSqIterStack
/-- The `ring_target` frame plus its largest callee. -/
def ringTargetStack : Nat := 1712 + max ringPsiStack (max polyEvalStack (max ewSqIterStack ewMulStack))
/-- The `ring_switch` frame plus its largest callee (`memset` needs no stack). -/
def ringSwitchStack : Nat := 464 + max sampleChallengesStack (max ringCoefficientsStack ringTargetStack)
/-- The `ring_weight` frame plus its largest callee (`memset` needs no stack). -/
def ringWeightStack : Nat := 1104 + max ewMulStack ewSquareStack
/-- The `ring_claim_weight` frame plus its largest callee. -/
def ringClaimWeightStack : Nat := 144 + max ringWeightStack (max eqEvalFnStack ewMulStack)
/-- The stack `stack_point` uses: 5 pushes, `selector_point`'s return address and stack. -/
def stackPointStack : Nat := 48 + selectorPointStack
/-- The `column_weight` frame plus its largest callee. -/
def columnWeightStack : Nat := 1600 + max stackPointStack eqEvalStack

/-! ## Arguments -/

/-- `RING_MAP_WIDTH`: `f`'s and `g`'s length. -/
def ringWidth : Nat := 8

/-- `stack_point`'s output: `66` elements of `E`. -/
def stackPointOut : Nat := 66

/-- The `n` elements of `E` from `a` (an array rustc passes by its pointer only). -/
def arr (m : MachineData) (a : BitVec 64) (n : Nat) : Array EW := (ewsOf m.dmem a n).toArray

/-- A readable array of `n` elements of `E` from `a`, apart from the `s` bytes below RSP and the
return address. -/
def ArrOk (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop :=
  Readable m a (24 * n) ∧ OffStack m a (24 * n) s

/-- An `Option<EW>` output (32 bytes) at `o`: readable, apart from the `s` bytes below RSP, the
return address and the `k` argument words above it. -/
def OptOutOk (m : MachineData) (o : BitVec 64) (s k : Nat) : Prop :=
  Readable m o 32 ∧ OffStack m o 32 s ∧ Apart o 32 (rspOf m + 8#64) (8 * k)

/-- The placement `p` in RSI (`variable_count`), RDX (`index`). -/
def placementArg (m : MachineData) : Placement := ⟨(reg m .rsi).toNat, (reg m .rdx).toNat⟩

/-! ## `ring_switch.rs` -/

/-- `ring_psi` uses the by-value input at RSI as its private Frobenius accumulator.
It must be separate from `g` (RDX) and the result (RDI). -/
def RingPsiPre (m : MachineData) : Prop :=
  let x := reg m .rsi; let g := reg m .rdx; let o := reg m .rdi
  StackOk m ringPsiStack ∧ ArrOk m x 1 ringPsiStack ∧
    ArrOk m g ringWidth ringPsiStack ∧ ArrOk m o 1 ringPsiStack ∧
    Apart x 24 g (24 * ringWidth) ∧ Apart x 24 o 24

/-- `ring_psi`'s postcondition. -/
def RingPsiPost (m m' : MachineData) : Prop :=
  let x := reg m .rsi; let o := reg m .rdi
  let v := NativeRustcVm.ewOf m.dmem x
  NativeRustcVm.EWAt m'.dmem o (ringPsi v (arr m (reg m .rdx) ringWidth)) ∧
    NativeRustcVm.EWAt m'.dmem x (EW.sqIter ringWidth v) ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o 24 q ∨ InRange x 24 q ∨
      InRange (stackBelow m ringPsiStack) ringPsiStack q) ∧ Saved m m'

/-- `ring_coefficients`'s precondition: `f` (RDI) and `g` (RSI), 8 elements each, `out` (RDX) 64,
apart from them. -/
def RingCoefficientsPre [Kraken.Labels] (m : MachineData) : Prop :=
  StackOk m ringCoefficientsStack ∧ ArrOk m (reg m .rdi) ringWidth ringCoefficientsStack ∧
    ArrOk m (reg m .rsi) ringWidth ringCoefficientsStack ∧
    ArrOk m (reg m .rdx) coeffCount ringCoefficientsStack ∧
    Apart (reg m .rdx) (24 * coeffCount) (reg m .rdi) (24 * ringWidth) ∧
    Apart (reg m .rdx) (24 * coeffCount) (reg m .rsi) (24 * ringWidth) ∧
    GotAt m ringCoefficientsStack [(reg m .rdi, 24 * ringWidth), (reg m .rsi, 24 * ringWidth),
      (reg m .rdx, 24 * coeffCount)] ["memcpy"]

/-- `ring_coefficients`'s postcondition. -/
def RingCoefficientsPost (m m' : MachineData) : Prop :=
  EWsAt m'.dmem (reg m .rdx)
      (ringCoefficients (arr m (reg m .rdi) ringWidth) (arr m (reg m .rsi) ringWidth)).toList ∧
    Changes m m' ringCoefficientsStack (reg m .rdx) (24 * coeffCount) ∧ Saved m m'

/-- `ring_target` reads the slices `s` (RSI) and the maps `f` (RDX), `g` (RCX);
RDI points to its field result. -/
def RingTargetPre (m : MachineData) : Prop :=
  StackOk m ringTargetStack ∧ ArrOk m (reg m .rsi) coeffCount ringTargetStack ∧
    ArrOk m (reg m .rdx) ringWidth ringTargetStack ∧ ArrOk m (reg m .rcx) ringWidth ringTargetStack ∧
    ArrOk m (reg m .rdi) 1 ringTargetStack

/-- `ring_target`'s postcondition. -/
def RingTargetPost (m m' : MachineData) : Prop :=
  NativeRustcVm.EWAt m'.dmem (reg m .rdi)
    (ringTarget (arr m (reg m .rsi) coeffCount) (arr m (reg m .rdx) ringWidth)
      (arr m (reg m .rcx) ringWidth)) ∧
    Changes m m' ringTargetStack (reg m .rdi) 24 ∧ Saved m m'

section
variable [Kraken.Labels]

/-- `ring_switch`'s precondition: the `TState` at RDI represents `s`; `s`'s 64 slices at RSI,
apart from the `TState` and from the `RingW` at RDX (`OutOk`). -/
def RingSwitchPre (a : NativeRustcVm.Region) (s : TState) (m : MachineData) : Prop :=
  let t := reg m .rdi; let sl := reg m .rsi; let o := reg m .rdx
  StackOk m ringSwitchStack ∧ RcAt m ringSwitchStack ∧ TStateAt m.dmem t a s ∧
    TStateOk m t a ringSwitchStack ∧ OutOk m t a o ringWBytes ringSwitchStack ∧
    ArrOk m sl coeffCount ringSwitchStack ∧ Apart sl (24 * coeffCount) t tstateBytes ∧
    Apart sl (24 * coeffCount) o ringWBytes ∧
    GotAt m ringSwitchStack [(t, tstateBytes), (a.addr, a.size), (o, ringWBytes),
      (sl, 24 * coeffCount), (rcAddr, 192)] ["memcpy", "memset"]

/-- `ring_switch` returns the exact target and coefficients and advances the transcript. -/
def RingSwitchPost (a : NativeRustcVm.Region) (s : TState) (m m' : MachineData) : Prop :=
  let t := reg m .rdi; let o := reg m .rdx
  let r := (ringSwitch (arr m (reg m .rsi) coeffCount)).run s
  (∃ target coefficients s', r = some ((target, coefficients), s') ∧
    RingWAt m'.dmem o target coefficients ∧ TStateAt m'.dmem t a s') ∧
    SameOutside m.dmem m'.dmem (fun q ↦ InRange o ringWBytes q ∨ InRange t tstateBytes q ∨
      InRange (stackBelow m ringSwitchStack) ringSwitchStack q) ∧ Saved m m'

end

/-! ## `stack.rs`'s weights -/

/-- `ring_weight`'s precondition: `r` (RSI, RDX; at most `36`), `r'` (RCX, R8), the 64
coefficients (R9), the `Option<EW>` at RDI. -/
def RingWeightPre [Kraken.Labels] (m : MachineData) : Prop :=
  StackOk m ringWeightStack ∧ (reg m .rdx).toNat ≤ 36 ∧
    SliceOk m (reg m .rsi) (reg m .rdx) ringWeightStack ∧
    SliceOk m (reg m .rcx) (reg m .r8) ringWeightStack ∧
    ArrOk m (reg m .r9) coeffCount ringWeightStack ∧ OptOutOk m (reg m .rdi) ringWeightStack 0 ∧
    GotAt m ringWeightStack [(reg m .rdi, 32), (reg m .rsi, 24 * (reg m .rdx).toNat),
      (reg m .rcx, 24 * (reg m .r8).toNat), (reg m .r9, 24 * coeffCount)] ["memset"]

/-- `ring_weight`'s postcondition. -/
def RingWeightPost (m m' : MachineData) : Prop :=
  OptEWAt m'.dmem (reg m .rdi) (some (ringWeight (slice m (reg m .rsi) (reg m .rdx))
      (slice m (reg m .rcx) (reg m .r8)) (arr m (reg m .r9) coeffCount))) ∧
    Changes m m' ringWeightStack (reg m .rdi) 32 ∧ Saved m m'

/-- `ring_claim_weight`'s precondition: `r` (RCX, R8; at most `36`), the 64 coefficients (R9),
`x` (stack words `0`, `1`; at most `64`), the `Option<EW>` at RDI. -/
def RingClaimWeightPre [Kraken.Labels] (m : MachineData) : Prop :=
  StackOk m ringClaimWeightStack ∧ ArgsOk m 2 ∧ (reg m .r8).toNat ≤ 36 ∧
    (stackArg m 1).toNat ≤ 64 ∧ SliceOk m (reg m .rcx) (reg m .r8) ringClaimWeightStack ∧
    ArrOk m (reg m .r9) coeffCount ringClaimWeightStack ∧
    SliceOk m (stackArg m 0) (stackArg m 1) ringClaimWeightStack ∧
    OptOutOk m (reg m .rdi) ringClaimWeightStack 2 ∧
    GotAt m ringClaimWeightStack [(reg m .rdi, 32), (reg m .rcx, 24 * (reg m .r8).toNat),
      (reg m .r9, 24 * coeffCount), (stackArg m 0, 24 * (stackArg m 1).toNat),
      (rspOf m + 8#64, 16)] ["memset"]

/-- `ring_claim_weight`'s postcondition. -/
def RingClaimWeightPost (m m' : MachineData) : Prop :=
  OptEWAt m'.dmem (reg m .rdi) (some (StackWeight.eval
      (.ring (placementArg m) (slice m (reg m .rcx) (reg m .r8)) (arr m (reg m .r9) coeffCount))
      (slice m (stackArg m 0) (stackArg m 1)))) ∧
    Changes m m' ringClaimWeightStack (reg m .rdi) 32 ∧ Saved m m'

/-- `stack_point`'s precondition: the point (RDX, RCX; fewer than `64` coordinates), the output's
`66` elements at R9. -/
def StackPointPre (m : MachineData) : Prop :=
  let o := reg m .r9; let n := 24 * stackPointOut
  StackOk m stackPointStack ∧ SliceOk m (reg m .rdx) (reg m .rcx) stackPointStack ∧
    Readable m o n ∧ OffStack m o n stackPointStack ∧
    Apart o n (reg m .rdx) (24 * (reg m .rcx).toNat) ∧ (reg m .rcx).toNat < 64

/-- `stack_point`'s postcondition. -/
def StackPointPost (m m' : MachineData) : Prop :=
  let o := reg m .r9; let n := (reg m .rcx).toNat + ((reg m .r8).toNat - (reg m .rdi).toNat)
  (if n ≤ stackPointOut then
      reg m' .rax = 1#64 ∧ (reg m' .rdx).toNat = n ∧
        EWsAt m'.dmem o (stackPoint ⟨(reg m .rdi).toNat, (reg m .rsi).toNat⟩
          (slice m (reg m .rdx) (reg m .rcx)) (reg m .r8).toNat).toList
    else reg m' .rax = 0#64) ∧
    Changes m m' stackPointStack o (24 * stackPointOut) ∧ Saved m m'

/-- `column_weight`'s precondition: `point` (RCX, R8; fewer than `64`, as `stack_point` needs),
`x` (stack words `0`, `1`), the `Option<EW>` at RDI. -/
def ColumnWeightPre (m : MachineData) : Prop :=
  StackOk m columnWeightStack ∧ ArgsOk m 2 ∧ SliceOk m (reg m .rcx) (reg m .r8) columnWeightStack ∧
    SliceOk m (stackArg m 0) (stackArg m 1) columnWeightStack ∧
    OptOutOk m (reg m .rdi) columnWeightStack 2 ∧ (reg m .r8).toNat < 64

/-- `column_weight`'s postcondition: `none` when the stack point does not fit its 66 slots. -/
def ColumnWeightPost (m m' : MachineData) : Prop :=
  OptEWAt m'.dmem (reg m .rdi)
      (if (reg m .r8).toNat + ((reg m .r9).toNat - (reg m .rsi).toNat) ≤ stackPointOut then
        some (StackWeight.eval (.eq (stackPoint (placementArg m) (slice m (reg m .rcx) (reg m .r8))
          (reg m .r9).toNat)) (slice m (stackArg m 0) (stackArg m 1)))
      else none) ∧
    Changes m m' columnWeightStack (reg m .rdi) 32 ∧ Saved m m'

end

end NativeRustcVmX64
