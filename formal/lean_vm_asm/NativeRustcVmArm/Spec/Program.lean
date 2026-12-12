module

public import NativeRustcVmArm.Spec.Scaled
public import NativeRustcVmArm.Spec.Field
public import NativeVm.Model.Program
public import NativeRustcVm.Transcript.Rep
public import NativeRustcVmArm.Code.Vm.ProgramBlockValue.Names
public import NativeRustcVmArm.Code.Vm.ProgramEvaluate.Names

/-!
# The contracts of `program.rs` on AArch64

rustc passes the program (`Program { words }`, `&self`) as the words' address and count, an
`Option<EW>` result as the 24 bytes at the `sret` pointer X0 (`OptEWAt`), `&mut usize` as its
address. Each function uses the stack below SP (`<fn>Stack` bytes: its frame and its callees'
stacks; `StackOk`) and returns with the callee-saved registers and SP kept, no byte changed outside
its outputs and that stack. The results are the model's (`NativeVm.Model.Program`):

- `block_value(&self, at, low)` (`out` X0; the words X1, X2; `at` X3; `low` X4, X5):
  `blockValue` of the program from the word `at` holds: its `Option` at `out`, and on `some` the
  word after the block at `at`.
- `evaluate(&self, point, low, scaled)` (`out` X0; the words X1, X2; `point` X3, X4; `low` X5,
  `2^BLOCK_LOG` elements; `scaled` X6): `evaluate` of the program at `point`, at `out`; `low` and
  the `Scaled` are working space. After checking the point's length, rustc reads the count
  (word `4`) without a bounds check, so the caller supplies at least the header (`Program::new`).
-/

namespace NativeRustcVmArm

open NativeRustcArm NativeVm.Model NativeRustcVm.Field
open NativeRustcVm (ewsOf wordsOf wordOf WordAt)
open NativeRustcVm.Transcript (OptEWAt)

@[expose] public section

/-! ## Stacks -/

/-- The stack `block_value` uses: its 128-byte frame and `kmul`'s stack. -/
def programBlockValueStack : Nat := 128 + kmulStack

/-- The stack `evaluate` uses: its 144-byte frame (the `at` cursor, `block_value`'s result) and the
largest of its callees' stacks (`eq_kernel_scaled`, `eq_eval_fn`, `block_value`, `EW::mul`). -/
def programEvaluateStack : Nat :=
  144 + max (max eqKernelScaledStack eqEvalFnStack) (max programBlockValueStack ewMulStack)

/-! ## Arguments -/

/-- The program of the `n` words from `a`. -/
def progOf (m : MachineData) (a n : UInt64) : NativeVm.Model.Program :=
  ⟨(wordsOf m.dmem a.toBitVec n.toNat).toArray⟩

/-- `low`'s length: `2^BLOCK_LOG` elements. -/
def lowCount : Nat := 2 ^ blockLog

/-- An area of `n` bytes at `a` the function reads or writes: data memory, not wrapping, apart from
the `s` bytes below SP. -/
def AreaOk (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop :=
  Readable m a n ∧ OffStack m a n s

/-! ## `block_value` -/

/-- `block_value`'s precondition: the words (X1, X2), `low` (X4, X5), the cursor `at` (X3, 8
bytes) and `out` (X0, 24 bytes), the outputs apart from each other and from the inputs. -/
def ProgramBlockValuePre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let w := m.regs.X1.toBitVec; let c := m.regs.X3.toBitVec
  let nw := 8 * m.regs.X2.toNat; let nl := 16 * m.regs.X5.toNat
  StackOk m programBlockValueStack ∧ AreaOk m w nw programBlockValueStack ∧
    SliceOk m m.regs.X4 m.regs.X5 programBlockValueStack ∧ AreaOk m c 8 programBlockValueStack ∧
    AreaOk m o 24 programBlockValueStack ∧ Apart c 8 o 24 ∧ Apart c 8 w nw ∧
    Apart c 8 m.regs.X4.toBitVec nl ∧ Apart o 24 w nw ∧ Apart o 24 m.regs.X4.toBitVec nl

/-- `block_value`'s result: `blockValue` of the program from the word `at` holds. -/
def programBlockValueRes (m : MachineData) : Option (EW × Nat) :=
  (progOf m m.regs.X1 m.regs.X2).blockValue (wordOf m.dmem m.regs.X3.toBitVec).toNat
    (slice m m.regs.X4 m.regs.X5)

/-- `block_value`'s postcondition. -/
def ProgramBlockValuePost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let c := m.regs.X3.toBitVec
  OptEWAt m'.dmem o ((programBlockValueRes m).map (·.1)) ∧
    (∀ v n, programBlockValueRes m = some (v, n) → WordAt m'.dmem c n.toUInt64) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 24 p ∨ InRange c 8 p ∨
      InRange (stackBelow m programBlockValueStack) programBlockValueStack p) ∧ Saved m m'

/-! ## `evaluate` -/

/-- `evaluate`'s precondition: the words (X1, X2), at least the header; `point` (X3, X4); `low`
(X5) and the `Scaled` (X6), apart from each other and from the inputs; `out` (X0, 24 bytes) apart
from all of them. -/
def ProgramEvaluatePre (m : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec; let w := m.regs.X1.toBitVec; let pt := m.regs.X3.toBitVec
  let lo := m.regs.X5.toBitVec; let sc := m.regs.X6.toBitVec
  let nw := 8 * m.regs.X2.toNat; let np := 16 * m.regs.X4.toNat; let nl := 16 * lowCount
  StackOk m programEvaluateStack ∧ programHeader ≤ m.regs.X2.toNat ∧
    AreaOk m w nw programEvaluateStack ∧ SliceOk m m.regs.X3 m.regs.X4 programEvaluateStack ∧
    AreaOk m lo nl programEvaluateStack ∧ AreaOk m sc scaledBytes programEvaluateStack ∧
    AreaOk m o 24 programEvaluateStack ∧
    Apart o 24 w nw ∧ Apart o 24 pt np ∧ Apart o 24 lo nl ∧ Apart o 24 sc scaledBytes ∧
    Apart lo nl w nw ∧ Apart lo nl pt np ∧ Apart lo nl sc scaledBytes ∧
    Apart sc scaledBytes w nw ∧ Apart sc scaledBytes pt np

/-- `evaluate`'s postcondition. -/
def ProgramEvaluatePost (m m' : MachineData) : Prop :=
  let o := m.regs.X0.toBitVec
  OptEWAt m'.dmem o ((progOf m m.regs.X1 m.regs.X2).evaluate (slice m m.regs.X3 m.regs.X4)) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 24 p ∨
      InRange m.regs.X5.toBitVec (16 * lowCount) p ∨ InRange m.regs.X6.toBitVec scaledBytes p ∨
      InRange (stackBelow m programEvaluateStack) programEvaluateStack p) ∧ Saved m m'

end

end NativeRustcVmArm
