module

public import NativeRustcVmX64.Spec.Scaled
public import NativeRustcVmX64.Spec.Field
public import NativeVm.Model.Program
public import NativeRustcVm.Transcript.Rep
public import NativeRustcVmX64.Code.Vm.ProgramBlockValue.Names
public import NativeRustcVmX64.Code.Vm.ProgramEvaluate.Names

/-!
# The contracts of `program.rs` on x86-64

rustc passes the program (`Program { words }`, `&self`) as the words' address and count, an
`Option<EW>` result as the 24 bytes at the `sret` pointer RDI (`OptEWAt`), `&mut usize` as its
address. Each function uses the stack below RSP (`<fn>Stack` bytes: its pushes, its frame, its
callees' return addresses and stacks; `StackOk` also maps its return address at RSP) and returns
with the callee-saved registers kept, no byte changed outside its outputs and that stack. The
results are the model's (`NativeVm.Model.Program`):

- `block_value(&self, at, low)` (`out` RDI; the words RSI, RDX; `at` RCX; `low` R8, R9):
  `blockValue` of the program from the word `at` holds: its `Option` at `out`, and on `some` the
  word after the block at `at`.
- `evaluate(&self, point, low, scaled)` (`out` RDI; the words RSI, RDX; `point` RCX, R8; `low` R9,
  `2^BLOCK_LOG` elements; `scaled` the stack word `0`): `evaluate` of the program at `point`, at
  `out`; `low` and the `Scaled` are working space. rustc reads the count (word `4`) before any
  check, so the words are at least the header (`Program::new`'s check, the caller's).
-/

namespace NativeRustcVmX64

open NativeRustcX64 NativeVm.Model NativeRustcVm.Field
open NativeRustcVm (ewsOf wordsOf wordOf WordAt)
open NativeRustcVm.Transcript (OptEWAt)

@[expose] public section

/-! ## Stacks -/

/-- The stack `block_value` uses: 6 pushes, its 72-byte frame, `kmul`'s return address and
stack. -/
def programBlockValueStack : Nat := 128 + kmulStack

/-- The stack `evaluate` uses: 6 pushes, its 88-byte frame (the `at` cursor, `block_value`'s
result), the return address and stack of the largest of its callees' (`eq_kernel_scaled`,
`eq_eval_fn`, `block_value`, `EW::mul`). -/
def programEvaluateStack : Nat :=
  144 + max (max eqKernelScaledStack eqEvalFnStack) (max programBlockValueStack ewMulStack)

/-! ## Arguments -/

/-- The program of the `n` words from `a`. -/
def progOf (m : MachineData) (a n : BitVec 64) : NativeVm.Model.Program :=
  ⟨(wordsOf m.dmem a n.toNat).toArray⟩

/-- `low`'s length: `2^BLOCK_LOG` elements. -/
def lowCount : Nat := 2 ^ blockLog

/-- An area of `n` bytes at `a` the function reads or writes: data memory, not wrapping, apart from
the `s` bytes below RSP and the return address. -/
def AreaOk (m : MachineData) (a : BitVec 64) (n s : Nat) : Prop :=
  Readable m a n ∧ OffStack m a n s

/-! ## `block_value` -/

/-- `block_value`'s precondition: the words (RSI, RDX), `low` (R8, R9), the cursor `at` (RCX, 8
bytes) and `out` (RDI, 24 bytes), the outputs apart from each other and from the inputs. -/
def ProgramBlockValuePre (m : MachineData) : Prop :=
  let o := reg m .rdi; let w := reg m .rsi; let c := reg m .rcx
  let nw := 8 * (reg m .rdx).toNat; let nl := 16 * (reg m .r9).toNat
  StackOk m programBlockValueStack ∧ AreaOk m w nw programBlockValueStack ∧
    SliceOk m (reg m .r8) (reg m .r9) programBlockValueStack ∧ AreaOk m c 8 programBlockValueStack ∧
    AreaOk m o 24 programBlockValueStack ∧ Apart c 8 o 24 ∧ Apart c 8 w nw ∧
    Apart c 8 (reg m .r8) nl ∧ Apart o 24 w nw ∧ Apart o 24 (reg m .r8) nl

/-- `block_value`'s result: `blockValue` of the program from the word `at` holds. -/
def programBlockValueRes (m : MachineData) : Option (EW × Nat) :=
  (progOf m (reg m .rsi) (reg m .rdx)).blockValue (wordOf m.dmem (reg m .rcx)).toNat
    (slice m (reg m .r8) (reg m .r9))

/-- `block_value`'s postcondition. -/
def ProgramBlockValuePost (m m' : MachineData) : Prop :=
  let o := reg m .rdi; let c := reg m .rcx
  OptEWAt m'.dmem o ((programBlockValueRes m).map (·.1)) ∧
    (∀ v n, programBlockValueRes m = some (v, n) → WordAt m'.dmem c n.toUInt64) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 24 p ∨ InRange c 8 p ∨
      InRange (stackBelow m programBlockValueStack) programBlockValueStack p) ∧ Saved m m'

/-! ## `evaluate` -/

/-- `evaluate`'s precondition: the words (RSI, RDX), at least the header; `point` (RCX, R8);
`low` (R9) and the `Scaled` (stack word `0`), apart from each other and from the inputs; `out`
(RDI, 24 bytes) apart from all of them; the words, `low`, the `Scaled` and `out` apart from the
stack word. -/
def ProgramEvaluatePre (m : MachineData) : Prop :=
  let o := reg m .rdi; let w := reg m .rsi; let pt := reg m .rcx; let lo := reg m .r9
  let sc := stackArg m 0; let arg := rspOf m + 8#64
  let nw := 8 * (reg m .rdx).toNat; let np := 16 * (reg m .r8).toNat; let nl := 16 * lowCount
  StackOk m programEvaluateStack ∧ ArgsOk m 1 ∧ programHeader ≤ (reg m .rdx).toNat ∧
    AreaOk m w nw programEvaluateStack ∧ SliceOk m pt (reg m .r8) programEvaluateStack ∧
    AreaOk m lo nl programEvaluateStack ∧ AreaOk m sc scaledBytes programEvaluateStack ∧
    AreaOk m o 24 programEvaluateStack ∧
    Apart w nw arg 8 ∧ Apart lo nl arg 8 ∧ Apart sc scaledBytes arg 8 ∧ Apart o 24 arg 8 ∧
    Apart o 24 w nw ∧ Apart o 24 pt np ∧ Apart o 24 lo nl ∧ Apart o 24 sc scaledBytes ∧
    Apart lo nl w nw ∧ Apart lo nl pt np ∧ Apart lo nl sc scaledBytes ∧
    Apart sc scaledBytes w nw ∧ Apart sc scaledBytes pt np

/-- `evaluate`'s postcondition. -/
def ProgramEvaluatePost (m m' : MachineData) : Prop :=
  let o := reg m .rdi
  OptEWAt m'.dmem o ((progOf m (reg m .rsi) (reg m .rdx)).evaluate
      (slice m (reg m .rcx) (reg m .r8))) ∧
    SameOutside m.dmem m'.dmem (fun p ↦ InRange o 24 p ∨ InRange (reg m .r9) (16 * lowCount) p ∨
      InRange (stackArg m 0) scaledBytes p ∨
      InRange (stackBelow m programEvaluateStack) programEvaluateStack p) ∧ Saved m m'

end

end NativeRustcVmX64
