module

public import StackOffsetsX64.Program
public import StackOffsetsX64.RunImage
public import StackOffsetsX64.Singleton
import StackOffsetsX64.MachineSteps
import all Kraken.Mem

/-!
# The run from `_start` to the stub's comparison, for the cases 0 to 2

This module composes the stub, `stack_offsets` and the checks after its return into one run of the test program, from
`_start` at `0x4002f0` to the stub's comparison of the result with the case's expected offsets, the `repz cmpsq` at
`0x4004ea`. It covers the selector bytes `0`, `1` and `2`: the empty input `[]` and the one-entry inputs `[0]` and
`[63]`, whose runs do not reach the sort functions.

`stockSmallCaseRunFailsOrReachesCompare` holds for any executable with `ProgramWithoutSortAt` and the admission
placement, and `stockFileSmallCaseRunFailsOrReachesCompare` for the executable that `stockProgramWithoutSortOfSlice`
returns from a file's stub bytes. Both are about the runs of `hostSetupStep`, so they rest on the host-call premise.
Their other premises are those of `stockEntryOutcome`, with `StockSmallCaseRunImage` in place of `StockEntryImage`, a
selector byte `0`, `1` or `2`, and DF clear at `_start`. Every run reaches `fail` at `0x40050f` in a state with
`StockSetupFailed`, because `argc` is not 2 or a host call of the setup did not return its success value, or reaches
`0x4004ea` in `StockCompareReady`: RSP and RBX, RBP and R13 to R15 hold what the checks require (R12 passed its check
and then took the record's address), the result holds the case's length as its capacity and its length and the
case's expected log size, RCX is the length, RSI the result's data pointer, RDI the case's expected offsets pointer,
each of the RCX qwords at RSI equals the qword at RDI, ZF is set and DF is clear. The `fail` branch is typed: the
checks after the return jump to `fail` too, when the length or the log size differs, and no run here takes those
jumps. At those jumps RBX holds its sentinel and RDI `0x405008`, while every `StockSetupFailed` state with `argc = 2`
and an accepted byte has RBX = `byte - 48` (`stockSetupFailedRbxSelector`); an `example` below checks that no such
state has the sentinel in RBX.

The run has four parts:

1. `stockCliSetupFailsOrDone` and `stockAdmissionRunOutcome`, from `_start` to the entry state `stockFixtureEntry` of
   `stack_offsets`, or to `fail` with the cause of the failure. The run's proofs read `stockFixtureEntry` through
   `stockFixtureEntryData`.
2. The entry premises of `stack_offsets`: `EmptyEntry` for case 0, and `SingletonEntry` with the cursor `HEAP_START`
   for cases 1 and 2. They follow from `StockSmallCaseRunImage` at `_start`, from `StockSetupDone` (the arena that the
   first `mmap` zero-filled, the stack that `mprotect` opened, and every byte below the guard region as at `_start`)
   and from the two stores of the call setup.
3. `emptyReturns` or `singletonReturnsKeepsDf`, a run of `step1` that `hostSetupStepOfStep1` lifts.
4. The 32 rows of the checks after the return, `stockReturnChecksCode`, from `0x400449` to `0x4004ea`, which
   `ProgramWithoutSortAt` places. They read RSP and the sentinels, which the body restores, the record's address in
   `selected_case` and the record's words, which the body does not write, and the result, which the body writes.

The run stops at `0x4004ea`. Kraken has no `cmps`, so the stub holds `repz cmpsq` as raw bytes, which a step cannot
execute: no theorem states that the comparison sets ZF, that the run reaches `exit`, or the exit code. The state at
`0x4004ea` states the comparison's operands, which a model of `repz cmpsq` needs: the count, the two pointers, equal
qwords from RSI and RDI upward, and DF clear.

DF clear at `_start` is a premise on the entry state, not an image fact: Linux starts a process with DF clear, and the
loader is not modeled. The host calls keep DF (`HostSyscallFrame`), and no row of the run writes it, so it is clear at
`0x4004ea`. It makes `StockCompareReady` the precondition that a model of `cmps` needs for a count of 2 or more, where
DF decides which qwords the comparison reads. For the cases here, of count 0 or 1, the comparison's outcome does not
depend on DF: it compares no pair or the one pair at RSI and RDI, and DF changes only RSI and RDI after it.

`stockSmallCaseRunPremisesSatisfiable` shows that the premises of `stockFileSmallCaseRunFailsOrReachesCompare` hold
together for the synthetic file `stockSmallCaseRunEntryFile`, the entry state `stockSmallCaseRunEntryState byte` and
the selector byte `byte`, for each of the bytes `0`, `1` and `2`, and an `example` applies
`stockFileSmallCaseRunFailsOrReachesCompare` to them. Neither is the linked image or the state that Linux builds.

The cases 3 to 10 are not covered: cases 3, 4 and 8 to 10 reach the sort functions, whose rows `ProgramWithoutSortAt`
does not hold, and cases 5 to 7 are rejected before the call.
-/
@[expose] public section

open StackOffsetsX64.Admission StackOffsetsX64.Program StackOffsetsX64.Singleton StackOffsetsX64.MachineSteps
open StackOffsetsX64.Allocator (alignUp8)
open StackOffsetsX64.TextLookup (Executes)

namespace StackOffsetsX64.StockRun

/-! ## The checks after the return -/

/-- The 32 rows of the stub from the return address `0x400449` to the comparison `repz cmpsq` at `0x4004ea`, with
their addresses and sizes in the linked stub: the check of RSP, the checks of the six sentinels, and the checks of
the result's capacity, length and log size against the selected case record. -/
def stockReturnChecksCode : List (Int64 × Kraken.Sized Directive) :=
  [ (0x400449, ⟨⸨dir| cmp    $0x10011000,%rsp⸩, 7⟩)
  , (0x400450, ⟨⸨dir| jne reject_abi⸩, 6⟩)
  , (0x400456, ⟨⸨dir| movabs $0x1122334455667788,%rax⸩, 10⟩)
  , (0x400460, ⟨⸨dir| cmp    %rax,%rbx⸩, 3⟩)
  , (0x400463, ⟨⸨dir| jne reject_abi⸩, 6⟩)
  , (0x400469, ⟨⸨dir| movabs $0x2233445566778899,%rax⸩, 10⟩)
  , (0x400473, ⟨⸨dir| cmp    %rax,%rbp⸩, 3⟩)
  , (0x400476, ⟨⸨dir| jne reject_abi⸩, 6⟩)
  , (0x40047c, ⟨⸨dir| movabs $0x33445566778899aa,%rax⸩, 10⟩)
  , (0x400486, ⟨⸨dir| cmp    %rax,%r12⸩, 3⟩)
  , (0x400489, ⟨⸨dir| jne reject_abi⸩, 2⟩)
  , (0x40048b, ⟨⸨dir| movabs $0x445566778899aabb,%rax⸩, 10⟩)
  , (0x400495, ⟨⸨dir| cmp    %rax,%r13⸩, 3⟩)
  , (0x400498, ⟨⸨dir| jne reject_abi⸩, 2⟩)
  , (0x40049a, ⟨⸨dir| movabs $0x5566778899aabbcc,%rax⸩, 10⟩)
  , (0x4004a4, ⟨⸨dir| cmp    %rax,%r14⸩, 3⟩)
  , (0x4004a7, ⟨⸨dir| jne reject_abi⸩, 2⟩)
  , (0x4004a9, ⟨⸨dir| movabs $0x66778899aabbccdd,%rax⸩, 10⟩)
  , (0x4004b3, ⟨⸨dir| cmp    %rax,%r15⸩, 3⟩)
  , (0x4004b6, ⟨⸨dir| jne reject_abi⸩, 2⟩)
  , (0x4004b8, ⟨⸨dir| lea    0x4b49(%rip),%rdi⸩, 7⟩)
  , (0x4004bf, ⟨⸨dir| mov    0x4b62(%rip),%r12⸩, 7⟩)
  , (0x4004c6, ⟨⸨dir| mov    0x8(%r12),%rcx⸩, 5⟩)
  , (0x4004cb, ⟨⸨dir| cmp    %rcx,(%rdi)⸩, 3⟩)
  , (0x4004ce, ⟨⸨dir| jne reject_abi⸩, 2⟩)
  , (0x4004d0, ⟨⸨dir| cmp    %rcx,0x10(%rdi)⸩, 4⟩)
  , (0x4004d4, ⟨⸨dir| jne fail⸩, 2⟩)
  , (0x4004d6, ⟨⸨dir| mov    0x18(%r12),%rax⸩, 5⟩)
  , (0x4004db, ⟨⸨dir| cmp    %rax,0x18(%rdi)⸩, 4⟩)
  , (0x4004df, ⟨⸨dir| jne fail⸩, 2⟩)
  , (0x4004e1, ⟨⸨dir| mov    0x8(%rdi),%rsi⸩, 4⟩)
  , (0x4004e5, ⟨⸨dir| mov    0x10(%r12),%rdi⸩, 5⟩) ]

/-- The two labels that the checks after the return jump to. -/
def stockReturnCheckLabels : List (Kraken.Label × Int64) := [("reject_abi", 0x400508), ("fail", 0x40050f)]

/-- `e` holds the rows of the checks after the return at their addresses and binds their two labels. -/
abbrev StockReturnChecksAt (e : Executable) : Prop :=
  TextLookup.RowsAt stockReturnChecksCode stockReturnCheckLabels e

/-- `stockStubText` holds the rows of the checks after the return and binds their labels. -/
private theorem stockStubTextReturnChecksAt : StockReturnChecksAt stockStubText :=
  TextLookup.RowsAt.of_check (by decide +kernel) (by decide +kernel)

/-- An executable with `ProgramWithoutSortAt` holds the rows of the checks after the return, as `stockStubText` does,
and binds their labels, which are among the stub's. -/
private theorem returnChecksOfProgram {e : Executable} (placed : ProgramWithoutSortAt e) :
    StockReturnChecksAt e where
  directiveAt pc instr row := placed.stubRow (stockStubTextReturnChecksAt.directiveAt pc instr row)
    (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
  labelAt name addr label := placed.stubLabels name addr
    ((show stockReturnCheckLabels ⊆ stockStubLabels by decide) label)

/-! ## Steps of the forms that the checks add -/

/-- Unfolds one instruction's interpretation down to its effects. -/
local macro "interpret" : tactic => `(tactic| simp only [Directives.interp, Directive.interp, Instr.interp,
  Operation.interp, Operand.interp, RegOrMem.interp, RelRegOrMem.interp, AddrExpr.interp, ConstExpr.interp!,
  MachineData.load, MachineData.store, MachineData.set, MachineData.setReg, get_low64, get_low32,
  set_low64, set_low32, Kraken.Effects.All, Kraken.Effects.All_require_read_access,
  Kraken.Effects.All_require_write_access, Width.bits, Width.bytes])

section Forms

variable {e : Executable} {pc : Int64} {n : Nat}

/-- The step of `lea disp(%rip),%d`: the address `a` that the displacement gives into `d`. -/
private theorem leaRipStep {d : Reg64} {disp : Int64} {a : BitVec 64}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64 (.lea (.low d .W64) ⟨some .rip, none, .int64 disp⟩)), n⟩)
    (address : BitVec.ofInt 64 ((pc + .ofNat n).toInt + 0 + disp.toInt) = a)
    (s : MachineData) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d a }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, address]
  exact post

/-- A 64-bit base register plus a displacement, as Kraken computes the address of `disp(%b)`. -/
private theorem baseDisplacement (x : BitVec 64) (disp : Int64) :
    BitVec.ofInt 64 ((x.take 64).signed + 0 + disp.toInt) = x + disp.toBitVec := by
  simp only [BitVec.take, BitVec.signed, BitVec.extractLsb'_eq_self, Int.add_zero, BitVec.ofInt_add,
    BitVec.ofInt_toInt, Int64.toInt]

/-- The step of a 64-bit load `mov disp(%b),%d`, when the eight bytes at `a`, which is `b + disp`, hold `v`. -/
private theorem loadDisp64Step {d b : Reg64} {disp : Int64} {v : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.mov (.reg (.low d .W64)) (.regOrMem (.mem ⟨some (.reg b), none, .int64 disp⟩)))), n⟩)
    (s : MachineData) {a : BitVec 64} (address : s.regs.get64 b + disp.toBitVec = a)
    (slot : s.dmem.loadInt a 8 = some v) (P : MachineState → Prop)
    (post : P ⟨{ s with regs := s.regs.set64 d (BitVec.ofInt 64 v) }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  simp only [BitVec.toAddressSize, AddressSize.address_size, baseDisplacement, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_eq, address, slot]
  exact post

/-- The step of `cmp %r,disp(%b)` on 64 bits, when the eight bytes at `a`, which is `b + disp`, hold `v`: the zero
flag set exactly when the word `v` equals `r`. -/
private theorem cmpMemReg64Step {r b : Reg64} {disp : Int64} {v : Int}
    (h : Executes e pc ⟨.instr (.regular .W64 .W64
      (.cmp (.mem ⟨some (.reg b), none, .int64 disp⟩) (.regOrMem (.reg (.low r .W64))))), n⟩)
    (s : MachineData) {a : BitVec 64} (address : s.regs.get64 b + disp.toBitVec = a)
    (slot : s.dmem.loadInt a 8 = some v) (P : MachineState → Prop)
    (post : ∀ status : StatusFlags, (status.zf = true ↔ BitVec.ofInt 64 v = s.regs.get64 r) →
      P ⟨{ s with status }, pc + .ofNat n⟩) : step1 e ⟨s, pc⟩ P := by
  rw [h]; interpret
  simp only [BitVec.toAddressSize, AddressSize.address_size, baseDisplacement, BitVec.zeroExtend_eq_setWidth,
    BitVec.setWidth_eq, address, slot]
  refine post _ ?_
  simp only [StatusFlags.from_result, BitVec.zero_eq, beq_iff_eq]
  rw [BitVec.sub_eq_iff_eq_add, BitVec.zero_add]

end Forms

/-- A word read back from its unsigned value. -/
private theorem wordOfNat (x : BitVec 64) : BitVec.ofInt 64 (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Steps the check of one sentinel: `movabs $k,%rax`, `cmp %rax,%r` and the `jne` to `reject_abi`, which falls
through when `held` shows that `r` holds `k`. -/
local macro "sentinel_check " checks:ident abi:ident i:num j:num k:num held:ident : tactic => `(tactic| (
  refine stepThen (movImm64Step (($checks).executes (i := $i) rfl) _ _ ?_)
  refine stepThen (cmp64RRStep (($checks).executes (i := $j) rfl) _ _ fun st _ zf => ?_)
  refine stepThen (jccStep (($checks).executes (i := $k) rfl) $abi _ _ ?_)
  simp only [CondCode.interp, zf.mpr (by simp only [Reg64s.get64, Reg64s.set64, $held:ident]; decide), Bool.not_true,
    Bool.cond_false]))

/-- The checks after the return, from `0x400449` to the comparison at `0x4004ea`, when they all pass: RSP is
`0x10011000`, the six registers hold the sentinels, `selected_case` holds the address `record` of a case record whose
length, expected offsets pointer and expected log size are `length`, `expected` and `log`, and the result buffer
holds the capacity `length`, the data pointer `data`, the length `length` and the log size `log`. The run reaches
`0x4004ea` with RCX the length, RSI the data pointer, RDI the expected offsets pointer and ZF set, with RSP, RBX, RBP
and R13 to R15 as before, and with memory and DF unchanged. -/
private theorem returnChecksPass {e : Executable} (checks : StockReturnChecksAt e) (s : MachineData)
    (rsp : s.regs.rsp = 0x10011000) (rbx : s.regs.rbx = 0x1122334455667788)
    (rbp : s.regs.rbp = 0x2233445566778899) (r12 : s.regs.r12 = 0x33445566778899aa)
    (r13 : s.regs.r13 = 0x445566778899aabb) (r14 : s.regs.r14 = 0x5566778899aabbcc)
    (r15 : s.regs.r15 = 0x66778899aabbccdd) (record : BitVec 64) (length data expected log : UInt64)
    (selected : s.dmem.loadInt 0x405028#64 8 = some (record.toNat : Int))
    (recordLength : s.dmem.loadInt (record + 8#64) 8 = some (length.toNat : Int))
    (recordExpected : s.dmem.loadInt (record + 16#64) 8 = some (expected.toNat : Int))
    (recordLog : s.dmem.loadInt (record + 24#64) 8 = some (log.toNat : Int))
    (capacity : s.dmem.loadInt 0x405008#64 8 = some (length.toNat : Int))
    (resultLength : s.dmem.loadInt 0x405018#64 8 = some (length.toNat : Int))
    (resultLog : s.dmem.loadInt 0x405020#64 8 = some (log.toNat : Int))
    (dataPointer : s.dmem.loadInt 0x405010#64 8 = some (data.toNat : Int)) :
    Eventually (step1 e) (fun t => t.pc = 0x4004ea ∧ t.data.regs.rcx = length ∧ t.data.regs.rsi = data ∧
      t.data.regs.rdi = expected ∧ t.data.status.zf = true ∧ t.data.df = s.df ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r13 = s.regs.r13 ∧ t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, 0x400449⟩ := by
  have abi := checks.labelAt "reject_abi" 0x400508 (by decide)
  have failAt := checks.labelAt "fail" 0x40050f (by decide)
  refine stepThen (cmp64RIStep (checks.executes (i := 0) rfl) _ _ fun st _ zf => ?_)
  refine stepThen (jccStep (checks.executes (i := 1) rfl) abi _ _ ?_)
  simp only [CondCode.interp, zf.mpr (by simp only [Reg64s.get64, rsp]; decide), Bool.not_true, Bool.cond_false]
  sentinel_check checks abi 2 3 4 rbx
  sentinel_check checks abi 5 6 7 rbp
  sentinel_check checks abi 8 9 10 r12
  sentinel_check checks abi 11 12 13 r13
  sentinel_check checks abi 14 15 16 r14
  sentinel_check checks abi 17 18 19 r15
  refine stepThen (leaRipStep (a := 0x405008#64) (checks.executes (i := 20) rfl) (by decide) _ _ ?_)
  refine stepThen (loadRipStep (a := 0x405028#64) (checks.executes (i := 21) rfl) (by decide) _ (by exact selected) _
    ?_)
  refine stepThen (loadDisp64Step (checks.executes (i := 22) rfl) _
    (by simp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, wordOfNat]; rfl) (by exact recordLength) _ ?_)
  refine stepThen (cmpMemReg64Step (checks.executes (i := 23) rfl) _ (by rfl) (by exact capacity) _ fun st zf => ?_)
  refine stepThen (jccStep (checks.executes (i := 24) rfl) abi _ _ ?_)
  simp only [CondCode.interp, zf.mpr rfl, Bool.not_true, Bool.cond_false]
  refine stepThen (cmpMemReg64Step (checks.executes (i := 25) rfl) _ (by rfl) (by exact resultLength) _ fun st zf => ?_)
  refine stepThen (jccStep (checks.executes (i := 26) rfl) failAt _ _ ?_)
  simp only [CondCode.interp, zf.mpr rfl, Bool.not_true, Bool.cond_false]
  refine stepThen (loadDisp64Step (checks.executes (i := 27) rfl) _
    (by simp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, wordOfNat]; rfl) (by exact recordLog) _ ?_)
  refine stepThen (cmpMemReg64Step (checks.executes (i := 28) rfl) _ (by rfl) (by exact resultLog) _ fun st zf => ?_)
  have z : st.zf = true := zf.mpr rfl
  refine stepThen (jccStep (checks.executes (i := 29) rfl) failAt _ _ ?_)
  simp only [CondCode.interp, z, Bool.not_true, Bool.cond_false]
  refine stepThen (loadDisp64Step (checks.executes (i := 30) rfl) _ (by rfl) (by exact dataPointer) _ ?_)
  refine stepThen (loadDisp64Step (checks.executes (i := 31) rfl) _
    (by simp only [Reg64s.get64, Reg64s.set64, UInt64.toBitVec_ofBitVec, wordOfNat]; rfl) (by exact recordExpected)
    _ ?_)
  exact .done _ ⟨rfl, restored _, restored _, restored _, z, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The state at the comparison -/

/-- The state `t` of a run for case `index` at the comparison `repz cmpsq` at `0x4004ea`, after every check that
follows the return of `stack_offsets` has passed: the fields give the comparison's operands and the values that the
checks compared. -/
structure StockCompareReady (index : Fin stockCaseArguments.length) (t : MachineState) : Prop where
  /-- The run is at the comparison. -/
  pc : t.pc = 0x4004ea
  /-- RSP is the stack top that the call left, as the first check requires. -/
  rsp : t.data.regs.rsp = 0x10011000
  /-- RBX holds its sentinel, as its check requires. -/
  rbx : t.data.regs.rbx = 0x1122334455667788
  /-- RBP holds its sentinel, as its check requires. -/
  rbp : t.data.regs.rbp = 0x2233445566778899
  /-- R13 holds its sentinel, as its check requires. R12 passed its check and then took the record's address. -/
  r13 : t.data.regs.r13 = 0x445566778899aabb
  /-- R14 holds its sentinel, as its check requires. -/
  r14 : t.data.regs.r14 = 0x5566778899aabbcc
  /-- R15 holds its sentinel, as its check requires. -/
  r15 : t.data.regs.r15 = 0x66778899aabbccdd
  /-- The result's capacity, at `0x405008`, is the case's length. -/
  capacity : t.data.dmem.loadInt 0x405008#64 8 = some ((stockCaseLength index).toNat : Int)
  /-- RSI is the result's data pointer, the word at `0x405010`. -/
  dataPointer : t.data.dmem.loadInt 0x405010#64 8 = some (t.data.regs.rsi.toNat : Int)
  /-- The result's length, at `0x405018`, is the case's length. -/
  length : t.data.dmem.loadInt 0x405018#64 8 = some ((stockCaseLength index).toNat : Int)
  /-- The log size, at `0x405020`, is the case record's expected log size. -/
  log : t.data.dmem.loadInt 0x405020#64 8 = some ((stockCaseExpectedWords index).2.toNat : Int)
  /-- RCX, the comparison's count, is the case's length. -/
  count : t.data.regs.rcx = stockCaseLength index
  /-- RDI is the case record's expected offsets pointer. -/
  expected : t.data.regs.rdi = (stockCaseExpectedWords index).1
  /-- For each of the `RCX` qwords, the result's offset at RSI and the expected offset at RDI are present and
  equal. -/
  offsets : ∀ j < (stockCaseLength index).toNat, ∃ v : Int,
    t.data.dmem.loadInt (t.data.regs.rsi.toBitVec + BitVec.ofNat 64 (8 * j)) 8 = some v ∧
    t.data.dmem.loadInt (t.data.regs.rdi.toBitVec + BitVec.ofNat 64 (8 * j)) 8 = some v
  /-- ZF is set, by the check of the log size, so a count of zero leaves it set. -/
  zf : t.data.status.zf = true
  /-- DF is clear, so a comparison of two or more qwords steps RSI and RDI up. -/
  df : t.data.df = false

/-! ## From the return to the comparison, for a case of length 0 or 1 -/

/-- The facts at the entry of `stack_offsets` that the checks after the return read and the body does not write: the
six sentinels, DF clear, the record's address in `selected_case` and the record's last three words. -/
private structure ReturnCheckFacts (s : MachineData) (index : Fin stockCaseArguments.length) : Prop where
  rbx : s.regs.rbx = 0x1122334455667788
  rbp : s.regs.rbp = 0x2233445566778899
  r12 : s.regs.r12 = 0x33445566778899aa
  r13 : s.regs.r13 = 0x445566778899aabb
  r14 : s.regs.r14 = 0x5566778899aabbcc
  r15 : s.regs.r15 = 0x66778899aabbccdd
  df : s.df = false
  selected : s.dmem.loadInt 0x405028#64 8 = some ((stockCaseRecordAddress index).toNat : Int)
  recordLength : s.dmem.loadInt (stockCaseRecordAddress index + 8#64) 8 = some ((stockCaseLength index).toNat : Int)
  recordExpected : s.dmem.loadInt (stockCaseRecordAddress index + 16#64) 8 =
    some ((stockCaseExpectedWords index).1.toNat : Int)
  recordLog : s.dmem.loadInt (stockCaseRecordAddress index + 24#64) 8 =
    some ((stockCaseExpectedWords index).2.toNat : Int)

/-- Two memories that agree on the eight bytes from `a` give the same eight-byte load at `a`. -/
private theorem loadKept {m m' : DataMem} {a : BitVec 64} (fits : a.toNat + 8 ≤ 2 ^ 64)
    (keep : ∀ b : BitVec 64, a.toNat ≤ b.toNat → b.toNat < a.toNat + 8 → m'.get? b = m.get? b) :
    m'.loadInt a 8 = m.loadInt a 8 :=
  loadInt_congr fun i hi => keep _ (by address_bound) (by address_bound)

/-- A case record lies in `[0x403000, 0x403160)`. -/
private theorem recordBounds (index : Fin stockCaseArguments.length) :
    0x403000 ≤ (stockCaseRecordAddress index).toNat ∧ (stockCaseRecordAddress index).toNat + 32 ≤ 0x403160 := by
  have bound : index.val < 11 := index.isLt
  simp only [stockCaseRecordAddress, BitVec.toNat_ofNat]
  omega

/-- The facts carry over to a later memory that has the same bytes in the case records and in `selected_case`. -/
private theorem ReturnCheckFacts.kept {s : MachineData} {index : Fin stockCaseArguments.length}
    (facts : ReturnCheckFacts s index) (m : DataMem)
    (keep : ∀ b : BitVec 64,
      (0x403000 ≤ b.toNat ∧ b.toNat < 0x403160) ∨ (0x405028 ≤ b.toNat ∧ b.toNat < 0x405030) →
      m.get? b = s.dmem.get? b) :
    m.loadInt 0x405028#64 8 = some ((stockCaseRecordAddress index).toNat : Int) ∧
    m.loadInt (stockCaseRecordAddress index + 8#64) 8 = some ((stockCaseLength index).toNat : Int) ∧
    m.loadInt (stockCaseRecordAddress index + 16#64) 8 = some ((stockCaseExpectedWords index).1.toNat : Int) ∧
    m.loadInt (stockCaseRecordAddress index + 24#64) 8 = some ((stockCaseExpectedWords index).2.toNat : Int) := by
  have bounds := recordBounds index
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [loadKept (by decide) fun b low high => keep b (.inr (by address_bound))]
    exact facts.selected
  · rw [loadKept (by address_bound) fun b low high => keep b (.inl (by address_bound))]
    exact facts.recordLength
  · rw [loadKept (by address_bound) fun b low high => keep b (.inl (by address_bound))]
    exact facts.recordExpected
  · rw [loadKept (by address_bound) fun b low high => keep b (.inl (by address_bound))]
    exact facts.recordLog

/-- An eight-byte load at `a` reads zero when each of the eight bytes from `a` is zero. -/
private theorem loadZeros {m : DataMem} {a : BitVec 64} (fits : a.toNat + 8 ≤ 2 ^ 64)
    (zeros : ∀ b : BitVec 64, a.toNat ≤ b.toNat → b.toNat < a.toNat + 8 → m.get? b = some 0) :
    m.loadInt a 8 = some 0 := by
  rw [loadKept (m := (∅ : DataMem).storeInt a 8 0) fits fun b low high => by
    rw [zeros b low high, zeroByte ⟨low, high⟩ fits]]
  exact loadStoreNat _ _ 0 (by decide)

/-- From the entry of `stack_offsets` for a case of length 1 whose input word holds `k`, under `SingletonEntry` with
the cursor `HEAP_START` and the facts of the checks, the run returns and passes the checks: it reaches the comparison
with the result's offset 0 and the case's expected offset 0, when the case's expected log size is `k`. -/
private theorem singletonReachesCompare {e : Executable} (placed : ProgramWithoutSortAt e) (s : MachineData)
    (index : Fin stockCaseArguments.length) (k : Nat) (entry : SingletonEntry s 0x20000000 k)
    (facts : ReturnCheckFacts s index) (length : stockCaseLength index = 1)
    (log : (stockCaseExpectedWords index).2.toNat = k)
    (expectedBelow : (stockCaseExpectedWords index).1.toNat + 8 ≤ 0x403160 ∨
      (0x403d70 ≤ (stockCaseExpectedWords index).1.toNat ∧ (stockCaseExpectedWords index).1.toNat + 8 ≤ 0x403da0))
    (expectedWord : s.dmem.loadInt (stockCaseExpectedWords index).1.toBitVec 8 = some 0) :
    Eventually (step1 e) (StockCompareReady index) ⟨s, 0x400120⟩ := by
  refine eventually_trans _ _ _ _ (singletonReturnsKeepsDf placed.fixture s 0x20000000 k entry (by decide)) ?_
  rintro ⟨t, pc⟩ ⟨⟨atReturn, rsp, rbx, rbp, r12, r13, r14, r15, capacity, data, resultLength, resultLog, -, -,
    -, -, zero, frame⟩, df⟩
  obtain rfl : pc = 0x400449 := atReturn
  have rounded : alignUp8 0x20000000 = 0x20000000 := rfl
  simp only [rounded] at data zero frame
  have keep : ∀ b : BitVec 64, b.toNat < 0x405000 ∨ (0x405028 ≤ b.toNat ∧ b.toNat < 0x10010fa8) →
      t.dmem.get? b = s.dmem.get? b := fun b out => frame b (by omega) (by omega) (by omega)
  obtain ⟨selected, recordLength, recordExpected, recordLog⟩ :=
    facts.kept t.dmem fun b inside => keep b (by omega)
  refine eventually_weaken _ _ _ _ ?_ (returnChecksPass (returnChecksOfProgram placed) t rsp (rbx.trans facts.rbx)
    (rbp.trans facts.rbp) (r12.trans facts.r12) (r13.trans facts.r13) (r14.trans facts.r14) (r15.trans facts.r15)
    (stockCaseRecordAddress index) (stockCaseLength index) 0x20000008 (stockCaseExpectedWords index).1
    (stockCaseExpectedWords index).2 selected recordLength recordExpected recordLog
    (by rw [capacity, length]; rfl) (by rw [resultLength, length]; rfl) (by rw [resultLog, log]) data)
  rintro u ⟨pcU, rcx, rsi, rdi, zf, dfU, mem, rspU, rbxU, rbpU, r13U, r14U, r15U⟩
  refine ⟨pcU, rspU.trans rsp, rbxU.trans (rbx.trans facts.rbx), rbpU.trans (rbp.trans facts.rbp),
    r13U.trans (r13.trans facts.r13), r14U.trans (r14.trans facts.r14), r15U.trans (r15.trans facts.r15), ?_, ?_, ?_,
    ?_, rcx, rdi, ?_, zf, dfU.trans (df.trans facts.df)⟩
  all_goals rw [mem]
  · rw [capacity, length]; rfl
  · rw [data, rsi]; rfl
  · rw [resultLength, length]; rfl
  · rw [resultLog, log]
  · intro j hj
    rw [length] at hj
    obtain rfl : j = 0 := by simp at hj; omega
    refine ⟨0, ?_, ?_⟩
    · rw [rsi]
      exact loadZeros (by decide) fun b low high => zero b (by address_bound) (by address_bound)
    · rw [rdi, show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero,
        loadKept (by address_bound) fun b low high => keep b (by address_bound)]
      exact expectedWord

/-- From the entry of `stack_offsets` for a case of length 0, under `EmptyEntry` and the facts of the checks, the run
returns and passes the checks: it reaches the comparison with a count of zero, when the case's expected log size is
zero. -/
private theorem emptyReachesCompare {e : Executable} (placed : ProgramWithoutSortAt e) (s : MachineData)
    (index : Fin stockCaseArguments.length) (entry : EmptyEntry s) (facts : ReturnCheckFacts s index)
    (length : stockCaseLength index = 0) (log : (stockCaseExpectedWords index).2 = 0) :
    Eventually (step1 e) (StockCompareReady index) ⟨s, 0x400120⟩ := by
  refine eventually_trans _ _ _ _ (emptyReturns placed.fixture.1 s entry) ?_
  rintro ⟨t, pc⟩ ⟨atReturn, rsp, rbx, rbp, r12, r13, r14, r15, df, capacity, data, resultLength, resultLog,
    frame⟩
  obtain rfl : pc = 0x400449 := atReturn
  obtain ⟨selected, recordLength, recordExpected, recordLog⟩ :=
    facts.kept t.dmem fun b inside => frame b (by omega) (by omega)
  refine eventually_weaken _ _ _ _ ?_ (returnChecksPass (returnChecksOfProgram placed) t rsp (rbx.trans facts.rbx)
    (rbp.trans facts.rbp) (r12.trans facts.r12) (r13.trans facts.r13) (r14.trans facts.r14) (r15.trans facts.r15)
    (stockCaseRecordAddress index) (stockCaseLength index) 8 (stockCaseExpectedWords index).1
    (stockCaseExpectedWords index).2 selected recordLength recordExpected recordLog
    (by rw [capacity, length]; rfl) (by rw [resultLength, length]; rfl) (by rw [resultLog, log]; rfl) data)
  rintro u ⟨pcU, rcx, rsi, rdi, zf, dfU, mem, rspU, rbxU, rbpU, r13U, r14U, r15U⟩
  refine ⟨pcU, rspU.trans rsp, rbxU.trans (rbx.trans facts.rbx), rbpU.trans (rbp.trans facts.rbp),
    r13U.trans (r13.trans facts.r13), r14U.trans (r14.trans facts.r14), r15U.trans (r15.trans facts.r15), ?_, ?_, ?_,
    ?_, rcx, rdi, ?_, zf, dfU.trans (df.trans facts.df)⟩
  all_goals rw [mem]
  · rw [capacity, length]; rfl
  · rw [data, rsi]; rfl
  · rw [resultLength, length]; rfl
  · rw [resultLog, log]; rfl
  · intro j hj
    rw [length] at hj
    exact absurd hj (by simp)

/-! ## The entry of `stack_offsets` after the setup -/

/-- The entry state of `stack_offsets` after an admitted run for `index` from `d`, when RBX holds the index: the six
sentinels, DF as in `d`, and the memory of `d` with the record's address stored in `selected_case` and the return
address `0x400449` at `0x10010ff8`. Stated so that the run does not unfold `stockFixtureEntry`. -/
private theorem stockFixtureEntryData (d : MachineData) (index : Fin stockCaseArguments.length)
    (selector : d.regs.rbx.toBitVec = BitVec.ofNat 64 index.val) :
    (stockFixtureEntry d index).data.regs.rbx = 0x1122334455667788 ∧
    (stockFixtureEntry d index).data.regs.rbp = 0x2233445566778899 ∧
    (stockFixtureEntry d index).data.regs.r12 = 0x33445566778899aa ∧
    (stockFixtureEntry d index).data.regs.r13 = 0x445566778899aabb ∧
    (stockFixtureEntry d index).data.regs.r14 = 0x5566778899aabbcc ∧
    (stockFixtureEntry d index).data.regs.r15 = 0x66778899aabbccdd ∧
    (stockFixtureEntry d index).data.df = d.df ∧
    (stockFixtureEntry d index).data.dmem =
      (d.dmem.storeInt 0x405028#64 8 (stockCaseRecordAddress index).toInt).storeInt 0x10010ff8#64 8 0x400449 := by
  have frame := admissionSuccessorFrame (stockSelectedData d index)
  have r12 : (admissionSuccessor (stockSelectedData d index)).data.regs.r12 = (stockSelectedData d index).regs.r12 := by
    rw [frame.1]
    split <;> rfl
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, frame.2.2.1, ?_⟩
  change ((admissionSuccessor (stockSelectedData d index)).data.dmem.storeInt 0x405028#64 8
    (admissionSuccessor (stockSelectedData d index)).data.regs.r12.toBitVec.toInt).storeInt 0x10010ff8#64 8
      0x400449 = _
  rw [frame.2.2.2, r12, stockSelectedRecord d index selector]
  rfl

/-- After the setup, every byte below `selected_case` at `0x405028` of the entry memory of `stack_offsets` is the
byte of the entry memory at `_start`. -/
private theorem entryLowByte {s0 d : MachineData} {byte : UInt8} (done : StockSetupDone s0 byte d) (record : Int)
    (a : BitVec 64) (below : a.toNat < 0x405028) :
    ((d.dmem.storeInt 0x405028#64 8 record).storeInt 0x10010ff8#64 8 0x400449).get? a = s0.dmem.get? a := by
  rw [keepByte (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide),
    keepByte (.inl (by simp only [BitVec.toNat_ofNat]; omega)) (by decide), stockSetupDoneBelowGuard done a (by omega)]

/-- After the setup, the eight-byte loads below `selected_case` of the entry memory of `stack_offsets` for `index` are
those of the entry memory at `_start`. -/
private theorem entryLowLoad {s0 d : MachineData} {byte : UInt8} (done : StockSetupDone s0 byte d)
    (index : Fin stockCaseArguments.length) (selector : d.regs.rbx.toBitVec = BitVec.ofNat 64 index.val)
    (a : BitVec 64) (below : a.toNat + 8 ≤ 0x405028) :
    (stockFixtureEntry d index).data.dmem.loadInt a 8 = s0.dmem.loadInt a 8 := by
  rw [(stockFixtureEntryData d index selector).2.2.2.2.2.2.2]
  exact loadKept (by omega) fun b low high => entryLowByte done _ b (by omega)

/-- After the setup, every byte of the arena `[0x20000000, 0x78000000)` reads zero: the arena's `mmap` zero-filled
it, and the guard's `mmap` and the stack's `mprotect` lie below it. -/
private theorem stockSetupDoneArena {s0 d : MachineData} {byte : UInt8} (done : StockSetupDone s0 byte d)
    (a : BitVec 64) (low : 0x20000000 ≤ a.toNat) (high : a.toNat < 0x78000000) : d.dmem.get? a = some 0 := by
  obtain ⟨arena, guard, arenaFilled, guardUnmapped, stackOpened⟩ := done.memory
  have opened := stackOpened a
  simp only [outsideRange a 0x10001000 0x10000 (by decide) (.inr (by change 0x10001000 + 0x10000 ≤ a.toNat; omega)),
    ite_false] at opened
  rw [opened, guardUnmapped a,
    ite_eq_right
      (outsideRange a 0x10000000 0x11000 (by decide) (.inr (by change 0x10000000 + 0x11000 ≤ a.toNat; omega))),
    arenaFilled a, ite_eq_left (insideRange a 0x20000000 0x58000000 (by change 0x20000000 ≤ a.toNat; omega)
      (by change a.toNat < 0x20000000 + 0x58000000; omega))]

/-- After the setup with `StockSmallCaseRunImage` at `_start` and DF clear there, the entry state of `stack_offsets`
for `index` meets `ReturnCheckFacts`. -/
private theorem returnCheckFactsOfSetup {file : List UInt8} {s0 d : MachineData} {byte : UInt8}
    (image : StockSmallCaseRunImage file s0.dmem) (done : StockSetupDone s0 byte d) (clear : s0.df = false)
    (index : Fin stockCaseArguments.length) (selector : d.regs.rbx.toBitVec = BitVec.ofNat 64 index.val) :
    ReturnCheckFacts (stockFixtureEntry d index).data index := by
  obtain ⟨rbx, rbp, r12, r13, r14, r15, df, mem⟩ := stockFixtureEntryData d index selector
  have bounds := recordBounds index
  have low := entryLowLoad done index selector
  have entry := image.entryImage
  refine ⟨rbx, rbp, r12, r13, r14, r15, df.trans ((done.df).trans clear), ?_, ?_, ?_, ?_⟩
  · rw [mem, storeKeepsLoad _ _ _ _ (.inl ⟨by decide, by decide⟩)]
    exact loadStoreWord _ _ _
  · rw [low _ (by address_bound)]
    exact (stockCaseLoadsOfMappedFile file s0.dmem index (entry.caseFile index) (entry.caseMapped index)).2
  · rw [low _ (by address_bound)]
    exact image.expectedOffsetsWord index
  · rw [low _ (by address_bound)]
    exact image.expectedLogWord index

/-- After the setup with `StockSmallCaseRunImage` at `_start`, the entry state of `stack_offsets` for a case of length
1 whose input word holds `k` below 64 meets `SingletonEntry` with the cursor `HEAP_START`. -/
private theorem singletonEntryOfSetup {file : List UInt8} {s0 d : MachineData} {byte : UInt8}
    (image : StockSmallCaseRunImage file s0.dmem) (done : StockSetupDone s0 byte d)
    (index : Fin stockCaseArguments.length) (selector : d.regs.rbx.toBitVec = BitVec.ofNat 64 index.val) (k : Nat)
    (exponent : k < 64) (length : stockCaseLength index = 1)
    (inputBelow : (stockCasePointer index).toNat + 8 ≤ 0x404d10)
    (input : s0.dmem.loadInt (stockCasePointer index).toBitVec 8 = some (k : Int)) :
    SingletonEntry (stockFixtureEntry d index).data 0x20000000 k := by
  obtain ⟨-, rdi, rsi, rdx, rsp, returnSlot⟩ := stockFixtureEntryAbi d index
  have mem := (stockFixtureEntryData d index selector).2.2.2.2.2.2.2
  have low := entryLowLoad done index selector
  refine ⟨rsp, returnSlot, ?_, rdi, ?_, by rw [rdx, length], exponent, ?_, by rw [rsi]; exact inputBelow, ?_,
    by decide, fun j hj _ => ?_, ?_⟩
  · refine loadInt_isSome.mpr fun i hi => ?_
    rw [mem]
    exact storeKeepsPresent (storeKeepsPresent ((stockSetupDoneStack done).2.2.2.2.1 _ (by address_bound)
      (by address_bound)) _ _ _) _ _ _
  · refine loadInt_isSome.mpr fun i hi => ?_
    rw [mem]
    refine storeKeepsPresent (storeKeepsPresent ?_ _ _ _) _ _ _
    rw [stockSetupDoneBelowGuard done _ (by address_bound)]
    exact loadInt_isSome.mp image.resultPresent i hi
  · rw [rsi, low _ (by simp only [UInt64.toNat_toBitVec]; omega)]
    exact input
  · rw [low _ (by decide)]
    exact image.nextWord
  · have rounded : alignUp8 0x20000000 = 0x20000000 := rfl
    refine loadInt_isSome.mpr fun i hi => ?_
    rw [mem]
    refine storeKeepsPresent (storeKeepsPresent ?_ _ _ _) _ _ _
    rw [stockSetupDoneArena done _ (by simp only [rounded] at *; address_bound)
      (by simp only [rounded] at *; address_bound)]
    rfl
  · rw [low _ (by decide)]
    exact image.memsetSlotWord

/-- After the setup with `StockSmallCaseRunImage` at `_start`, the entry state of `stack_offsets` for a case of length
0 meets `EmptyEntry`. -/
private theorem emptyEntryOfSetup {file : List UInt8} {s0 d : MachineData} {byte : UInt8}
    (image : StockSmallCaseRunImage file s0.dmem) (done : StockSetupDone s0 byte d)
    (index : Fin stockCaseArguments.length) (selector : d.regs.rbx.toBitVec = BitVec.ofNat 64 index.val)
    (length : stockCaseLength index = 0) : EmptyEntry (stockFixtureEntry d index).data := by
  obtain ⟨-, rdi, -, rdx, rsp, returnSlot⟩ := stockFixtureEntryAbi d index
  have mem := (stockFixtureEntryData d index selector).2.2.2.2.2.2.2
  refine ⟨rsp, returnSlot, ?_, rdi, ?_, by rw [rdx, length]⟩
  · refine loadInt_isSome.mpr fun i hi => ?_
    rw [mem]
    exact storeKeepsPresent (storeKeepsPresent ((stockSetupDoneStack done).2.2.2.2.1 _ (by address_bound)
      (by address_bound)) _ _ _) _ _ _
  · refine loadInt_isSome.mpr fun i hi => ?_
    rw [mem]
    refine storeKeepsPresent (storeKeepsPresent ?_ _ _ _) _ _ _
    rw [stockSetupDoneBelowGuard done _ (by address_bound)]
    exact loadInt_isSome.mp image.resultPresent i hi

/-- The run of `stack_offsets` and the checks after it, from the entry state that an admitted run for a case of
index 0, 1 or 2 reaches after the setup: it reaches the comparison in `StockCompareReady`. -/
private theorem fixtureRunReachesCompare {e : Executable} (placed : ProgramWithoutSortAt e) {file : List UInt8}
    {s0 d : MachineData} {byte : UInt8} (image : StockSmallCaseRunImage file s0.dmem) (done : StockSetupDone s0 byte d)
    (clear : s0.df = false) (index : Fin stockCaseArguments.length)
    (selector : d.regs.rbx.toBitVec = BitVec.ofNat 64 index.val) (small : index.val < 3) :
    Eventually (step1 e) (StockCompareReady index) (stockFixtureEntry d index) := by
  have facts := returnCheckFactsOfSetup image done clear index selector
  have start : stockFixtureEntry d index = ⟨(stockFixtureEntry d index).data, 0x400120⟩ := rfl
  rw [start]
  have cases : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
  rcases cases with value | value | value
  · obtain rfl : index = ⟨0, by decide⟩ := Fin.ext value
    exact emptyReachesCompare placed _ _ (emptyEntryOfSetup image done _ selector rfl) facts rfl rfl
  · obtain rfl : index = ⟨1, by decide⟩ := Fin.ext value
    exact singletonReachesCompare placed _ _ 0
      (singletonEntryOfSetup image done _ selector 0 (by decide) rfl (by decide)
        (image.smallCaseWord ⟨2, by decide⟩))
      facts rfl rfl (.inr (by decide))
      (by rw [entryLowLoad done _ selector _ (by decide)]; exact image.smallCaseWord ⟨3, by decide⟩)
  · obtain rfl : index = ⟨2, by decide⟩ := Fin.ext value
    exact singletonReachesCompare placed _ _ 63
      (singletonEntryOfSetup image done _ selector 63 (by decide) rfl (by decide)
        (image.smallCaseWord ⟨4, by decide⟩))
      facts rfl rfl (.inr (by decide))
      (by rw [entryLowLoad done _ selector _ (by decide)]; exact image.smallCaseWord ⟨5, by decide⟩)

/-- The run from `_start` for the selector bytes `0`, `1` and `2`, under the host-call premise, in an executable that
holds the rows outside the sort functions (`ProgramWithoutSortAt`) and the admission placement. Every run either
reaches `fail` at `0x40050f` in a state with `StockSetupFailed`, because `argc` is not 2 or a host call of the setup
did not return its success value, or has `argc = 2` and reaches the comparison `repz cmpsq` at `0x4004ea` in
`StockCompareReady` for the selected case: `stack_offsets` returned, the checks of RSP, the sentinels, the capacity,
the length and the log size passed, and for each of the case's qwords the result's offset at RSI equals the expected
offset at RDI. No run reaches `fail` from the checks after the return: at those jumps RBX holds its sentinel and RDI
`0x405008`, while every `StockSetupFailed` state with `argc = 2` and an accepted byte has RBX = `byte - 48`
(`stockSetupFailedRbxSelector`).

The hypotheses: `argcRead`, `argvRead` and `byteRead` are the entry loads of `stockEntryOutcome`; `image` gives the
bytes of the image that the run reads (`StockSmallCaseRunImage`, which gives `StockEntryImage`); `smallCase` selects
the cases 0 to 2, whose runs do not reach the sort functions, which `ProgramWithoutSortAt` does not place; and
`directionClear`, DF clear at `_start` as Linux starts a process, keeps DF clear at the comparison. It makes
`StockCompareReady` the precondition that a model of `cmps` needs for a count of 2 or more; for the counts 0 and 1 of
these cases, the comparison's outcome does not depend on DF. -/
theorem stockSmallCaseRunFailsOrReachesCompare (e : Executable) (placed : ProgramWithoutSortAt e)
    {readCode : Int64 → Nat → Option (List UInt8)} (admission : StockAdmissionPlacement e readCode)
    (file : List UInt8) (s : MachineData) (argc argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (argvRead : argc = 2 → s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : argc = 2 → s.dmem.loadInt argv1.toBitVec 1 = some (byte.toNat : Int))
    (image : StockSmallCaseRunImage file s.dmem) (smallCase : byte = 0x30 ∨ byte = 0x31 ∨ byte = 0x32)
    (directionClear : s.df = false) :
    Eventually (hostSetupStep e) (fun t => StockSetupFailed s argc argv1 byte t ∨
      argc = 2 ∧ ∃ digit : CliSelectorByte byte, StockCompareReady (cliCaseIndex byte digit) t)
      ⟨s, 0x4002f0⟩ := by
  refine stockCliSetupFailsOrDone e placed.cliSelection placed.setupChecks s argc argv1 byte argcRead argvRead
    byteRead _ (fun t failure => .done _ (.inl failure)) fun two digit d done => ?_
  have small : (cliCaseIndex byte digit).val < 3 := by
    change byte.toNat - 48 < 3
    rcases smallCase with rfl | rfl | rfl <;> decide
  have short : ∀ index : Fin stockCaseArguments.length, index.val < 3 → (stockCaseLength index).toNat ≤ 1 := by
    decide
  refine eventually_trans _ _ _ _ (hostSetupStepOfStep1 (stockAdmissionRunOutcome e placed.stackWindow
    placed.caseSelection admission file d (cliCaseIndex byte digit) (stockSetupDoneHostAt digit image.entryImage done)))
    fun t result => ?_
  obtain ⟨-, rfl⟩ : (stockCaseLength (cliCaseIndex byte digit)).toNat ≤ 96 ∧
      t = stockFixtureEntry d (cliCaseIndex byte digit) := by
    have := short _ small
    rcases result with admitted | ⟨long, -⟩ | ⟨long, -⟩
    · exact admitted
    all_goals omega
  exact eventually_weaken _ _ _ _ (fun u ready => .inr ⟨two, digit, ready⟩)
    (hostSetupStepOfStep1 (fixtureRunReachesCompare placed image done directionClear _
      (stockSetupDoneHostAt digit image.entryImage done).selector small))

/-- `stockSmallCaseRunFailsOrReachesCompare` for the executable that `stockProgramWithoutSortOfSlice` returns from the
555 bytes of `file` at `stubRange`: the run bound to the file's stub bytes, under the host-call premise. -/
theorem stockFileSmallCaseRunFailsOrReachesCompare (file : List UInt8) {e : Executable}
    (accepted : stockProgramWithoutSortOfSlice (stubRange.slice file) = some e) (s : MachineData)
    (argc argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (argvRead : argc = 2 → s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : argc = 2 → s.dmem.loadInt argv1.toBitVec 1 = some (byte.toNat : Int))
    (image : StockSmallCaseRunImage file s.dmem) (smallCase : byte = 0x30 ∨ byte = 0x31 ∨ byte = 0x32)
    (directionClear : s.df = false) :
    Eventually (hostSetupStep e) (fun t => StockSetupFailed s argc argv1 byte t ∨
      argc = 2 ∧ ∃ digit : CliSelectorByte byte, StockCompareReady (cliCaseIndex byte digit) t)
      ⟨s, 0x4002f0⟩ :=
  let ⟨placed, admission⟩ := stockProgramWithoutSortFilePlacements file accepted
  stockSmallCaseRunFailsOrReachesCompare e placed admission file s argc argv1 byte argcRead argvRead byteRead image
    smallCase directionClear

/-! ## A file and an entry state that meet every premise -/

/-- The witness file: `stockStubBytes` at `stubRange`, after zeros, and the bytes of `stockSmallCaseRunFile` from
offset `0x51b`, which hold every range of `StockSmallCaseRunImage`. It is not the linked image. -/
def stockSmallCaseRunEntryFile : List UInt8 :=
  List.replicate 0x2f0 0 ++ stockStubBytes ++ stockSmallCaseRunFile.drop 0x51b

/-- The witness entry stack for the selector byte `byte`: `stockEntryStack` (`argc = 2`, a null `argv[0]` and an
`argv[1]` pointer to `0x7f7000000018`) with `byte` in place of its last byte, the byte `0` that `argv[1]` points
to. -/
def stockSmallCaseRunEntryStack (byte : UInt8) : List UInt8 :=
  stockEntryStack.take 24 ++ [byte]

/-- The witness entry state for the selector byte `byte`: `stockEntryState`'s registers, the 25-byte entry stack
`stockSmallCaseRunEntryStack byte` at RSP and DF clear, with `stockSmallCaseRunEntryFile` mapped at `0x400000`. -/
def stockSmallCaseRunEntryState (byte : UInt8) : MachineData :=
  { stockEntryState with
    dmem := stockSmallCaseRunEntryFile.At 0x400000#64 ∪ (stockSmallCaseRunEntryStack byte).At 0x7f7000000000#64 }

private theorem stockSmallCaseRunEntryFileDrop :
    stockSmallCaseRunEntryFile.drop 0x51b = stockSmallCaseRunFile.drop 0x51b :=
  List.drop_left' (by rw [List.length_append, List.length_replicate, stockStubBytesLength])

private theorem stockSmallCaseRunEntryFileLength : stockSmallCaseRunEntryFile.length = 0x5030 := by
  rw [stockSmallCaseRunEntryFile, List.length_append, List.length_append, List.length_replicate, stockStubBytesLength,
    List.length_drop, stockSmallCaseRunFileLength]

private theorem stockSmallCaseRunEntryStackLength (byte : UInt8) : (stockSmallCaseRunEntryStack byte).length = 25 :=
  rfl

/-- The witness memory returns the entry stack's byte `i` at `0x7f7000000000 + i`. -/
private theorem entryStackByte (byte : UInt8) (i : Nat) (inStack : i < 25) :
    (stockSmallCaseRunEntryState byte).dmem.get? (0x7f7000000000#64 + BitVec.ofNat 64 i) =
      (stockSmallCaseRunEntryStack byte)[i]? := by
  obtain ⟨v, found⟩ : ∃ v, (stockSmallCaseRunEntryStack byte)[i]? = some v :=
    ⟨_, List.getElem?_eq_getElem (by rw [stockSmallCaseRunEntryStackLength]; exact inStack)⟩
  have hit := get?_At_idx (stockSmallCaseRunEntryStack byte) 0x7f7000000000#64 i (by omega)
    (by rw [stockSmallCaseRunEntryStackLength]; decide)
  rw [Std.ExtHashMap.get?_eq_getElem?] at hit
  change (stockSmallCaseRunEntryFile.At 0x400000#64 ∪ (stockSmallCaseRunEntryStack byte).At 0x7f7000000000#64)[
    0x7f7000000000#64 + BitVec.ofNat 64 i]? = _
  rw [Std.ExtHashMap.getElem?_union, hit, found]
  rfl

/-- The witness memory's load of `n` bytes from the entry stack's byte `offset` reads the stack's bytes. -/
private theorem entryStackLoad (byte : UInt8) (offset n : Nat) (fits : offset + n ≤ 25) :
    (stockSmallCaseRunEntryState byte).dmem.loadInt (0x7f7000000000#64 + BitVec.ofNat 64 offset) n =
      (((List.range n).map fun i => (stockSmallCaseRunEntryStack byte)[offset + i]?).mapM id).map Int.ofBytes := by
  simp only [Mem.loadInt, Mem.loadBytes]
  congr 2
  refine List.map_congr_left fun i member => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entryStackByte byte _ (by have := List.mem_range.mp member; omega)

/-- The witness memory returns the bytes of `stockSmallCaseRunFile` mapped at `0x400000` in `[0x403000, 0x405030)`. -/
private theorem stockSmallCaseRunEntryMem (byte : UInt8) (a : BitVec 64) (low : 0x403000 ≤ a.toNat)
    (high : a.toNat < 0x405030) :
    (stockSmallCaseRunEntryState byte).dmem.get? a = (stockSmallCaseRunFile.At 0x400000#64).get? a := by
  have offset : (a - 0x400000#64).toNat = 0x51b + ((a - 0x400000#64).toNat - 0x51b) := by
    rw [BitVec.toNat_sub]
    simp only [BitVec.toNat_ofNat]
    omega
  have far : ¬(a - 0x7f7000000000#64).toNat < (stockSmallCaseRunEntryStack byte).length := by
    rw [BitVec.toNat_sub, stockSmallCaseRunEntryStackLength]
    simp only [BitVec.toNat_ofNat]
    omega
  change (stockSmallCaseRunEntryFile.At 0x400000#64 ∪ (stockSmallCaseRunEntryStack byte).At 0x7f7000000000#64)[a]? =
    (stockSmallCaseRunFile.At 0x400000#64)[a]?
  rw [Std.ExtHashMap.getElem?_union,
    get?_At _ _ a (by rw [stockSmallCaseRunEntryStackLength]; decide), List.getElem?_eq_none (by omega),
    Option.none_or, get?_At _ _ a (by rw [stockSmallCaseRunEntryFileLength]; decide),
    get?_At _ _ a (by rw [stockSmallCaseRunFileLength]; decide), offset, ← List.getElem?_drop, ← List.getElem?_drop,
    stockSmallCaseRunEntryFileDrop]

/-- A range at offset `0x3000` or above holds the same bytes in two files that agree from `0x51b`. -/
private theorem sliceOfSameTail {r : FileRange} {file file' : List UInt8} (same : file'.drop 0x51b = file.drop 0x51b)
    (above : 0x51b ≤ r.offset) : r.slice file' = r.slice file := by
  rw [FileRange.slice, FileRange.slice, show r.offset = 0x51b + (r.offset - 0x51b) by omega, ← List.drop_drop,
    ← List.drop_drop, same]

/-- `StockSmallCaseRunImage` holds for a file that agrees with `file` from `0x51b` and a memory that agrees with `m`
on `[0x403000, 0x405030)`, where every range of the image lies. -/
private theorem imageOfSameTail {file file' : List UInt8} {m m' : Mem 64}
    (image : StockSmallCaseRunImage file m) (same : file'.drop 0x51b = file.drop 0x51b)
    (agree : ∀ a : BitVec 64, 0x403000 ≤ a.toNat → a.toNat < 0x405030 → m'.get? a = m.get? a) :
    StockSmallCaseRunImage file' m' := by
  have mapped : ∀ r : FileRange, 0x51b ≤ r.offset → 0x403000 ≤ r.address →
      r.address + r.length ≤ 0x405030 → r.Mapped file m → r.Mapped file' m' :=
    fun r above low high mapped i inRange => by
    rw [agree _ (by simp only [BitVec.toNat_ofNat]; omega) (by simp only [BitVec.toNat_ofNat]; omega),
      mapped i inRange, show r.offset + i = 0x51b + (r.offset + i - 0x51b) by omega, ← List.getElem?_drop,
      ← List.getElem?_drop, same]
  exact ⟨(sliceOfSameTail same (by decide)).trans image.recordsFile,
    mapped _ (by decide) (by decide) (by decide) image.recordsMapped,
    (sliceOfSameTail same (by decide)).trans image.smallCasesFile,
    mapped _ (by decide) (by decide) (by decide) image.smallCasesMapped,
    (sliceOfSameTail same (by decide)).trans image.tableFile,
    mapped _ (by decide) (by decide) (by decide) image.tableMapped,
    (sliceOfSameTail same (by decide)).trans image.memsetSlotFile,
    mapped _ (by decide) (by decide) (by decide) image.memsetSlotMapped,
    (sliceOfSameTail same (by decide)).trans image.nextFile,
    mapped _ (by decide) (by decide) (by decide) image.nextMapped,
    fun i inRange => by
      have : i < 40 := inRange
      rw [agree _ (by simp only [BitVec.toNat_ofNat]; change 0x403000 ≤ (0x405008 + i) % 2 ^ 64; omega)
        (by simp only [BitVec.toNat_ofNat]; change (0x405008 + i) % 2 ^ 64 < 0x405030; omega)]
      exact image.bssPresent i inRange⟩

/-- The premises of `stockFileSmallCaseRunFailsOrReachesCompare` other than `smallCase` hold together, for the file
`stockSmallCaseRunEntryFile`, the state `stockSmallCaseRunEntryState byte` and the selector byte `byte`, for every
byte: `stockProgramWithoutSortOfSlice` accepts the file's stub bytes and returns `programTextWithoutSort`, the entry
loads give `argc = 2`, the `argv[1]` pointer `0x7f7000000018` and `byte`, the memory meets `StockSmallCaseRunImage`
for the file, and DF is clear. For the bytes `0`, `1` and `2`, which `smallCase` accepts, every premise holds, so the
witness covers the cases 0 to 2; an `example` below applies `stockFileSmallCaseRunFailsOrReachesCompare` to it for
each of them. The file and the state are synthetic: the file holds the stub, the case data, the table, the GOT word
and `NEXT` at their offsets and zeros elsewhere, and the stack is `stockEntryState`'s with `byte` as its last byte. -/
theorem stockSmallCaseRunPremisesSatisfiable (byte : UInt8) :
    stockProgramWithoutSortOfSlice (stubRange.slice stockSmallCaseRunEntryFile) = some programTextWithoutSort ∧
    (stockSmallCaseRunEntryState byte).dmem.loadInt (stockSmallCaseRunEntryState byte).regs.rsp.toBitVec 8 =
      some ((2 : UInt64).toNat : Int) ∧
    (stockSmallCaseRunEntryState byte).dmem.loadInt
        ((stockSmallCaseRunEntryState byte).regs.rsp.toBitVec + 16#64) 8 =
      some ((0x7f7000000018 : UInt64).toNat : Int) ∧
    (stockSmallCaseRunEntryState byte).dmem.loadInt (0x7f7000000018 : UInt64).toBitVec 1 =
      some (byte.toNat : Int) ∧
    StockSmallCaseRunImage stockSmallCaseRunEntryFile (stockSmallCaseRunEntryState byte).dmem ∧
    (stockSmallCaseRunEntryState byte).df = false := by
  have rsp : (stockSmallCaseRunEntryState byte).regs.rsp.toBitVec = 0x7f7000000000#64 := rfl
  refine ⟨?_, ?_, ?_, ?_,
    imageOfSameTail stockSmallCaseRunImageSatisfiable stockSmallCaseRunEntryFileDrop (stockSmallCaseRunEntryMem byte),
    rfl⟩
  · unfold stockProgramWithoutSortOfSlice
    rw [ite_eq_left]
    rw [FileRange.slice, show stubRange.offset = 0x2f0 from rfl, show stubRange.length = 555 from rfl,
      stockSmallCaseRunEntryFile, List.append_assoc, List.drop_left' (List.length_replicate ..),
      List.take_left' stockStubBytesLength]
  · have load := entryStackLoad byte 0 8 (by decide)
    simp only [BitVec.add_zero] at load
    rw [rsp, load]
    rfl
  · rw [rsp, entryStackLoad byte 16 8 (by decide)]
    rfl
  · rw [show (0x7f7000000018 : UInt64).toBitVec = 0x7f7000000000#64 + BitVec.ofNat 64 24 by decide,
      entryStackLoad byte 24 1 (by decide)]
    change some (0 * 256 + (byte.toNat : Int)) = _
    rw [Int.zero_mul, Int.zero_add]

/-- No `StockSetupFailed` state with `argc = 2` and an accepted byte has the sentinel `0x1122334455667788` in RBX,
which RBX holds at the jumps to `fail` after the return: those jumps are not setup failures. -/
example (s : MachineData) (argc argv1 : UInt64) (byte : UInt8) (t : MachineState) (two : argc = 2)
    (digit : CliSelectorByte byte) (sentinel : t.data.regs.rbx = 0x1122334455667788) :
    ¬ StockSetupFailed s argc argv1 byte t := fun failed => by
  have small : byte.toNat - 48 < 11 := by have := digit.2; omega
  have apart : ∀ n < 11, UInt64.ofNat n ≠ 0x1122334455667788 := by decide
  exact apart _ small ((stockSetupFailedRbxSelector two digit failed).symm.trans sentinel)

/-- `stockFileSmallCaseRunFailsOrReachesCompare` applies to the witness for each selector byte `0`, `1` and `2`. -/
example (byte : UInt8) (smallCase : byte = 0x30 ∨ byte = 0x31 ∨ byte = 0x32) :
    Eventually (hostSetupStep programTextWithoutSort) (fun t =>
      StockSetupFailed (stockSmallCaseRunEntryState byte) 2 0x7f7000000018 byte t ∨
      (2 : UInt64) = 2 ∧ ∃ digit : CliSelectorByte byte, StockCompareReady (cliCaseIndex byte digit) t)
      ⟨stockSmallCaseRunEntryState byte, 0x4002f0⟩ :=
  let ⟨accepted, argc, argv, byteRead, image, clear⟩ := stockSmallCaseRunPremisesSatisfiable byte
  stockFileSmallCaseRunFailsOrReachesCompare stockSmallCaseRunEntryFile accepted (stockSmallCaseRunEntryState byte) 2
    0x7f7000000018 byte argc (fun _ => argv) (fun _ => byteRead) image smallCase clear

end StackOffsetsX64.StockRun
