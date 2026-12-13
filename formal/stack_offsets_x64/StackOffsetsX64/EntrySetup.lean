module

public import StackOffsetsX64.StubFileBinding
import all Kraken.Mem
import StackOffsetsX64.MachineSteps
import StackOffsetsX64.TextLookup

/-!
# The stock stub from `_start` to the stack window

The stock `_start` stub runs from `0x4002f0` to the stack window at `0x400393`. It reads the command line,
selects a case, makes three host calls (an `mmap` of the arena, an `mmap` of the guard and stack region and an
`mprotect` of the stack) and checks their results. This file proves that run and composes it with the
admission run of `AdmissionRun.lean`.

## Placements

The proofs hold for any executable `e` with the typed placements of two structures. `StockCliSelectionAt e`
lists the 15 rows from `0x4002f0` through `0x400334`. `StockSetupChecksAt e` lists the 20 rows from `0x400337`
through `0x40038d`, the three raw `syscall` rows among them. Both bind the label `fail` to `0x40050f`.
`stockStubTextCliSelectionAt` and `stockStubTextSetupChecksAt` derive both from `stockStubText`, and
`stockStubFileCliPlacements` derives them from a file slice that `stockStubOfSlice` accepts.

## Command line

`stockCliSelectionEventually` starts at `0x4002f0` from any machine state `s`. It assumes three loads, in the
x86-64 System V process entry layout: the 8 bytes at RSP hold `argc`, and if `argc = 2`, the 8 bytes at RSP +
16 hold the `argv[1]` pointer and the byte at that pointer is `byte`. No premise constrains any other register
or memory location. The run reaches one of three states:

- `fail`, in `cliArgcFailure s argc`, if `argc` is not 2.
- `fail`, in `cliSelectorFailure s argv1 byte`, if `byte` is not one of the ASCII characters `0` through `:`
  (`CliSelectorByte`). The stub subtracts 48 from the zero-extended byte in EBX and `ja` jumps when the result
  is above 10 as an unsigned number (`cliSelectorAbove`, over all 256 bytes), so a byte below `0` wraps around
  and is rejected.
- The first `syscall` at `0x400337`, in `cliSelectedData s byte af`, for both values of the AF flag, which
  Kraken leaves undefined after `xor %r9d,%r9d`. `cliSelectedData` sets RBX to `byte - 48`, RSP to the entry
  RSP AND `-16`, the arena's `mmap` arguments (RAX, RDI, RSI, RDX, R10, R8, R9) and the flags of the `xor`,
  and takes every other field from the entry state.

`stockCliSelectionOutcome` closes the three continuations with a three-way postcondition.

## Result checks

`stockArenaCheckEventually`, `stockGuardCheckEventually` and `stockStackCheckEventually` start after the three
calls, at `0x400339`, `0x400368` and `0x40038a`, from any machine state. Each reaches `fail` when RAX differs
from the expected result (`0x20000000`, `0x10000000` and 0). Otherwise the first two reach the next `syscall`
with its arguments, and the third reaches `0x400393`. `stockSetupChecksOutcome` states the three outcomes.

## The host-call premise

Kraken models a raw `syscall` row as data (`cliSyscall`). Its `Directive.interp` sends a nonempty byte array to
`.unimplemented`, so Kraken's `step1` does not execute the row; these proofs trust that and do not restate it.
`hostSetupStep e` extends `step1 e` with one host transition: at a raw `syscall` row whose registers satisfy
`HostSetupArgs`, the run continues at the next instruction from every state `d` with `HostSetupCall s d`. This
transition is an assumption about Linux, not a proved model of it.

`HostSetupArgs` admits two calls. It admits `mmap` (RAX = 9) with protection `PROT_NONE` or `PROT_READ
| PROT_WRITE` in RDX, flags `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE` (`0x100022`) in R10, and a
page-aligned address and length. It admits `mprotect` (RAX = 10) with `PROT_READ | PROT_WRITE` and a
page-aligned address and length. A page-aligned address cannot equal an error return. Any other call, such as
the `exit` call at `0x400519`, has no host transition.

`HostSetupCall pre post` records four facts about a call:

- `frame` (`HostSyscallFrame`): the call may change RAX, RCX, R11 and the status flags. The other
  general-purpose registers, the vector registers and DF keep their values. Linux leaves the return address in
  RCX and restores RFLAGS from R11. The premise records neither, which is weaker than Linux. A `cmp` or `test`
  sets the flags after every call before a branch reads them.
- `mmapNone`: if a `PROT_NONE` `mmap` returns the requested address in RDI, the RSI bytes from RDI are absent
  from memory and all other bytes are unchanged (`HostUnmapped`). A Kraken load from an absent byte has no
  successor, so these bytes behave as a fault.
- `mmapReadWrite`: if a read-write `mmap` returns the requested address, those bytes read as zero and all
  other bytes are unchanged (`HostZeroFilled`).
- `mprotect`: if an `mprotect` returns 0, every byte of the range is present, a byte that was present keeps
  its value, and all other bytes are unchanged (`HostOpened`). The value of a byte that was absent is not
  fixed, because `mprotect` can expose file-backed pages.

Any other result is allowed and leaves memory unconstrained, because the stub then takes `fail`. The premise
does not model `EEXIST`: Linux refuses a `MAP_FIXED_NOREPLACE` request that overlaps an existing mapping, but
the premise still allows the requested address as the result. This is weaker than Linux. The success branch
matches Linux only if both request ranges are free of existing mappings, which is part of the loader's
obligation below. `hostSetupCallSatisfiable` shows that the premise allows every `mmap` result other than the
requested address, a successful `mmap` of either protection, and every `mprotect` result, so no branch of the
composed theorems holds vacuously. The premise covers only the two calls that the stub makes, in the forms it
makes them. Every part of it carries the `Host` prefix, and each part is assumed, not proved.

## The setup run and the admission run

`stockCliSetupEventually` composes the selection, the three host calls and the three checks from `0x4002f0`.
Every failure continues at `fail` from an arbitrary state. When `argc = 2`, the byte is accepted and all three
calls succeed, the run reaches `0x400393` in a state `d` with `StockSetupDone s byte d`: the arena
`[0x20000000, 0x78000000)` reads as zero, the guard and stack region `[0x10000000, 0x10011000)` is absent, and
then the stack `[0x10001000, 0x10011000)` is present.
`stockCliSetupFailsOrDone` is the same run with the cause of each failure: the run is at `fail` in a state with
`StockSetupFailed`, which names the failed check (`argc`, the selector byte or one of the three host calls) and the
host calls before it. `stockCliSetupEventually` follows from it. In such a state with `argc = 2` and an accepted
byte, RBX holds `byte - 48` (`stockSetupFailedRbxSelector`).

`StockEntryImage file m` states the case-record, table and `selected_case` premises of `StockHostAt` for the
entry memory `m`, for all 11 cases. `stockSetupDoneHostAt` derives `StockHostAt` for the selected case from
`StockEntryImage file s.dmem` and `StockSetupDone s byte d`. The record, table and slot addresses lie below
`0x10000000`, outside both `mmap` requests (`stockSetupDoneBelowGuard`), and the return slot `0x10010ff8` lies
in the stack that `mprotect` opens.

`stockEntryOutcome` chains the setup run with `stockAdmissionRunOutcome`. From `0x4002f0`, every run reaches
`fail`, or has `argc = 2`, an accepted byte, a state satisfying `StockSetupDone` and the three-way admission
outcome `StockAdmissionResult` for the selected case. `stockStubFileEntryOutcome` states this for an
executable accepted from the stub slice of `file`. The run relation is `hostSetupStep`, so both rest on the
host-call premise.

## Stack facts

`stockSetupDoneStack` gives the stack at `0x400393`: the `mprotect` range is `[0x10001000, 0x10011000)`, the
top is a multiple of 16, the window that the stack window checks lies inside the range, every byte of the
range is present and every byte of the guard page `[0x10000000, 0x10001000)` is absent. The stub loads RSP
from R13 before the call, so the fixture does not run on the aligned entry stack: at the fixture entry RSP is
`0x10010ff8` (`stockFixtureEntryAbi`).

## Witness

`stockEntryState` is a synthetic entry state: RSP = `0x7f7000000000`, and its memory `stockEntryMem` adds a
25-byte stack (`argc = 2`, a null `argv[0]`, an `argv[1]` pointer to RSP + 24 and the byte `0` there) to the
file image `stockHostFile.At 0x400000#64`. `stockEntrySatisfiable` and `stockEntryFileSatisfiable` show that
the premises of the entry theorems hold together. `stockEntrySucceeds` shows that the success branch is
satisfiable: case 0 is selected and the admission run reaches the fixture entry. The witness is not the image
the Linux loader builds: its stack has no program name, argument terminator, environment or auxiliary vector,
and of the stub's bytes its memory holds only the 120 admission bytes at `0x4003d1` (`stockHostFile`), the
rest of the stub's range being zero. Kraken runs the stub from the `Executable`, not from memory.

## Not proved

- That Linux honors the three calls as `HostSetupCall` states: it is a premise.
- Page permissions. Kraken checks none and does not distinguish read-only from writable bytes, so the proofs
  do not show that the stack window is writable. The premise does not record the zero contents of the stack
  pages after `mprotect`.
- The loader: it must produce the entry stack, map the stub, supply `StockEntryImage` and leave both `mmap`
  request ranges free of existing mappings. These premises are not derived from a loader model.
- The `fail` and `exit` paths after `0x40050f`.
- The placements rest on `stockStubText` and its byte binding (`StubFileBinding.lean`). That the bytes encode
  its directives rests on the encoding replay through Kraken's AT&T printer and GNU `as`.
-/

@[expose] public section

namespace StackOffsetsX64.Admission

open MachineSteps (outsideRange insideRange)

/-- `_start` at `0x4002f0`: the label of the stub's entry. -/
def cliStart : Kraken.Sized Directive :=
  ⟨.label "_start", 0⟩

/-- `cmpq $0x2,(%rsp)` at `0x4002f0`: compares `argc` with 2. -/
def cliArgcCmp : Kraken.Sized Directive :=
  ⟨⸨dir| cmpq   $0x2,(%rsp)⸩, 5⟩

/-- `jne fail`: the branch to `fail` after a failed `argc` or host-call result check. -/
def cliJneFail : Kraken.Sized Directive :=
  ⟨⸨dir| jne fail⸩, 6⟩

/-- `mov 0x10(%rsp),%rax` at `0x4002fb`: loads the `argv[1]` pointer. -/
def cliArgvLoad : Kraken.Sized Directive :=
  ⟨⸨dir| mov    0x10(%rsp),%rax⸩, 5⟩

/-- `movzbl (%rax),%ebx` at `0x400300`: loads the first byte of `argv[1]`. -/
def cliByteLoad : Kraken.Sized Directive :=
  ⟨⸨dir| movzbl (%rax),%ebx⸩, 3⟩

/-- `sub $0x30,%ebx` at `0x400303`: subtracts the ASCII code of `0` from the selector byte. -/
def cliSelectorSub : Kraken.Sized Directive :=
  ⟨⸨dir| sub    $0x30,%ebx⸩, 3⟩

/-- `cmp $0xa,%ebx` at `0x400306`: compares the selector offset with 10. -/
def cliSelectorCmp : Kraken.Sized Directive :=
  ⟨⸨dir| cmp    $0xa,%ebx⸩, 3⟩

/-- `ja fail` at `0x400309`: rejects a selector offset above 10 as an unsigned number. -/
def cliSelectorJa : Kraken.Sized Directive :=
  ⟨⸨dir| ja fail⸩, 6⟩

/-- `and $0xfffffffffffffff0,%rsp` at `0x40030f`: aligns the entry stack pointer to 16 bytes. -/
def cliStackAlign : Kraken.Sized Directive :=
  ⟨⸨dir| and    $0xfffffffffffffff0,%rsp⸩, 4⟩

/-- `mov $0x9,%eax`: the `mmap` system call number, for the arena and the guard calls. -/
def cliMmapNumber : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x9,%eax⸩, 5⟩

/-- `mov $0x20000000,%edi` at `0x400318`: the arena's requested address. -/
def cliArenaAddress : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x20000000,%edi⸩, 5⟩

/-- `mov $0x58000000,%esi` at `0x40031d`: the arena's length. -/
def cliArenaLength : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x58000000,%esi⸩, 5⟩

/-- `mov $0x3,%edx`: the protection `PROT_READ | PROT_WRITE`, for the arena and the stack. -/
def cliReadWrite : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x3,%edx⸩, 5⟩

/-- `mov $0x100022,%r10d`: the flags `MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE` of both `mmap`
    calls. -/
def cliMmapFlags : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x100022,%r10d⸩, 6⟩

/-- `mov $0xffffffffffffffff,%r8`: the file descriptor -1 of both anonymous `mmap` calls. -/
def cliMmapFd : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0xffffffffffffffff,%r8⸩, 7⟩

/-- `xor %r9d,%r9d`: the offset 0 of both `mmap` calls. -/
def cliMmapOffset : Kraken.Sized Directive :=
  ⟨⸨dir| xor    %r9d,%r9d⸩, 3⟩

/-- A raw `syscall` row (`0f 05`). Kraken has no semantics for it: see `hostSetupStep`. -/
def cliSyscall : Kraken.Sized Directive :=
  ⟨.byteArray ⟨#[0x0f, 0x05]⟩, 2⟩

/-- `cmp $0x20000000,%rax` at `0x400339`: checks that the arena `mmap` returned its address. -/
def cliArenaCheck : Kraken.Sized Directive :=
  ⟨⸨dir| cmp    $0x20000000,%rax⸩, 6⟩

/-- `mov $0x10000000,%edi` at `0x40034a`: the guard and stack region's requested address. -/
def cliGuardAddress : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x10000000,%edi⸩, 5⟩

/-- `mov $0x11000,%esi` at `0x40034f`: the guard and stack region's length. -/
def cliGuardLength : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x11000,%esi⸩, 5⟩

/-- `xor %edx,%edx` at `0x400354`: the protection `PROT_NONE` of the guard and stack region. -/
def cliGuardProt : Kraken.Sized Directive :=
  ⟨⸨dir| xor    %edx,%edx⸩, 2⟩

/-- `cmp $0x10000000,%rax` at `0x400368`: checks that the guard `mmap` returned its address. -/
def cliGuardCheck : Kraken.Sized Directive :=
  ⟨⸨dir| cmp    $0x10000000,%rax⸩, 6⟩

/-- `mov $0xa,%eax` at `0x400374`: the `mprotect` system call number. -/
def cliMprotectNumber : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0xa,%eax⸩, 5⟩

/-- `mov $0x10001000,%edi` at `0x400379`: the stack's address, above the guard page. -/
def cliStackAddress : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x10001000,%edi⸩, 5⟩

/-- `mov $0x10000,%esi` at `0x40037e`: the stack's length. -/
def cliStackLength : Kraken.Sized Directive :=
  ⟨⸨dir| mov    $0x10000,%esi⸩, 5⟩

/-- `test %rax,%rax` at `0x40038a`: checks that `mprotect` returned 0. -/
def cliStackCheck : Kraken.Sized Directive :=
  ⟨⸨dir| test   %rax,%rax⸩, 3⟩

/-- The executable `e` holds the 15 rows of the command-line selection, from `_start` at `0x4002f0` through
    the last `mmap` argument at `0x400334`, and binds `fail` to `0x40050f`. -/
structure StockCliSelectionAt (e : Executable) : Prop where
  argcCmp : e.directivesAtAddress 0x4002f0 = [cliStart, cliArgcCmp]
  argcJne : e.directivesAtAddress 0x4002f5 = [cliJneFail]
  argvLoad : e.directivesAtAddress 0x4002fb = [cliArgvLoad]
  byteLoad : e.directivesAtAddress 0x400300 = [cliByteLoad]
  selectorSub : e.directivesAtAddress 0x400303 = [cliSelectorSub]
  selectorCmp : e.directivesAtAddress 0x400306 = [cliSelectorCmp]
  selectorJa : e.directivesAtAddress 0x400309 = [cliSelectorJa]
  stackAlign : e.directivesAtAddress 0x40030f = [cliStackAlign]
  arenaNumber : e.directivesAtAddress 0x400313 = [cliMmapNumber]
  arenaAddress : e.directivesAtAddress 0x400318 = [cliArenaAddress]
  arenaLength : e.directivesAtAddress 0x40031d = [cliArenaLength]
  arenaProt : e.directivesAtAddress 0x400322 = [cliReadWrite]
  arenaFlags : e.directivesAtAddress 0x400327 = [cliMmapFlags]
  arenaFd : e.directivesAtAddress 0x40032d = [cliMmapFd]
  arenaOffset : e.directivesAtAddress 0x400334 = [cliMmapOffset]
  failLabel : e.labels.label? "fail" = some 0x40050f

/-- The executable `e` holds the 20 rows from the first `syscall` at `0x400337` through the last result check
    at `0x40038d`, the three raw `syscall` rows among them, and binds `fail` to `0x40050f`. -/
structure StockSetupChecksAt (e : Executable) : Prop where
  arenaCall : e.directivesAtAddress 0x400337 = [cliSyscall]
  arenaCheck : e.directivesAtAddress 0x400339 = [cliArenaCheck]
  arenaJne : e.directivesAtAddress 0x40033f = [cliJneFail]
  guardNumber : e.directivesAtAddress 0x400345 = [cliMmapNumber]
  guardAddress : e.directivesAtAddress 0x40034a = [cliGuardAddress]
  guardLength : e.directivesAtAddress 0x40034f = [cliGuardLength]
  guardProt : e.directivesAtAddress 0x400354 = [cliGuardProt]
  guardFlags : e.directivesAtAddress 0x400356 = [cliMmapFlags]
  guardFd : e.directivesAtAddress 0x40035c = [cliMmapFd]
  guardOffset : e.directivesAtAddress 0x400363 = [cliMmapOffset]
  guardCall : e.directivesAtAddress 0x400366 = [cliSyscall]
  guardCheck : e.directivesAtAddress 0x400368 = [cliGuardCheck]
  guardJne : e.directivesAtAddress 0x40036e = [cliJneFail]
  stackNumber : e.directivesAtAddress 0x400374 = [cliMprotectNumber]
  stackAddress : e.directivesAtAddress 0x400379 = [cliStackAddress]
  stackLength : e.directivesAtAddress 0x40037e = [cliStackLength]
  stackProt : e.directivesAtAddress 0x400383 = [cliReadWrite]
  stackCall : e.directivesAtAddress 0x400388 = [cliSyscall]
  stackCheck : e.directivesAtAddress 0x40038a = [cliStackCheck]
  stackJne : e.directivesAtAddress 0x40038d = [cliJneFail]
  failLabel : e.labels.label? "fail" = some 0x40050f

/-- The status flags of `cmp` on `a` and `b`: those of `a - b`. -/
def cliCompareFlags {w : Nat} (a b : BitVec w) : StatusFlags :=
  let v := a - b
  StatusFlags.from_result v {
    cf := v.unsigned != a.unsigned - b.unsigned
    af := (v.take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
    of := v.signed != a.signed - b.signed }

/-- The status flags of a logic instruction with result `v`: CF and OF clear, AF the given value, which
    Kraken leaves undefined. -/
def cliLogicFlags {w : Nat} (v : BitVec w) (af : Bool) : StatusFlags :=
  StatusFlags.from_result v { cf := false, af, of := false }

/-- The selector byte, zero-extended to 32 bits, minus 48: the value in EBX after `sub`. -/
def cliSelectorOffset (byte : UInt8) : BitVec 32 :=
  byte.toBitVec.setWidth 32 - 48#32

/-- The stub accepts `byte` as a case selector: it is one of the ASCII characters `0` through `:`
    (`0x30` through `0x3a`). -/
def CliSelectorByte (byte : UInt8) : Prop :=
  48 ≤ byte.toNat ∧ byte.toNat ≤ 58

instance (byte : UInt8) : Decidable (CliSelectorByte byte) :=
  inferInstanceAs (Decidable (48 ≤ byte.toNat ∧ byte.toNat ≤ 58))

/-- The state at `fail` when `argc` is not 2: the flags of the comparison with 2. -/
def cliArgcFailure (s : MachineData) (argc : UInt64) : MachineState :=
  ⟨{ s with status := cliCompareFlags argc.toBitVec 2#64 }, 0x40050f⟩

/-- The state at `fail` when the selector byte is rejected: the `argv[1]` pointer in RAX, the 32-bit
    difference `byte - 48` in RBX and the flags of its comparison with 10. -/
def cliSelectorFailure (s : MachineData) (argv1 : UInt64) (byte : UInt8) : MachineState :=
  ⟨{ s with
      regs := { s.regs with
        rax := argv1, rbx := UInt64.ofBitVec ((cliSelectorOffset byte).setWidth 64) }
      status := cliCompareFlags (cliSelectorOffset byte) 10#32 }, 0x40050f⟩

/-- The state at the first `syscall` (`0x400337`) after an accepted selector byte: RBX = `byte - 48`,
    RSP aligned down to 16 bytes, and the arena's `mmap` arguments in RAX, RDI, RSI, RDX, R10, R8 and R9.
    `af` is the AF flag that `xor` leaves undefined. -/
def cliSelectedData (s : MachineData) (byte : UInt8) (af : Bool) : MachineData :=
  { s with
    regs := { s.regs with
      rax := 9, rbx := UInt64.ofNat (byte.toNat - 48), rdx := 3, rsi := 0x58000000,
      rdi := 0x20000000, rsp := s.regs.rsp &&& 0xfffffffffffffff0, r8 := 0xffffffffffffffff,
      r9 := 0, r10 := 0x100022 }
    status := cliLogicFlags 0#32 af }

private theorem loadThen [Kraken.Labels] (s : MachineData) (addr : BitVec 64) (w : Width) (i : Int)
    (read : s.dmem.loadInt addr w.bytes = some i) (ret : w.type → MachineData → Effects)
    (post : MachineState → Prop) :
    (s.load addr w ret).All post ↔ (ret (.ofInt _ i) s).All post := by
  unfold MachineData.load
  rw [Kraken.Effects.All_require_read_access]
  simp only [read]

private theorem failJccStep (e : Executable) (failAt : e.labels.label? "fail" = some 0x40050f)
    (cc : CondCode) (pc : Int64) (size : Nat)
    (code : e.directivesAtAddress pc = [⟨.instr (.regular .W64 .W64 (.jcc cc "fail")), size⟩])
    (s : MachineData) (post : MachineState → Prop) :
    step1 e ⟨s, pc⟩ post ↔
      post ⟨s, if cc.interp s.status then 0x40050f else pc + Int64.ofNat size⟩ := by
  unfold step1 Executable.step
  rw [code]
  letI := e.labels
  cases cond : cc.interp s.status
  · simp [Directives.interp, Directive.interp, Instr.interp, Operation.interp, cond, Kraken.Effects.All]
  · simp [Directives.interp, Directive.interp, Instr.interp, Operation.interp, cond, Kraken.Effects.All]
    rw [Kraken.Labels.label!_of_label? failAt]

private theorem argcCmpStep (e : Executable) (code : StockCliSelectionAt e) (s : MachineData)
    (argc : UInt64) (read : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x4002f0⟩ post ↔
      post ⟨{ s with status := cliCompareFlags argc.toBitVec 2#64 }, 0x4002f5⟩ := by
  unfold step1 Executable.step
  rw [code.argcCmp]
  simp only [cliStart, cliArgcCmp, Directives.interp, Directive.interp, Instr.interp,
    Operation.interp, Operand.interp, RegOrMem.interp, AddrExpr.interp, ConstExpr.interp!]
  simp only [Width.bits, Reg64s.get64, BitVec.toAddressSize, AddressSize.address_size,
    BitVec.signed, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, BitVec.take,
    BitVec.extractLsb'_eq_self]
  have zero : (0 : Int64).toInt = 0 := by decide
  rw [zero, Int.add_zero, Int.add_zero, BitVec.ofInt_toInt]
  letI := e.labels
  simp only [Kraken.Effects.All]
  rw [loadThen _ _ _ _ read]
  have decode : BitVec.ofInt 64 (argc.toNat : Int) = argc.toBitVec := by
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [decode]
  rfl

private theorem argvLoadStep (e : Executable) (code : StockCliSelectionAt e) (s : MachineData)
    (argv1 : UInt64)
    (read : s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x4002fb⟩ post ↔
      post ⟨{ s with regs := { s.regs with rax := argv1 } }, 0x400300⟩ := by
  unfold step1 Executable.step
  rw [code.argvLoad]
  simp only [cliArgvLoad, Directives.interp, Directive.interp, Instr.interp,
    Operation.interp, Operand.interp, RegOrMem.interp, AddrExpr.interp, ConstExpr.interp!]
  simp only [Width.bits, Reg64s.get64, BitVec.toAddressSize, AddressSize.address_size,
    BitVec.signed, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, BitVec.take,
    BitVec.extractLsb'_eq_self, Int.add_zero]
  have sixteen : (16 : Int64).toInt = 16 := by decide
  have offset : BitVec.ofInt 64 16 = 16#64 := by decide
  rw [sixteen, BitVec.ofInt_add, BitVec.ofInt_toInt, offset]
  letI := e.labels
  simp only [Kraken.Effects.All]
  rw [loadThen _ _ _ _ read]
  have decode : BitVec.ofInt 64 (argv1.toNat : Int) = argv1.toBitVec := by
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [decode]
  rfl

private theorem byteLoadStep (e : Executable) (code : StockCliSelectionAt e) (s : MachineData)
    (byte : UInt8) (read : s.dmem.loadInt s.regs.rax.toBitVec 1 = some (byte.toNat : Int))
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x400300⟩ post ↔
      post ⟨{ s with regs := { s.regs with
        rbx := UInt64.ofBitVec ((byte.toBitVec.setWidth 32).setWidth 64) } }, 0x400303⟩ := by
  unfold step1 Executable.step
  rw [code.byteLoad]
  simp only [cliByteLoad, Directives.interp, Directive.interp, Instr.interp,
    Operation.interp, RegOrMem.interp, AddrExpr.interp, ConstExpr.interp!]
  simp only [Width.bits, Reg64s.get64, BitVec.toAddressSize, AddressSize.address_size,
    BitVec.signed, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq, BitVec.take,
    BitVec.extractLsb'_eq_self]
  have zero : (0 : Int64).toInt = 0 := by decide
  rw [zero, Int.add_zero, Int.add_zero, BitVec.ofInt_toInt]
  letI := e.labels
  simp only [Kraken.Effects.All]
  rw [loadThen _ _ _ _ read]
  have decode : BitVec.ofInt 8 (byte.toNat : Int) = byte.toBitVec := by
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [decode]
  rfl

private theorem low32Rbx (r : Reg64s) (x : BitVec 32)
    (h : r.rbx = UInt64.ofBitVec (x.setWidth 64)) :
    r.get (.low .rbx .W32) = x := by
  simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, h]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.take, BitVec.drop]
  exact x.isLt

private theorem digitSubStep (e : Executable) (code : StockCliSelectionAt e) (s : MachineData)
    (byte : UInt8) (rbx : s.regs.rbx = UInt64.ofBitVec ((byte.toBitVec.setWidth 32).setWidth 64))
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x400303⟩ post ↔
      post ⟨{ s with
        regs := { s.regs with rbx := UInt64.ofBitVec ((cliSelectorOffset byte).setWidth 64) }
        status := cliCompareFlags (byte.toBitVec.setWidth 32) 48#32 }, 0x400306⟩ := by
  unfold step1 Executable.step
  rw [code.selectorSub]
  simp only [cliSelectorSub, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    Operand.interp, RegOrMem.interp, ConstExpr.interp!, MachineData.set, MachineData.setReg]
  rw [low32Rbx _ _ rbx]
  rfl

private theorem digitCmpStep (e : Executable) (code : StockCliSelectionAt e) (s : MachineData)
    (byte : UInt8) (rbx : s.regs.rbx = UInt64.ofBitVec ((cliSelectorOffset byte).setWidth 64))
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x400306⟩ post ↔
      post ⟨{ s with status := cliCompareFlags (cliSelectorOffset byte) 10#32 }, 0x400309⟩ := by
  unfold step1 Executable.step
  rw [code.selectorCmp]
  simp only [cliSelectorCmp, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    Operand.interp, RegOrMem.interp, ConstExpr.interp!]
  rw [low32Rbx _ _ rbx]
  rfl

private theorem stackAlignStep (e : Executable) (code : StockCliSelectionAt e) (s : MachineData)
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x40030f⟩ post ↔ ∀ af, post ⟨{ s with
      regs := { s.regs with rsp := s.regs.rsp &&& 0xfffffffffffffff0 }
      status := cliLogicFlags (s.regs.rsp &&& 0xfffffffffffffff0).toBitVec af }, 0x400313⟩ := by
  unfold step1 Executable.step
  rw [code.stackAlign]
  simp only [cliStackAlign, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    Operand.interp, RegOrMem.interp, ConstExpr.interp!, MachineData.set, MachineData.setReg]
  have rsp : s.regs.get (.low .rsp .W64) = s.regs.rsp.toBitVec := by
    simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop]
  rw [rsp]
  exact Iff.rfl

private theorem selectionMovesStep (e : Executable) (code : StockCliSelectionAt e)
    (s : MachineData) (post : MachineState → Prop) :
    (step1 e ⟨s, 0x400313⟩ post ↔
      post ⟨{ s with regs := { s.regs with rax := 9 } }, 0x400318⟩) ∧
    (step1 e ⟨s, 0x400318⟩ post ↔
      post ⟨{ s with regs := { s.regs with rdi := 0x20000000 } }, 0x40031d⟩) ∧
    (step1 e ⟨s, 0x40031d⟩ post ↔
      post ⟨{ s with regs := { s.regs with rsi := 0x58000000 } }, 0x400322⟩) ∧
    (step1 e ⟨s, 0x400322⟩ post ↔
      post ⟨{ s with regs := { s.regs with rdx := 3 } }, 0x400327⟩) ∧
    (step1 e ⟨s, 0x400327⟩ post ↔
      post ⟨{ s with regs := { s.regs with r10 := 0x100022 } }, 0x40032d⟩) ∧
    (step1 e ⟨s, 0x40032d⟩ post ↔
      post ⟨{ s with regs := { s.regs with r8 := 0xffffffffffffffff } }, 0x400334⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold step1 Executable.step
  · rw [code.arenaNumber]; rfl
  · rw [code.arenaAddress]; rfl
  · rw [code.arenaLength]; rfl
  · rw [code.arenaProt]; rfl
  · rw [code.arenaFlags]; rfl
  · rw [code.arenaFd]; rfl

private theorem offsetXorStep (e : Executable) (pc : Int64)
    (code : e.directivesAtAddress pc = [cliMmapOffset]) (s : MachineData)
    (post : MachineState → Prop) :
    step1 e ⟨s, pc⟩ post ↔ ∀ af, post ⟨{ s with
      regs := { s.regs with r9 := 0 }
      status := cliLogicFlags 0#32 af }, pc + Int64.ofNat 3⟩ := by
  unfold step1 Executable.step
  rw [code]
  simp only [cliMmapOffset, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    Operand.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, BitVec.xor_self]
  exact Iff.rfl

/-- The `ja` after `cmp $0xa,%ebx` jumps exactly when `byte` is not a selector byte (`CliSelectorByte`), for
    all 256 byte values. -/
theorem cliSelectorAbove (byte : UInt8) :
    CondCode.a.interp (cliCompareFlags (cliSelectorOffset byte) 10#32) =
      !decide (CliSelectorByte byte) := by
  have all : ∀ n, n < 256 →
      CondCode.a.interp (cliCompareFlags (cliSelectorOffset (UInt8.ofNat n)) 10#32) =
        !decide (CliSelectorByte (UInt8.ofNat n)) := by
    decide +kernel
  have := all byte.toNat byte.toNat_lt
  rwa [UInt8.ofNat_toNat] at this

private theorem cliSelectorValue (byte : UInt8) (digit : CliSelectorByte byte) :
    UInt64.ofBitVec ((cliSelectorOffset byte).setWidth 64) = UInt64.ofNat (byte.toNat - 48) := by
  have all : ∀ n, n < 256 → CliSelectorByte (UInt8.ofNat n) →
      UInt64.ofBitVec ((cliSelectorOffset (UInt8.ofNat n)).setWidth 64) =
        UInt64.ofNat ((UInt8.ofNat n).toNat - 48) := by
    decide +kernel
  have := all byte.toNat byte.toNat_lt
  rw [UInt8.ofNat_toNat] at this
  exact this digit

private theorem jccFallThrough (e : Executable) (failAt : e.labels.label? "fail" = some 0x40050f)
    (cc : CondCode) (pc : Int64) (size : Nat)
    (code : e.directivesAtAddress pc = [⟨.instr (.regular .W64 .W64 (.jcc cc "fail")), size⟩])
    (s : MachineData) (stay : cc.interp s.status = false) (next : Int64)
    (fits : pc + Int64.ofNat size = next) (post : MachineState → Prop) :
    step1 e ⟨s, pc⟩ post ↔ post ⟨s, next⟩ := by
  rw [failJccStep e failAt cc pc size code s post, stay, ← fits]
  rfl

private theorem cliCompareZf {w : Nat} (a b : BitVec w) : (cliCompareFlags a b).zf = (a == b) := by
  simp only [cliCompareFlags, StatusFlags.from_result]
  rw [show BitVec.zero w = 0#w from rfl]
  by_cases h : a = b
  · subst h
    simp
  · have ne : a - b ≠ 0#w := fun z => h (by
      rw [← BitVec.sub_add_cancel a b, z, BitVec.zero_add])
    rw [beq_eq_false_iff_ne.mpr ne, beq_eq_false_iff_ne.mpr h]

private theorem jccTaken (e : Executable) (failAt : e.labels.label? "fail" = some 0x40050f)
    (cc : CondCode) (pc : Int64) (size : Nat)
    (code : e.directivesAtAddress pc = [⟨.instr (.regular .W64 .W64 (.jcc cc "fail")), size⟩])
    (s : MachineData) (taken : cc.interp s.status = true) (post : MachineState → Prop) :
    step1 e ⟨s, pc⟩ post ↔ post ⟨s, 0x40050f⟩ := by
  rw [failJccStep e failAt cc pc size code s post, taken]
  rfl

private theorem advance {e : Executable} {post : MachineState → Prop} {s t : MachineState}
    (step : ∀ q, step1 e s q ↔ q t) (next : Eventually (step1 e) post t) :
    Eventually (step1 e) post s :=
  .step s (· = t) ((step _).mpr rfl) (fun _ eq => eq ▸ next)

private theorem advanceFlag {e : Executable} {post : MachineState → Prop} {s : MachineState}
    {t : Bool → MachineState} (step : ∀ q, step1 e s q ↔ ∀ af, q (t af))
    (next : ∀ af, Eventually (step1 e) post (t af)) : Eventually (step1 e) post s :=
  .step s (fun u => ∃ af, u = t af) ((step _).mpr fun af => ⟨af, rfl⟩)
    (fun _ ⟨af, eq⟩ => eq ▸ next af)

/-- The command-line selection from `0x4002f0`, for any `e` with `StockCliSelectionAt e`. Assume that the
    8 bytes at RSP hold `argc` and, if `argc = 2`, that the 8 bytes at RSP + 16 hold `argv1` and the byte at
    `argv1` is `byte`. Then the run reaches `cliArgcFailure s argc` if `argc` is not 2,
    `cliSelectorFailure s argv1 byte` if `byte` is rejected, and otherwise `cliSelectedData s byte af` at
    `0x400337` for both values of `af`. Each outcome continues as its continuation says. -/
theorem stockCliSelectionEventually (e : Executable) (code : StockCliSelectionAt e)
    (s : MachineData) (argc argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (argvRead : argc = 2 →
      s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : argc = 2 → s.dmem.loadInt argv1.toBitVec 1 = some (byte.toNat : Int))
    (post : MachineState → Prop)
    (argcRejected : argc ≠ 2 → Eventually (step1 e) post (cliArgcFailure s argc))
    (selectorRejected : argc = 2 → ¬ CliSelectorByte byte →
      Eventually (step1 e) post (cliSelectorFailure s argv1 byte))
    (selected : argc = 2 → CliSelectorByte byte → ∀ af,
      Eventually (step1 e) post ⟨cliSelectedData s byte af, 0x400337⟩) :
    Eventually (step1 e) post ⟨s, 0x4002f0⟩ := by
  apply advance (argcCmpStep e code s argc argcRead)
  by_cases two : argc = 2
  case neg =>
    have ne : argc.toBitVec ≠ 2#64 := fun h => two (UInt64.toBitVec_inj.mp h)
    apply advance (jccTaken e code.failLabel .nz 0x4002f5 6 code.argcJne _
      (by simp [CondCode.interp, cliCompareZf, ne]))
    exact argcRejected two
  subst two
  refine advance (jccFallThrough e code.failLabel .nz 0x4002f5 6 code.argcJne _ rfl 0x4002fb
    (by decide)) ?_
  refine advance (argvLoadStep e code _ argv1 ?_) ?_
  · exact argvRead rfl
  refine advance (byteLoadStep e code _ byte ?_) ?_
  · exact byteRead rfl
  refine advance (digitSubStep e code _ byte rfl) ?_
  refine advance (digitCmpStep e code _ byte rfl) ?_
  by_cases digit : CliSelectorByte byte
  case neg =>
    apply advance (jccTaken e code.failLabel .a 0x400309 6 code.selectorJa _
      (by rw [cliSelectorAbove]; simp [digit]))
    exact selectorRejected rfl digit
  refine advance (jccFallThrough e code.failLabel .a 0x400309 6 code.selectorJa _
    (by rw [cliSelectorAbove]; simp [digit]) 0x40030f (by decide)) ?_
  apply advanceFlag (stackAlignStep e code _)
  intro _
  refine advance (fun q => (selectionMovesStep e code _ q).1) ?_
  refine advance (fun q => (selectionMovesStep e code _ q).2.1) ?_
  refine advance (fun q => (selectionMovesStep e code _ q).2.2.1) ?_
  refine advance (fun q => (selectionMovesStep e code _ q).2.2.2.1) ?_
  refine advance (fun q => (selectionMovesStep e code _ q).2.2.2.2.1) ?_
  refine advance (fun q => (selectionMovesStep e code _ q).2.2.2.2.2) ?_
  apply advanceFlag (offsetXorStep e 0x400334 code.arenaOffset _)
  intro af
  have done := selected rfl digit af
  unfold cliSelectedData at done
  rw [← cliSelectorValue byte digit] at done
  exact done

/-- The three outcomes of the command-line selection, under the premises of `stockCliSelectionEventually`:
    `argc` is not 2 and the run is at `cliArgcFailure s argc`, or the byte is rejected and the run is at
    `cliSelectorFailure s argv1 byte`, or the byte is accepted and the run is at `cliSelectedData s byte af`
    at `0x400337` for some `af`. -/
theorem stockCliSelectionOutcome (e : Executable) (code : StockCliSelectionAt e)
    (s : MachineData) (argc argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (argvRead : argc = 2 →
      s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : argc = 2 → s.dmem.loadInt argv1.toBitVec 1 = some (byte.toNat : Int)) :
    Eventually (step1 e) (fun t =>
      (argc ≠ 2 ∧ t = cliArgcFailure s argc) ∨
      (argc = 2 ∧ ¬ CliSelectorByte byte ∧ t = cliSelectorFailure s argv1 byte) ∨
      (argc = 2 ∧ CliSelectorByte byte ∧ ∃ af, t = ⟨cliSelectedData s byte af, 0x400337⟩))
      ⟨s, 0x4002f0⟩ :=
  stockCliSelectionEventually e code s argc argv1 byte argcRead argvRead byteRead _
    (fun two => .done _ (.inl ⟨two, rfl⟩))
    (fun two digit => .done _ (.inr (.inl ⟨two, digit, rfl⟩)))
    (fun two digit af => .done _ (.inr (.inr ⟨two, digit, af, rfl⟩)))

/-- The state at `fail` when the arena `mmap` returned another address than `0x20000000`. -/
def cliArenaCheckFailure (d : MachineData) : MachineState :=
  ⟨{ d with status := cliCompareFlags d.regs.rax.toBitVec 0x20000000#64 }, 0x40050f⟩

/-- The state at the second `syscall` (`0x400366`) after the arena check: the guard `mmap` arguments
    RAX = 9, RDI = `0x10000000`, RSI = `0x11000`, RDX = 0 (`PROT_NONE`), R10 = `0x100022`, R8 = -1, R9 = 0.
    `af` is the AF flag that `xor` leaves undefined. -/
def cliArenaCheckedData (d : MachineData) (af : Bool) : MachineData :=
  { d with
    regs := { d.regs with
      rax := 9, rdx := 0, rsi := 0x11000, rdi := 0x10000000, r8 := 0xffffffffffffffff, r9 := 0,
      r10 := 0x100022 }
    status := cliLogicFlags 0#32 af }

/-- The state at `fail` when the guard `mmap` returned another address than `0x10000000`. -/
def cliGuardCheckFailure (d : MachineData) : MachineState :=
  ⟨{ d with status := cliCompareFlags d.regs.rax.toBitVec 0x10000000#64 }, 0x40050f⟩

/-- The state at the third `syscall` (`0x400388`) after the guard check: the `mprotect` arguments RAX = 10,
    RDI = `0x10001000`, RSI = `0x10000` and RDX = 3. -/
def cliGuardCheckedData (d : MachineData) : MachineData :=
  { d with
    regs := { d.regs with rax := 10, rdx := 3, rsi := 0x10000, rdi := 0x10001000 }
    status := cliCompareFlags 0x10000000#64 0x10000000#64 }

/-- The state at `fail` when `mprotect` returned a nonzero value. -/
def cliStackCheckFailure (d : MachineData) (af : Bool) : MachineState :=
  ⟨{ d with status := cliLogicFlags d.regs.rax.toBitVec af }, 0x40050f⟩

/-- The state at `0x400393` after the stack check: the flags of `test` on a zero RAX. -/
def cliStackCheckedData (d : MachineData) (af : Bool) : MachineData :=
  { d with status := cliLogicFlags 0#64 af }

private theorem cliLogicZf {w : Nat} (v : BitVec w) (af : Bool) :
    (cliLogicFlags v af).zf = (v == 0#w) := by
  simp only [cliLogicFlags, StatusFlags.from_result]
  rfl

private theorem raxGet (r : Reg64s) : r.get (.low .rax .W64) = r.rax.toBitVec := by
  simp [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, BitVec.take, BitVec.drop]

private theorem raxCompareStep (e : Executable) (pc : Int64) (size : Nat) (bound : Int64)
    (code : e.directivesAtAddress pc =
      [⟨.instr (.regular .W64 .W64
        (.cmp (.reg (.low .rax .W64)) (.imm (.int64 bound)))), size⟩])
    (d : MachineData) (post : MachineState → Prop) :
    step1 e ⟨d, pc⟩ post ↔
      post ⟨{ d with status := cliCompareFlags d.regs.rax.toBitVec bound.toBitVec },
        pc + Int64.ofNat size⟩ := by
  unfold step1 Executable.step
  rw [code]
  simp only [Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    Operand.interp, RegOrMem.interp, ConstExpr.interp!, raxGet]
  rfl

private theorem stackTestStep (e : Executable) (code : StockSetupChecksAt e) (d : MachineData)
    (post : MachineState → Prop) :
    step1 e ⟨d, 0x40038a⟩ post ↔
      ∀ af, post ⟨{ d with status := cliLogicFlags d.regs.rax.toBitVec af }, 0x40038d⟩ := by
  unfold step1 Executable.step
  rw [code.stackCheck]
  simp only [cliStackCheck, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    Operand.interp, RegOrMem.interp, raxGet, BitVec.and_self]
  exact Iff.rfl

private theorem checkMovesStep (e : Executable) (code : StockSetupChecksAt e)
    (s : MachineData) (post : MachineState → Prop) :
    (step1 e ⟨s, 0x400345⟩ post ↔
      post ⟨{ s with regs := { s.regs with rax := 9 } }, 0x40034a⟩) ∧
    (step1 e ⟨s, 0x40034a⟩ post ↔
      post ⟨{ s with regs := { s.regs with rdi := 0x10000000 } }, 0x40034f⟩) ∧
    (step1 e ⟨s, 0x40034f⟩ post ↔
      post ⟨{ s with regs := { s.regs with rsi := 0x11000 } }, 0x400354⟩) ∧
    (step1 e ⟨s, 0x400356⟩ post ↔
      post ⟨{ s with regs := { s.regs with r10 := 0x100022 } }, 0x40035c⟩) ∧
    (step1 e ⟨s, 0x40035c⟩ post ↔
      post ⟨{ s with regs := { s.regs with r8 := 0xffffffffffffffff } }, 0x400363⟩) ∧
    (step1 e ⟨s, 0x400374⟩ post ↔
      post ⟨{ s with regs := { s.regs with rax := 10 } }, 0x400379⟩) ∧
    (step1 e ⟨s, 0x400379⟩ post ↔
      post ⟨{ s with regs := { s.regs with rdi := 0x10001000 } }, 0x40037e⟩) ∧
    (step1 e ⟨s, 0x40037e⟩ post ↔
      post ⟨{ s with regs := { s.regs with rsi := 0x10000 } }, 0x400383⟩) ∧
    (step1 e ⟨s, 0x400383⟩ post ↔
      post ⟨{ s with regs := { s.regs with rdx := 3 } }, 0x400388⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold step1 Executable.step
  · rw [code.guardNumber]; rfl
  · rw [code.guardAddress]; rfl
  · rw [code.guardLength]; rfl
  · rw [code.guardFlags]; rfl
  · rw [code.guardFd]; rfl
  · rw [code.stackNumber]; rfl
  · rw [code.stackAddress]; rfl
  · rw [code.stackLength]; rfl
  · rw [code.stackProt]; rfl

private theorem guardProtStep (e : Executable) (code : StockSetupChecksAt e) (s : MachineData)
    (post : MachineState → Prop) :
    step1 e ⟨s, 0x400354⟩ post ↔ ∀ af, post ⟨{ s with
      regs := { s.regs with rdx := 0 }
      status := cliLogicFlags 0#32 af }, 0x400356⟩ := by
  unfold step1 Executable.step
  rw [code.guardProt]
  simp only [cliGuardProt, Directives.interp, Directive.interp, Instr.interp, Operation.interp,
    Operand.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, BitVec.xor_self]
  exact Iff.rfl

/-- The arena check from `0x400339`, for any `e` with `StockSetupChecksAt e` and any state `d`. If RAX is not
    `0x20000000`, the run reaches `cliArenaCheckFailure d`. Otherwise it reaches `cliArenaCheckedData d af`
    at `0x400366` for both values of `af`. -/
theorem stockArenaCheckEventually (e : Executable) (code : StockSetupChecksAt e) (d : MachineData)
    (post : MachineState → Prop)
    (rejected : d.regs.rax ≠ 0x20000000 → Eventually (step1 e) post (cliArenaCheckFailure d))
    (accepted : d.regs.rax = 0x20000000 → ∀ af,
      Eventually (step1 e) post ⟨cliArenaCheckedData d af, 0x400366⟩) :
    Eventually (step1 e) post ⟨d, 0x400339⟩ := by
  refine advance (raxCompareStep e 0x400339 6 0x20000000 code.arenaCheck d) ?_
  by_cases ok : d.regs.rax = 0x20000000
  case neg =>
    have ne : d.regs.rax.toBitVec ≠ 0x20000000#64 :=
      fun h => ok (UInt64.toBitVec_inj.mp h)
    refine advance (jccTaken e code.failLabel .nz _ 6 code.arenaJne _
      (by simp [CondCode.interp, cliCompareZf, ne])) ?_
    exact rejected ok
  refine advance (jccFallThrough e code.failLabel .nz _ 6 code.arenaJne _
    (by simp [CondCode.interp, cliCompareZf, ok]) 0x400345 (by decide)) ?_
  refine advance (fun q => (checkMovesStep e code _ q).1) ?_
  refine advance (fun q => (checkMovesStep e code _ q).2.1) ?_
  refine advance (fun q => (checkMovesStep e code _ q).2.2.1) ?_
  refine advanceFlag (guardProtStep e code _) fun _ => ?_
  refine advance (fun q => (checkMovesStep e code _ q).2.2.2.1) ?_
  refine advance (fun q => (checkMovesStep e code _ q).2.2.2.2.1) ?_
  refine advanceFlag (offsetXorStep e 0x400363 code.guardOffset _) fun af => ?_
  exact accepted ok af

/-- The guard check from `0x400368`, for any `e` with `StockSetupChecksAt e` and any state `d`. If RAX is not
    `0x10000000`, the run reaches `cliGuardCheckFailure d`. Otherwise it reaches `cliGuardCheckedData d` at
    `0x400388`. -/
theorem stockGuardCheckEventually (e : Executable) (code : StockSetupChecksAt e) (d : MachineData)
    (post : MachineState → Prop)
    (rejected : d.regs.rax ≠ 0x10000000 → Eventually (step1 e) post (cliGuardCheckFailure d))
    (accepted : d.regs.rax = 0x10000000 →
      Eventually (step1 e) post ⟨cliGuardCheckedData d, 0x400388⟩) :
    Eventually (step1 e) post ⟨d, 0x400368⟩ := by
  refine advance (raxCompareStep e 0x400368 6 0x10000000 code.guardCheck d) ?_
  by_cases ok : d.regs.rax = 0x10000000
  case neg =>
    have ne : d.regs.rax.toBitVec ≠ 0x10000000#64 :=
      fun h => ok (UInt64.toBitVec_inj.mp h)
    refine advance (jccTaken e code.failLabel .nz _ 6 code.guardJne _
      (by simp [CondCode.interp, cliCompareZf, ne])) ?_
    exact rejected ok
  refine advance (jccFallThrough e code.failLabel .nz _ 6 code.guardJne _
    (by simp [CondCode.interp, cliCompareZf, ok]) 0x400374 (by decide)) ?_
  refine advance (fun q => (checkMovesStep e code _ q).2.2.2.2.2.1) ?_
  refine advance (fun q => (checkMovesStep e code _ q).2.2.2.2.2.2.1) ?_
  refine advance (fun q => (checkMovesStep e code _ q).2.2.2.2.2.2.2.1) ?_
  refine advance (fun q => (checkMovesStep e code _ q).2.2.2.2.2.2.2.2) ?_
  have equal : d.regs.rax.toBitVec = 0x10000000#64 := by
    rw [ok]
    rfl
  rw [equal]
  exact accepted ok

/-- The stack check from `0x40038a`, for any `e` with `StockSetupChecksAt e` and any state `d`. If RAX is not
    0, the run reaches `cliStackCheckFailure d af`. Otherwise it reaches `cliStackCheckedData d af` at
    `0x400393`. Both hold for both values of `af`. -/
theorem stockStackCheckEventually (e : Executable) (code : StockSetupChecksAt e) (d : MachineData)
    (post : MachineState → Prop)
    (rejected : d.regs.rax ≠ 0 → ∀ af, Eventually (step1 e) post (cliStackCheckFailure d af))
    (accepted : d.regs.rax = 0 → ∀ af,
      Eventually (step1 e) post ⟨cliStackCheckedData d af, 0x400393⟩) :
    Eventually (step1 e) post ⟨d, 0x40038a⟩ := by
  refine advanceFlag (stackTestStep e code d) fun af => ?_
  by_cases ok : d.regs.rax = 0
  case neg =>
    have ne : d.regs.rax.toBitVec ≠ 0#64 := fun h => ok (UInt64.toBitVec_inj.mp h)
    refine advance (jccTaken e code.failLabel .nz _ 6 code.stackJne _
      (by simp [CondCode.interp, cliLogicZf, ne])) ?_
    exact rejected ok af
  have zero : d.regs.rax.toBitVec = 0#64 := by rw [ok]; rfl
  refine advance (jccFallThrough e code.failLabel .nz _ 6 code.stackJne _
    (by simp [CondCode.interp, cliLogicZf, zero]) 0x400393 (by decide)) ?_
  rw [zero]
  exact accepted ok af

/-- The outcomes of the three result checks, for any `e` with `StockSetupChecksAt e` and any state `d`: each
    check reaches its failure state at `fail` when RAX differs from the expected result, and otherwise the
    state that `stockArenaCheckEventually`, `stockGuardCheckEventually` or `stockStackCheckEventually`
    names. -/
theorem stockSetupChecksOutcome (e : Executable) (code : StockSetupChecksAt e) (d : MachineData) :
    Eventually (step1 e) (fun t =>
      (d.regs.rax ≠ 0x20000000 ∧ t = cliArenaCheckFailure d) ∨
      (d.regs.rax = 0x20000000 ∧ ∃ af, t = ⟨cliArenaCheckedData d af, 0x400366⟩))
      ⟨d, 0x400339⟩ ∧
    Eventually (step1 e) (fun t =>
      (d.regs.rax ≠ 0x10000000 ∧ t = cliGuardCheckFailure d) ∨
      (d.regs.rax = 0x10000000 ∧ t = ⟨cliGuardCheckedData d, 0x400388⟩)) ⟨d, 0x400368⟩ ∧
    Eventually (step1 e) (fun t =>
      (d.regs.rax ≠ 0 ∧ ∃ af, t = cliStackCheckFailure d af) ∨
      (d.regs.rax = 0 ∧ ∃ af, t = ⟨cliStackCheckedData d af, 0x400393⟩)) ⟨d, 0x40038a⟩ :=
  ⟨stockArenaCheckEventually e code d _ (fun ne => .done _ (.inl ⟨ne, rfl⟩))
      (fun ok af => .done _ (.inr ⟨ok, af, rfl⟩)),
    stockGuardCheckEventually e code d _ (fun ne => .done _ (.inl ⟨ne, rfl⟩))
      (fun ok => .done _ (.inr ⟨ok, rfl⟩)),
    stockStackCheckEventually e code d _ (fun ne af => .done _ (.inl ⟨ne, af, rfl⟩))
      (fun ok af => .done _ (.inr ⟨ok, af, rfl⟩))⟩

/-- Part of the host-call premise: a call may change RAX, RCX and R11, and keeps the other general-purpose
    registers, the vector registers and DF. It leaves the status flags and memory unconstrained. -/
structure HostSyscallFrame (pre post : MachineData) : Prop where
  regs : ∃ rax rcx r11, post.regs = { pre.regs with rax, rcx, r11 }
  zmms : post.zmms = pre.zmms
  df : post.df = pre.df

/-- Part of the host-call premise: in `post`, the `length` bytes from `base` (modulo 2^64) read as zero and
    every other byte is as in `pre`. -/
def HostZeroFilled (base : UInt64) (length : Nat) (pre post : Mem 64) : Prop :=
  ∀ a : BitVec 64, post.get? a = if (a - base.toBitVec).toNat < length then some 0 else pre.get? a

/-- Part of the host-call premise: in `post`, the `length` bytes from `base` (modulo 2^64) are absent and
    every other byte is as in `pre`. A Kraken load from an absent byte has no successor. -/
def HostUnmapped (base : UInt64) (length : Nat) (pre post : Mem 64) : Prop :=
  ∀ a : BitVec 64, post.get? a = if (a - base.toBitVec).toNat < length then none else pre.get? a

/-- Part of the host-call premise: in `post`, every one of the `length` bytes from `base` (modulo 2^64) is
    present and keeps its value if it was present in `pre`. Every other byte is as in `pre`. -/
def HostOpened (base : UInt64) (length : Nat) (pre post : Mem 64) : Prop :=
  ∀ a : BitVec 64, if (a - base.toBitVec).toNat < length then
      (post.get? a).isSome ∧ ∀ v, pre.get? a = some v → post.get? a = some v
    else post.get? a = pre.get? a

/-- Part of the host-call premise: the registers request one of the stub's two calls. Either `mmap`
    (RAX = 9) with protection `PROT_NONE` or `PROT_READ | PROT_WRITE` in RDX, flags `0x100022` in R10
    and a page-aligned address and length, or `mprotect` (RAX = 10) with `PROT_READ | PROT_WRITE` and a
    page-aligned address and length. -/
def HostSetupArgs (regs : Reg64s) : Prop :=
  (regs.rax = 9 ∧ (regs.rdx = 0 ∨ regs.rdx = 3) ∧ regs.r10 = 0x100022 ∧
    regs.rdi.toNat % 0x1000 = 0 ∧ regs.rsi.toNat % 0x1000 = 0) ∨
  (regs.rax = 10 ∧ regs.rdx = 3 ∧ regs.rdi.toNat % 0x1000 = 0 ∧ regs.rsi.toNat % 0x1000 = 0)

/-- The host-call premise: what a call admitted by `HostSetupArgs` may do from `pre` to `post`. It
    is an assumption about Linux, weaker than Linux: RCX and R11 are arbitrary after the call, the memory is
    unconstrained when the call does not return its success value, and `EEXIST` is not modeled. -/
structure HostSetupCall (pre post : MachineData) : Prop where
  frame : HostSyscallFrame pre post
  mmapNone : pre.regs.rax = 9 → pre.regs.rdx = 0 → post.regs.rax = pre.regs.rdi →
    HostUnmapped pre.regs.rdi pre.regs.rsi.toNat pre.dmem post.dmem
  mmapReadWrite : pre.regs.rax = 9 → pre.regs.rdx = 3 → post.regs.rax = pre.regs.rdi →
    HostZeroFilled pre.regs.rdi pre.regs.rsi.toNat pre.dmem post.dmem
  mprotect : pre.regs.rax = 10 → post.regs.rax = 0 →
    HostOpened pre.regs.rdi pre.regs.rsi.toNat pre.dmem post.dmem

/-- `step1 e` with one host transition: at a raw `syscall` row (`cliSyscall`) whose registers satisfy
    `HostSetupArgs`, the run continues at the next instruction from every state `d` with
    `HostSetupCall s.data d`. At other `syscall` rows only `step1` applies, which does not execute a raw row in
    Kraken's semantics. -/
def hostSetupStep (e : Executable) (s : MachineState) (post : MachineState → Prop) :
    Prop :=
  step1 e s post ∨
    (e.directivesAtAddress s.pc = [cliSyscall] ∧ HostSetupArgs s.data.regs ∧
      ∀ d, HostSetupCall s.data d → post ⟨d, s.pc + 2⟩)

/-- The host-call premise excludes no result: an `mmap` may return any value other than the requested
    address, a `PROT_NONE` or a read-write `mmap` may return the requested address, and an `mprotect` may
    return any value, each with a state that satisfies `HostSetupCall`. -/
theorem hostSetupCallSatisfiable (pre : MachineData) :
    (pre.regs.rax = 9 → ∀ result, result ≠ pre.regs.rdi →
      ∃ post, HostSetupCall pre post ∧ post.regs.rax = result) ∧
    (pre.regs.rax = 9 → pre.regs.rdx = 0 →
      ∃ post, HostSetupCall pre post ∧ post.regs.rax = pre.regs.rdi) ∧
    (pre.regs.rax = 9 → pre.regs.rdx = 3 →
      ∃ post, HostSetupCall pre post ∧ post.regs.rax = pre.regs.rdi) ∧
    (pre.regs.rax = 10 →
      ∀ result, ∃ post, HostSetupCall pre post ∧ post.regs.rax = result) := by
  let zeros := List.replicate pre.regs.rsi.toNat (0 : UInt8)
  have fits : zeros.length ≤ 2 ^ 64 := by
    simp only [zeros, List.length_replicate]
    exact Nat.le_of_lt pre.regs.rsi.toNat_lt
  have zerosAt : ∀ a : BitVec 64, (zeros.At pre.regs.rdi.toBitVec)[a]? =
      if (a - pre.regs.rdi.toBitVec).toNat < pre.regs.rsi.toNat then some 0 else none := by
    intro a
    rw [get?_At _ _ _ fits, List.getElem?_replicate]
  refine ⟨fun nine result ne => ?_, fun nine protNone => ?_, fun nine rw => ?_,
    fun ten result => ?_⟩
  · refine ⟨{ pre with regs := { pre.regs with rax := result } },
      ⟨⟨⟨result, _, _, rfl⟩, rfl, rfl⟩, fun _ _ eq => absurd eq ne,
        fun _ _ eq => absurd eq ne,
        fun ten => absurd (nine.symm.trans ten) (by decide)⟩, rfl⟩
  · refine ⟨{ pre with
        regs := { pre.regs with rax := pre.regs.rdi }
        dmem := pre.dmem.filter fun a _ =>
          !decide ((a - pre.regs.rdi.toBitVec).toNat < pre.regs.rsi.toNat) },
      ⟨⟨⟨_, _, _, rfl⟩, rfl, rfl⟩, fun _ _ _ a => ?_,
        fun _ three => absurd (protNone.symm.trans three) (by decide),
        fun ten => absurd (nine.symm.trans ten) (by decide)⟩, rfl⟩
    change (pre.dmem.filter _)[a]? = _
    rw [Std.ExtHashMap.getElem?_filter', Std.ExtHashMap.get?_eq_getElem?]
    by_cases inside : (a - pre.regs.rdi.toBitVec).toNat < pre.regs.rsi.toNat
    · cases pre.dmem[a]? <;>
        simp only [Option.filter, inside, decide_true, Bool.not_true, ite_true, Bool.false_eq_true,
          ite_false]
    · cases pre.dmem[a]? <;>
        simp only [Option.filter, inside, decide_false, Bool.not_false, ite_true, ite_false]
  · refine ⟨{ pre with
        regs := { pre.regs with rax := pre.regs.rdi }
        dmem := pre.dmem.storeBytes pre.regs.rdi.toBitVec zeros },
      ⟨⟨⟨_, _, _, rfl⟩, rfl, rfl⟩, fun _ zero => absurd (zero.symm.trans rw) (by decide),
        fun _ _ _ a => ?_, fun ten => absurd (nine.symm.trans ten) (by decide)⟩, rfl⟩
    change (pre.dmem ∪ zeros.At pre.regs.rdi.toBitVec)[a]? = _
    rw [Std.ExtHashMap.getElem?_union, zerosAt, Std.ExtHashMap.get?_eq_getElem?]
    by_cases inside : (a - pre.regs.rdi.toBitVec).toNat < pre.regs.rsi.toNat
    · simp only [inside, ite_true, Option.some_or]
    · simp only [inside, ite_false, Option.none_or]
  · refine ⟨{ pre with
        regs := { pre.regs with rax := result }
        dmem := zeros.At pre.regs.rdi.toBitVec ∪ pre.dmem },
      ⟨⟨⟨result, _, _, rfl⟩, rfl, rfl⟩,
        fun nine => absurd (ten.symm.trans nine) (by decide),
        fun nine => absurd (ten.symm.trans nine) (by decide), fun _ _ a => ?_⟩, rfl⟩
    change if (a - pre.regs.rdi.toBitVec).toNat < pre.regs.rsi.toNat then
        ((zeros.At pre.regs.rdi.toBitVec ∪ pre.dmem).get? a).isSome ∧
          ∀ v, pre.dmem.get? a = some v →
            (zeros.At pre.regs.rdi.toBitVec ∪ pre.dmem).get? a = some v
      else (zeros.At pre.regs.rdi.toBitVec ∪ pre.dmem).get? a = pre.dmem.get? a
    simp only [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, zerosAt]
    by_cases inside : (a - pre.regs.rdi.toBitVec).toNat < pre.regs.rsi.toNat
    · simp only [inside, ite_true]
      refine ⟨?_, fun v old => by rw [old, Option.some_or]⟩
      cases pre.dmem[a]? <;> simp
    · simp only [inside, ite_false, Option.or_none]

/-- A run of `step1 e` is a run of `hostSetupStep e`. -/
theorem hostSetupStepOfStep1 {e : Executable} {post : MachineState → Prop}
    {s : MachineState} (run : Eventually (step1 e) post s) :
    Eventually (hostSetupStep e) post s := by
  induction run with
  | done t holds => exact .done t holds
  | step t mid first _ next => exact .step t mid (.inl first) next

private theorem hostCallAdvance {e : Executable} {post : MachineState → Prop} (pc next : Int64)
    (fits : pc + 2 = next) (code : e.directivesAtAddress pc = [cliSyscall]) (d : MachineData)
    (args : HostSetupArgs d.regs)
    (cont : ∀ d', HostSetupCall d d' →
      Eventually (hostSetupStep e) post ⟨d', next⟩) :
    Eventually (hostSetupStep e) post ⟨d, pc⟩ :=
  .step _ (fun t => ∃ d', HostSetupCall d d' ∧ t = ⟨d', next⟩)
    (.inr ⟨code, args, fun d' call => ⟨d', call, by rw [← fits]⟩⟩)
    (fun _ ⟨d', call, eq⟩ => eq ▸ cont d' call)

/-- The state `d` at `0x400393` after a successful setup from `entry` with selector `byte`. RBX =
    `byte - 48`, RSP = entry RSP AND `-16`, RAX = 0, RDI, RSI, RDX, R8, R9 and R10 hold the last call
    arguments, RCX and R11 are arbitrary, and every other register keeps its entry value. The flags are
    those of `test` on a zero RAX, with an arbitrary AF. The vector registers and DF keep their entry values.
    The memory is the entry memory with the arena `[0x20000000, 0x78000000)` zero-filled, then the region
    `[0x10000000, 0x10011000)` absent, then the stack `[0x10001000, 0x10011000)` present. -/
structure StockSetupDone (entry : MachineData) (byte : UInt8) (d : MachineData) : Prop where
  regs : d.regs = { entry.regs with
    rax := 0, rbx := UInt64.ofNat (byte.toNat - 48), rcx := d.regs.rcx, rdx := 3, rsi := 0x10000,
    rdi := 0x10001000, rsp := entry.regs.rsp &&& 0xfffffffffffffff0, r8 := 0xffffffffffffffff,
    r9 := 0, r10 := 0x100022, r11 := d.regs.r11 }
  status : ∃ af, d.status = cliLogicFlags 0#64 af
  zmms : d.zmms = entry.zmms
  df : d.df = entry.df
  memory : ∃ arena guard, HostZeroFilled 0x20000000 0x58000000 entry.dmem arena ∧
    HostUnmapped 0x10000000 0x11000 arena guard ∧
    HostOpened 0x10001000 0x10000 guard d.dmem

/-- The run from `s` at `_start`, with the entry loads `argc`, `argv1` and `byte`, is at `fail` (`0x40050f`)
    because the command line or the setup failed: `argc` is not 2 (`cliArgcFailure`); or the selector byte is not
    one of `0` to `:` (`cliSelectorFailure`); or, with an accepted byte, one of the three host calls did not return
    its success value after the calls before it returned theirs, in the failure state of its check
    (`cliArenaCheckFailure`, `cliGuardCheckFailure`, `cliStackCheckFailure`). Each call goes from the state in which the stub makes it to a
    state that `HostSetupCall` allows. -/
def StockSetupFailed (s : MachineData) (argc argv1 : UInt64) (byte : UInt8) (t : MachineState) : Prop :=
  (argc ≠ 2 ∧ t = cliArgcFailure s argc) ∨
  (argc = 2 ∧ ¬ CliSelectorByte byte ∧ t = cliSelectorFailure s argv1 byte) ∨
  (argc = 2 ∧ CliSelectorByte byte ∧ ∃ af d1, HostSetupCall (cliSelectedData s byte af) d1 ∧
    (d1.regs.rax ≠ 0x20000000 ∧ t = cliArenaCheckFailure d1 ∨
      d1.regs.rax = 0x20000000 ∧ ∃ af1 d2, HostSetupCall (cliArenaCheckedData d1 af1) d2 ∧
        (d2.regs.rax ≠ 0x10000000 ∧ t = cliGuardCheckFailure d2 ∨
          d2.regs.rax = 0x10000000 ∧ ∃ d3, HostSetupCall (cliGuardCheckedData d2) d3 ∧
            d3.regs.rax ≠ 0 ∧ ∃ af3, t = cliStackCheckFailure d3 af3)))

/-- In every `StockSetupFailed` state with `argc = 2` and an accepted selector byte, RBX holds `byte - 48`: the
    host calls keep RBX (`HostSyscallFrame`), and the stub sets it before the first call. -/
theorem stockSetupFailedRbxSelector {s : MachineData} {argc argv1 : UInt64} {byte : UInt8} {t : MachineState}
    (two : argc = 2) (digit : CliSelectorByte byte) (failed : StockSetupFailed s argc argv1 byte t) :
    t.data.regs.rbx = UInt64.ofNat (byte.toNat - 48) := by
  have keeps : ∀ {pre post : MachineData}, HostSetupCall pre post → post.regs.rbx = pre.regs.rbx := fun call => by
    obtain ⟨_, _, _, regs⟩ := call.frame.regs
    rw [regs]
  rcases failed with ⟨ne, -⟩ | ⟨-, bad, -⟩ |
    ⟨-, -, af, d1, call1, ⟨-, rfl⟩ | ⟨-, af1, d2, call2, ⟨-, rfl⟩ | ⟨-, d3, call3, -, af3, rfl⟩⟩⟩
  · exact absurd two ne
  · exact absurd digit bad
  · exact keeps call1
  · change d2.regs.rbx = _
    rw [keeps call2]
    exact keeps call1
  · change d3.regs.rbx = _
    rw [keeps call3]
    change d2.regs.rbx = _
    rw [keeps call2]
    exact keeps call1

/-- `stockCliSetupEventually` with the cause of each failure: every failure reaches `fail` in a state `t` with
    `StockSetupFailed s argc argv1 byte t`, and if `argc = 2` and the byte is accepted, every run that passes the
    three checks reaches `0x400393` in a state `d` with `StockSetupDone s byte d`. -/
theorem stockCliSetupFailsOrDone (e : Executable) (selection : StockCliSelectionAt e)
    (checks : StockSetupChecksAt e) (s : MachineData) (argc argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (argvRead : argc = 2 →
      s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : argc = 2 → s.dmem.loadInt argv1.toBitVec 1 = some (byte.toNat : Int))
    (post : MachineState → Prop)
    (failed : ∀ t, StockSetupFailed s argc argv1 byte t → Eventually (hostSetupStep e) post t)
    (ready : argc = 2 → CliSelectorByte byte → ∀ d, StockSetupDone s byte d →
      Eventually (hostSetupStep e) post ⟨d, 0x400393⟩) :
    Eventually (hostSetupStep e) post ⟨s, 0x4002f0⟩ := by
  refine eventually_trans _ _ _ _ (hostSetupStepOfStep1
    (stockCliSelectionOutcome e selection s argc argv1 byte argcRead argvRead byteRead)) ?_
  rintro _ (⟨ne, rfl⟩ | ⟨two, bad, rfl⟩ | ⟨two, digit, af, rfl⟩)
  · exact failed _ (.inl ⟨ne, rfl⟩)
  · exact failed _ (.inr (.inl ⟨two, bad, rfl⟩))
  refine hostCallAdvance 0x400337 0x400339 (by decide) checks.arenaCall _
    (.inl ⟨rfl, .inr rfl, rfl, by change (0x20000000 : UInt64).toNat % 0x1000 = 0; decide,
      by change (0x58000000 : UInt64).toNat % 0x1000 = 0; decide⟩)
    fun d1 call1 => ?_
  refine eventually_trans _ _ _ _ (hostSetupStepOfStep1
    (stockSetupChecksOutcome e checks d1).1) ?_
  rintro _ (⟨ne1, rfl⟩ | ⟨ok1, af1, rfl⟩)
  · exact failed _ (.inr (.inr ⟨two, digit, af, d1, call1, .inl ⟨ne1, rfl⟩⟩))
  refine hostCallAdvance 0x400366 0x400368 (by decide) checks.guardCall _
    (.inl ⟨rfl, .inl rfl, rfl, by change (0x10000000 : UInt64).toNat % 0x1000 = 0; decide,
      by change (0x11000 : UInt64).toNat % 0x1000 = 0; decide⟩)
    fun d2 call2 => ?_
  refine eventually_trans _ _ _ _ (hostSetupStepOfStep1
    (stockSetupChecksOutcome e checks d2).2.1) ?_
  rintro _ (⟨ne2, rfl⟩ | ⟨ok2, rfl⟩)
  · exact failed _ (.inr (.inr ⟨two, digit, af, d1, call1, .inr ⟨ok1, af1, d2, call2, .inl ⟨ne2, rfl⟩⟩⟩))
  refine hostCallAdvance 0x400388 0x40038a (by decide) checks.stackCall _
    (.inr ⟨rfl, rfl, by change (0x10001000 : UInt64).toNat % 0x1000 = 0; decide,
      by change (0x10000 : UInt64).toNat % 0x1000 = 0; decide⟩)
    fun d3 call3 => ?_
  refine eventually_trans _ _ _ _ (hostSetupStepOfStep1
    (stockSetupChecksOutcome e checks d3).2.2) ?_
  rintro _ (⟨ne3, af3, rfl⟩ | ⟨ok3, af3, rfl⟩)
  · exact failed _
      (.inr (.inr ⟨two, digit, af, d1, call1,
        .inr ⟨ok1, af1, d2, call2, .inr ⟨ok2, d3, call3, ne3, af3, rfl⟩⟩⟩))
  apply ready two digit
  obtain ⟨⟨rax1, rcx1, r111, regs1⟩, zmms1, df1⟩ := call1.frame
  obtain ⟨⟨rax2, rcx2, r112, regs2⟩, zmms2, df2⟩ := call2.frame
  obtain ⟨⟨rax3, rcx3, r113, regs3⟩, zmms3, df3⟩ := call3.frame
  have arena := call1.mmapReadWrite rfl rfl (by rw [ok1]; rfl)
  have guard := call2.mmapNone rfl rfl (by rw [ok2]; rfl)
  have stack := call3.mprotect rfl ok3
  refine ⟨?_, ⟨af3, rfl⟩, ?_, ?_, ⟨d1.dmem, d2.dmem, arena, guard, stack⟩⟩
  · dsimp only [cliStackCheckedData]
    rw [regs3] at ok3 ⊢
    change rax3 = 0 at ok3
    rw [ok3]
    change { (cliGuardCheckedData d2).regs with rax := 0, rcx := rcx3, r11 := r113 } = _
    unfold cliGuardCheckedData
    rw [regs2]
    unfold cliArenaCheckedData
    rw [regs1]
    rfl
  · exact zmms3.trans (zmms2.trans zmms1)
  · exact df3.trans (df2.trans df1)

/-- The setup run from `0x4002f0` under the host-call premise, for any `e` with `StockCliSelectionAt e` and
    `StockSetupChecksAt e`, with the three load premises of `stockCliSelectionEventually`. Every failure
    reaches `fail` (`0x40050f`) in some state. If `argc = 2` and the byte is accepted, every run that
    passes the three checks reaches `0x400393` in a state `d` with `StockSetupDone s byte d`. -/
theorem stockCliSetupEventually (e : Executable) (selection : StockCliSelectionAt e)
    (checks : StockSetupChecksAt e) (s : MachineData) (argc argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (argvRead : argc = 2 →
      s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : argc = 2 → s.dmem.loadInt argv1.toBitVec 1 = some (byte.toNat : Int))
    (post : MachineState → Prop)
    (failed : ∀ d, Eventually (hostSetupStep e) post ⟨d, 0x40050f⟩)
    (ready : argc = 2 → CliSelectorByte byte → ∀ d, StockSetupDone s byte d →
      Eventually (hostSetupStep e) post ⟨d, 0x400393⟩) :
    Eventually (hostSetupStep e) post ⟨s, 0x4002f0⟩ := by
  refine stockCliSetupFailsOrDone e selection checks s argc argv1 byte argcRead argvRead byteRead post
    (fun t failure => ?_) ready
  rcases failure with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ |
    ⟨_, _, _, _, _, ⟨_, rfl⟩ | ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩⟩ <;> exact failed _

/-- For every entry state and byte, some state satisfies `StockSetupDone`. -/
theorem stockSetupDoneSatisfiable (entry : MachineData) (byte : UInt8) :
    ∃ d, StockSetupDone entry byte d := by
  let arenaCall : MachineData := { entry with
    regs := { entry.regs with rax := 9, rdx := 3, rdi := 0x20000000, rsi := 0x58000000 } }
  obtain ⟨arena, arenaOk, arenaRax⟩ := (hostSetupCallSatisfiable arenaCall).2.2.1 rfl rfl
  let guardCall : MachineData := { entry with
    regs := { entry.regs with rax := 9, rdx := 0, rdi := 0x10000000, rsi := 0x11000 }
    dmem := arena.dmem }
  obtain ⟨guard, guardOk, guardRax⟩ := (hostSetupCallSatisfiable guardCall).2.1 rfl rfl
  let stackCall : MachineData := { entry with
    regs := { entry.regs with rax := 10, rdi := 0x10001000, rsi := 0x10000 }
    dmem := guard.dmem }
  obtain ⟨stack, stackOk, stackRax⟩ := (hostSetupCallSatisfiable stackCall).2.2.2 rfl 0
  refine ⟨{ entry with
      regs := { entry.regs with
        rax := 0, rbx := UInt64.ofNat (byte.toNat - 48), rdx := 3, rsi := 0x10000,
        rdi := 0x10001000, rsp := entry.regs.rsp &&& 0xfffffffffffffff0,
        r8 := 0xffffffffffffffff, r9 := 0, r10 := 0x100022 }
      status := cliLogicFlags 0#64 false
      dmem := stack.dmem }, rfl, ⟨false, rfl⟩, rfl, rfl, arena.dmem, guard.dmem,
    arenaOk.mmapReadWrite rfl rfl arenaRax, guardOk.mmapNone rfl rfl guardRax,
    stackOk.mprotect rfl stackRax⟩

private theorem loadBytesAgree (m m' : Mem 64) (addr : BitVec 64) (n : Nat)
    (agree : ∀ i, i < n →
      m'.get? (addr + BitVec.ofNat 64 i) = m.get? (addr + BitVec.ofNat 64 i)) :
    m'.loadBytes addr n = m.loadBytes addr n := by
  unfold Mem.loadBytes
  congr 1
  apply List.map_congr_left
  intro i member
  exact agree i (List.mem_range.mp member)

private theorem loadBytesPresent (m : Mem 64) (addr : BitVec 64) (n : Nat)
    (present : ∀ i, i < n → (m.get? (addr + BitVec.ofNat 64 i)).isSome) :
    ∃ bytes, m.loadBytes addr n = some bytes := by
  unfold Mem.loadBytes
  have all : ∀ x ∈ (List.range n).map (fun i => m.get? (addr + BitVec.ofNat 64 i)),
      x.isSome := by
    intro x member
    obtain ⟨i, inRange, rfl⟩ := List.mem_map.mp member
    exact present i (List.mem_range.mp inRange)
  generalize (List.range n).map (fun i => m.get? (addr + BitVec.ofNat 64 i)) = lookups at all ⊢
  induction lookups with
  | nil => exact ⟨[], rfl⟩
  | cons x rest ih =>
    obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp (all x List.mem_cons_self)
    obtain ⟨bytes, loaded⟩ := ih (fun y member => all y (List.mem_cons_of_mem _ member))
    exact ⟨v :: bytes, by simp [List.mapM_cons, found, loaded]⟩

/-- After a successful setup, every byte below `0x10000000` has its entry value: the three calls touch only
    `[0x10000000, 0x78000000)`. -/
theorem stockSetupDoneBelowGuard {entry d : MachineData} {byte : UInt8}
    (done : StockSetupDone entry byte d) (a : BitVec 64) (below : a.toNat < 0x10000000) :
    d.dmem.get? a = entry.dmem.get? a := by
  obtain ⟨arena, guard, arenaFilled, guardUnmapped, stackOpened⟩ := done.memory
  have stackOut := outsideRange a 0x10001000 0x10000 (by decide)
    (.inl (by change a.toNat < 0x10001000; omega))
  have guardOut := outsideRange a 0x10000000 0x11000 (by decide)
    (.inl (by change a.toNat < 0x10000000; omega))
  have arenaOut := outsideRange a 0x20000000 0x58000000 (by decide)
    (.inl (by change a.toNat < 0x20000000; omega))
  have opened := stackOpened a
  simp only [stackOut, ite_false] at opened
  rw [opened]
  simp only [guardUnmapped a, arenaFilled a, guardOut, arenaOut, ite_false]

/-- The stack after a successful setup. The `mprotect` range in RDI and RSI is `[0x10001000, 0x10011000)`,
    its top is a multiple of 16, and the stack window's range `[0x10011000 - 8 - 0x4000, 0x10011000)`
    starts inside it. Every byte of the range is present, and every byte of the guard page
    `[0x10000000, 0x10001000)` is absent. -/
theorem stockSetupDoneStack {entry d : MachineData} {byte : UInt8}
    (done : StockSetupDone entry byte d) :
    d.regs.rdi.toNat = 0x10001000 ∧ d.regs.rdi.toNat + d.regs.rsi.toNat = 0x10011000 ∧
    0x10011000 % 16 = 0 ∧ 0x10001000 ≤ 0x10011000 - 8 - 0x4000 ∧
    (∀ a : BitVec 64, 0x10001000 ≤ a.toNat → a.toNat < 0x10011000 →
      (d.dmem.get? a).isSome) ∧
    (∀ a : BitVec 64, 0x10000000 ≤ a.toNat → a.toNat < 0x10001000 →
      d.dmem.get? a = none) := by
  have rdi : d.regs.rdi = 0x10001000 := by rw [done.regs]
  have rsi : d.regs.rsi = 0x10000 := by rw [done.regs]
  obtain ⟨arena, guard, _, guardUnmapped, stackOpened⟩ := done.memory
  refine ⟨by rw [rdi]; rfl, by rw [rdi, rsi]; rfl, by decide, by decide, fun a low high => ?_,
    fun a low high => ?_⟩
  · have opened := stackOpened a
    simp only [insideRange a 0x10001000 0x10000 low high, ite_true] at opened
    exact opened.1
  · have opened := stackOpened a
    simp only [outsideRange a 0x10001000 0x10000 (by decide) (.inl high), ite_false]
      at opened
    have inside := insideRange a 0x10000000 0x11000 low (by
      change a.toNat < 0x10000000 + 0x11000
      omega)
    simp only [opened, guardUnmapped a, inside, ite_true]

/-- The entry memory `m` holds the parts of `file` that the admission run reads: the file holds the 11 case
    records and the stack table and `m` returns their bytes, and `m` holds 8 bytes at the `selected_case`
    slot `0x405028`. These are the case, table and slot premises of `StockHostAt`, for every case. -/
structure StockEntryImage (file : List UInt8) (m : Mem 64) : Prop where
  caseFile : ∀ index, stockCaseFileArguments file index = stockCaseArgumentBytes index
  caseMapped : ∀ index, StockCaseArgumentsMapped file m index
  tableFile : (file.drop 0x49f8).take 784 = stockTableBytes
  tableMapped : ∀ i : Nat, i < 784 →
    m.get? (BitVec.ofNat 64 (0x4049f8 + i)) = file[0x49f8 + i]?
  selectedSlot : ∃ old, m.loadInt 0x405028#64 8 = some old

private theorem stockEntryImageOfLow {file : List UInt8} {m m' : Mem 64}
    (low : ∀ a : BitVec 64, a.toNat < 0x10000000 → m'.get? a = m.get? a)
    (image : StockEntryImage file m) : StockEntryImage file m' := by
  have agreeAt : ∀ (addr : BitVec 64) (n : Nat), addr.toNat + n ≤ 0x10000000 →
      m'.loadBytes addr n = m.loadBytes addr n := by
    intro addr n fits
    apply loadBytesAgree
    intro i inRange
    apply low
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨image.caseFile, fun index => ?_, image.tableFile, fun i inTable => ?_, ?_⟩
  · obtain ⟨first, second⟩ := image.caseMapped index
    have bound : index.val < 11 := index.isLt
    have record : (stockCaseRecordAddress index).toNat = 0x403000 + 32 * index.val := by
      unfold stockCaseRecordAddress
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, ?_⟩
    · rw [agreeAt _ 8 (by omega)]
      exact first
    · rw [agreeAt _ 8 (by rw [(stockCaseArgumentSpan _).2.2.2]; omega)]
      exact second
  · rw [low _ (by rw [BitVec.toNat_ofNat]; omega)]
    exact image.tableMapped i inTable
  · obtain ⟨old, slot⟩ := image.selectedSlot
    refine ⟨old, ?_⟩
    unfold Mem.loadInt at slot ⊢
    rw [agreeAt _ 8 (by decide)]
    exact slot

private theorem stockHostMemLow (a : BitVec 64) (low : a.toNat < 0x10000000) :
    stockHostMem.get? a = (stockHostFile.At 0x400000#64).get? a := by
  have far : ¬ (a - 0x10010ff8#64).toNat < 8 := by
    rw [BitVec.toNat_sub]
    have := a.isLt
    simp
    omega
  change (stockHostFile.At 0x400000#64 ∪ (Int.toBytes 8 0).At 0x10010ff8#64)[a]? = _
  rw [Std.ExtHashMap.getElem?_union, get?_At _ _ _ (by simp [Int.toBytes_length]),
    List.getElem?_eq_none (by simpa [Int.toBytes_length] using far), Option.none_or,
    Std.ExtHashMap.get?_eq_getElem?]

/-- The file image of the synthetic `stockHostFile` at `0x400000` satisfies
    `StockEntryImage stockHostFile`. -/
theorem stockEntryImageSatisfiable :
    StockEntryImage stockHostFile (stockHostFile.At 0x400000#64) :=
  stockEntryImageOfLow (fun a low => (stockHostMemLow a low).symm)
    ⟨stockHostFileCases, fun index => (stockHostAtSatisfiable index).caseMapped,
      stockHostFileTable, (stockHostAtSatisfiable ⟨0, by decide⟩).tableMapped,
      (stockHostAtSatisfiable ⟨0, by decide⟩).selectedSlot⟩

/-- The case index that an accepted selector byte selects: `byte - 48`, below 11. -/
def cliCaseIndex (byte : UInt8) (digit : CliSelectorByte byte) : Fin stockCaseArguments.length :=
  ⟨byte.toNat - 48, by
    have := digit.2
    change byte.toNat - 48 < 11
    omega⟩

/-- After a successful setup with an accepted byte, the premises of the admission run hold for the selected
    case: `StockEntryImage file entry.dmem` and `StockSetupDone entry byte d` give
    `StockHostAt file d (cliCaseIndex byte digit)`. -/
theorem stockSetupDoneHostAt {file : List UInt8} {entry d : MachineData} {byte : UInt8}
    (digit : CliSelectorByte byte) (image : StockEntryImage file entry.dmem)
    (done : StockSetupDone entry byte d) :
    StockHostAt file d (cliCaseIndex byte digit) := by
  have below := stockSetupDoneBelowGuard done
  have bound : (cliCaseIndex byte digit).val < 11 := (cliCaseIndex byte digit).isLt
  have record : (stockCaseRecordAddress (cliCaseIndex byte digit)).toNat =
      0x403000 + 32 * (cliCaseIndex byte digit).val := by
    unfold stockCaseRecordAddress
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have agreeAt : ∀ (addr : BitVec 64) (n : Nat), addr.toNat + n ≤ 0x10000000 →
      d.dmem.loadBytes addr n = entry.dmem.loadBytes addr n := by
    intro addr n fits
    apply loadBytesAgree
    intro i inRange
    apply below
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨first, second⟩ := image.caseMapped (cliCaseIndex byte digit)
  refine ⟨?_, image.caseFile _, ⟨?_, ?_⟩, image.tableFile, ?_, ?_, ?_⟩
  · rw [done.regs]
    change (UInt64.ofNat (byte.toNat - 48)).toBitVec = _
    rw [UInt64.toBitVec_ofNat']
    rfl
  · rw [agreeAt _ 8 (by omega)]
    exact first
  · rw [agreeAt _ 8 (by rw [(stockCaseArgumentSpan _).2.2.2]; omega)]
    exact second
  · intro i inTable
    rw [below _ (by rw [BitVec.toNat_ofNat]; omega)]
    exact image.tableMapped i inTable
  · obtain ⟨old, slot⟩ := image.selectedSlot
    refine ⟨old, ?_⟩
    unfold Mem.loadInt at slot ⊢
    rw [agreeAt _ 8 (by decide)]
    exact slot
  · obtain ⟨bytes, loaded⟩ := loadBytesPresent d.dmem 0x10010ff8#64 8 fun i inWord =>
      (stockSetupDoneStack done).2.2.2.2.1 _
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
        (by rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)
    refine ⟨Int.ofBytes bytes, ?_⟩
    unfold Mem.loadInt
    rw [loaded]
    rfl

private theorem stockStubFailLabel : stockStubText.labels.label? "fail" = some 0x40050f :=
  TextLookup.label?_of_labelAt (by decide +kernel)

/-- `stockStubText` holds the rows of the command-line selection. -/
theorem stockStubTextCliSelectionAt : StockCliSelectionAt stockStubText := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, stockStubFailLabel⟩
  all_goals exact TextLookup.directivesAtAddress_of_keys (by decide +kernel)

/-- `stockStubText` holds the rows of the three host calls and their checks. -/
theorem stockStubTextSetupChecksAt : StockSetupChecksAt stockStubText := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    stockStubFailLabel⟩
  all_goals exact TextLookup.directivesAtAddress_of_keys (by decide +kernel)

/-- An executable that `stockStubOfSlice` accepts from the 555 bytes at offset `0x2f0` of `file` holds the
    rows of the command-line selection and of the host calls and their checks. -/
theorem stockStubFileCliPlacements (file : List UInt8) {e : Executable}
    (accepted : stockStubOfSlice ((file.drop 0x2f0).take 555) = some e) :
    StockCliSelectionAt e ∧ StockSetupChecksAt e := by
  obtain ⟨_, rfl⟩ := stockStubOfSliceSome accepted
  exact ⟨stockStubTextCliSelectionAt, stockStubTextSetupChecksAt⟩

/-- The three outcomes of the admission run for case `index` from state `s`: a length of at most 96 reaches
    the fixture entry (`stockFixtureEntry`), a length of 97 reaches `reject_input` at `0x4004fa`, and a
    length of 98 or more reaches `reject_range` at `0x400501`. -/
def StockAdmissionResult (s : MachineData) (index : Fin stockCaseArguments.length)
    (t : MachineState) : Prop :=
  ((stockCaseLength index).toNat ≤ 96 ∧ t = stockFixtureEntry s index) ∨
  ((stockCaseLength index).toNat = 97 ∧ t = stockRejection s index ∧ t.pc = 0x4004fa) ∨
  (98 ≤ (stockCaseLength index).toNat ∧ t = stockRejection s index ∧ t.pc = 0x400501)

/-- The stub from `_start` to the fixture entry or a rejection, under the host-call premise. Assume the
    placements `StockCliSelectionAt`, `StockSetupChecksAt`, `StockStackWindowAt`, `StockCaseSelectionAt`
    and `StockAdmissionPlacement` in `e`, the three load premises of `stockCliSelectionEventually` and
    `StockEntryImage file s.dmem`. Then every run from `0x4002f0` reaches `fail`, or has `argc = 2`, an
    accepted byte, a state `d` with `StockSetupDone s byte d` and the outcome `StockAdmissionResult` of the
    selected case from `d`. -/
theorem stockEntryOutcome (e : Executable) (selection : StockCliSelectionAt e)
    (checks : StockSetupChecksAt e) (window : StockStackWindowAt e)
    (caseSelection : StockCaseSelectionAt e) {readCode : Int64 → Nat → Option (List UInt8)}
    (admission : StockAdmissionPlacement e readCode) (file : List UInt8) (s : MachineData)
    (argc argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (argvRead : argc = 2 →
      s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : argc = 2 → s.dmem.loadInt argv1.toBitVec 1 = some (byte.toNat : Int))
    (image : StockEntryImage file s.dmem) :
    Eventually (hostSetupStep e) (fun t =>
      t.pc = 0x40050f ∨
      (argc = 2 ∧ ∃ (digit : CliSelectorByte byte) (d : MachineData),
        StockSetupDone s byte d ∧
        StockAdmissionResult d (cliCaseIndex byte digit) t)) ⟨s, 0x4002f0⟩ := by
  apply stockCliSetupEventually e selection checks s argc argv1 byte argcRead argvRead byteRead
  · intro d
    exact .done _ (.inl rfl)
  · intro two digit d done
    exact eventually_weaken _ _ _ _ (fun t result => .inr ⟨two, digit, d, done, result⟩)
      (hostSetupStepOfStep1 (stockAdmissionRunOutcome e window caseSelection admission
        file d (cliCaseIndex byte digit) (stockSetupDoneHostAt digit image done)))

/-- `stockEntryOutcome` for an executable that `stockStubOfSlice` accepts from the 555 bytes at offset
    `0x2f0` of `file`: the stub run bound to the file's bytes, under the host-call premise. -/
theorem stockStubFileEntryOutcome (file : List UInt8) {e : Executable}
    (accepted : stockStubOfSlice ((file.drop 0x2f0).take 555) = some e) (s : MachineData)
    (argc argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some (argc.toNat : Int))
    (argvRead : argc = 2 →
      s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : argc = 2 → s.dmem.loadInt argv1.toBitVec 1 = some (byte.toNat : Int))
    (image : StockEntryImage file s.dmem) :
    Eventually (hostSetupStep e) (fun t =>
      t.pc = 0x40050f ∨
      (argc = 2 ∧ ∃ (digit : CliSelectorByte byte) (d : MachineData),
        StockSetupDone s byte d ∧
        StockAdmissionResult d (cliCaseIndex byte digit) t)) ⟨s, 0x4002f0⟩ :=
  let ⟨selection, checks⟩ := stockStubFileCliPlacements file accepted
  let ⟨window, caseSelection, admission⟩ := stockStubFilePlacements file accepted
  stockEntryOutcome e selection checks window caseSelection admission file s argc argv1 byte
    argcRead argvRead byteRead image

/-- The witness's 25-byte entry stack: `argc = 2`, a null `argv[0]`, an `argv[1]` pointer to
    `0x7f7000000018` and the byte `0` there. It has no terminator, environment or auxiliary vector. -/
def stockEntryStack : List UInt8 :=
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18, 0, 0, 0, 0x70, 0x7f, 0, 0, 0x30]

/-- The witness's memory: `stockHostFile` at `0x400000` and `stockEntryStack` at `0x7f7000000000`. -/
def stockEntryMem : Mem 64 :=
  stockHostFile.At 0x400000#64 ∪ stockEntryStack.At 0x7f7000000000#64

/-- The witness's entry state: RSP = `0x7f7000000000`, memory `stockEntryMem`. -/
def stockEntryState : MachineData :=
  { regs := { rsp := 0x7f7000000000 }, dmem := stockEntryMem }

/-- `stockHostFile` with `stockStubBytes` copied to offset `0x2f0`. -/
def stockEntryFile : List UInt8 :=
  stockHostFile.take 0x2f0 ++ stockStubBytes ++ stockHostFile.drop 0x51b

private theorem stockEntryMemStack (i : Nat) (inStack : i < 25) :
    stockEntryMem.get? (0x7f7000000000#64 + BitVec.ofNat 64 i) = stockEntryStack[i]? := by
  have stack := get?_At_idx stockEntryStack 0x7f7000000000#64 i (by omega)
    (by simp [stockEntryStack])
  obtain ⟨v, found⟩ := Option.isSome_iff_exists.mp
    (show stockEntryStack[i]?.isSome by simp [stockEntryStack]; omega)
  rw [Std.ExtHashMap.get?_eq_getElem?] at stack
  unfold stockEntryMem
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union, stack, found]
  rfl

private theorem stockEntryMemLow (a : BitVec 64) (low : a.toNat < 0x10000000) :
    stockEntryMem.get? a = (stockHostFile.At 0x400000#64).get? a := by
  have far : ¬ (a - 0x7f7000000000#64).toNat < 25 := by
    rw [BitVec.toNat_sub]
    have := a.isLt
    simp
    omega
  have size : stockEntryStack.length = 25 := rfl
  unfold stockEntryMem
  rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_union,
    get?_At _ _ _ (by simp [stockEntryStack]), List.getElem?_eq_none (by rw [size]; omega),
    Option.none_or, Std.ExtHashMap.get?_eq_getElem?]

private theorem stockEntryStackLoad (offset n : Nat) (fits : offset + n ≤ 25) :
    stockEntryMem.loadBytes (0x7f7000000000#64 + BitVec.ofNat 64 offset) n =
      ((List.range n).map fun i => stockEntryStack[offset + i]?).mapM id := by
  unfold Mem.loadBytes
  have lookups : ∀ i ∈ List.range n, stockEntryMem.get?
      (0x7f7000000000#64 + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) =
        stockEntryStack[offset + i]? := by
    intro i member
    have := List.mem_range.mp member
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stockEntryMemStack _ (by omega)
  rw [List.map_congr_left lookups]

private theorem stockEntryImageOfSuffix {file file' : List UInt8} {m : Mem 64}
    (same : file'.drop 0x51b = file.drop 0x51b) (image : StockEntryImage file m) :
    StockEntryImage file' m := by
  have dropAt : ∀ (l : List UInt8) (k : Nat), 0x51b ≤ k →
      l.drop k = (l.drop 0x51b).drop (k - 0x51b) := by
    intro l k above
    rw [List.drop_drop, Nat.add_sub_cancel' above]
  have cases : ∀ index,
      stockCaseFileArguments file' index = stockCaseFileArguments file index := by
    intro index
    have bound : index.val < 11 := index.isLt
    have above : 0x51b ≤ stockCaseRecordOffset index := by
      unfold stockCaseRecordOffset
      omega
    unfold stockCaseFileArguments
    rw [dropAt file' _ above, dropAt file _ above, same]
  refine ⟨fun index => (cases index).trans (image.caseFile index), fun index => ?_, ?_,
    fun i inTable => ?_, image.selectedSlot⟩
  · unfold StockCaseArgumentsMapped
    rw [cases index]
    exact image.caseMapped index
  · rw [dropAt file' 0x49f8 (by decide), same, ← dropAt file 0x49f8 (by decide)]
    exact image.tableFile
  · rw [image.tableMapped i inTable, show 0x49f8 + i = 0x51b + (0x49f8 + i - 0x51b) by omega,
      ← List.getElem?_drop, ← List.getElem?_drop, same]

/-- The witness satisfies the premises of the entry theorems: its loads give `argc = 2`, the `argv[1]`
    pointer `0x7f7000000018` and the byte `0`, and its memory satisfies `StockEntryImage stockHostFile`. -/
theorem stockEntrySatisfiable :
    stockEntryState.dmem.loadInt stockEntryState.regs.rsp.toBitVec 8 =
      some ((2 : UInt64).toNat : Int) ∧
    stockEntryState.dmem.loadInt (stockEntryState.regs.rsp.toBitVec + 16#64) 8 =
      some ((0x7f7000000018 : UInt64).toNat : Int) ∧
    stockEntryState.dmem.loadInt (0x7f7000000018 : UInt64).toBitVec 1 =
      some ((0x30 : UInt8).toNat : Int) ∧
    StockEntryImage stockHostFile stockEntryState.dmem := by
  refine ⟨?_, ?_, ?_, stockEntryImageOfLow stockEntryMemLow stockEntryImageSatisfiable⟩
  · have load := stockEntryStackLoad 0 8 (by decide)
    simp only [BitVec.add_zero] at load
    change (stockEntryMem.loadBytes 0x7f7000000000#64 8).map Int.ofBytes = _
    rw [load]
    rfl
  · change (stockEntryMem.loadBytes (0x7f7000000000#64 + BitVec.ofNat 64 16) 8).map
      Int.ofBytes = _
    rw [stockEntryStackLoad 16 8 (by decide)]
    rfl
  · change (stockEntryMem.loadBytes (0x7f7000000000#64 + BitVec.ofNat 64 24) 1).map
      Int.ofBytes = _
    rw [stockEntryStackLoad 24 1 (by decide)]
    rfl

/-- `stockStubOfSlice` accepts the stub slice of `stockEntryFile`, and the witness's memory satisfies
    `StockEntryImage stockEntryFile`. -/
theorem stockEntryFileSatisfiable :
    stockStubOfSlice ((stockEntryFile.drop 0x2f0).take 555) = some stockStubText ∧
    StockEntryImage stockEntryFile stockEntryState.dmem := by
  have prefixSize : (stockHostFile.take 0x2f0).length = 0x2f0 := by
    simp [stockHostFileLength]
  have stubSize : (stockHostFile.take 0x2f0 ++ stockStubBytes).length = 0x51b := by
    simp [prefixSize, stockStubBytesLength]
  refine ⟨?_, stockEntryImageOfSuffix ?_ stockEntrySatisfiable.2.2.2⟩
  · unfold stockEntryFile stockStubOfSlice
    rw [List.append_assoc, List.drop_left' prefixSize, List.take_left' stockStubBytesLength]
    simp
  · unfold stockEntryFile
    rw [List.drop_left' stubSize]

/-- The success branch is satisfiable for the witness: its byte is `0`, some state `d` satisfies
    `StockSetupDone stockEntryState 0x30 d` with RBX = 0, the selected case is case 0, and the admission run
    of `stockStubText` from `d` at `0x400393` reaches the fixture entry. -/
theorem stockEntrySucceeds :
    stockEntryState.dmem.loadInt (0x7f7000000018 : UInt64).toBitVec 1 =
      some ((0x30 : UInt8).toNat : Int) ∧
    ∃ (digit : CliSelectorByte 0x30) (d : MachineData),
      StockSetupDone stockEntryState 0x30 d ∧ d.regs.rbx = 0 ∧
      cliCaseIndex 0x30 digit = ⟨0, by decide⟩ ∧
      Eventually (step1 stockStubText) (· = stockFixtureEntry d (cliCaseIndex 0x30 digit))
        ⟨d, 0x400393⟩ := by
  have digit : CliSelectorByte 0x30 := by decide
  obtain ⟨d, done⟩ := stockSetupDoneSatisfiable stockEntryState 0x30
  have admitted : (stockCaseLength (cliCaseIndex 0x30 digit)).toNat ≤ 96 :=
    (stockCaseAdmitted ⟨0, by decide⟩).1.2 (by decide)
  refine ⟨stockEntrySatisfiable.2.2.1, digit, d, done, by rw [done.regs]; rfl, rfl, ?_⟩
  refine eventually_weaken _ _ _ _ ?_ (stockStubTextAdmissionOutcome stockHostFile d
    (cliCaseIndex 0x30 digit) (stockSetupDoneHostAt digit stockEntrySatisfiable.2.2.2 done))
  rintro t (⟨_, rfl⟩ | ⟨long, _⟩ | ⟨long, _⟩)
  · rfl
  all_goals omega

example : Eventually (hostSetupStep stockStubText) (fun t =>
      t.pc = 0x40050f ∨
      ((2 : UInt64) = 2 ∧ ∃ (digit : CliSelectorByte 0x30) (d : MachineData),
        StockSetupDone stockEntryState 0x30 d ∧
        StockAdmissionResult d (cliCaseIndex 0x30 digit) t)) ⟨stockEntryState, 0x4002f0⟩ :=
  let ⟨argc, argv, byte, _⟩ := stockEntrySatisfiable
  let ⟨accepted, image⟩ := stockEntryFileSatisfiable
  stockStubFileEntryOutcome stockEntryFile accepted stockEntryState 2 0x7f7000000018 0x30 argc
    (fun _ => argv) (fun _ => byte) image

example (s : MachineData) (argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some ((3 : UInt64).toNat : Int)) :
    Eventually (step1 stockStubText) (· = cliArgcFailure s 3) ⟨s, 0x4002f0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (stockCliSelectionOutcome stockStubText
    stockStubTextCliSelectionAt s 3 argv1 byte argcRead
    (fun three => absurd three (by decide)) (fun three => absurd three (by decide)))
  rintro t (⟨_, rfl⟩ | ⟨two, _⟩ | ⟨two, _⟩)
  · rfl
  all_goals exact absurd two (by decide)

example (s : MachineData) (argv1 : UInt64)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some ((2 : UInt64).toNat : Int))
    (argvRead : s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : s.dmem.loadInt argv1.toBitVec 1 = some ((0x3b : UInt8).toNat : Int)) :
    Eventually (step1 stockStubText) (· = cliSelectorFailure s argv1 0x3b) ⟨s, 0x4002f0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (stockCliSelectionOutcome stockStubText
    stockStubTextCliSelectionAt s 2 argv1 0x3b argcRead (fun _ => argvRead) (fun _ => byteRead))
  rintro t (⟨two, _⟩ | ⟨_, _, rfl⟩ | ⟨_, digit, _⟩)
  · exact absurd rfl two
  · rfl
  · exact absurd digit (by decide)

example (s : MachineData) (argv1 : UInt64)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some ((2 : UInt64).toNat : Int))
    (argvRead : s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : s.dmem.loadInt argv1.toBitVec 1 = some ((0x2f : UInt8).toNat : Int)) :
    Eventually (step1 stockStubText) (· = cliSelectorFailure s argv1 0x2f) ⟨s, 0x4002f0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (stockCliSelectionOutcome stockStubText
    stockStubTextCliSelectionAt s 2 argv1 0x2f argcRead (fun _ => argvRead) (fun _ => byteRead))
  rintro t (⟨two, _⟩ | ⟨_, _, rfl⟩ | ⟨_, digit, _⟩)
  · exact absurd rfl two
  · rfl
  · exact absurd digit (by decide)

example : (cliSelectorOffset 0x2f).setWidth 64 = 0xffffffff#64 ∧ CondCode.a.interp
    (cliCompareFlags (cliSelectorOffset 0x2f) 10#32) = true := by
  decide

example (s : MachineData) (af : Bool) :
    (cliSelectedData s 0x30 af).regs.rbx = 0 ∧ (cliSelectedData s 0x3a af).regs.rbx = 10 :=
  ⟨rfl, rfl⟩

example (file : List UInt8) (s : MachineData) (argv1 : UInt64) (byte : UInt8)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some ((3 : UInt64).toNat : Int))
    (image : StockEntryImage file s.dmem) :
    Eventually (hostSetupStep stockStubText) (·.pc = 0x40050f) ⟨s, 0x4002f0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (stockEntryOutcome stockStubText
    stockStubTextCliSelectionAt stockStubTextSetupChecksAt stockStubTextStackWindowAt
    stockStubTextCaseSelectionAt (stockStubTextAdmissionPlacement stockHostFile stockHostFileAdmission)
    file s 3 argv1 byte argcRead
    (fun three => absurd three (by decide)) (fun three => absurd three (by decide)) image)
  rintro t (fail | ⟨two, _⟩)
  · exact fail
  · exact absurd two (by decide)

example (file : List UInt8) (s : MachineData) (argv1 : UInt64)
    (argcRead : s.dmem.loadInt s.regs.rsp.toBitVec 8 = some ((2 : UInt64).toNat : Int))
    (argvRead : s.dmem.loadInt (s.regs.rsp.toBitVec + 16#64) 8 = some (argv1.toNat : Int))
    (byteRead : s.dmem.loadInt argv1.toBitVec 1 = some ((0x3b : UInt8).toNat : Int))
    (image : StockEntryImage file s.dmem) :
    Eventually (hostSetupStep stockStubText) (·.pc = 0x40050f) ⟨s, 0x4002f0⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (stockEntryOutcome stockStubText
    stockStubTextCliSelectionAt stockStubTextSetupChecksAt stockStubTextStackWindowAt
    stockStubTextCaseSelectionAt (stockStubTextAdmissionPlacement stockHostFile stockHostFileAdmission)
    file s 2 argv1 0x3b argcRead
    (fun _ => argvRead) (fun _ => byteRead) image)
  rintro t (fail | ⟨_, digit, _⟩)
  · exact fail
  · exact absurd digit (by decide)

end StackOffsetsX64.Admission
