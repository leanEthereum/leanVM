module

public import ProverAsm.Layout.X64.Build.Jobs.Counters.States
public meta import ProverAsm.Layout.X64.Build.Jobs.Counters.States
public import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.Div
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

/-!
# The bytecode counters' trampoline, run by the symbolic executor (x86-64)

- `wEntry`, from the entry: the five pushes, `start ≥ stop` to the `ret`, else a task's head (`21`),
  RBX `8·start`, RCX `stop`, R11 the environment's word `e`, R14 `-start`;
- `wTask`, from a task's head: the view's width `w`, a panic for `w = 0` (`106`), then the 64- or
  32-bit `div` (`stuck`, run by `step_div`), continued by `wT64`, `wT32`: the task count `⌈n / w⌉`,
  then the next task or the `ret` (for `t` at or past it, or an empty chunk), else the chunk's first
  slot (`L9`, `74`) with the chain's words in registers;
- `wSlot`, from a slot whose `bytecode_count` index and count are in bounds: the slot written, then
  the next slot, the next task or the `ret`.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.Counters

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Witness.Closure5Closure3Closure0

set_option Elab.async false

sym_walk wEntry := run code (jumpTable code) cuts 0 entryS
sym_walk wTask := run code (jumpTable code) cuts 21 taskS
sym_walk wT64 := run code (jumpTable code) cuts 35 (afterDiv 0 1 wTask.S2)
sym_walk wT32 := run code (jumpTable code) cuts 45 (afterDiv 0 1 wTask.S1)
sym_walk wSlot := run code (jumpTable code) cuts 74 slotS

@[expose] public section

/-- `start ≥ stop` at the entry. -/
def cDone : SBool := .not (.cmp .ult .W64 (.reg .rsi) (.reg .rdx))

/-- The width is zero. -/
def cW0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 8 8) (.load 2 8 8)) (.lit 0)

/-- The length and the width are below `2 ^ 32`. -/
def cHi : SBool :=
  .cmp .eq .W64 (.bin .shr .W64 (.bin .or .W64 (.load 2 16 8) (.load 2 8 8)) (.lit 32)) (.lit 0)

/-- The task count, from the quotient (variable `0`) and the remainder (variable `1`). -/
def nTS : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 0) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 1) (.lit 1)) (.lit 1) (.lit 0))

/-- The task at or past the count. -/
def cGe : SBool := .not (.cmp .ult .W64 (.reg .rsi) nTS)

/-- The last task of the claim. -/
def cLast : SBool := .cmp .eq .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.reg .rcx)

/-- The chunk is empty: its first slot `w·t` is the length. -/
def cEmpty : SBool := .cmp .eq .W64 (.load 2 16 8) (.bin .mul .W64 (.load 2 8 8) (.reg .rsi))

/-- The chunk's length in bytes, `8·min (w, n - w·t)` (R14 is `-t`). -/
def lenS : Sym :=
  .bin .shl .W64
    (.ite (.cmp .ult .W64 (.load 2 8 8)
        (.bin .add .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .r14)) (.load 2 16 8)))
      (.load 2 8 8) (.bin .add .W64 (.bin .mul .W64 (.load 2 8 8) (.reg .r14)) (.load 2 16 8)))
    (.lit 3)

/-- The chunk's first slot's address, `base + w·8t` (RBX is `8t`). -/
def chunkS : Sym := .bin .add .W64 (.load 2 0 8) (.bin .mul .W64 (.load 2 8 8) (.reg .rbx))

/-- The slot's `bytecode_count` index at or past its length (RAX). -/
def cOut : SBool := .not (.cmp .ult .W64 (.reg .rdi) (.reg .rax))

/-- The count at or past `gpow`'s length. -/
def cBad : SBool :=
  .or (.cmp .ult .W64 (.load 3 8 8) (.load 2 0 4)) (.cmp .eq .W64 (.load 3 8 8) (.load 2 0 4))

/-- More slots in the chunk. -/
def cMore : SBool := .not (.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.lit 8) (.reg .r13)))

/-- The pushes at the entry. -/
def pushes : List Write :=
  [⟨0, 8, 8, .reg .rbx⟩, ⟨0, 16, 8, .reg .r12⟩, ⟨0, 24, 8, .reg .r13⟩, ⟨0, 32, 8, .reg .r14⟩,
    ⟨0, 40, 8, .reg .r15⟩]

end

public section

theorem wEntry_eq : run code (jumpTable code) cuts 0 entryS = some
    [⟨[(cDone, true)], wEntry.S0, .ret (.load 0 48 8)⟩, ⟨[(cDone, false)], wEntry.S1, .at 21⟩] := by
  rw [wEntry]; rfl

theorem wEntry_S1 : wEntry.S1.reg .rsp = some (.ptr 0 8) ∧
    wEntry.S1.reg .rbx = some (.bin .mul .W64 (.reg .rsi) (.lit 8)) ∧
    wEntry.S1.reg .rcx = some (.reg .rdx) ∧ wEntry.S1.reg .r11 = some (.load 1 0 8) ∧
    wEntry.S1.reg .r14 = some (.un .neg .W64 (.reg .rsi)) ∧ keepsAll wEntry.S1 [.rsi, .rbp] = true ∧
    wEntry.S1.mem = pushes := by
  heavy_decide

theorem wTask_eq : run code (jumpTable code) cuts 21 taskS = some
    [⟨[(cW0, true)], wTask.S0, .at 106⟩,
     ⟨[(cHi, true), (cW0, false)], wTask.S1, .stuck 44⟩,
     ⟨[(cHi, false), (cW0, false)], wTask.S2, .stuck 34⟩] := by
  rw [wTask]; rfl

theorem wTask_S0 : wTask.S0.reg .rsp = some (.ptr 0 8) := by heavy_decide

theorem wTask_S1 : wTask.S1.reg .rax = some (.un .trunc .W32 (.load 2 16 8)) ∧
    wTask.S1.reg .rdx = some (.lit 0) ∧ wTask.S1.reg .rdi = some (.load 2 8 8) := by
  heavy_decide

theorem wTask_S2 : wTask.S2.reg .rax = some (.load 2 16 8) ∧
    wTask.S2.reg .rdx = some (.lit 0) ∧ wTask.S2.reg .rdi = some (.load 2 8 8) := by
  heavy_decide

/-- The two `div`s. -/
theorem div32_at : code[44]? = some (divDir .W32 .rdi) := by rfl

theorem div64_at : code[34]? = some (divDir .W64 .rdi) := by rfl

/-- A task's head after the `div`, either: the next task or the `ret` past the task count or at an
empty chunk, else the chunk's first slot. -/
@[expose] def AfterDiv (j : Nat) (S : SState) (S0 S1 S2 S3 S4 : SState) : Prop :=
  run code (jumpTable code) cuts j S = some
      [⟨[(cLast, true), (cGe, true)], S0, .ret (.load 0 48 8)⟩,
       ⟨[(cLast, false), (cGe, true)], S1, .at 21⟩,
       ⟨[(cLast, true), (cEmpty, true), (cGe, false)], S2, .ret (.load 0 48 8)⟩,
       ⟨[(cLast, false), (cEmpty, true), (cGe, false)], S3, .at 21⟩,
       ⟨[(cEmpty, false), (cGe, false)], S4, .at 74⟩] ∧
    S4.reg .rsp = some (.ptr 0 8) ∧ S4.reg .rax = some (.load 8 8 8) ∧
    S4.reg .rdx = some (.load 7 0 8) ∧ S4.reg .rdi = some (.bin .mul .W64 (.load 6 0 8) (.reg .rsi)) ∧
    S4.reg .r8 = some lenS ∧ S4.reg .r12 = some chunkS ∧ S4.reg .r13 = some (.lit 0) ∧
    S4.reg .r15 = some (.load 7 8 8) ∧ S4.reg .r11 = some (.ptr 1 0) ∧
    keepsAll S4 [.rbx, .rcx, .rsi, .r14, .rbp] = true ∧ S4.mem = []

theorem wT64_ok : AfterDiv 35 (afterDiv 0 1 wTask.S2) wT64.S0 wT64.S1 wT64.S2 wT64.S3 wT64.S4 :=
  ⟨by rw [wT64]; rfl, by heavy_decide⟩

theorem wT32_ok : AfterDiv 45 (afterDiv 0 1 wTask.S1) wT32.S0 wT32.S1 wT32.S2 wT32.S3 wT32.S4 :=
  ⟨by rw [wT32]; rfl, by heavy_decide⟩

theorem wSlot_eq : run code (jumpTable code) cuts 74 slotS = some
    [⟨[(cOut, true)], wSlot.S0, .at 102⟩,
     ⟨[(cBad, true), (cOut, false)], wSlot.S1, .at 97⟩,
     ⟨[(cMore, true), (cBad, false), (cOut, false)], wSlot.S2, .at 74⟩,
     ⟨[(cLast, true), (cMore, false), (cBad, false), (cOut, false)], wSlot.S3, .ret (.load 0 48 8)⟩,
     ⟨[(cLast, false), (cMore, false), (cBad, false), (cOut, false)], wSlot.S4, .at 21⟩] := by
  rw [wSlot]; rfl

/-- The slot's write: `gpow`'s word (region 4) to the slot (region 5). -/
@[expose] def slotMem : List Write := [⟨5, 0, 8, .load 4 0 8⟩]

theorem wSlot_S2 : wSlot.S2.reg .rsp = some (.ptr 0 8) ∧
    wSlot.S2.reg .rdi = some (.bin .add .W64 (.reg .rdi) (.lit 1)) ∧
    wSlot.S2.reg .r13 = some (.bin .add .W64 (.lit 8) (.reg .r13)) ∧
    wSlot.S2.reg .r15 = some (.ptr 1 (-200)) ∧ wSlot.S2.reg .rdx = some (.ptr 3 (-8)) ∧
    keepsAll wSlot.S2 [.rax, .rbx, .rcx, .rsi, .rbp, .r8, .r11, .r12, .r14] = true ∧
    wSlot.S2.mem = slotMem := by
  heavy_decide

/-- The `ret`'s pops: the callee-saved registers from the frame. -/
theorem wSlot_S3 : popped wSlot.S3 slotMem = true := by heavy_decide

theorem wSlot_S3_mem : wSlot.S3.mem = slotMem := by heavy_decide

theorem wSlot_S4 : wSlot.S4.reg .rsp = some (.ptr 0 8) ∧
    wSlot.S4.reg .rbx = some (.bin .add .W64 (.lit 8) (.reg .rbx)) ∧
    wSlot.S4.reg .rsi = some (.bin .add .W64 (.reg .rsi) (.lit 1)) ∧
    wSlot.S4.reg .r14 = some (.bin .sub .W64 (.reg .r14) (.lit 1)) ∧
    keepsAll wSlot.S4 [.rcx, .rbp, .r11] = true ∧ wSlot.S4.mem = slotMem := by
  heavy_decide

end

end ProverAsm.Layout.X64.Build.Jobs.Counters
