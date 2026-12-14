module

public import NativeRustcVmX64.Layout.BuildFrame
public import NativeRustcVmX64.Code.Vm.ColumnKappas
public import NativeRustcVmX64.Code.Vm.Memcpy.Names
public import NativeRustcVmX64.Code.Vm.Memset.Names
public meta import NativeRustcVmX64.Code.Vm.ColumnKappas
public meta import NativeRustcVmX64.Layout.BuildFrame

/-!
# `column_kappas`'s blocks on x86-64

The 1648-byte frame holds the callee's return address at byte 0, the 201 kappas from byte
8, and the saved registers from byte 1616. The prologue zeros the tail, the next block writes
the 73 framework and non-KECCAK entries, then the loop overwrites the 128 KECCAK entries eight
at a time. `memcpy` copies the finished array to the caller's output.
-/

namespace NativeRustcVmX64.Layout.ColumnKappas

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ColumnKappas NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame (Keeps)

@[expose] public section

abbrev F : Nat := 1648

def slots : Slots := [(1640, .r15), (1632, .r14), (1624, .r12), (1616, .rbx)]

/-- The frame and the GOT slot for the first call. -/
def entryS : SState :=
  (init [1656, 8] [(.rsp, .ptr 0 1648)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")

/-- The frame and the caller's six heights. -/
def fillS : SState := init [1656, 48] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- The frame, with the loop's byte-index calculation fixed for one turn. -/
def loopS (j : Fin 16) : SState := init [1656] [(.rsp, .ptr 0 8), (.rcx, .lit (80 + 8 * j.val))]

/-- The frame and the GOT slot for the copy. -/
def copyS : SState :=
  (init [1656, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memcpy", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")

def retS : SState := init [1656] [(.rsp, .ptr 0 8)]

/-- A column's source: the memory height, bytecode height, QKECCAK height or a table height. -/
def srcOf (c : Nat) : Nat :=
  if c < 4 then 0 else if c = 4 then 1 else if c = 5 then 2 else if c < 21 then 3
  else if c < 36 then 4 else if c < 44 then 5 else if c < 59 then 6 else if c < 73 then 7 else 8

/-- The symbolic value of a source through the end of `b1`. -/
def colSym : Nat → Sym
  | 0 => .reg .r12
  | 1 => .reg .r15
  | 2 => .bin .add .W64 (.lit 6) (.load 1 40 8)
  | s => .load 1 (8 * (s - 3)) 8

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 fillS
sym_block run_b3 := exec b3 copyS
sym_block run_b4 := exec b4 retS

public theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by decide
public theorem slots_ge : ∀ p ∈ slots, 1616 ≤ p.1 := by decide
public theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

public theorem b0_facts : ProOk F 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 592) ∧
    (after b0 entryS).reg .rsi = some (.lit 0) ∧ (after b0 entryS).reg .rdx = some (.lit 1024) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdi) ∧ (after b0 entryS).reg .r14 = some (.reg .rcx) ∧
    (after b0 entryS).reg .r12 = some (.reg .rsi) ∧ (after b0 entryS).reg .r15 = some (.reg .rdx) := by
  decide +kernel

public theorem b1_facts : MidOk F 8 slots (after b1 fillS) = true ∧
    (∀ w ∈ (after b1 fillS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (∀ c < 73, ∀ i < 8, findWrite 0 (8 + 8 * c + i) (after b1 fillS).mem =
      some (colSym (srcOf c), i)) ∧
    (after b1 fillS).reg .rax = some (.load 1 40 8) ∧
    (after b1 fillS).reg .rcx = some (.lit 80) ∧ Keeps (after b1 fillS) [.rbx] = true := by
  decide +kernel

public theorem loop_exec : ∀ j : Fin 16,
    exec b2 (loopS j) = some (after b2 (loopS j), .cond (.lit (j.val + 1 < 16)) label_1) := by
  decide +kernel

public theorem loop_facts : ∀ j : Fin 16, let sy := after b2 (loopS j)
    MidOk F 8 slots sy = true ∧
    (∀ w ∈ sy.mem, w.r = 0 ∧ 592 + 64 * j.val ≤ w.off ∧ w.off + w.n ≤ 592 + 64 * (j.val + 1)) ∧
    (∀ c < 8, ∀ i < 8, findWrite 0 (592 + 64 * j.val + 8 * c + i) sy.mem = some (.reg .rax, i)) ∧
    sy.reg .rcx = some (.lit (80 + 8 * (j.val + 1))) ∧ Keeps sy [.rax, .rbx] = true := by
  decide +kernel

public theorem b3_facts : MidOk F 0 slots (after b3 copyS) = true ∧
    (∀ w ∈ (after b3 copyS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b3 copyS).reg .rdi = some (.reg .rbx) ∧
    (after b3 copyS).reg .rsi = some (.ptr 0 8) ∧ (after b3 copyS).reg .rdx = some (.lit 1608) := by
  decide +kernel

public theorem b4_facts : EpiOk F slots (after b4 retS) = true ∧ (after b4 retS).mem = [] := by
  decide +kernel

end NativeRustcVmX64.Layout.ColumnKappas
