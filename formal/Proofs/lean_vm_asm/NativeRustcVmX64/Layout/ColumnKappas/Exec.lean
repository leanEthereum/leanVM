module

public import NativeRustcVmX64.Layout.BuildFrame
public import Bridge.NativeRustcVmX64.Code.Vm.ColumnKappas
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.ColumnKappas
public meta import NativeRustcVmX64.Layout.BuildFrame

/-!
# `column_kappas`'s blocks on x86-64

The 1728-byte frame holds the callee's return address at byte 0, an unused word at byte 8, the
210 kappas from byte 16, and the saved registers from byte 1696. The prologue zeros the tail,
the next block writes the 73 framework and non-KECCAK entries and the first KECCAK entry, then
after the alignment `b2` the loop `b3` writes the remaining 136 KECCAK entries eight at a time.
`memcpy` copies the finished array to the caller's output.
-/

namespace NativeRustcVmX64.Layout.ColumnKappas

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ColumnKappas NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame (Keeps)

@[expose] public section

abbrev F : Nat := 1728

def slots : Slots := [(1720, .r15), (1712, .r14), (1704, .r12), (1696, .rbx)]

/-- The frame and the GOT slot for the first call. -/
def entryS : SState :=
  (init [1736, 8] [(.rsp, .ptr 0 1728)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")

/-- The frame and the caller's six heights. -/
def fillS : SState := init [1736, 48] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- The frame, with the loop's byte-index calculation fixed for one turn. -/
def loopS (j : Fin 17) : SState := init [1736] [(.rsp, .ptr 0 8), (.rcx, .lit (80 + 8 * j.val))]

/-- The frame and the GOT slot for the copy. -/
def copyS : SState :=
  (init [1736, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memcpy", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")

def retS : SState := init [1736] [(.rsp, .ptr 0 8)]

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
sym_block run_b4 := exec b4 copyS
sym_block run_b5 := exec b5 retS

public theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by native_decide
public theorem slots_ge : ∀ p ∈ slots, 1696 ≤ p.1 := by native_decide
public theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by native_decide

public theorem b0_facts : ProOk F 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 600) ∧
    (after b0 entryS).reg .rsi = some (.lit 0) ∧ (after b0 entryS).reg .rdx = some (.lit 1096) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdi) ∧ (after b0 entryS).reg .r14 = some (.reg .rcx) ∧
    (after b0 entryS).reg .r12 = some (.reg .rsi) ∧ (after b0 entryS).reg .r15 = some (.reg .rdx) := by
  native_decide

public theorem b1_facts : MidOk F 8 slots (after b1 fillS) = true ∧
    (∀ w ∈ (after b1 fillS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (∀ c < 74, ∀ i < 8, findWrite 0 (16 + 8 * c + i) (after b1 fillS).mem =
      some (colSym (srcOf c), i)) ∧
    (after b1 fillS).reg .rax = some (.load 1 40 8) ∧
    (after b1 fillS).reg .rcx = some (.lit 80) ∧ Keeps (after b1 fillS) [.rbx] = true := by
  native_decide

public theorem b1_exit : exec b1 fillS = some (after b1 fillS, .cond (.lit false) label_3) :=
  run_b1.trans (by rw [after_eq run_b1])

/-- The alignment falls through, keeping every state. -/
public theorem align_exec (S : SState) : exec b2 S = some (S, .fall) := rfl

public theorem loop_exec : ∀ j : Fin 17,
    exec b3 (loopS j) = some (after b3 (loopS j), .cond (.lit (j.val + 1 < 17)) label_2) := by
  native_decide

public theorem loop_facts : ∀ j : Fin 17, let sy := after b3 (loopS j)
    MidOk F 8 slots sy = true ∧
    (∀ w ∈ sy.mem, w.r = 0 ∧ 608 + 64 * j.val ≤ w.off ∧ w.off + w.n ≤ 608 + 64 * (j.val + 1)) ∧
    (∀ c < 8, ∀ i < 8, findWrite 0 (608 + 64 * j.val + 8 * c + i) sy.mem = some (.reg .rax, i)) ∧
    sy.reg .rcx = some (.lit (80 + 8 * (j.val + 1))) ∧ Keeps sy [.rax, .rbx] = true := by
  native_decide

public theorem b4_facts : MidOk F 0 slots (after b4 copyS) = true ∧
    (∀ w ∈ (after b4 copyS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b4 copyS).reg .rdi = some (.reg .rbx) ∧
    (after b4 copyS).reg .rsi = some (.ptr 0 16) ∧ (after b4 copyS).reg .rdx = some (.lit 1680) := by
  native_decide

public theorem b5_facts : EpiOk F slots (after b5 retS) = true ∧ (after b5 retS).mem = [] := by
  native_decide

end NativeRustcVmX64.Layout.ColumnKappas
