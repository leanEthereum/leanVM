module

public import NativeRustcVmX64.Layout.BuildFrame
public import Bridge.NativeRustcVmX64.Code.Vm.ColumnKappas
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import NativeRustcVm.Layout.ColumnKappas
import NativeRustcVm.Layout.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.ColumnKappas
public meta import NativeRustcVmX64.Layout.BuildFrame

/-!
# `column_kappas`'s blocks on x86-64

The 2112-byte frame holds the callee's return address at byte 0, an unused word at byte 8, the
258 kappas from byte 16, and the saved registers from byte 2080. The prologue zeros the tail,
the next block writes the 71 framework and non-KECCAK entries, then the loop writes the 187
KECCAK entries eight at a time, three in `b2`, which leaves after the last ones, and five in `b3`.
`memcpy` copies the finished array to the caller's output.
-/

namespace NativeRustcVmX64.Layout.ColumnKappas

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ColumnKappas NativeRustcVmX64.Transcript
open NativeRustcVmX64.Layout.BuildFrame (Keeps)
open NativeRustcVm.Layout (kappasBytes srcOf)

@[expose] public section

abbrev F : Nat := 2112

def slots : Slots := [(2104, .r15), (2096, .r14), (2088, .r12), (2080, .rbx)]

/-- The frame and the GOT slot for the first call. -/
def entryS : SState :=
  (init [2120, 8] [(.rsp, .ptr 0 2112)] [] [] [(.gotSlot "memset", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")

/-- The frame and the caller's six heights. -/
def fillS : SState := init [2120, 48] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]

/-- The frame, with the loop's byte-index calculation fixed for one turn. -/
def loopS (j : Fin 24) : SState := init [2120] [(.rsp, .ptr 0 8), (.rcx, .lit (78 + 8 * j.val))]

/-- The frame and the GOT slot for the copy. -/
def copyS : SState :=
  (init [2120, 8] [(.rsp, .ptr 0 8)] [] [] [(.gotSlot "memcpy", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")

def retS : SState := init [2120] [(.rsp, .ptr 0 8)]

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

public theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ F := by decide
public theorem slots_ge : ∀ p ∈ slots, 2080 ≤ p.1 := by decide
public theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

public theorem b0_facts : ProOk F 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 584) ∧
    (after b0 entryS).reg .rsi = some (.lit 0) ∧ (after b0 entryS).reg .rdx = some (.lit 1496) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdi) ∧ (after b0 entryS).reg .r14 = some (.reg .rcx) ∧
    (after b0 entryS).reg .r12 = some (.reg .rsi) ∧ (after b0 entryS).reg .r15 = some (.reg .rdx) := by
  decide +kernel

public theorem b1_facts : MidOk F 8 slots (after b1 fillS) = true ∧
    (∀ w ∈ (after b1 fillS).mem, w.r = 0 ∧ w.off + w.n ≤ F) ∧
    (∀ c < 71, ∀ i < 8, findWrite 0 (16 + 8 * c + i) (after b1 fillS).mem =
      some (colSym (srcOf c), i)) ∧
    (after b1 fillS).reg .rax = some (.load 1 40 8) ∧
    (after b1 fillS).reg .rcx = some (.lit 78) ∧ Keeps (after b1 fillS) [.rbx] = true := by
  decide +kernel

public theorem b1_exit : exec b1 fillS = some (after b1 fillS, .fall) :=
  run_b1.trans (by rw [after_eq run_b1])

public theorem loop_exec : ∀ j : Fin 24,
    exec b2 (loopS j) = some (after b2 (loopS j), .cond (.lit (j.val + 1 = 24)) label_3) ∧
      exec b3 (loopS j) = some (after b3 (loopS j), .jump label_1) := by
  decide +kernel

/-- `b2` writes the columns from `71 + 8 * j`, three of them. -/
public theorem loop_facts : ∀ j : Fin 24, let sy := after b2 (loopS j)
    MidOk F 8 slots sy = true ∧
    (∀ w ∈ sy.mem, w.r = 0 ∧ 16 + 8 * (71 + 8 * j.val) ≤ w.off ∧
      w.off + w.n ≤ 16 + 8 * (71 + 8 * j.val + 3)) ∧
    (∀ c < 3, ∀ i < 8, findWrite 0 (16 + 8 * (71 + 8 * j.val + c) + i) sy.mem = some (.reg .rax, i)) ∧
    sy.reg .rcx = some (.lit (78 + 8 * j.val)) ∧ Keeps sy [.rax, .rbx] = true := by
  decide +kernel

/-- `b3` writes the five columns from `74 + 8 * j`, before the last turn. -/
public theorem tail_facts : ∀ j : Fin 24, j.val + 1 < 24 → let sy := after b3 (loopS j)
    MidOk F 8 slots sy = true ∧
    (∀ w ∈ sy.mem, w.r = 0 ∧ 16 + 8 * (71 + 8 * j.val + 3) ≤ w.off ∧
      w.off + w.n ≤ 16 + 8 * (71 + 8 * j.val + 3 + 5)) ∧
    (∀ c < 5, ∀ i < 8, findWrite 0 (16 + 8 * (71 + 8 * j.val + 3 + c) + i) sy.mem =
      some (.reg .rax, i)) ∧
    sy.reg .rcx = some (.lit (78 + 8 * (j.val + 1))) ∧ Keeps sy [.rax, .rbx] = true := by
  decide +kernel

public theorem b4_facts : MidOk F 0 slots (after b4 copyS) = true ∧
    (∀ w ∈ (after b4 copyS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b4 copyS).reg .rdi = some (.reg .rbx) ∧
    (after b4 copyS).reg .rsi = some (.ptr 0 16) ∧ (after b4 copyS).reg .rdx = some (.lit lit% kappasBytes) := by
  decide +kernel

public theorem b5_facts : EpiOk F slots (after b5 retS) = true ∧ (after b5 retS).mem = [] := by
  decide +kernel

end NativeRustcVmX64.Layout.ColumnKappas
