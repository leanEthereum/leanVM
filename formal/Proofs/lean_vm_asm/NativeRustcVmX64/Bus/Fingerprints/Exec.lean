module

public import NativeRustcVmX64.Bus.Facts
public import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints
public meta import NativeRustcVmX64.Transcript.Frame
public meta import NativeRustcVmX64.Bus.Facts

namespace NativeRustcVmX64.Bus.Fingerprints

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Fingerprints
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus

@[expose] public section

abbrev F : Nat := 368

def slots : Slots := [(360, .rbp), (352, .r15), (344, .r14), (336, .r13), (328, .r12), (320, .rbx)]
def kept : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]
def aliases : List (Sym × Nat × Int) := [(.ptr 0 376, 1, 0), (.ptr 0 384, 1, 8), (.ptr 0 392, 1, 16)]
def entryS : SState := init [376, 24] [(.rsp, .ptr 0 368)] [] [] aliases
def argsS : SState := init [376, 24] [(.rsp, .ptr 0 8)] [] [] aliases
def inputS (r : Reg64) (n : Nat) : SState := init [376, n] [(.rsp, .ptr 0 8), (r, .ptr 1 0)]
def finalS : SState := init [376, 24, 72] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]
abbrev part (ds : List Directive) (i n : Nat) := (ds.drop i).take n

/-- Register saves and the only possible writes between two symbolic cut points. -/
def Shape (p : Option Reg64) (o lo hi : Nat) (s : SState) : Prop :=
  MidOk F o slots s = true ∧
  (∀ r ∈ kept, s.reg r = some (if p = some r then .ptr 1 0 else .reg r)) ∧
  ∀ w ∈ s.mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ lo ≤ w.off ∧ w.off + w.n ≤ hi)
instance (p : Option Reg64) (o lo hi : Nat) (s : SState) : Decidable (Shape p o lo hi s) := by
  unfold Shape
  infer_instance

/-- The three limbs of a copied element, listed in address order. -/
def words (o : Nat) (x y z : Sym) : List (Nat × Sym) := [(o, x), (o + 8, y), (o + 16, z)]
def copyWords (o src : Nat) : List (Nat × Sym) :=
  words o (.load 1 src 8) (.load 1 (src + 8) 8) (.load 1 (src + 16) 8)
def baseWords (o v : Nat) : List (Nat × Sym) := words o (.lit v) (.lit 0) (.lit 0)

end

set_option Elab.async false

sym_block run_entry := exec (b0.take 15) entryS
sym_block run_state := exec (b0.drop 15) (inputS .rax 24)
sym_block run_mem_tail := exec (b1.take 15) (inputS .r13 72)
sym_block run_mem_index := exec (part b1 15 6) (inputS .rbp 24)
sym_block run_mem_arg := exec (part b1 21 1) argsS
sym_block run_mem_count := exec (part b1 22 6) (inputS .rcx 24)
sym_block run_mem_first := exec (b1.drop 28) (inputS .r13 72)
sym_block run_bc_index := exec (b2.take 9) (inputS .r12 24)
sym_block run_bc_arg := exec (part b2 9 1) argsS
sym_block run_bc_count := exec (b2.drop 10) (inputS .rdx 24)
sym_block run_final := exec b3 finalS

public theorem entry_ok : ProOk F 8 slots (after (b0.take 15) entryS) = true ∧
    (∀ w ∈ (after (b0.take 15) entryS).mem, w.r = 0) ∧
    (after (b0.take 15) entryS).reg .rax = some (.load 1 0 8) ∧
    (after (b0.take 15) entryS).reg .rbx = some (.reg .r9) ∧
    (after (b0.take 15) entryS).reg .rbp = some (.reg .rcx) ∧
    (after (b0.take 15) entryS).reg .r12 = some (.reg .r8) ∧
    (after (b0.take 15) entryS).reg .r13 = some (.reg .rdx) ∧
    (after (b0.take 15) entryS).reg .r14 = some (.reg .rdi) ∧
    (after (b0.take 15) entryS).reg .r15 = some (.reg .rsi) := by native_decide

public theorem state_ok : let s := after (b0.drop 15) (inputS .rax 24)
    Shape none 0 32 104 s ∧ Wrote 0 (baseWords 32 1 ++ copyWords 56 0 ++ baseWords 80 1) s ∧
    s.reg .rdi = some (.reg .rdi) ∧ s.reg .rsi = some (.reg .rsi) ∧
    s.reg .rdx = some (.lit 3) ∧ s.reg .rcx = some (.ptr 0 32) ∧ s.reg .r8 = some (.lit 3) := by
  native_decide

public theorem mem_tail_ok : let s := after (b1.take 15) (inputS .r13 72)
    Shape (some .r13) 8 176 320 s ∧ Wrote 0 (baseWords 176 2 ++ copyWords 272 24 ++ copyWords 296 48) s := by
  native_decide

public theorem mem_index_ok : let s := after (part b1 15 6) (inputS .rbp 24)
    Shape (some .rbp) 8 200 224 s ∧ Wrote 0 (copyWords 200 0) s := by native_decide

public theorem mem_arg_ok : let s := after (part b1 21 1) argsS
    Shape none 8 0 0 s ∧ s.reg .rcx = some (.load 1 8 8) := by native_decide

public theorem mem_count_ok : let s := after (part b1 22 6) (inputS .rcx 24)
    Shape none 8 224 248 s ∧ Wrote 0 (copyWords 224 0) s := by native_decide

public theorem mem_first_ok : let s := after (b1.drop 28) (inputS .r13 72)
    Shape (some .r13) 0 248 272 s ∧ Wrote 0 (copyWords 248 0) s ∧
    s.reg .rdi = some (.bin .add .W64 (.reg .r14) (.lit 24)) ∧ s.reg .rsi = some (.reg .r15) ∧
    s.reg .rdx = some (.lit 6) ∧ s.reg .rcx = some (.ptr 0 176) ∧ s.reg .r8 = some (.lit 6) := by
  native_decide

public theorem bc_index_ok : let s := after (b2.take 9) (inputS .r12 24)
    Shape (some .r12) 8 104 152 s ∧ Wrote 0 (baseWords 104 4 ++ copyWords 128 0) s := by native_decide

public theorem bc_arg_ok : let s := after (part b2 9 1) argsS
    Shape none 8 0 0 s ∧ s.reg .rdx = some (.load 1 16 8) := by native_decide

public theorem bc_count_ok : let s := after (b2.drop 10) (inputS .rdx 24)
    Shape none 0 152 176 s ∧ Wrote 0 (copyWords 152 0) s ∧
    s.reg .rdi = some (.ptr 0 8) ∧ s.reg .rsi = some (.reg .r15) ∧
    s.reg .rdx = some (.lit 3) ∧ s.reg .rcx = some (.ptr 0 104) ∧ s.reg .r8 = some (.lit 3) := by
  native_decide

public theorem final_ok : let s := after b3 finalS
    EpiOk F slots s = true ∧ (∀ w ∈ s.mem, w.r = 2 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 72) ∧
    Wrote 2 (words 48 (.bin .xor .W64 (.load 0 8 8) (.load 1 0 8))
      (.bin .xor .W64 (.load 0 16 8) (.load 1 8 8))
      (.bin .xor .W64 (.load 0 24 8) (.load 1 16 8))) s := by native_decide

public theorem exit_entry : exec (b0.take 15) entryS = some (after (b0.take 15) entryS, .fall) :=
  run_entry.trans (by rw [after_eq run_entry])

public theorem exit_state : exec (b0.drop 15) (inputS .rax 24) = some (after (b0.drop 15) (inputS .rax 24), (.call NativeRustcVmX64.Vm.Dot.entryLabel)) :=
  run_state.trans (by rw [after_eq run_state])

public theorem exit_mem_tail : exec (b1.take 15) (inputS .r13 72) = some (after (b1.take 15) (inputS .r13 72), .fall) :=
  run_mem_tail.trans (by rw [after_eq run_mem_tail])

public theorem exit_mem_index : exec (part b1 15 6) (inputS .rbp 24) = some (after (part b1 15 6) (inputS .rbp 24), .fall) :=
  run_mem_index.trans (by rw [after_eq run_mem_index])

public theorem exit_mem_arg : exec (part b1 21 1) argsS = some (after (part b1 21 1) argsS, .fall) :=
  run_mem_arg.trans (by rw [after_eq run_mem_arg])

public theorem exit_mem_count : exec (part b1 22 6) (inputS .rcx 24) = some (after (part b1 22 6) (inputS .rcx 24), .fall) :=
  run_mem_count.trans (by rw [after_eq run_mem_count])

public theorem exit_mem_first : exec (b1.drop 28) (inputS .r13 72) = some (after (b1.drop 28) (inputS .r13 72), (.call NativeRustcVmX64.Vm.Dot.entryLabel)) :=
  run_mem_first.trans (by rw [after_eq run_mem_first])

public theorem exit_bc_index : exec (b2.take 9) (inputS .r12 24) = some (after (b2.take 9) (inputS .r12 24), .fall) :=
  run_bc_index.trans (by rw [after_eq run_bc_index])

public theorem exit_bc_arg : exec (part b2 9 1) argsS = some (after (part b2 9 1) argsS, .fall) :=
  run_bc_arg.trans (by rw [after_eq run_bc_arg])

public theorem exit_bc_count : exec (b2.drop 10) (inputS .rdx 24) = some (after (b2.drop 10) (inputS .rdx 24), (.call NativeRustcVmX64.Vm.Dot.entryLabel)) :=
  run_bc_count.trans (by rw [after_eq run_bc_count])

public theorem exit_final : exec b3 finalS = some (after b3 finalS, (.ret (.load 0 368 8))) :=
  run_final.trans (by rw [after_eq run_final])

end NativeRustcVmX64.Bus.Fingerprints
