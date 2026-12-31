module

public import NativeRustcVmX64.Bus.Facts
public import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.Fingerprints
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Bus.Fingerprints

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.Fingerprints
open NativeRustcVmX64.Transcript NativeRustcVmX64.Bus

@[expose] public section

abbrev F : Nat := 512

def slots : Slots := [(504, .rbp), (496, .r15), (488, .r14), (480, .r13), (472, .r12), (464, .rbx)]
def kept : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]
/-- The six stack arguments, at the frame's offsets above the return address. -/
def aliases : List (Sym × Nat × Int) :=
  [(.ptr 0 520, 1, 0), (.ptr 0 528, 1, 8), (.ptr 0 536, 1, 16), (.ptr 0 544, 1, 24),
    (.ptr 0 552, 1, 32), (.ptr 0 560, 1, 40)]
def entryS : SState := init [520, 48] [(.rsp, .ptr 0 512)] [] [] aliases
def argsS : SState := init [520, 48] [(.rsp, .ptr 0 8)] [] [] aliases
def inputS (r : Reg64) (n : Nat) : SState := init [520, n] [(.rsp, .ptr 0 8), (r, .ptr 1 0)]
def finalS : SState := init [520, 24, 96] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0), (.rbx, .ptr 2 0)]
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
sym_block run_in_tail := exec (b1.take 15) (inputS .r13 72)
sym_block run_in_index := exec (part b1 15 6) (inputS .rbp 24)
sym_block run_in_arg := exec (part b1 21 1) argsS
sym_block run_in_count := exec (part b1 22 6) (inputS .rcx 24)
sym_block run_in_first := exec (b1.drop 28) (inputS .r13 72)
sym_block run_mem_tail := exec (b2.take 15) (inputS .r15 72)
sym_block run_mem_index := exec (part b2 15 6) (inputS .r12 24)
sym_block run_mem_arg := exec (part b2 21 1) argsS
sym_block run_mem_count := exec (part b2 22 6) (inputS .rcx 24)
sym_block run_mem_first := exec (b2.drop 28) (inputS .r15 72)
sym_block run_bc_arg := exec (b3.take 4) argsS
sym_block run_bc_index := exec (part b3 4 6) (inputS .rdx 24)
sym_block run_bc_arg2 := exec (part b3 10 1) argsS
sym_block run_bc_count := exec (b3.drop 11) (inputS .rdx 24)
sym_block run_share := exec (b4.take 3) argsS
sym_block run_final := exec (b4.drop 3) finalS

public theorem entry_ok : ProOk F 8 slots (after (b0.take 15) entryS) = true ∧
    (∀ w ∈ (after (b0.take 15) entryS).mem, w.r = 0) ∧
    (after (b0.take 15) entryS).reg .rax = some (.load 1 16 8) ∧
    (after (b0.take 15) entryS).reg .rbx = some (.reg .rdi) ∧
    (after (b0.take 15) entryS).reg .rbp = some (.reg .rcx) ∧
    (after (b0.take 15) entryS).reg .r12 = some (.reg .r9) ∧
    (after (b0.take 15) entryS).reg .r13 = some (.reg .rdx) ∧
    (after (b0.take 15) entryS).reg .r14 = some (.reg .rsi) ∧
    (after (b0.take 15) entryS).reg .r15 = some (.reg .r8) := by decide +kernel

public theorem state_ok : let s := after (b0.drop 15) (inputS .rax 24)
    Shape none 0 32 104 s ∧ Wrote 0 (baseWords 32 1 ++ copyWords 56 0 ++ baseWords 80 1) s ∧
    s.reg .rdi = some (.reg .rdi) ∧ s.reg .rsi = some (.reg .rsi) ∧
    s.reg .rdx = some (.lit 3) ∧ s.reg .rcx = some (.ptr 0 32) ∧ s.reg .r8 = some (.lit 3) := by
  decide +kernel

public theorem in_tail_ok : let s := after (b1.take 15) (inputS .r13 72)
    Shape (some .r13) 8 176 320 s ∧ Wrote 0 (baseWords 176 2 ++ copyWords 272 24 ++ copyWords 296 48) s := by
  decide +kernel

public theorem in_index_ok : let s := after (part b1 15 6) (inputS .rbp 24)
    Shape (some .rbp) 8 200 224 s ∧ Wrote 0 (copyWords 200 0) s := by decide +kernel

public theorem in_arg_ok : let s := after (part b1 21 1) argsS
    Shape none 8 0 0 s ∧ s.reg .rcx = some (.load 1 24 8) := by decide +kernel

public theorem in_count_ok : let s := after (part b1 22 6) (inputS .rcx 24)
    Shape none 8 224 248 s ∧ Wrote 0 (copyWords 224 0) s := by decide +kernel

public theorem in_first_ok : let s := after (b1.drop 28) (inputS .r13 72)
    Shape (some .r13) 0 248 272 s ∧ Wrote 0 (copyWords 248 0) s ∧
    s.reg .rdi = some (.bin .add .W64 (.reg .rbx) (.lit 24)) ∧ s.reg .rsi = some (.reg .r14) ∧
    s.reg .rdx = some (.lit 6) ∧ s.reg .rcx = some (.ptr 0 176) ∧ s.reg .r8 = some (.lit 6) := by
  decide +kernel

public theorem mem_tail_ok : let s := after (b2.take 15) (inputS .r15 72)
    Shape (some .r15) 8 320 464 s ∧ Wrote 0 (baseWords 320 2 ++ copyWords 416 24 ++ copyWords 440 48) s := by
  decide +kernel

public theorem mem_index_ok : let s := after (part b2 15 6) (inputS .r12 24)
    Shape (some .r12) 8 344 368 s ∧ Wrote 0 (copyWords 344 0) s := by decide +kernel

public theorem mem_arg_ok : let s := after (part b2 21 1) argsS
    Shape none 8 0 0 s ∧ s.reg .rcx = some (.load 1 32 8) := by decide +kernel

public theorem mem_count_ok : let s := after (part b2 22 6) (inputS .rcx 24)
    Shape none 8 368 392 s ∧ Wrote 0 (copyWords 368 0) s := by decide +kernel

public theorem mem_first_ok : let s := after (b2.drop 28) (inputS .r15 72)
    Shape (some .r15) 0 392 416 s ∧ Wrote 0 (copyWords 392 0) s ∧
    s.reg .rdi = some (.bin .add .W64 (.reg .rbx) (.lit 48)) ∧ s.reg .rsi = some (.reg .r14) ∧
    s.reg .rdx = some (.lit 6) ∧ s.reg .rcx = some (.ptr 0 320) ∧ s.reg .r8 = some (.lit 6) := by
  decide +kernel

public theorem bc_arg_ok : let s := after (b3.take 4) argsS
    Shape none 8 104 128 s ∧ Wrote 0 (baseWords 104 4) s ∧ s.reg .rdx = some (.load 1 0 8) := by
  decide +kernel

public theorem bc_index_ok : let s := after (part b3 4 6) (inputS .rdx 24)
    Shape none 8 128 152 s ∧ Wrote 0 (copyWords 128 0) s := by decide +kernel

public theorem bc_arg2_ok : let s := after (part b3 10 1) argsS
    Shape none 8 0 0 s ∧ s.reg .rdx = some (.load 1 40 8) := by decide +kernel

public theorem bc_count_ok : let s := after (b3.drop 11) (inputS .rdx 24)
    Shape none 0 152 176 s ∧ Wrote 0 (copyWords 152 0) s ∧
    s.reg .rdi = some (.ptr 0 8) ∧ s.reg .rsi = some (.reg .r14) ∧
    s.reg .rdx = some (.lit 3) ∧ s.reg .rcx = some (.ptr 0 104) ∧ s.reg .r8 = some (.lit 3) := by
  decide +kernel

public theorem share_ok : let s := after (b4.take 3) argsS
    Shape none 8 0 0 s ∧ s.reg .rax = some (.load 0 8 8) ∧ s.reg .rcx = some (.load 0 16 8) ∧
    s.reg .rsi = some (.load 1 8 8) := by decide +kernel

public theorem final_ok : let s := after (b4.drop 3) finalS
    EpiOk F slots s = true ∧ (∀ w ∈ s.mem, w.r = 2 ∧ 72 ≤ w.off ∧ w.off + w.n ≤ 96) ∧
    Wrote 2 (words 72 (.bin .xor .W64 (.reg .rax) (.load 1 0 8))
      (.bin .xor .W64 (.reg .rcx) (.load 1 8 8))
      (.bin .xor .W64 (.load 0 24 8) (.load 1 16 8))) s := by decide +kernel

public theorem exit_entry : exec (b0.take 15) entryS =
    some (after (b0.take 15) entryS, .fall) :=
  run_entry.trans (by rw [after_eq run_entry])

public theorem exit_state : exec (b0.drop 15) (inputS .rax 24) =
    some (after (b0.drop 15) (inputS .rax 24), (.call NativeRustcVmX64.Vm.Dot.entryLabel)) :=
  run_state.trans (by rw [after_eq run_state])

public theorem exit_in_tail : exec (b1.take 15) (inputS .r13 72) =
    some (after (b1.take 15) (inputS .r13 72), .fall) :=
  run_in_tail.trans (by rw [after_eq run_in_tail])

public theorem exit_in_index : exec (part b1 15 6) (inputS .rbp 24) =
    some (after (part b1 15 6) (inputS .rbp 24), .fall) :=
  run_in_index.trans (by rw [after_eq run_in_index])

public theorem exit_in_arg : exec (part b1 21 1) argsS =
    some (after (part b1 21 1) argsS, .fall) :=
  run_in_arg.trans (by rw [after_eq run_in_arg])

public theorem exit_in_count : exec (part b1 22 6) (inputS .rcx 24) =
    some (after (part b1 22 6) (inputS .rcx 24), .fall) :=
  run_in_count.trans (by rw [after_eq run_in_count])

public theorem exit_in_first : exec (b1.drop 28) (inputS .r13 72) =
    some (after (b1.drop 28) (inputS .r13 72), (.call NativeRustcVmX64.Vm.Dot.entryLabel)) :=
  run_in_first.trans (by rw [after_eq run_in_first])

public theorem exit_mem_tail : exec (b2.take 15) (inputS .r15 72) =
    some (after (b2.take 15) (inputS .r15 72), .fall) :=
  run_mem_tail.trans (by rw [after_eq run_mem_tail])

public theorem exit_mem_index : exec (part b2 15 6) (inputS .r12 24) =
    some (after (part b2 15 6) (inputS .r12 24), .fall) :=
  run_mem_index.trans (by rw [after_eq run_mem_index])

public theorem exit_mem_arg : exec (part b2 21 1) argsS =
    some (after (part b2 21 1) argsS, .fall) :=
  run_mem_arg.trans (by rw [after_eq run_mem_arg])

public theorem exit_mem_count : exec (part b2 22 6) (inputS .rcx 24) =
    some (after (part b2 22 6) (inputS .rcx 24), .fall) :=
  run_mem_count.trans (by rw [after_eq run_mem_count])

public theorem exit_mem_first : exec (b2.drop 28) (inputS .r15 72) =
    some (after (b2.drop 28) (inputS .r15 72), (.call NativeRustcVmX64.Vm.Dot.entryLabel)) :=
  run_mem_first.trans (by rw [after_eq run_mem_first])

public theorem exit_bc_arg : exec (b3.take 4) argsS =
    some (after (b3.take 4) argsS, .fall) :=
  run_bc_arg.trans (by rw [after_eq run_bc_arg])

public theorem exit_bc_index : exec (part b3 4 6) (inputS .rdx 24) =
    some (after (part b3 4 6) (inputS .rdx 24), .fall) :=
  run_bc_index.trans (by rw [after_eq run_bc_index])

public theorem exit_bc_arg2 : exec (part b3 10 1) argsS =
    some (after (part b3 10 1) argsS, .fall) :=
  run_bc_arg2.trans (by rw [after_eq run_bc_arg2])

public theorem exit_bc_count : exec (b3.drop 11) (inputS .rdx 24) =
    some (after (b3.drop 11) (inputS .rdx 24), (.call NativeRustcVmX64.Vm.Dot.entryLabel)) :=
  run_bc_count.trans (by rw [after_eq run_bc_count])

public theorem exit_share : exec (b4.take 3) argsS =
    some (after (b4.take 3) argsS, .fall) :=
  run_share.trans (by rw [after_eq run_share])

public theorem exit_final : exec (b4.drop 3) finalS =
    some (after (b4.drop 3) finalS, (.ret (.load 0 512 8))) :=
  run_final.trans (by rw [after_eq run_final])

end NativeRustcVmX64.Bus.Fingerprints
