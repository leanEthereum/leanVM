module

public import NativeRustcVmX64.Sumcheck.Common
public import NativeRustcVmX64.Bus.Facts
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyBusBalance
public import Bridge.NativeRustcVmX64.Code.Vm.BusLayout.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memcpy.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Memset.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EqKernel.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSampleChallenges.Names
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyGkrGrandProducts.Names
import NativeRustcVm.Bus.Rep
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyBusBalance
public meta import NativeRustcVmX64.Sumcheck.Common

/-!
# Layouts, challenges, and GKR entry in `verify_bus_balance`

Region 0 extends 6976 bytes below the entry RSP, including the space for the ten stack
arguments of `accumulate_side` and its return address. In the body RSP is at offset 88.
The prologue probes the page at offset 3120. A call without stack arguments enters at 80.
-/

namespace NativeRustcVmX64.Bus.VerifyBusBalance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyBusBalance
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck NativeRustcVmX64.Bus
open NativeRustcVm.Bus (busLayoutBytes)

@[expose] public section

/-- The prologue's six saved words. -/
def slots : Slots :=
  [(6968, .rbp), (6960, .r15), (6952, .r14), (6944, .r13), (6936, .r12), (6928, .rbx)]

def cs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def nsp : List Reg64 :=
  [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

def l6 : Label := NativeRustcVmX64.itemLabel .pushBlocks
def l7 : Label := NativeRustcVmX64.itemLabel .pullBlocks
def l8 : Label := NativeRustcVmX64.itemLabel .countBlocks
def lF : Label := NativeRustcVmX64.Vm.VerifyBusBalance.label_28

def eS : SState := init [6984, 16] [(.rsp, .ptr 0 6976), (.rsi, .ptr 1 0)]
def fS (o : Nat) : SState := init [6984] [(.rsp, .ptr 0 (o : Int))]

/-- The frame and the loader slot for an indirect memory call. -/
def gotS (l : Label) : SState :=
  (init [6984, 8] [(.rsp, .ptr 0 88)] [] [] [(.gotSlot l, 1, 0)]).withKnownBytes
    1 0 8 (.label l)

abbrev copyS := gotS "memcpy"
abbrev setS := gotS "memset"
abbrev Mid (o : Nat) (S : SState) : Prop := MidOk 6976 o slots S = true

/-- Every write is within the given range in region 0. -/
def W0 (lo hi : Nat) (S : SState) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi

instance (lo hi : Nat) (S : SState) : Decidable (W0 lo hi S) := by unfold W0; infer_instance

/-- Every write is within one of the two given ranges. -/
def W01 (lo hi lo1 hi1 : Nat) (S : SState) : Prop :=
  ∀ w ∈ S.mem, (w.r = 0 ∧ lo ≤ w.off ∧ w.off + w.n ≤ hi) ∨
    (w.r = 1 ∧ lo1 ≤ w.off ∧ w.off + w.n ≤ hi1)

instance (lo hi lo1 hi1 : Nat) (S : SState) : Decidable (W01 lo hi lo1 hi1 S) := by
  unfold W01; infer_instance

/-- A test preserves registers and memory. -/
def TestOk (S : SState) : Prop := Mid 88 S ∧ S.mem = [] ∧ Keeps nsp S

instance (S : SState) : Decidable (TestOk S) := by unfold TestOk; infer_instance

def tag32 (o : Nat) : SBool := .not (.cmp .eq .W32 (.load 0 o 4) (.lit 1))
def tag8 (o : Nat) : SBool := .cmp .eq .W8 (.load 0 o 1) (.lit 0)
def wordZ (o : Nat) : SBool := .cmp .eq .W64 (.load 0 o 8) (.lit 0)
def alZ : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)
/-- `testb $1, %al` is zero. -/
def al1Z : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.lit 1)) (.lit 0)

end

set_option Elab.async false

sym_block run_b0 := exec b0 eS
sym_block run_b1 := exec b1 (fS 88)
sym_block run_b2 := exec b2 copyS
sym_block run_b3 := exec b3 (fS 88)
sym_block run_b4 := exec b4 (fS 88)
sym_block run_b5 := exec b5 copyS
sym_block run_b6 := exec b6 (fS 88)
sym_block run_b7 := exec b7 (fS 88)
sym_block run_b8 := exec b8 copyS
sym_block run_b9 := exec b9 (fS 88)
sym_block run_b10 := exec b10 setS
sym_block run_b11 := exec b11 (fS 88)
sym_block run_b12 := exec b12 (fS 88)
sym_block run_b13 := exec b13 (fS 88)
sym_part pointCopy := exec b14 copyS
sym_block run_b15 := exec b15 (fS 88)
sym_block run_b16 := exec b16 (fS 88)
sym_block run_b17 := exec b17 (fS 88)
sym_block run_b18 := exec b18 (fS 88)
sym_block run_b19 := exec b19 (fS 88)
sym_block run_b62 := exec b62 (fS 88)
sym_block run_b63 := exec b63 (fS 88)

public theorem exit_b0 : exec b0 eS =
    some (after b0 eS, .call NativeRustcVmX64.Vm.BusLayout.entryLabel) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 6976 80 slots (after b0 eS) = true ∧ W0 80 6976 (after b0 eS) ∧
    Wrote 0 [(384, .lit 0), (392, .lit 1), (400, .load 1 0 8), (408, .load 1 8 8),
      (112, .reg .r8)] (after b0 eS) ∧
    (after b0 eS).reg .r12 = some (.reg .rdx) ∧ (after b0 eS).reg .rcx = some (.label l6) ∧
    (after b0 eS).reg .rdx = some (.lit 4) ∧ (after b0 eS).reg .rsi = some (.ptr 0 384) ∧
    (after b0 eS).reg .rdi = some (.ptr 0 2288) ∧ (after b0 eS).reg .r15 = some (.load 1 0 8) ∧
    (after b0 eS).reg .r8 = some (.lit 50) ∧ (after b0 eS).reg .r9 = some (.ptr 1 0) ∧
    (after b0 eS).reg .rbx = some (.reg .rcx) ∧ (after b0 eS).reg .rbp = some (.load 1 8 8) ∧
    (after b0 eS).reg .r14 = some (.ptr 1 0) ∧ (after b0 eS).reg .r13 = some (.reg .rdi) := by
  decide +kernel

public theorem exit_b1 : exec b1 (fS 88) = some (after b1 (fS 88), .cond (tag32 2288) lF) :=
  run_b1.trans (by rw [after_eq run_b1]; rfl)
public theorem ok_b1 : TestOk (after b1 (fS 88)) := by decide +kernel

public theorem exit_b2 : exec b2 copyS = some (after b2 copyS, .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : Mid 80 (after b2 copyS) ∧ W0 80 128 (after b2 copyS) ∧
    Wrote 0 [(120, .reg .r13)] (after b2 copyS) ∧
    (after b2 copyS).reg .rdi = some (.ptr 0 4272) ∧ (after b2 copyS).reg .rsi = some (.ptr 0 2304) ∧
    (after b2 copyS).reg .rdx = some (.lit 880) ∧ (after b2 copyS).reg .r13 = some (.load 0 2296 8) ∧
    Keeps [.rbx, .rbp, .r12, .r14, .r15] (after b2 copyS) := by decide +kernel

public theorem exit_b3 : exec b3 (fS 88) = some (after b3 (fS 88), .call NativeRustcVmX64.Vm.BusLayout.entryLabel) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : Mid 80 (after b3 (fS 88)) ∧ W0 80 4272 (after b3 (fS 88)) ∧
    Wrote 0 [(4264, .reg .r13)] (after b3 (fS 88)) ∧
    (after b3 (fS 88)).reg .rcx = some (.label l7) ∧ (after b3 (fS 88)).reg .rdx = some (.lit 4) ∧
    (after b3 (fS 88)).reg .rsi = some (.ptr 0 384) ∧ (after b3 (fS 88)).reg .rdi = some (.ptr 0 2288) ∧
    (after b3 (fS 88)).reg .r8 = some (.lit 50) ∧ (after b3 (fS 88)).reg .r9 = some (.reg .r14) ∧
    Keeps cs (after b3 (fS 88)) := by decide +kernel

public theorem exit_b4 : exec b4 (fS 88) = some (after b4 (fS 88), .cond (tag8 2288) lF) :=
  run_b4.trans (by rw [after_eq run_b4]; rfl)
public theorem ok_b4 : TestOk (after b4 (fS 88)) := by decide +kernel

public theorem exit_b5 : exec b5 copyS = some (after b5 copyS, .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : Mid 80 (after b5 copyS) ∧ W0 80 88 (after b5 copyS) ∧
    (after b5 copyS).reg .rdi = some (.ptr 0 5152) ∧ (after b5 copyS).reg .rsi = some (.ptr 0 2296) ∧
    (after b5 copyS).reg .rdx = some (.lit lit% busLayoutBytes) ∧ Keeps cs (after b5 copyS) := by decide +kernel

public theorem exit_b6 : exec b6 (fS 88) = some (after b6 (fS 88), .call NativeRustcVmX64.Vm.BusLayout.entryLabel) :=
  run_b6.trans (by rw [after_eq run_b6])
public theorem ok_b6 : Mid 80 (after b6 (fS 88)) ∧ W0 80 88 (after b6 (fS 88)) ∧
    (after b6 (fS 88)).reg .rcx = some (.label l8) ∧ (after b6 (fS 88)).reg .rdx = some (.lit 0) ∧
    (after b6 (fS 88)).reg .rsi = some (.lit 8) ∧ (after b6 (fS 88)).reg .rdi = some (.ptr 0 2288) ∧
    (after b6 (fS 88)).reg .r8 = some (.lit 43) ∧ (after b6 (fS 88)).reg .r9 = some (.reg .r14) ∧
    Keeps cs (after b6 (fS 88)) := by decide +kernel

public theorem exit_b7 : exec b7 (fS 88) = some (after b7 (fS 88), .cond (tag8 2288) lF) :=
  run_b7.trans (by rw [after_eq run_b7]; rfl)
public theorem ok_b7 : TestOk (after b7 (fS 88)) := by decide +kernel

public theorem exit_b8 : exec b8 copyS = some (after b8 copyS, .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem ok_b8 : Mid 80 (after b8 copyS) ∧ W0 80 240 (after b8 copyS) ∧
    Wrote 0 [(88, .reg .r13), (232, .reg .r12), (104, .reg .rbx)] (after b8 copyS) ∧
    (after b8 copyS).reg .rdi = some (.ptr 0 6040) ∧ (after b8 copyS).reg .rsi = some (.ptr 0 2296) ∧
    (after b8 copyS).reg .rdx = some (.lit lit% busLayoutBytes) ∧ Keeps cs (after b8 copyS) := by decide +kernel

public theorem exit_b9 : exec b9 (fS 88) =
    some (after b9 (fS 88), .call NativeRustcVmX64.Vm.TStateSampleChallenges.entryLabel) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : Mid 80 (after b9 (fS 88)) ∧ W0 80 2024 (after b9 (fS 88)) ∧
    Wrote 0 [(1928, .lit 0), (1936, .lit 0), (1944, .lit 0), (1952, .lit 0), (1960, .lit 0),
      (1968, .lit 0), (1976, .lit 0), (1984, .lit 0), (1992, .lit 0), (2000, .lit 0), (2008, .lit 0),
      (2016, .lit 0)] (after b9 (fS 88)) ∧
    (after b9 (fS 88)).reg .rdi = some (.load 0 120 8) ∧ (after b9 (fS 88)).reg .rsi = some (.ptr 0 1928) ∧
    (after b9 (fS 88)).reg .rdx = some (.lit 4) ∧ (after b9 (fS 88)).reg .rbx = some (.ptr 0 1928) ∧
    (after b9 (fS 88)).reg .r13 = some (.load 0 120 8) ∧
    Keeps [.rbp, .r12, .r14, .r15] (after b9 (fS 88)) := by decide +kernel

/-- The slot point's zeroing misses the depth, the saved pointers and the stored side layouts. -/
public theorem keep_b9 : ((after b9 (fS 88)).mem.all fun w ↦ w.r != 0 ||
    ([(88, 128), (232, 240), (4264, 6928)] : List (Nat × Nat)).all
      (fun p ↦ decide (w.off + w.n ≤ p.1) || decide (p.2 ≤ w.off))) = true := by
  decide +kernel

public theorem exit_b10 : exec b10 setS = some (after b10 setS, .call NativeRustcVmX64.Vm.Memset.entryLabel) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 : Mid 80 (after b10 setS) ∧ W0 80 88 (after b10 setS) ∧
    (after b10 setS).reg .rdi = some (.ptr 0 3880) ∧ (after b10 setS).reg .rsi = some (.lit 0) ∧
    (after b10 setS).reg .rdx = some (.lit 384) ∧ (after b10 setS).reg .r12 = some (.ptr 0 3880) ∧
    Keeps [.rbx, .rbp, .r13, .r14, .r15] (after b10 setS) := by decide +kernel

public theorem exit_b11 : exec b11 (fS 88) =
    some (after b11 (fS 88), .call NativeRustcVmX64.Vm.EqKernel.entryLabel) :=
  run_b11.trans (by rw [after_eq run_b11])
public theorem ok_b11 : Mid 80 (after b11 (fS 88)) ∧ W0 80 88 (after b11 (fS 88)) ∧
    (after b11 (fS 88)).reg .rdi = some (.reg .rbx) ∧ (after b11 (fS 88)).reg .rsi = some (.lit 4) ∧
    (after b11 (fS 88)).reg .rdx = some (.reg .r12) ∧ (after b11 (fS 88)).reg .rcx = some (.lit 16) ∧
    Keeps cs (after b11 (fS 88)) := by decide +kernel

public theorem exit_b12 : exec b12 (fS 88) = some (after b12 (fS 88), .cond al1Z lF) :=
  run_b12.trans (by rw [after_eq run_b12]; rfl)
public theorem ok_b12 : TestOk (after b12 (fS 88)) := by decide +kernel

public theorem exit_b13 : exec b13 (fS 88) =
    some (after b13 (fS 88), .call NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) :=
  run_b13.trans (by rw [after_eq run_b13])
public theorem ok_b13 : Mid 80 (after b13 (fS 88)) ∧ W0 80 88 (after b13 (fS 88)) ∧
    (after b13 (fS 88)).reg .rdi = some (.ptr 0 2096) ∧ (after b13 (fS 88)).reg .rsi = some (.reg .r13) ∧
    Keeps cs (after b13 (fS 88)) := by decide +kernel

public theorem exit_b14 : exec b14 copyS = some (pointCopy.out, .call NativeRustcVmX64.Vm.Memcpy.entryLabel) :=
  pointCopy.run
public theorem ok_b14 : Mid 80 pointCopy.out ∧ W0 80 1928 pointCopy.out ∧
    pointCopy.out.reg .rdi = some (.ptr 0 2368) ∧ pointCopy.out.reg .rsi = some (.ptr 0 416) ∧
    pointCopy.out.reg .rdx = some (.lit 1512) ∧ pointCopy.out.reg .r12 = some (.ptr 0 2368) ∧
    Keeps [.rbx, .rbp, .r13, .r14, .r15] pointCopy.out := by decide +kernel

/-- Point initialization misses the depth, the saved pointers and the stored side layouts. -/
public theorem keep_b14 : (pointCopy.out.mem.all fun w ↦ w.r != 0 ||
    ([(88, 128), (232, 240), (4264, 6928)] : List (Nat × Nat)).all
      (fun p ↦ decide (w.off + w.n ≤ p.1) || decide (p.2 ≤ w.off))) = true := by
  decide +kernel

public theorem exit_b15 : exec b15 (fS 88) =
    some (after b15 (fS 88), .call NativeRustcVmX64.Vm.VerifyGkrGrandProducts.entryLabel) :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem ok_b15 : Mid 80 (after b15 (fS 88)) ∧ W0 80 2368 (after b15 (fS 88)) ∧
    (after b15 (fS 88)).reg .rdi = some (.ptr 0 416) ∧ (after b15 (fS 88)).reg .rsi = some (.reg .r13) ∧
    (after b15 (fS 88)).reg .rdx = some (.load 0 88 8) ∧ (after b15 (fS 88)).reg .rcx = some (.ptr 0 2288) ∧
    Keeps cs (after b15 (fS 88)) := by decide +kernel

public theorem exit_b16 : exec b16 (fS 88) = some (after b16 (fS 88), .cond (tag8 416) lF) :=
  run_b16.trans (by rw [after_eq run_b16]; rfl)
public theorem ok_b16 : TestOk (after b16 (fS 88)) := by decide +kernel

public theorem exit_b17 : exec b17 (fS 88) = some (after b17 (fS 88), .cond (.not (wordZ 424)) label_8) :=
  run_b17.trans (by rw [after_eq run_b17]; rfl)
public theorem ok_b17 : TestOk (after b17 (fS 88)) := by decide +kernel

public theorem exit_b18 : exec b18 (fS 88) = some (after b18 (fS 88), .cond (.not (wordZ 432)) label_8) :=
  run_b18.trans (by rw [after_eq run_b18]; rfl)
public theorem ok_b18 : TestOk (after b18 (fS 88)) := by decide +kernel

public theorem exit_b19 : exec b19 (fS 88) = some (after b19 (fS 88), .cond (wordZ 440) lF) :=
  run_b19.trans (by rw [after_eq run_b19]; rfl)
public theorem ok_b19 : TestOk (after b19 (fS 88)) := by decide +kernel

public theorem exit_b62 : exec b62 (fS 88) = some (after b62 (fS 88), .fall) :=
  run_b62.trans (by rw [after_eq run_b62])
public theorem ok_b62 : Mid 88 (after b62 (fS 88)) ∧ (after b62 (fS 88)).mem = [] ∧
    (after b62 (fS 88)).reg .rax = some (.lit 0) ∧ Keeps cs (after b62 (fS 88)) := by decide +kernel

public theorem exit_b63 : exec b63 (fS 88) = some (after b63 (fS 88), .ret (.load 0 6976 8)) :=
  run_b63.trans (by rw [after_eq run_b63])
public theorem ok_b63 : EpiOk 6976 slots (after b63 (fS 88)) = true ∧
    (after b63 (fS 88)).mem = [] ∧ Keeps [.rax] (after b63 (fS 88)) := by decide +kernel

end NativeRustcVmX64.Bus.VerifyBusBalance
