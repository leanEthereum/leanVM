module

public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.IndexMleFrom
public meta import Bridge.NativeRustcVmX64.Code.Vm.IndexMleFrom
public meta import NativeRustcVmX64.Arrays.Common
public meta import NativeRustcVmX64.Transcript.Frame

namespace NativeRustcVmX64.Arrays.IndexMleFrom

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.IndexMleFrom NativeRustcVmX64.Transcript

@[expose] public section

abbrev F : Nat := 112

def slots : Slots := [(104, .rbp), (96, .r15), (88, .r14), (80, .r13), (72, .r12), (64, .rbx)]

def entryS : SState := init [120, 24] [(.rsp, .ptr 0 112)] [] [] [(.reg .rdi, 1, 0)]
def mid : SState := init [120] [(.rsp, .ptr 0 8)]
def genS : SState := init [120, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .rbx, 1, 0)]
def storeS : SState :=
  init [120, 24, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .r14, 1, 0), (.reg .rbx, 2, 0)]

def regsAre (S : SState) (p : List (Reg64 × Sym)) : Prop :=
  ∀ e ∈ p, S.reg e.1 = some e.2
instance (S : SState) (p : List (Reg64 × Sym)) : Decidable (regsAre S p) := by unfold regsAre; infer_instance

def words (S : SState) (r : Nat) (p : List (Nat × Sym)) : Prop :=
  ∀ e ∈ p, ∀ i < 8, findWrite r (e.1 + i) S.mem = some (e.2, i)
instance (S : SState) (r : Nat) (p : List (Nat × Sym)) : Decidable (words S r p) := by unfold words; infer_instance

def writesLocal (S : SState) (n : Nat) : Prop := ∀ w ∈ S.mem, w.r = 0 ∧ w.off + w.n ≤ n
instance (S : SState) (n : Nat) : Decidable (writesLocal S n) := by unfold writesLocal; infer_instance

def c0PlusOne (r o : Nat) : Sym := .bin .xor .W64 (.load r o 8) (.lit 1)
def leftArg (r o : Nat) : List (Nat × Sym) :=
  [(16, c0PlusOne r o), (24, .load r (o + 8) 8), (32, .load r (o + 16) 8)]
def mulRegs (x : Reg64) : List (Reg64 × Sym) :=
  [(.rdi, .reg .r15), (.rsi, .reg x), (.rdx, .reg .r12), (.rbx, .reg .rbx), (.r14, .reg .r14),
    (.r12, .reg .r12), (.r15, .reg .r15), (.r13, .reg .r13)]
def countBytes : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .rcx) (.lit 3))
  (.bin .mul .W64 (.bin .shl .W64 (.reg .rcx) (.lit 3)) (.lit 2))
def nextCount : Sym := .bin .add .W64 (.lit 18446744073709551592) (.reg .r13)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 genS
sym_block run_b3 := exec b3 mid
sym_block run_b4 := exec b4 storeS
sym_block run_b5 := exec b5 mid
sym_block run_b6 := exec b6 mid
sym_block run_b7 := exec b7 (after b6 mid)
sym_block run_empty := exec b7 (after b0 entryS)

public section

theorem ok_b0 : ∀ w ∈ (after b0 entryS).mem, w.r = 1 ∧ w.off + w.n ≤ 24 := by
  rw [after_eq run_b0]; decide +kernel

theorem ok_one : words (after b0 entryS) 1 [(0, .lit 1), (8, .lit 0), (16, .lit 0)] := by
  rw [after_eq run_b0]; decide +kernel

theorem ok_b1 : ProOk F 8 slots (after b1 (after b0 entryS)) = true ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, (w.r = 0 ∧ w.off + w.n ≤ F) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    regsAre (after b1 (after b0 entryS)) [(.rbx, .reg .rsi), (.r14, .reg .rdi), (.r13, countBytes),
      (.r15, .ptr 0 40), (.r12, .ptr 0 16), (.rdx, .reg .rdx)] := by
  rw [after_eq run_b1]; decide +kernel

theorem ok_b2 : MidOk F 0 slots (after b2 genS) = true ∧ writesLocal (after b2 genS) 40 ∧
    words (after b2 genS) 0 (leftArg 1 0) ∧
    regsAre (after b2 genS) ((.rbp, .bin .add .W64 (.reg .rdx) (.lit 24)) :: mulRegs .rdx) := by
  rw [after_eq run_b2]; decide +kernel

theorem ok_b3 : MidOk F 0 slots (after b3 mid) = true ∧ writesLocal (after b3 mid) 40 ∧
    words (after b3 mid) 0 (leftArg 0 40) ∧ regsAre (after b3 mid) ((.rbp, .reg .rbp) :: mulRegs .r14) := by
  rw [after_eq run_b3]; decide +kernel

theorem ok_b4 : MidOk F 0 slots (after b4 storeS) = true ∧
    (∀ w ∈ (after b4 storeS).mem, w.r = 0 ∧ w.off + w.n ≤ 40 ∨ w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    words (after b4 storeS) 0 [(16, .load 2 0 8), (24, .load 2 8 8), (32, .load 2 16 8)] ∧
    words (after b4 storeS) 1 [(0, .load 0 40 8), (8, .load 0 48 8), (16, .load 0 56 8)] ∧
    regsAre (after b4 storeS) [(.rdi, .reg .rbx), (.rsi, .reg .r12), (.rbx, .reg .rbx),
      (.r14, .reg .r14), (.rbp, .reg .rbp), (.r12, .reg .r12), (.r15, .reg .r15), (.r13, .reg .r13)] := by
  rw [after_eq run_b4]; decide +kernel

theorem ok_b5 : MidOk F 8 slots (after b5 mid) = true ∧ (after b5 mid).mem = [] ∧
    regsAre (after b5 mid) [(.rdx, .reg .rbp), (.r13, nextCount), (.rbx, .reg .rbx),
      (.r12, .reg .r12), (.r14, .reg .r14), (.r15, .reg .r15)] := by
  rw [after_eq run_b5]; decide +kernel

theorem exit_b0 : exec b0 entryS = some (after b0 entryS,
    .cond (.cmp .eq .W64 (.bin .and .W64 (.reg .rcx) (.reg .rcx)) (.lit 0)) label_4) :=
  run_b0.trans (by rw [after_eq run_b0])

theorem exit_b5 : exec b5 mid = some (after b5 mid, .cond (.not (.cmp .eq .W64 nextCount (.lit 0))) label_2) :=
  run_b5.trans (by rw [after_eq run_b5]; rfl)

theorem exit_b7 : exec b7 (after b6 mid) = some (after b7 (after b6 mid), .ret (.load 0 112 8)) :=
  run_b7.trans (by rw [after_eq run_b7])

theorem exit_empty : exec b7 (after b0 entryS) = some (after b7 (after b0 entryS), .ret (.load 0 112 8)) :=
  run_empty.trans (by rw [after_eq run_empty])

theorem ok_ret : EpiOk F slots (after b7 (after b6 mid)) = true ∧ (after b7 (after b6 mid)).mem = [] := by
  rw [after_eq run_b7]; decide +kernel

theorem ok_empty : (after b7 (after b0 entryS)).reg .rsp = some (.ptr 0 120) ∧
    (after b7 (after b0 entryS)).mem = (after b0 entryS).mem ∧
    keepsOthers [] (after b7 (after b0 entryS)) = true := by
  rw [after_eq run_empty, after_eq run_b0]; decide +kernel

end

end NativeRustcVmX64.Arrays.IndexMleFrom
