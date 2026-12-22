module

public import NativeRustcVmX64.Tables.TableTerms.Body
public import NativeRustcVmX64.Field.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.ReadAnnouncedSizes
public import Bridge.NativeRustcVmX64.Code.Vm.BuildLayout.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ReadAnnouncedSizes.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.ReadAnnouncedSizes
public meta import NativeRustcVmX64.Tables.TableTerms.Body
public meta import NativeRustcVmX64.Field.Frame

/-! Symbolic blocks of `read_announced_sizes`. The return address of a call is at frame offset 0,
rows at 8, the eight cubic scalars at 56, and saved registers at 248. -/

namespace NativeRustcVmX64.Layout.ReadAnnouncedSizes

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ReadAnnouncedSizes
open NativeRustcVmX64.Transcript NativeRustcVmX64.Tables.Body

@[expose] public section

def slots : Slots := [(280, .r15), (272, .r14), (264, .r13), (256, .r12), (248, .rbx)]
def entryS : SState :=
  (init [296, 8] [(.rsp, .ptr 0 288)] [] [] [(.label "memset@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memset")
abbrev frS : SState := NativeRustcVmX64.Field.midS 288
def layS : SState := init [296, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .rbx, 1, 0)]
def cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)
def cnz (o : Nat) : SBool :=
  (SBool.cmp .eq .W64 (.bin .or .W64 (.load 0 (o + 8) 8) (.load 0 o 8)) (.lit 0)).not
def r11S : Sym := .bin .add .W64 (.load 0 224 8) (.lit 18446744073709551615)
def c11 : SBool := (SBool.cmp .ult .W64 r11S (.lit 3)).not.and (SBool.cmp .eq .W64 r11S (.lit 3)).not
def b16d : List Directive := b16.drop 1
abbrev OkC (S : SState) : Prop :=
  MidOk 288 8 slots S = true ∧ S.mem = [] ∧ Keeps S [.rbx, .r15] = true
def ax14 : Sym := .bin .merge .W8 (.lit 0)
  (.ite (.cmp .ult .W64 (.bin .add .W64 (.lit 18446744073709551600) (.load 1 16 8)) (.lit 15))
    (.lit 1) (.lit 0))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 frS
sym_block run_b2 := exec b2 frS
sym_block run_b3 := exec b3 frS
sym_block run_b4 := exec b4 frS
sym_block run_b5 := exec b5 frS
sym_block run_b6 := exec b6 frS
sym_block run_b7 := exec b7 frS
sym_block run_b8 := exec b8 frS
sym_block run_b9 := exec b9 frS
sym_block run_b10 := exec b10 frS
sym_block run_b11 := exec b11 frS
sym_block run_b12 := exec b12 frS
sym_block run_b13 := exec b13 frS
sym_block run_b14 := exec b14 layS
sym_block run_b15 := exec b15 frS
sym_block run_b16 := exec b16 frS
sym_block run_b17 := exec b17 frS
sym_block run_b16d := exec b16d frS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .call "memset") :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 288 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0) ∧
    (after b0 entryS).reg .rdi = some (.ptr 0 56) ∧ (after b0 entryS).reg .rdx = some (.lit 192) ∧
    (after b0 entryS).reg .r12 = some (.reg .rdi) ∧ (after b0 entryS).reg .r13 = some (.ptr 0 56) ∧
    (after b0 entryS).reg .rbx = some (.reg .rdx) ∧ (after b0 entryS).reg .r15 = some (.reg .rsi) ∧
    (after b0 entryS).reg .r14 = some (.lit 0) := by decide +kernel
public theorem exit_b1 : exec b1 frS = some (after b1 frS, .call NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : MidOk 288 0 slots (after b1 frS) = true ∧ WrOk (after b1 frS) [] = true ∧
    (∀ w ∈ (after b1 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b1 frS).reg .rdi = some (.reg .r12) ∧ (after b1 frS).reg .rsi = some (.reg .r13) ∧
    (after b1 frS).reg .rdx = some (.lit 8) ∧ Keeps (after b1 frS) [.rbx, .r14, .r15] = true := by decide +kernel
public theorem exit_b2 : exec b2 frS = some (after b2 frS, .cond cAl label_14) :=
  run_b2.trans (by rw [after_eq run_b2]; rfl)
public theorem ok_b2 : MidOk 288 8 slots (after b2 frS) = true ∧ (after b2 frS).mem = [] ∧
    Keeps (after b2 frS) [.rbx, .r14, .r15] = true := by decide +kernel
public theorem exit_b3 : exec b3 frS = some (after b3 frS, .cond (cnz 64) label_13) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)
public theorem exit_b4 : exec b4 frS = some (after b4 frS, .cond (cnz 88) label_13) :=
  run_b4.trans (by rw [after_eq run_b4]; rfl)
public theorem exit_b5 : exec b5 frS = some (after b5 frS, .cond (cnz 112) label_13) :=
  run_b5.trans (by rw [after_eq run_b5]; rfl)
public theorem exit_b6 : exec b6 frS = some (after b6 frS, .cond (cnz 136) label_13) :=
  run_b6.trans (by rw [after_eq run_b6]; rfl)
public theorem exit_b7 : exec b7 frS = some (after b7 frS, .cond (cnz 160) label_13) :=
  run_b7.trans (by rw [after_eq run_b7]; rfl)
public theorem exit_b8 : exec b8 frS = some (after b8 frS, .cond (cnz 184) label_13) :=
  run_b8.trans (by rw [after_eq run_b8]; rfl)
public theorem exit_b9 : exec b9 frS = some (after b9 frS, .cond (cnz 208) label_13) :=
  run_b9.trans (by rw [after_eq run_b9]; rfl)
public theorem exit_b10 : exec b10 frS = some (after b10 frS, .cond (cnz 232) label_13) :=
  run_b10.trans (by rw [after_eq run_b10]; rfl)
public theorem ok_b3_b10 : OkC (after b3 frS) ∧
    OkC (after b4 frS) ∧
    OkC (after b5 frS) ∧
    OkC (after b6 frS) ∧
    OkC (after b7 frS) ∧
    OkC (after b8 frS) ∧
    OkC (after b9 frS) ∧
    OkC (after b10 frS) := by decide +kernel
public theorem exit_b11 : exec b11 frS = some (after b11 frS, .cond c11 label_17) :=
  run_b11.trans (by rw [after_eq run_b11]; rfl)
public theorem ok_b11 : MidOk 288 8 slots (after b11 frS) = true ∧ WrOk (after b11 frS) [] = true ∧
    (∀ w ∈ (after b11 frS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 56) ∧
    (∀ t < 6, ∀ i < 8, findWrite 0 (8 + 8 * t + i) (after b11 frS).mem =
      some (.load 0 (80 + 24 * t) 8, i)) ∧
    (after b11 frS).reg .r12 = some (.load 0 224 8) ∧ (after b11 frS).reg .rsi = some (.load 0 56 8) ∧
    Keeps (after b11 frS) [.rbx, .r15] = true := by decide +kernel
public theorem exit_b12 : exec b12 frS = some (after b12 frS, .call NativeRustcVmX64.Vm.BuildLayout.entryLabel) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem ok_b12 : MidOk 288 0 slots (after b12 frS) = true ∧ WrOk (after b12 frS) [] = true ∧
    (∀ w ∈ (after b12 frS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b12 frS).reg .rdx = some (.ptr 0 8) ∧ (after b12 frS).reg .rdi = some (.reg .r15) ∧
    (after b12 frS).reg .rcx = some (.reg .rbx) ∧ Keeps (after b12 frS) [.rsi, .rbx, .r12] = true := by decide +kernel
public theorem exit_b13 : exec b13 frS = some (after b13 frS, .cond cAl label_17) :=
  run_b13.trans (by rw [after_eq run_b13]; rfl)
public theorem ok_b13 : MidOk 288 8 slots (after b13 frS) = true ∧ (after b13 frS).mem = [] ∧
    Keeps (after b13 frS) [.rbx, .r12] = true := by decide +kernel
public theorem exit_b14 : exec b14 layS = some (after b14 layS, .jump label_15) :=
  run_b14.trans (by rw [after_eq run_b14])
public theorem ok_b14 : MidOk 288 8 slots (after b14 layS) = true ∧ (after b14 layS).mem = [] ∧
    (after b14 layS).reg .r14 = some ax14 ∧ Keeps (after b14 layS) [.r12] = true := by decide +kernel
public theorem exit_b15 : exec b15 frS = some (after b15 frS, .fall) :=
  run_b15.trans (by rw [after_eq run_b15])
public theorem ok_b15 : MidOk 288 8 slots (after b15 frS) = true ∧ (after b15 frS).mem = [] ∧
    (after b15 frS).reg .r14 = some (.lit 0) := by decide +kernel
public theorem exit_b16 : exec b16 frS = some (after b16 frS, .ret (.load 0 288 8)) :=
  run_b16.trans (by rw [after_eq run_b16])
public theorem ok_b16 : EpiOk 288 slots (after b16 frS) = true ∧ (after b16 frS).mem = [] ∧
    (after b16 frS).reg .rax = some (.reg .r14) ∧ (after b16 frS).reg .rdx = some (.reg .r12) := by decide +kernel
public theorem exit_b16d : exec b16d frS = some (after b16d frS, .ret (.load 0 288 8)) :=
  run_b16d.trans (by rw [after_eq run_b16d])
public theorem ok_b16d : EpiOk 288 slots (after b16d frS) = true ∧ (after b16d frS).mem = [] ∧
    (after b16d frS).reg .rax = some (.reg .r14) ∧ (after b16d frS).reg .rdx = some (.reg .r12) := by decide +kernel
public theorem exit_b17 : exec b17 frS = some (after b17 frS, .jump label_15) :=
  run_b17.trans (by rw [after_eq run_b17])
public theorem ok_b17 : MidOk 288 8 slots (after b17 frS) = true ∧ (after b17 frS).mem = [] ∧
    (after b17 frS).reg .r14 = some (.lit 0) := by decide +kernel
public theorem slots_le : ∀ p ∈ slots, p.1 + 8 ≤ 288 := by decide
public theorem slots_cs : ∀ p ∈ slots, calleeSaved p.2 = true := by decide

end NativeRustcVmX64.Layout.ReadAnnouncedSizes
