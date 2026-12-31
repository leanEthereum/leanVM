module

public import NativeRustcVmX64.Sumcheck.Common
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain
public import Bridge.NativeRustcVmX64.Code.Vm.PolyEval.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SpongeWSqueeze.Names
public import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateSumcheckRoundPoly.Names
public meta import Bridge.NativeRustcVmX64.Code.Vm.SumcheckOfSumcheckPlain
public meta import NativeRustcVmX64.Sumcheck.Common

/-!
# `sumcheck` with `sumcheck_plain`'s closure: its blocks, run by the symbolic executor (x86-64)

Region 0 is the frame (the call return address at `0`, spills of `out`, claim, byte end and
slots at `8`–`32`, equality or challenge at `40`, message at `72`, pushed registers from `192`),
with the entry return address. The `b5` template adds the current challenge's 24-byte slot.
The successful exit reads the claim (region 2) and writes the result (region 1); the failure
exit only needs the result.
-/

namespace NativeRustcVmX64.Sumcheck.Plain

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain
open NativeRustcVmX64.Transcript NativeRustcVmX64.Sumcheck

@[expose] public section

/-- The frame's slots: the pushed registers. -/
def slots : Slots := [(232, .rbp), (224, .r15), (216, .r14), (208, .r13), (200, .r12), (192, .rbx)]

/-- At the entry, the frame is not yet allocated. -/
def entryS : SState := init [248] [(.rsp, .ptr 0 240)]

/-- In the body. -/
def bodyS : SState := init [248] [(.rsp, .ptr 0 8)]

/-- The frame and the current slot, reached through RBX in `b5`. -/
def slotS : SState := init [248, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

/-- The result address is spilled at `8`; on success RBP holds the claim address. -/
def outS : SState := init [248, 32, 24] [(.rsp, .ptr 0 8), (.rbp, .ptr 2 0)]
  (aliases := [(.load 0 8 8, 1, 0)])

def failS : SState := init [248, 32] [(.rsp, .ptr 0 8)] (aliases := [(.load 0 8 8, 1, 0)])

/-- `b0`'s exit: no slot. -/
def c0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .r9) (.reg .r9)) (.lit 0)

/-- `test %al, %al`, zero. -/
def cAl : SBool := .cmp .eq .W8 (.bin .and .W8 (.reg .rax) (.reg .rax)) (.lit 0)

/-- `b6`'s exit: another round. -/
def c6 : SBool := .not (.cmp .eq .W64 (.load 0 24 8) (.bin .add .W64 (.lit 24) (.reg .r15)))

/-- The byte length of the challenge slice, computed as three times eight times its size. -/
def endBytes : Sym :=
  let off := Sym.bin .shl .W64 (.reg .r9) (.lit 3)
  .bin .add .W64 off (.bin .mul .W64 off (.lit 2))

/-- `b4`'s slot pointer, from the spilled slice address and current byte index. -/
def slotPtr : Sym := .bin .add .W64 (.load 0 32 8) (.reg .r15)

/-- What a block keeps: the given registers' atoms. -/
def Keeps (S : SState) (rs : List Reg64) : Bool := rs.all fun r ↦ S.reg r == some (.reg r)

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (after b0 entryS)
sym_block run_b2 := exec b2 bodyS
sym_block run_b3 := exec b3 bodyS
sym_block run_b4 := exec b4 bodyS
sym_block run_b5 := exec b5 slotS
sym_block run_b6 := exec b6 bodyS
sym_block run_b7 := exec b7 outS
sym_block run_b8 := exec b8 failS
sym_block run_b9a := exec b9 (after b7 outS)
sym_block run_b9b := exec b9 (after b8 failS)

public theorem exit_b0 : exec b0 entryS =
    some (after b0 entryS, .cond c0 NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.label_5) :=
  run_b0.trans (by rw [after_eq run_b0]; rfl)
public theorem ok_b0 : ProOk 240 8 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0) ∧ WordW 0 8 (.reg .rdi) (after b0 entryS) ∧
    (after b0 entryS).reg .rbp = some (.reg .rdx) := by
  decide +kernel
public theorem exit_b1 : exec b1 (after b0 entryS) = some (after b1 (after b0 entryS), .fall) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : ProOk 240 8 slots (after b1 (after b0 entryS)) = true ∧
    (∀ w ∈ (after b1 (after b0 entryS)).mem, w.r = 0) ∧
    WordW 0 8 (.reg .rdi) (after b1 (after b0 entryS)) ∧
    WordW 0 16 (.reg .rdx) (after b1 (after b0 entryS)) ∧
    WordW 0 24 endBytes (after b1 (after b0 entryS)) ∧
    WordW 0 32 (.reg .r8) (after b1 (after b0 entryS)) ∧
    (after b1 (after b0 entryS)).reg .rbx = some (.ptr 0 72) ∧
    (after b1 (after b0 entryS)).reg .rbp = some (.reg .rdx) ∧
    (after b1 (after b0 entryS)).reg .r12 = some (.reg .rcx) ∧
    (after b1 (after b0 entryS)).reg .r13 = some (.reg .rsi) ∧
    (after b1 (after b0 entryS)).reg .r15 = some (.lit 0) := by
  decide +kernel

public theorem exit_b2 : exec b2 bodyS = some (after b2 bodyS,
    .call NativeRustcVmX64.Vm.TStateSumcheckRoundPoly.entryLabel) :=
  run_b2.trans (by rw [after_eq run_b2])
public theorem ok_b2 : MidOk 240 0 slots (after b2 bodyS) = true ∧
    (∀ w ∈ (after b2 bodyS).mem, w.r = 0 ∧ (w.off + w.n ≤ 8 ∨ 40 ≤ w.off ∧ w.off + w.n ≤ 48)) ∧
    WordW 0 40 (.lit 0) (after b2 bodyS) ∧
    (after b2 bodyS).reg .rdi = some (.reg .r13) ∧ (after b2 bodyS).reg .rsi = some (.reg .r12) ∧
    (after b2 bodyS).reg .rdx = some (.reg .rbp) ∧ (after b2 bodyS).reg .rcx = some (.ptr 0 40) ∧
    (after b2 bodyS).reg .r8 = some (.reg .rbx) ∧
    Keeps (after b2 bodyS) [.rbx, .rbp, .r12, .r13, .r15] = true := by
  decide +kernel
public theorem exit_b3 : exec b3 bodyS =
    some (after b3 bodyS, .cond cAl NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.label_3) :=
  run_b3.trans (by rw [after_eq run_b3]; rfl)
public theorem ok_b3 : MidOk 240 8 slots (after b3 bodyS) = true ∧ (after b3 bodyS).mem = [] ∧
    Keeps (after b3 bodyS) [.rbx, .rbp, .r12, .r13, .r15] = true := by
  decide +kernel
public theorem exit_b4 : exec b4 bodyS = some (after b4 bodyS,
    .call NativeRustcVmX64.Vm.SpongeWSqueeze.entryLabel) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : MidOk 240 0 slots (after b4 bodyS) = true ∧
    (∀ w ∈ (after b4 bodyS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b4 bodyS).reg .rdi = some (.ptr 0 40) ∧
    (after b4 bodyS).reg .rsi = some (.reg .r13) ∧
    (after b4 bodyS).reg .rbx = some slotPtr ∧
    (after b4 bodyS).reg .r14 = some (.ptr 0 40) ∧
    (after b4 bodyS).reg .rbp = some (.reg .r12) ∧
    (after b4 bodyS).reg .r12 = some (.reg .rbx) ∧
    Keeps (after b4 bodyS) [.r13, .r15] = true := by
  decide +kernel
public theorem exit_b5 : exec b5 slotS = some (after b5 slotS,
    .call NativeRustcVmX64.Vm.PolyEval.entryLabel) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : MidOk 240 0 slots (after b5 slotS) = true ∧
    (∀ w ∈ (after b5 slotS).mem, (w.r = 0 ∧ w.off + w.n ≤ 8) ∨ (w.r = 1 ∧ w.off + w.n ≤ 24)) ∧
    WordW 1 0 (.load 0 40 8) (after b5 slotS) ∧ WordW 1 8 (.load 0 48 8) (after b5 slotS) ∧
    WordW 1 16 (.load 0 56 8) (after b5 slotS) ∧
    (after b5 slotS).reg .rdi = some (.load 0 16 8) ∧ (after b5 slotS).reg .rsi = some (.reg .r12) ∧
    (after b5 slotS).reg .rdx = some (.reg .rbp) ∧ (after b5 slotS).reg .rcx = some (.reg .r14) ∧
    (after b5 slotS).reg .rbx = some (.reg .r12) ∧ (after b5 slotS).reg .rbp = some (.load 0 16 8) ∧
    (after b5 slotS).reg .r12 = some (.reg .rbp) ∧
    Keeps (after b5 slotS) [.r13, .r15] = true := by
  decide +kernel
public theorem exit_b6 : exec b6 bodyS =
    some (after b6 bodyS, .cond c6 NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.label_2) :=
  run_b6.trans (by rw [after_eq run_b6]; rfl)
public theorem ok_b6 : MidOk 240 8 slots (after b6 bodyS) = true ∧ (after b6 bodyS).mem = [] ∧
    (after b6 bodyS).reg .r15 = some (.bin .add .W64 (.lit 24) (.reg .r15)) ∧
    Keeps (after b6 bodyS) [.rbx, .rbp, .r12, .r13] = true := by
  decide +kernel

public theorem exit_b7 : exec b7 outS = some (after b7 outS, .jump NativeRustcVmX64.Vm.SumcheckOfSumcheckPlain.label_6) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem exit_b9a : exec b9 (after b7 outS) =
    some (after b9 (after b7 outS), .ret (.load 0 240 8)) :=
  run_b9a.trans (by rw [after_eq run_b9a])
public theorem ok_b9a : EpiOk 240 slots (after b9 (after b7 outS)) = true ∧
    (∀ w ∈ (after b9 (after b7 outS)).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    WordW 1 0 (.lit 1) (after b9 (after b7 outS)) ∧
    WordW 1 8 (.load 2 0 8) (after b9 (after b7 outS)) ∧
    WordW 1 16 (.load 2 8 8) (after b9 (after b7 outS)) ∧
    WordW 1 24 (.load 2 16 8) (after b9 (after b7 outS)) := by
  decide +kernel
public theorem exit_b8 : exec b8 failS = some (after b8 failS, .fall) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem exit_b9b : exec b9 (after b8 failS) =
    some (after b9 (after b8 failS), .ret (.load 0 240 8)) :=
  run_b9b.trans (by rw [after_eq run_b9b])
public theorem ok_b9b : EpiOk 240 slots (after b9 (after b8 failS)) = true ∧
    (∀ w ∈ (after b9 (after b8 failS)).mem, w.r = 1 ∧ w.off + w.n ≤ 32) ∧
    WordW 1 0 (.lit 0) (after b9 (after b8 failS)) := by
  decide +kernel

end NativeRustcVmX64.Sumcheck.Plain
