module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.TranscriptInsD
public import NativeRustcVmX64.Code.Vm.TranscriptInsD.Names
public meta import NativeRustcVmX64.Code.Vm.TranscriptInsD
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `ins_d`'s blocks, run by the symbolic executor (x86-64)

Region 0 the 48-byte frame (RBP to RBX pushed at offsets `40` to `0`) and the return address.
rustc indexes the `QUERY_CAP` words modulo `230` by a reciprocal multiplication by R9 = `M`
(`q230 x`, the quotient `x / 230`, `mod230`); region 1, where a block reads or writes the words, is
the words it touches, at the address its index computation gives (the aliases):

- `entryS` at `b0` (the prologue; R8 = `0`, RCX = `x`; `n = 0`?);
- `regS`, registers only: `b1` (alignment), `b3` (the next index), `b4`, `b6` (`min n 229`), `b7`
  (the parity of the words to move), `b9`, `b10` (the shift's registers), `b13` (the epilogue);
- `scanS` at `b2` (word `R8` against `x`), and `b5` after it (equal?);
- `oddS` at `b8` (word `R11` from word `R11 - 1`);
- `shiftS` at `b11` (words `j`, `j - 1` from `j - 1`, `j - 2`, `j` = `R10 + R13`);
- `endS` at `b12` (word `R8` set to `x`, the count advanced).
-/

namespace NativeRustcVmX64.Sumcheck.InsD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.TranscriptInsD
open NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots := [(40, .rbp), (32, .r15), (24, .r14), (16, .r13), (8, .r12), (0, .rbx)]

/-- The reciprocal of `230` rustc multiplies by. -/
def magic : Nat := 2566503523298720225

/-- `x / 230`, as rustc computes it with R9 = `magic`. -/
def q230 (x : Sym) : Sym :=
  .bin .shr .W64 (.bin .mulhi .W64 (.bin .shr .W64 x (.lit 1)) (.reg .r9)) (.lit 4)

/-- `-1840 · (x / 230)`. -/
def neg1840 (x : Sym) : Sym := .bin .mul .W64 (q230 x) (.lit 18446744073709549776)

/-- `x mod 230`, in 32 bits. -/
def mod230 (x : Sym) : Sym := .bin .sub .W32 x (.bin .mul .W32 (q230 x) (.lit 230))

/-- `b + 8 · R13`. -/
def w8 (b : Sym) : Sym := .bin .add .W64 b (.bin .mul .W64 (.reg .r13) (.lit 8))

/-- `R11 - 1`. -/
def r11m1 : Sym := .bin .add .W64 (.reg .r11) (.lit 18446744073709551615)

/-- `RDI + 8 · R10`. -/
def topAddr : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r10) (.lit 8))

/-- Word `R8`'s address, as `b2` computes it. -/
def scanAddr : Sym := .bin .add .W64 (.bin .add .W64 (.reg .rdi) (neg1840 (.reg .r8)))
  (.bin .mul .W64 (.reg .r8) (.lit 8))

/-- Word `R11 - 1`'s address, as `b8` computes it. -/
def oddLoad : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64
  (.bin .sub .W32 (.un .trunc .W32 r11m1) (.bin .mul .W32 (q230 r11m1) (.lit 230))) (.lit 8))

/-- Word `R11`'s address. -/
def oddStore : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (.reg .r11) (.lit 8))

/-- Word `R12 + R13`'s base (`j - 1`). -/
def k1 : Sym := .bin .add .W64 (.reg .r15) (neg1840 (.reg .r12))
/-- Word `RBP + R13`'s base (`j`). -/
def k2 : Sym := .bin .add .W64 topAddr (neg1840 (.reg .rbp))
/-- Word `RBX + R13`'s base (`j - 2`). -/
def k3 : Sym := .bin .add .W64 (.bin .add .W64 (.lit 18446744073709551600) topAddr)
  (neg1840 (.reg .rbx))

/-- Word `R8`'s address, as `b12` computes it. -/
def endAddr : Sym := .bin .add .W64 (.reg .rdi) (.bin .mul .W64 (mod230 (.reg .r8)) (.lit 8))

def entryS : SState := init [56] [(.rsp, .ptr 0 48)]
def regS : SState := init [56] [(.rsp, .ptr 0 0)]
def scanS : SState := init [56, 8] [(.rsp, .ptr 0 0)] (aliases := [(scanAddr, (1, 0))])
def oddS : SState :=
  init [56, 16] [(.rsp, .ptr 0 0)] (aliases := [(oddLoad, (1, 0)), (oddStore, (1, 8))])
def shiftS : SState := init [56, 24] [(.rsp, .ptr 0 0)]
  (aliases := [(w8 k1, (1, 8)), (w8 k2, (1, 16)), (w8 k3, (1, 0))])
def endS : SState := init [56, 8] [(.rsp, .ptr 0 0)] (aliases := [(endAddr, (1, 0))])

/-- `min n 229`. -/
def min229 : Sym :=
  .ite (SBool.cmp .ult .W64 (.reg .rsi) (.lit 229)) (.reg .rsi) (.lit 229)

/-- `R10 + R13 - 2`, the loop's next `j`. -/
def jNext : Sym := .bin .add .W64 (.lit 18446744073709551614) (.bin .add .W64 (.reg .r10) (.reg .r13))

/-- `b2`'s state, `b5`'s start. -/
def S2 : SState := after b2 scanS

/-- What a block of registers only keeps: the frame, and the registers outside `rs`. -/
def RegsOk (S S' : SState) (rs : List Reg64) : Prop :=
  MidOk 48 0 slots S' = true ∧ S'.mem = [] ∧
    ∀ r ∈ allRegs, rs.contains r = false → S'.reg r = S.reg r

instance (S S' : SState) (rs : List Reg64) : Decidable (RegsOk S S' rs) := by
  unfold RegsOk; infer_instance

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regS
sym_block run_b2 := exec b2 scanS
sym_block run_b3 := exec b3 regS
sym_block run_b4 := exec b4 regS
sym_block run_b5 := exec b5 S2
sym_block run_b6 := exec b6 regS
sym_block run_b7 := exec b7 regS
sym_block run_b8 := exec b8 oddS
sym_block run_b9 := exec b9 regS
sym_block run_b10 := exec b10 regS
sym_block run_b11 := exec b11 shiftS
sym_block run_b12 := exec b12 endS
sym_block run_b13 := exec b13 regS

public theorem exit_b0 : exec b0 entryS = some (after b0 entryS, .cond
    (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rsi) (.reg .rsi)) (.lit 0))
    NativeRustcVmX64.Vm.TranscriptInsD.label_1) :=
  run_b0.trans (by rw [after_eq run_b0])
public theorem ok_b0 : ProOk 48 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 48) ∧
    (after b0 entryS).reg .rcx = some (.reg .rdx) ∧ (after b0 entryS).reg .r8 = some (.lit 0) ∧
    (after b0 entryS).reg .r9 = some (.lit magic) ∧ (after b0 entryS).reg .rdi = some (.reg .rdi) ∧
    (after b0 entryS).reg .rsi = some (.reg .rsi) := by
  decide +kernel
public theorem exit_b1 : exec b1 regS = some (after b1 regS, .fall) :=
  run_b1.trans (by rw [after_eq run_b1])
public theorem ok_b1 : RegsOk regS (after b1 regS) [] := by decide +kernel
public theorem exit_b2 : exec b2 scanS = some (S2, .cond
    (SBool.cmp .ult .W64 (.load 1 0 8) (.reg .rcx)).not NativeRustcVmX64.Vm.TranscriptInsD.label_11) :=
  run_b2.trans (by rw [show S2 = _ from after_eq run_b2])
public theorem ok_b2 : MidOk 48 0 slots S2 = true ∧ S2.mem = [] ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rdx → S2.reg r = scanS.reg r := by
  decide +kernel
public theorem exit_b3 : exec b3 regS = some (after b3 regS, .cond
    (SBool.cmp .eq .W64 (.reg .rsi) (.bin .add .W64 (.reg .r8) (.lit 1))).not
    NativeRustcVmX64.Vm.TranscriptInsD.label_7) :=
  run_b3.trans (by rw [after_eq run_b3])
public theorem ok_b3 : RegsOk regS (after b3 regS) [.r8] ∧
    (after b3 regS).reg .r8 = some (.bin .add .W64 (.reg .r8) (.lit 1)) := by
  decide +kernel
public theorem exit_b4 : exec b4 regS = some (after b4 regS,
    .jump NativeRustcVmX64.Vm.TranscriptInsD.label_10) :=
  run_b4.trans (by rw [after_eq run_b4])
public theorem ok_b4 : RegsOk regS (after b4 regS) [.r8] ∧
    (after b4 regS).reg .r8 = some (.reg .rsi) := by
  decide +kernel
public theorem exit_b5 : exec b5 S2 = some (after b5 S2, .cond
    (SBool.cmp .eq .W64 (.load 1 0 8) (.reg .rcx)) NativeRustcVmX64.Vm.TranscriptInsD.label_12) :=
  run_b5.trans (by rw [after_eq run_b5])
public theorem ok_b5 : MidOk 48 0 slots (after b5 S2) = true ∧ (after b5 S2).mem = [] ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rdx → (after b5 S2).reg r = scanS.reg r := by
  decide +kernel
public theorem exit_b6 : exec b6 regS = some (after b6 regS, .cond
    ((SBool.cmp .ult .W64 min229 (.reg .r8)).or (SBool.cmp .eq .W64 min229 (.reg .r8)))
    NativeRustcVmX64.Vm.TranscriptInsD.label_10) :=
  run_b6.trans (by rw [after_eq run_b6]; rfl)
public theorem ok_b6 : RegsOk regS (after b6 regS) [.r11] ∧ (after b6 regS).reg .r11 = some min229 := by
  decide +kernel
public theorem exit_b7 : exec b7 regS = some (after b7 regS, .cond
    (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .sub .W32 (.un .trunc .W32 (.reg .r11)) (.reg .r8))
      (.lit 1)) (.lit 0)) NativeRustcVmX64.Vm.TranscriptInsD.label_4) :=
  run_b7.trans (by rw [after_eq run_b7])
public theorem ok_b7 : RegsOk regS (after b7 regS) [.rax, .rbx, .r10] ∧
    (after b7 regS).reg .rbx = some (.bin .add .W64 (.reg .r8) (.lit 1)) ∧
    (after b7 regS).reg .r10 = some (.reg .r11) := by
  decide +kernel
public theorem exit_b8 : exec b8 oddS = some (after b8 oddS, .fall) :=
  run_b8.trans (by rw [after_eq run_b8])
public theorem ok_b8 : MidOk 48 0 slots (after b8 oddS) = true ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b8 oddS).mem = some (.load 1 0 8, t)) ∧
    (∀ w ∈ (after b8 oddS).mem, w.r = 1 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 16) ∧
    (after b8 oddS).reg .r10 = some r11m1 ∧
    ∀ r ∈ allRegs, r ≠ .rax → r ≠ .rdx → r ≠ .r10 → (after b8 oddS).reg r = oddS.reg r := by
  decide +kernel
public theorem exit_b9 : exec b9 regS = some (after b9 regS, .cond
    (SBool.cmp .eq .W64 (.reg .r11) (.reg .rbx)) NativeRustcVmX64.Vm.TranscriptInsD.label_10) :=
  run_b9.trans (by rw [after_eq run_b9])
public theorem ok_b9 : RegsOk regS (after b9 regS) [] := by decide +kernel
public theorem exit_b10 : exec b10 regS = some (after b10 regS, .fall) :=
  run_b10.trans (by rw [after_eq run_b10])
public theorem ok_b10 : RegsOk regS (after b10 regS) [.rbx, .rbp, .r12, .r13, .r15] ∧
    (after b10 regS).reg .rbx = some (.bin .add .W64 (.reg .r10) (.lit 18446744073709551614)) ∧
    (after b10 regS).reg .rbp = some (.reg .r10) ∧
    (after b10 regS).reg .r12 = some (.bin .add .W64 (.reg .r10) (.lit 18446744073709551615)) ∧
    (after b10 regS).reg .r13 = some (.lit 0) ∧
    (after b10 regS).reg .r15 = some (.bin .add .W64 (.lit 18446744073709551608) topAddr) := by
  decide +kernel
public theorem exit_b11 : exec b11 shiftS = some (after b11 shiftS, .cond
    ((SBool.cmp .ult .W64 jNext (.reg .r8)).not.and (SBool.cmp .eq .W64 jNext (.reg .r8)).not)
    NativeRustcVmX64.Vm.TranscriptInsD.label_6) :=
  run_b11.trans (by rw [after_eq run_b11]; rfl)
public theorem ok_b11 : MidOk 48 0 slots (after b11 shiftS) = true ∧
    (∀ t < 8, findWrite 1 (8 + t) (after b11 shiftS).mem = some (.load 1 0 8, t)) ∧
    (∀ t < 8, findWrite 1 (16 + t) (after b11 shiftS).mem = some (.load 1 8 8, t)) ∧
    (∀ w ∈ (after b11 shiftS).mem, w.r = 1 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 24) ∧
    (after b11 shiftS).reg .r13 = some (.bin .add .W64 (.lit 18446744073709551614) (.reg .r13)) ∧
    (after b11 shiftS).reg .rbx = some (.bin .add .W64 (.lit 18446744073709551614) (.reg .rbx)) ∧
    (after b11 shiftS).reg .rbp = some (.bin .add .W64 (.lit 18446744073709551614) (.reg .rbp)) ∧
    (after b11 shiftS).reg .r12 = some (.bin .add .W64 (.lit 18446744073709551614) (.reg .r12)) ∧
    ∀ r ∈ allRegs, [Reg64.rax, .rdx, .r11, .r14, .r13, .rbx, .rbp, .r12].contains r = false →
      (after b11 shiftS).reg r = shiftS.reg r := by
  decide +kernel
public theorem exit_b12 : exec b12 endS = some (after b12 endS, .fall) :=
  run_b12.trans (by rw [after_eq run_b12])
public theorem ok_b12 : MidOk 48 0 slots (after b12 endS) = true ∧
    (∀ t < 8, findWrite 1 t (after b12 endS).mem = some (.reg .rcx, t)) ∧
    (∀ w ∈ (after b12 endS).mem, w.r = 1 ∧ w.off + w.n ≤ 8) ∧
    (after b12 endS).reg .rsi = some (.bin .add .W64 (.reg .rsi) (.lit 1)) := by
  decide +kernel
public theorem exit_b13 : exec b13 regS = some (after b13 regS, .ret (.load 0 48 8)) :=
  run_b13.trans (by rw [after_eq run_b13])
public theorem ok_b13 : EpiOk 48 slots (after b13 regS) = true ∧ (after b13 regS).mem = [] ∧
    (after b13 regS).reg .rax = some (.reg .rsi) := by
  decide +kernel

end NativeRustcVmX64.Sumcheck.InsD
