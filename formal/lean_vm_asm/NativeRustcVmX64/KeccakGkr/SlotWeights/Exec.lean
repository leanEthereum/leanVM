module

public import NativeRustcVmX64.Transcript.Frame
public import NativeRustcVmX64.Code.Vm.SlotWeights
public import NativeRustcVmX64.Code.Vm.EqKernel.Names
public import NativeRustcVmX64.Code.Vm.ScaledFill.Names
public import NativeRustcVmX64.Code.Vm.ScaledMul.Names
public import NativeRustcVmX64.Code.Vm.SlotWeights.Names
public meta import NativeRustcVmX64.Code.Vm.SlotWeights
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `slot_weights`' blocks, run by the symbolic executor (x86-64)

Region 0 the 144-byte frame (RBP to RBX pushed at offsets `136` to `96`, the locals from `8`:
`eq_kernel`'s result at `8`, `first` at `16`, `count` at `24`, the four segments at `32`; a
callee's return address at `0`) and the return address; the two stack arguments, region 1 (the
rows' address at its offset `0`, reached as `144(%rsp)`, and the `Scaled`'s at `8`, reached as
`152(%rsp)`: the frame offsets `152` and `160` are aliases of region 1's base and base plus `8`).
The weights' address lives in R15, the segment counter in R12, the bit counter in R13 (its byte
offset in RBP), the row base in RBX. From `entryS`: `b0` (the prologue, `call eq_kernel`). From
`callS`: `b1` (its result), `b2` (the rows' cursor), `b8` (the segment loop's test), `b10` (a
segment's row base), `b16` (the epilogue), and the blocks without memory accesses `b3`, `b5`,
`b6`, `b12`, `b13` (`b7`, `b11` are alignment only). The zeroing loop's body `b4` from `zeroS`
(region 1 the 64 bytes it zeroes, `RAX + RDX` an alias of its base plus `56`); a segment's start
`b9` (its element, `call Scaled::fill`) from `segS` (its offset `16 R12` at most `16`); the
weight's load `q1` from `mulS` (region 1 the weight, `R15 + RBP` its alias) and `call
Scaled::mul` `q2` from `callS`, the two parts of `b14`; the product's store, `b15`, in two parts: `p1` (the row's address, the element's offset)
from `callS`, `p2` (the stores) from `storeS` (region 1 the element, `RCX + R14` its alias).
-/

namespace NativeRustcVmX64.KeccakGkr.SlotWeights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.SlotWeights NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots. -/
def slots : Slots :=
  [(136, .rbp), (128, .r15), (120, .r14), (112, .r13), (104, .r12), (96, .rbx)]

/-- The stack arguments' aliases: the frame offsets `152` and `160`, region 1 at `0` and `8`. -/
def argAliases : List (Sym × Nat × Int) := [(.ptr 0 152, 1, 0), (.ptr 0 160, 1, 8)]

/-- At the entry. -/
def entryS : SState := init [152, 16] [(.rsp, .ptr 0 144)] [] [] argAliases
/-- In the body: RSP at offset `8`, region 1 the stack arguments. -/
def callS : SState := init [152, 16] [(.rsp, .ptr 0 8)] [] [] argAliases
/-- The zeroing loop's body: region 1 the 64 bytes at `RAX + RDX - 56`. -/
def zeroS : SState :=
  init [152, 64] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .rax) (.reg .rdx), 1, 56)]
/-- A segment's start: the segment's offset `16 R12` at most `16`. -/
def segS : SState :=
  init [152, 16] [(.rsp, .ptr 0 8)] [] [(.bin .shl .W64 (.reg .r12) (.lit 4), 17)] argAliases
/-- The weight's load: region 1 the weight at `R15 + RBP`. -/
def mulS : SState :=
  init [152, 16] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .r15) (.reg .rbp), 1, 0)]
/-- The product's stores: region 1 the element at `RCX + R14`. -/
def storeS : SState :=
  init [152, 16] [(.rsp, .ptr 0 8)] [] [] [(.bin .add .W64 (.reg .rcx) (.reg .r14), 1, 0)]

/-- rustc's `logSteps.saturating_sub(4)`. -/
def packS : Sym :=
  .ite (.cmp .ult .W64 (.reg .rdi) (.lit 4)) (.lit 0) (.bin .sub .W64 (.reg .rdi) (.lit 4))

/-- The address of the point's segment coordinates. -/
def ptrS : Sym :=
  .ite (SBool.cmp .ult .W64 (.reg .rdx) packS).not
    (.bin .add .W64 (.reg .rsi) (.bin .shl .W64 packS (.lit 4))) (.lit 8)

/-- The number of the point's segment coordinates. -/
def lenS : Sym :=
  .ite (SBool.cmp .ult .W64 (.reg .rdx) packS).not (.bin .sub .W64 (.reg .rdx) packS) (.lit 0)


/-- The row of a product: `25 (first + segment) + j / 64`. -/
def rowS : Sym :=
  .bin .add .W64 (.reg .rbx) (.bin .shr .W64 (.reg .r13) (.lit 6))

/-- `25 (first + segment)`, as `b10` computes it. -/
def rbxS : Sym :=
  let a := Sym.bin .add .W64 (.reg .r12) (.load 0 16 8)
  let b := Sym.bin .add .W64 a (.bin .mul .W64 a (.lit 4))
  .bin .add .W64 b (.bin .mul .W64 b (.lit 4))

/-- The element's offset in its row, as `b15` computes it. -/
def colS : Sym :=
  .bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.reg .r13)) (.lit 63)) (.lit 4)

/-- `b14`'s first part: the weight's load. -/
def q1 : List Directive := b14.take 2
/-- `b14`'s second part: the `Scaled`'s address, `call Scaled::mul`. -/
def q2 : List Directive := b14.drop 2

/-- `b15`'s first part: the row's address, the element's offset. -/
def p1 : List Directive := b15.take 5
/-- `b15`'s second part: the stores. -/
def p2 : List Directive := b15.drop 5

end

set_option Elab.async false

sym_block e0 := exec b0 entryS
sym_block e1 := exec b1 callS
sym_block e2 := exec b2 callS
sym_block e3 := exec b3 callS
sym_block e4 := exec b4 zeroS
sym_block e5 := exec b5 callS
sym_block e6 := exec b6 callS
sym_block e8 := exec b8 callS
sym_block e9 := exec b9 segS
sym_block e10 := exec b10 callS
sym_block e12 := exec b12 callS
sym_block e13 := exec b13 callS
sym_block eq1 := exec q1 mulS
sym_block eq2 := exec q2 callS
sym_block ep1 := exec p1 callS
sym_block ep2 := exec p2 storeS
sym_block e16 := exec b16 callS

public section

theorem p1_length : p1.length = 5 := by decide +kernel

/-- The prologue: the slots pushed, `first`, `count` saved, the weights' address in R15,
`eq_kernel`'s arguments. -/
theorem ok_b0 : ProOk 144 0 slots (after b0 entryS) = true ∧
    (∀ w ∈ (after b0 entryS).mem, w.r = 0 ∧ w.off + w.n ≤ 144) ∧
    (∀ i < 8, findWrite 0 (16 + i) (after b0 entryS).mem = some (.reg .r8, i)) ∧
    (∀ i < 8, findWrite 0 (24 + i) (after b0 entryS).mem = some (.reg .r9, i)) ∧
    (after b0 entryS).reg .r15 = some (.reg .rcx) ∧
    (after b0 entryS).reg .rdi = some ptrS ∧ (after b0 entryS).reg .rsi = some lenS ∧
    (after b0 entryS).reg .rdx = some (.ptr 0 32) ∧ (after b0 entryS).reg .rcx = some (.lit 4) := by
  rw [after_eq e0]; decide +kernel

theorem exit_b0 : exec b0 entryS = some (after b0 entryS,
    .call NativeRustcVmX64.Vm.EqKernel.entryLabel) := e0.trans (by rw [after_eq e0])

/-- `eq_kernel`'s result stored at `8`. -/
theorem ok_b1 : MidOk 144 8 slots (after b1 callS) = true ∧
    (∀ w ∈ (after b1 callS).mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ 16) ∧
    (∀ i < 8, findWrite 0 (8 + i) (after b1 callS).mem = some (.reg .rax, i)) ∧
    (after b1 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e1]; decide +kernel

theorem exit_b1 : exec b1 callS = some (after b1 callS,
    .cond (SBool.cmp .eq .W64 (.reg .rax) (.lit 1)).not NativeRustcVmX64.Vm.SlotWeights.label_11) :=
  e1.trans (by rw [after_eq e1])

theorem ok_b2 : MidOk 144 8 slots (after b2 callS) = true ∧ (after b2 callS).mem = [] ∧
    (after b2 callS).reg .rax = some (.bin .add .W64 (.lit 56) (.load 1 0 8)) ∧
    (after b2 callS).reg .rcx = some (.lit 0) ∧ (after b2 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e2]; decide +kernel

theorem exit_b2 : exec b2 callS = some (after b2 callS, .fall) := e2.trans (by rw [after_eq e2])

theorem ok_b3 : MidOk 144 8 slots (after b3 callS) = true ∧ (after b3 callS).mem = [] ∧
    (after b3 callS).reg .rax = some (.reg .rax) ∧
    (after b3 callS).reg .rcx = some (.reg .rcx) ∧ (after b3 callS).reg .rdx = some (.lit 0) ∧
    (after b3 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e3]; decide +kernel

theorem exit_b3 : exec b3 callS = some (after b3 callS, .fall) := e3.trans (by rw [after_eq e3])

/-- The zeroing loop's body: four zero elements. -/
theorem ok_b4 : MidOk 144 8 slots (after b4 zeroS) = true ∧
    (after b4 zeroS).reg .rax = some (.reg .rax) ∧
    (after b4 zeroS).reg .rcx = some (.reg .rcx) ∧
    (after b4 zeroS).reg .rdx = some (.bin .add .W64 (.lit 64) (.reg .rdx)) ∧
    (after b4 zeroS).reg .r15 = some (.reg .r15) ∧
    (∀ w ∈ (after b4 zeroS).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 64) ∧
    (∀ e < 4, ∀ t < 8, findWrite 1 (16 * e + t) (after b4 zeroS).mem = some (.lit 0, t) ∧
      findWrite 1 (16 * e + 8 + t) (after b4 zeroS).mem = some (.lit 0, t)) := by
  rw [after_eq e4]; decide +kernel

theorem exit_b4 : exec b4 zeroS = some (after b4 zeroS,
    .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 64) (.reg .rdx)) (.lit 1024)).not
      NativeRustcVmX64.Vm.SlotWeights.label_3) := e4.trans (by rw [after_eq e4])

theorem ok_b5 : MidOk 144 8 slots (after b5 callS) = true ∧ (after b5 callS).mem = [] ∧
    (after b5 callS).reg .rax = some (.bin .add .W64 (.lit 1024) (.reg .rax)) ∧
    (after b5 callS).reg .rcx = some (.bin .add .W64 (.lit 1024) (.reg .rcx)) ∧
    (after b5 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e5]; decide +kernel

theorem exit_b5 : exec b5 callS = some (after b5 callS,
    .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 1024) (.reg .rcx)) (.lit 65536)).not
      NativeRustcVmX64.Vm.SlotWeights.label_2) := e5.trans (by rw [after_eq e5])

theorem ok_b6 : MidOk 144 8 slots (after b6 callS) = true ∧ (after b6 callS).mem = [] ∧
    (after b6 callS).reg .r12 = some (.lit 0) ∧ (after b6 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e6]; decide +kernel

theorem exit_b6 : exec b6 callS = some (after b6 callS,
    .jump NativeRustcVmX64.Vm.SlotWeights.label_7) := e6.trans (by rw [after_eq e6])

theorem ok_b8 : MidOk 144 8 slots (after b8 callS) = true ∧ (after b8 callS).mem = [] ∧
    (after b8 callS).reg .r12 = some (.bin .add .W64 (.reg .r12) (.lit 1)) ∧
    (after b8 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e8]; decide +kernel

theorem exit_b8 : exec b8 callS = some (after b8 callS,
    .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.load 0 24 8))
      NativeRustcVmX64.Vm.SlotWeights.label_11) := e8.trans (by rw [after_eq e8])

/-- A segment's start: its element, the `Scaled`'s address, `call Scaled::fill`. -/
theorem ok_b9 : MidOk 144 0 slots (after b9 segS) = true ∧
    (∀ w ∈ (after b9 segS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after b9 segS).reg .rsi = some (.loadx 0 32 (.bin .shl .W64 (.reg .r12) (.lit 4)) 8) ∧
    (after b9 segS).reg .rdx = some (.loadx 0 40 (.bin .shl .W64 (.reg .r12) (.lit 4)) 8) ∧
    (after b9 segS).reg .rdi = some (.load 1 8 8) ∧
    (after b9 segS).reg .r12 = some (.reg .r12) ∧ (after b9 segS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e9]; decide +kernel

theorem exit_b9 : exec b9 segS = some (after b9 segS,
    .call NativeRustcVmX64.Vm.ScaledFill.entryLabel) := e9.trans (by rw [after_eq e9])

/-- A segment's row base and counters. -/
theorem ok_b10 : MidOk 144 8 slots (after b10 callS) = true ∧ (after b10 callS).mem = [] ∧
    (after b10 callS).reg .rbx = some rbxS ∧ (after b10 callS).reg .r13 = some (.lit 0) ∧
    (after b10 callS).reg .rbp = some (.lit 0) ∧
    (after b10 callS).reg .r12 = some (.reg .r12) ∧
    (after b10 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e10]; decide +kernel

theorem exit_b10 : exec b10 callS = some (after b10 callS,
    .jump NativeRustcVmX64.Vm.SlotWeights.label_8) := e10.trans (by rw [after_eq e10])

theorem ok_b12 : MidOk 144 8 slots (after b12 callS) = true ∧ (after b12 callS).mem = [] ∧
    (after b12 callS).reg .rbp = some (.bin .add .W64 (.lit 16) (.reg .rbp)) ∧
    (after b12 callS).reg .r13 = some (.bin .add .W64 (.reg .r13) (.lit 1)) ∧
    (after b12 callS).reg .rbx = some (.reg .rbx) ∧ (after b12 callS).reg .r12 = some (.reg .r12) ∧
    (after b12 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e12]; decide +kernel

theorem exit_b12 : exec b12 callS = some (after b12 callS,
    .cond (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rbp)) (.lit 25600))
      NativeRustcVmX64.Vm.SlotWeights.label_6) := e12.trans (by rw [after_eq e12])

theorem ok_b13 : MidOk 144 8 slots (after b13 callS) = true ∧ (after b13 callS).mem = [] ∧
    (after b13 callS).reg .r14 = some rowS ∧
    (after b13 callS).reg .r13 = some (.reg .r13) ∧ (after b13 callS).reg .rbp = some (.reg .rbp) ∧
    (after b13 callS).reg .rbx = some (.reg .rbx) ∧ (after b13 callS).reg .r12 = some (.reg .r12) ∧
    (after b13 callS).reg .r15 = some (.reg .r15) := by
  rw [after_eq e13]; decide +kernel

theorem exit_b13 : exec b13 callS = some (after b13 callS,
    .cond ((SBool.cmp .ult .W64 rowS (.lit 63)).not.and (SBool.cmp .eq .W64 rowS (.lit 63)).not)
      NativeRustcVmX64.Vm.SlotWeights.label_10) := e13.trans (by rw [after_eq e13]; rfl)

theorem q1_length : q1.length = 2 := by decide +kernel

/-- The weight's load. -/
theorem ok_q1 : MidOk 144 8 slots (after q1 mulS) = true ∧ (after q1 mulS).mem = [] ∧
    (after q1 mulS).reg .rsi = some (.load 1 0 8) ∧ (after q1 mulS).reg .rdx = some (.load 1 8 8) ∧
    (after q1 mulS).reg .r12 = some (.reg .r12) ∧ (after q1 mulS).reg .r13 = some (.reg .r13) ∧
    (after q1 mulS).reg .rbp = some (.reg .rbp) ∧ (after q1 mulS).reg .r14 = some (.reg .r14) ∧
    (after q1 mulS).reg .r15 = some (.reg .r15) ∧ (after q1 mulS).reg .rbx = some (.reg .rbx) := by
  rw [after_eq eq1]; decide +kernel

theorem exit_q1 : exec q1 mulS = some (after q1 mulS, .fall) := eq1.trans (by rw [after_eq eq1])

/-- The `Scaled`'s address and the call of `Scaled::mul`. -/
theorem ok_q2 : MidOk 144 0 slots (after q2 callS) = true ∧
    (∀ w ∈ (after q2 callS).mem, w.r = 0 ∧ w.off + w.n ≤ 8) ∧
    (after q2 callS).reg .rdi = some (.load 1 8 8) ∧
    (after q2 callS).reg .rsi = some (.reg .rsi) ∧ (after q2 callS).reg .rdx = some (.reg .rdx) ∧
    (after q2 callS).reg .r12 = some (.reg .r12) ∧ (after q2 callS).reg .r13 = some (.reg .r13) ∧
    (after q2 callS).reg .rbp = some (.reg .rbp) ∧ (after q2 callS).reg .r14 = some (.reg .r14) ∧
    (after q2 callS).reg .r15 = some (.reg .r15) ∧ (after q2 callS).reg .rbx = some (.reg .rbx) := by
  rw [after_eq eq2]; decide +kernel

theorem exit_q2 : exec q2 callS = some (after q2 callS,
    .call NativeRustcVmX64.Vm.ScaledMul.entryLabel) := eq2.trans (by rw [after_eq eq2])

theorem ok_p1 : MidOk 144 8 slots (after p1 callS) = true ∧ (after p1 callS).mem = [] ∧
    (after p1 callS).reg .rcx = some colS ∧
    (after p1 callS).reg .r14 =
      some (.bin .add .W64 (.load 1 0 8) (.bin .shl .W64 (.reg .r14) (.lit 10))) ∧
    (after p1 callS).reg .rax = some (.reg .rax) ∧ (after p1 callS).reg .rdx = some (.reg .rdx) ∧
    (after p1 callS).reg .r13 = some (.reg .r13) ∧ (after p1 callS).reg .rbp = some (.reg .rbp) ∧
    (after p1 callS).reg .r12 = some (.reg .r12) ∧ (after p1 callS).reg .r15 = some (.reg .r15) ∧
    (after p1 callS).reg .rbx = some (.reg .rbx) := by
  rw [after_eq ep1]; decide +kernel

theorem exit_p1 : exec p1 callS = some (after p1 callS, .fall) := ep1.trans (by rw [after_eq ep1])

theorem ok_p2 : MidOk 144 8 slots (after p2 storeS) = true ∧
    (after p2 storeS).reg .r13 = some (.reg .r13) ∧ (after p2 storeS).reg .rbp = some (.reg .rbp) ∧
    (after p2 storeS).reg .r12 = some (.reg .r12) ∧ (after p2 storeS).reg .r15 = some (.reg .r15) ∧
    (after p2 storeS).reg .rbx = some (.reg .rbx) ∧
    (∀ w ∈ (after p2 storeS).mem, w.r = 1 ∧ 0 ≤ w.off ∧ w.off + w.n ≤ 16) ∧
    (∀ t < 8, findWrite 1 (0 + t) (after p2 storeS).mem = some (.reg .rax, t)) ∧
    (∀ t < 8, findWrite 1 (0 + 8 + t) (after p2 storeS).mem = some (.reg .rdx, t)) := by
  rw [after_eq ep2]; decide +kernel

theorem exit_p2 : exec p2 storeS = some (after p2 storeS,
    .jump NativeRustcVmX64.Vm.SlotWeights.label_10) := ep2.trans (by rw [after_eq ep2])

/-- The epilogue: AL the low bit of `eq_kernel`'s result. -/
theorem ok_b16 : EpiOk 144 slots (after b16 callS) = true ∧ (after b16 callS).mem = [] ∧
    (after b16 callS).reg .rax =
      some (.bin .merge .W8 (.load 0 8 8) (.bin .and .W8 (.load 0 8 8) (.lit 1))) := by
  rw [after_eq e16]; decide +kernel

theorem exit_b16 : exec b16 callS = some (after b16 callS, .ret (.load 0 144 8)) :=
  e16.trans (by rw [after_eq e16])

end

end NativeRustcVmX64.KeccakGkr.SlotWeights
