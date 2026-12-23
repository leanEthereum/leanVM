module

public import ProverX64V3Clmul.Trace.Append.Tasks
public import ProverX64V3Clmul.Trace.Append.Leaves

/-!
# The walks' start states, in `RowSet::append` (x86-64)

The states and cuts the resize's (`Resize.lean`) and the copy's (`Copy.lean`) walks start from, for
any table. `SetLeaves.lean` holds the `SET` table's walks' leaves from them.
-/

namespace ProverX64V3Clmul.Trace.Append

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The cuts: after the reserve, the allocation loop, the copy, the drop (ruled out), the job. -/
def cutsR : List Nat := [17, 26, 55, 79, 203]

/-- The resize's entry: region 0 the frame, region 1 the chunks' `Vec`'s header (capacity, pointer,
length; the `RowSet` at the frame's word at 80, `- H`), region 2 `malloc`'s GOT slot. -/
def rszS (H : Nat) : SState := initRo [2] [176, 24, 8] [(.rsp, .ptr 0 8)] [(gotLabel "malloc", 2)] []
  [(.load 0 88 8, 1, -(H : Int))]

/-- `.LBB507_224`: as `rszS`, RBX the `RowSet`. -/
def rsz72S (H : Nat) : SState := initRo [2] [176, 24, 8] [(.rsp, .ptr 0 8)] [(gotLabel "malloc", 2)] []
  [(.reg .rbx, 1, -(H : Int))]

/-- The allocation loop's head: the frame, R14 `malloc`. -/
def malS : SState := init [176] [(.rsp, .ptr 0 8), (.r14, .label "malloc")]

/-- After `malloc`: region 1 the chunk's `Vec` (RBX `+ 16`), region 2 the chunks' length. -/
def malPostS (H : Nat) : SState := init [176, 24, 8] [(.rsp, .ptr 0 8), (.r14, .label "malloc")] [] []
  [(.reg .rbx, 1, 16), (.load 0 88 8, 2, -((H + 16 : Nat) : Int))]

/-- The frame alone. -/
def frS : SState := init [176] [(.rsp, .ptr 0 8)]

/-- After `do_reserve_and_handle`: region 1 the chunks' `Vec`'s header (RBX the `RowSet`). -/
def rsvPostS (H : Nat) : SState := init [176, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .rbx, 1, -(H : Int))]

/-- The copy's cuts: the loops' heads, `.LBB507_248`, the job. -/
def cutsC : List Nat := [113, 152, 162, 175, 190, 203]

/-- `dst`'s allocation: the frame, `malloc`'s GOT slot (region 1). -/
def dstS : SState := initRo [1] [176, 8] [(.rsp, .ptr 0 8)] [(gotLabel "malloc", 1)]

/-- `dst[i]`'s address, `rax + 8 i`. -/
def dstA (i : Reg64) : Sym := .bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg i) (.lit 8))

/-- YMM0's lanes, which the AVX loops' first `vinsertf128` reads. -/
def zmm0 : List (RegMm × List Sym) := [(.mm0, (List.range 8).map (.vreg .mm0 ·))]

/-- The loop of 16 (RDI the index): region 1 the 16 entries from `rsi - 288`, region 2 `dst`'s 16
words from `rax + 8 rdi`. -/
def v16S : SState := { initRo [1] [176, 368, 128] [(.rsp, .ptr 0 8)] [] []
  [(.reg .rsi, 1, 288), (dstA .rdi, 2, 0)] with vregs := zmm0 }

/-- The loop of 4 (RDX the index): region 1 the 4 entries from RSI, region 2 `dst`'s 4 words. -/
def v4S : SState := { initRo [1] [176, 80, 32] [(.rsp, .ptr 0 8)] [] []
  [(.reg .rsi, 1, 0), (dstA .rdx, 2, 0)] with vregs := zmm0 }

/-- The loop of 1 (RDX the index, R8 three times the step): region 1 the entry's pointer, region 2
`dst`'s word. -/
def s1S : SState := initRo [1] [176, 8, 8] [(.rsp, .ptr 0 8)] [] []
  [(.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r8) (.lit 8)), 1, 0), (dstA .rdx, 2, 0)]

/-- The unrolled loop of 4 (RDX the index): region 1 the 4 entries from `rcx - 72`, region 2
`dst`'s 4 words. -/
def s4S : SState := initRo [1] [176, 80, 32] [(.rsp, .ptr 0 8)] [] [] [(.reg .rcx, 1, 72), (dstA .rdx, 2, 0)]

end

end ProverX64V3Clmul.Trace.Append
