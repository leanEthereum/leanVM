module

public import NativeRustcVmX64.Whir.Common
public import NativeRustcVmX64.Code.Vm.EachRowOfNextLevel
public meta import NativeRustcVmX64.Code.Vm.EachRowOfNextLevel
public meta import NativeRustcVmX64.Whir.Common
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Frame
public meta import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Frame

/-!
# `each_row` with `next_level`'s closure: its blocks, run by the symbolic executor (x86-64)

Region 0 is the 2496 bytes below the entry's RSP (the call slot, the 2440-byte frame, the six
pushes), the return address and the 16 bytes of stack arguments (`stackBelow m0 2496`, 2520
bytes); the body's RSP is its offset `8`. `entryS` at the entry; `frameS` the frame alone. The
states with an input region keep region 0 without the arguments (2504 bytes; the inputs need not
be apart from them): `argS` in `b4` after its first instruction, the closure (RAX, the stack
argument `1`); `headS` the first instruction of `b9` (after its label), query `j` (R14); the rest of `b9` calls
`memset` through its loader slot (`EachRow.gotFrameS`); `muS` at `b17`, `μ` (the word at offset
`72`); `qwS` at `b6`, query weight `j` (16 bytes at the word at offset `16` plus `16 j`, RBX `j`)
and the batched value (the word at offset `32`); `batS` the batched value at the word at offset
`32`; `bat8S` the batched value at R13. `zS` an iteration of the lanes' clearing (`b13`, the 64
bytes at `RSP + RAX + 88`); `whatS` at `b18`, the `What`s (RCX) indexed by `μ` (RAX, below 31).
-/

namespace NativeRustcVmX64.Whir.EachRowOfNextLevel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.EachRowOfNextLevel

@[expose] public section

/-- The entry. -/
def entryS : SState := init [2520] [(.rsp, .ptr 0 2496)]
/-- The frame alone, RSP at offset `8`. -/
def frameS : SState := init [2520] [(.rsp, .ptr 0 8)]
/-- `b4` after its load of the closure's address (RAX), the closure region 1. -/
def argS : SState := init [2504, 48] [(.rsp, .ptr 0 8), (.rax, .ptr 1 0)]
/-- `b9`'s label and first instruction: query `j` (R14). -/
def headS : SState := init [2504, 8] [(.rsp, .ptr 0 8), (.r14, .ptr 1 0)]
/-- The 64 bytes `b13` clears: `RSP + RAX + 88`. -/
def zS : SState := init [64] [] [] [] [(.bin .add .W64 (.reg .rsp) (.reg .rax), 0, -88)]
/-- At `b17`: `μ`, at the word at offset `72`. -/
def muS : SState := init [2504, 8] [(.rsp, .ptr 0 8)] [] [] [(.load 0 72 8, 1, 0)]
/-- At `b18`: the `What`s (RCX), `μ` (RAX) below 31. -/
def whatS : SState := init [2520] [(.rsp, .ptr 0 8), (.rcx, .ptr 0 1184)] [] [(.reg .rax, 31)]
/-- Query weight `j`'s address: the weights' address plus `16 j`. -/
def qwAddr : Sym := .bin .add .W64 (.load 0 16 8) (.bin .shl .W64 (.reg .rbx) (.lit 4))
/-- At `b6`: query weight `j`, the batched value (the word at offset `32`). -/
def qwS : SState :=
  init [2504, 16, 16] [(.rsp, .ptr 0 8)] [] [] [(qwAddr, 1, 0), (.load 0 32 8, 2, 0)]
/-- The batched value, at the word at offset `32`. -/
def batS : SState := init [2504, 16] [(.rsp, .ptr 0 8)] [] [] [(.load 0 32 8, 1, 0)]
/-- The batched value (R13). -/
def bat8S : SState := init [2504, 16] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 (EachRow.gotFrameS 2496 16 "memcpy")
sym_block run_b2 := exec b2 (after b1 (EachRow.gotFrameS 2496 16 "memcpy"))
sym_block run_b3 := exec b3 frameS
sym_block run_b4a := exec (b4.take 1) frameS
sym_block run_b4b := exec (b4.drop 1) argS
sym_block run_b9a := exec (b9.take 2) headS
sym_block run_b9b := exec (b9.drop 2) (EachRow.gotFrameS 2496 16 "memset")
sym_block run_b10 := exec b10 frameS
sym_block run_b11 := exec b11 frameS
sym_block run_b12 := exec b12 frameS
sym_block run_b13 := exec b13 zS
sym_block run_b14 := exec b14 frameS
sym_block run_b15 := exec b15 frameS
sym_block run_b16 := exec b16 frameS
sym_block run_b17 := exec b17 muS
sym_block run_b18 := exec b18 whatS
sym_block run_b19 := exec b19 frameS
sym_block run_b20 := exec b20 frameS
sym_block run_b21 := exec b21 frameS
sym_block run_b22 := exec b22 frameS
sym_block run_b23 := exec b23 batS
sym_block run_b24 := exec b24 (after b23 batS)
sym_block run_b7z := exec b7 (after b24 (after b23 batS))
sym_block run_b6 := exec b6 qwS
sym_block run_b7 := exec b7 (after b6 qwS)
sym_block run_b8 := exec b8 bat8S
sym_block run_b25 := exec b25 frameS
sym_block run_b26f := exec b26 (after b25 frameS)
sym_block run_b27 := exec b27 frameS
sym_block run_b26 := exec b26 frameS

end NativeRustcVmX64.Whir.EachRowOfNextLevel
