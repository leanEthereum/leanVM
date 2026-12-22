module

public import NativeRustcVmX64.Transcript.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.VerifyStackedOpening
public meta import Bridge.NativeRustcVmX64.Code.Vm.VerifyStackedOpening
public meta import NativeRustcVmX64.Transcript.Frame

/-!
# `verify_stacked_opening`'s blocks, run by the symbolic executor (x86-64)

Region 0 contains the 560-byte frame and the return address. In the body, RSP is at offset 8;
the outgoing return address is at offset 0. External memory accesses use separate symbolic
regions: the claims and placements for counting and batching, the stack argument words,
the scales, the layout header, and the fresh WHIR state.
-/

namespace NativeRustcVmX64.Whir.VerifyStackedOpening

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.VerifyStackedOpening
open NativeRustcVmX64.Transcript

@[expose] public section

/-- The frame's slots: the pushed registers. -/
def slots : Slots := [(552, .rbp), (544, .r15), (536, .r14), (528, .r13), (520, .r12), (512, .rbx)]

/-- Three times `x`, as `leaq (%x,%x,2)` computes it. -/
def t3 (x : Sym) : Sym := .bin .add .W64 x (.bin .mul .W64 x (.lit 2))

/-- The stack arguments' aliases: `560(%rsp)` to `576(%rsp)` in the body. -/
def argAl : List (Sym × Nat × Int) := [(.ptr 0 568, 1, 0), (.ptr 0 576, 1, 8), (.ptr 0 584, 1, 16)]

/-- The entry: the frame, the claims' count word at R9. -/
def entryS : SState := init [568, 8] [(.rsp, .ptr 0 560)] [] [] [(.reg .r9, 1, 0)]
/-- The frame alone. -/
def regS : SState := init [568] [(.rsp, .ptr 0 8)]

/-- At the copy, the frame and its read-only `memcpy` loader slot. -/
def copyS : SState :=
  (init [568, 8] [(.rsp, .ptr 0 8)] [] [] [(.label "memcpy@GOTPCREL", 1, 0)]).withKnownBytes
    1 0 8 (.label "memcpy")
/-- The counting loop: the layout from `RAX − 128`, the pair of claims at RSI. -/
def cntS : SState :=
  init [568, 5168, 1808] [(.rsp, .ptr 0 8)] [] [] [(.reg .rax, 1, 128), (.reg .rsi, 2, 0)]
/-- The first claim of a pair has an in-range column in RDI. -/
def cntAS : SState :=
  init [568, 5168, 1808] [(.rsp, .ptr 0 8)] [] [(t3 (.reg .rdi), 628)]
    [(.reg .rax, 1, 128), (.reg .rsi, 2, 0)]
/-- The second claim of a pair has an in-range column in R9. -/
def cntBS : SState :=
  init [568, 5168, 1808] [(.rsp, .ptr 0 8)] [] [(t3 (.reg .r9), 628)]
    [(.reg .rax, 1, 128), (.reg .rsi, 2, 0)]
/-- `b16`: the claims from R14 and the last one's index in RCX. -/
def tailS : SState := init [568, 144640] [(.rsp, .ptr 0 8)] [] [(.reg .rcx, 160)] [(.reg .r14, 1, 0)]
/-- `b17`: the layout from `RAX − 128`, with the last claim's in-range column in RCX. -/
def tail2S : SState :=
  init [568, 5168, 1808] [(.rsp, .ptr 0 8)] [] [(t3 (.reg .rcx), 628)] [(.reg .rax, 1, 128)]
/-- `b23`: the stack arguments and the scales' count word. -/
def argScS : SState := init [568, 24, 8] [(.rsp, .ptr 0 8)] [] [] (argAl ++ [(.load 1 8 8, 2, 0)])
/-- `b24`: the scales' count word at R15. -/
def scS : SState := init [568, 8] [(.rsp, .ptr 0 8)] [] [] [(.reg .r15, 1, 0)]
/-- `b25`: the first scale at RSI. -/
def sc0S : SState := init [568, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .rsi, 1, 0)]
/-- `b34`: R14 points to the value in the current claim. -/
def claimS : SState := init [568, 904] [(.rsp, .ptr 0 8)] [] [] [(.reg .r14, 1, 880)]
/-- `b35`: the placements from the spilled pointer, with an in-range column in RAX. -/
def place2S : SState :=
  init [568, 5168] [(.rsp, .ptr 0 8)] [] [(t3 (.reg .rax), 628)] [(.load 0 120 8, 1, 128)]
/-- `b37`, `b40`: the next scale at R15. -/
def scaleS : SState := init [568, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .r15, 1, 0)]
/-- `b39`, `b47`: the stack argument words. -/
def argS : SState := init [568, 24] [(.rsp, .ptr 0 8)] [] [] argAl
/-- `b43`: the layout's header at R15. -/
def layS : SState := init [568, 24] [(.rsp, .ptr 0 8)] [] [] [(.reg .r15, 1, 0)]
/-- `b49`: the WHIR claim and the two array lengths. -/
def whirS : SState := init [568, 760] [(.rsp, .ptr 0 8)] [] [] [(.reg .rax, 1, 0)]

/-- The state after `b0`. -/
abbrev S0 : SState := after b0 entryS

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 regS
sym_block run_b2 := exec b2 regS
sym_block run_b3 := exec b3 regS
sym_block run_b4 := exec b4 regS
sym_block run_b5 := exec b5 regS
sym_block run_b7 := exec b7 cntBS
sym_block run_b8 := exec b8 cntS
sym_block run_b9 := exec b9 cntS
sym_block run_b10 := exec b10 cntAS
sym_block run_b11 := exec b11 cntS
sym_block run_b13 := exec b13 cntS
sym_block run_b14 := exec b14 cntS
sym_block run_b15 := exec b15 regS
sym_block run_b16 := exec b16 tailS
sym_block run_b17 := exec b17 tail2S
sym_block run_b18 := exec b18 regS
sym_block run_b19 := exec b19 regS
sym_block run_b20 := exec b20 regS
sym_block run_b21 := exec b21 regS
sym_block run_b22 := exec b22 regS
sym_block run_b23 := exec b23 argScS
sym_block run_b24 := exec b24 scS
sym_block run_b25 := exec b25 sc0S
sym_block run_b26 := exec b26 regS
sym_block run_b27 := exec b27 regS
sym_block run_b28 := exec b28 regS
sym_block run_b29 := exec b29 regS
sym_block run_b30 := exec b30 regS
sym_block run_b31 := exec b31 regS
sym_block run_b32 := exec b32 regS
sym_block run_b33 := exec b33 regS
sym_block run_b34 := exec b34 claimS
sym_block run_b35 := exec b35 place2S
sym_block run_b36 := exec b36 regS
sym_block run_b37 := exec b37 scaleS
sym_block run_b38 := exec b38 regS
sym_block run_b39 := exec b39 argS
sym_block run_b40 := exec b40 scaleS
sym_block run_b41 := exec b41 regS
sym_block run_b42 := exec b42 regS
sym_block run_b43 := exec b43 layS
sym_block run_b44 := exec b44 regS
sym_block run_b45 := exec b45 copyS
sym_block run_b46 := exec b46 regS
sym_block run_b47 := exec b47 argS
sym_block run_b48 := exec b48 regS
sym_block run_b49 := exec b49 whirS
sym_block run_b50 := exec b50 regS
sym_block run_b51 := exec b51 regS
sym_block run_b52 := exec b52 regS

end NativeRustcVmX64.Whir.VerifyStackedOpening
