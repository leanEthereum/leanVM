module

public import ProverX64V3Clmul.Pool.Leaves.Cuts
public meta import ProverX64V3Clmul.Pool.Leaves.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy

/-!
# `build_leaves`' trampoline: its walks and their edges

Each cut's walk to the next cuts (`sym_walk`), and each leaf's edge to its target cut, decided here,
where the kernel sees the leaves' states: `edgeOk2` for a leaf at a cut, `callOk2` for a call leaf
(`fill`, `products_into`, `memcpy`), `exitOk` for the `ret`. The leaves at a panic's call stop
there; the loops of stores are `Leaves.NtLoop` and `Leaves.PadLoop`.

A leaf's registers that a target names as ghosts are given by `σOf` of the leaf's state.
-/

namespace ProverX64V3Clmul.Pool.Leaves

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0

set_option Elab.async false

public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S
sym_walk wK21 := run code (jumpTable code) cuts k21.i k21.S
sym_walk wK24 := run code (jumpTable code) cuts k24.i k24.S
sym_walk wHead := run code (jumpTable code) cuts head.i head.S
sym_walk wTend := run code (jumpTable code) cuts tend.i tend.S
sym_walk wChunk := run code (jumpTable code) cuts chunk.i chunk.S
sym_walk wGrp := run code (jumpTable code) cuts grp.i grp.S
sym_walk wBlock := run code (jumpTable code) cuts block.i block.S
sym_walk wFilled := run code (jumpTable code) cuts filled.i filled.S
sym_walk wProd1 := run code (jumpTable code) cuts prod1.i prod1.S
sym_walk wProd2 := run code (jumpTable code) cuts prod2.i prod2.S
sym_walk wPad4 := run code (jumpTable code) cuts pad4.i pad4.S
sym_walk wOnes4 := run code (jumpTable code) cuts ones4.i ones4.S
sym_walk wPad16 := run code (jumpTable code) cuts pad16.i pad16.S
sym_walk wOnes16 := run code (jumpTable code) cuts ones16.i ones16.S
sym_walk wSide := run code (jumpTable code) cuts side.i side.S
sym_walk wM1 := run code (jumpTable code) cuts m1.i m1.S
sym_walk wX1 := run code (jumpTable code) cuts x1.i x1.S
sym_walk wM2 := run code (jumpTable code) cuts m2.i m2.S
sym_walk wM3 := run code (jumpTable code) cuts m3.i m3.S
sym_walk wX2 := run code (jumpTable code) cuts x2.i x2.S
sym_walk wM4 := run code (jumpTable code) cuts m4.i m4.S
sym_walk wM5 := run code (jumpTable code) cuts m5.i m5.S
sym_walk wX3 := run code (jumpTable code) cuts x3.i x3.S
sym_walk wM6 := run code (jumpTable code) cuts m6.i m6.S


/-! ## The edges -/

/-- The frame's dirty range, every walk's writes. -/
abbrev limF : List (Nat × Nat × Nat) := [(0, 0, fsz)]

theorem e_entry_exit : exitOk fsz entry.toCut wEntry.S0 (.var 16) limF = true := by heavy_decide
theorem e_entry_k21 : edgeOk2 [(20, .load 1 0 8)] entry k21 4 wEntry.S1 limF = true := by heavy_decide
theorem e_k21_k24 : edgeOk2 σK k21 k24 5 wK21.S0 limF = true := by heavy_decide
theorem e_k24_head : edgeOk2 σH0 k24 head 6 wK24.S0 limF = true := by heavy_decide
theorem e_head_tend : edgeOk2 [] head tend 6 wHead.S1 limF = true := by heavy_decide
theorem e_head_chunk : edgeOk2 σC head chunk 7 wHead.S2 limF = true := by heavy_decide
theorem e_tend_exit : exitOk fsz tend.toCut wTend.S0 (.var 16) limF = true := by heavy_decide
theorem e_tend_head : edgeOk2 σH tend head 6 wTend.S1 limF = true := by heavy_decide
theorem e_chunk_grp : edgeOk2 σG chunk grp 10 wChunk.S1 limF = true := by heavy_decide
theorem e_grp_tend : edgeOk2 [] grp tend 6 wGrp.S0 limF = true := by heavy_decide
theorem e_grp_chunk : edgeOk2 σN grp chunk 10 wGrp.S0 limF = true := by heavy_decide
theorem e_grp_block : edgeOk2 σB grp block 11 wGrp.S1 limF = true := by heavy_decide
theorem e_block_filled :
    callOk2 [] [(.rax, 40), (.rdx, 41)] [] block filled 12 wBlock.S0 limF [(0, 15552, 64704)] [] = true := by
  heavy_decide
theorem e_filled_prod1 :
    callOk2 σP [(.rax, 42), (.rdx, 43)] [] filled prod1 12 wFilled.S2 limF [(0, 3264, 15552)] [] = true := by
  heavy_decide
theorem e_prod1_prod2 : callOk2 [] [] [] prod1 prod2 12 wProd1.S1 limF [(0, 192, 3264)] [] = true := by
  heavy_decide
theorem e_prod2_ones4 : edgeOk2 [] prod2 ones4 12 wProd2.S0 limF = true := by heavy_decide
theorem e_prod2_pad4 : edgeOk2 (σOf wProd2.S1 [(.rax, 48)]) prod2 pad4 12 wProd2.S1 limF = true := by
  heavy_decide
theorem e_ones4_ones16 : edgeOk2 [] ones4 ones16 12 wOnes4.S0 limF = true := by heavy_decide
theorem e_ones4_pad16 : edgeOk2 (σOf wOnes4.S1 [(.rax, 49)]) ones4 pad16 12 wOnes4.S1 limF = true := by
  heavy_decide
theorem e_ones16_side : edgeOk2 σS ones16 side 12 wOnes16.S1 limF = true := by heavy_decide
theorem e_side_m1 : callOk2 (σOf wSide.S1 [(.rbx, 53), (.r12, 54), (.r14, 55), (.r15, 56), (.rbp, 57)]) []
    [] side m1 12 wSide.S1 limF [] [] = true := by heavy_decide
theorem e_m1_nt1 : edgeOk2 (σOf wM1.S1 [(.rax, 58), (.rbp, 59), (.rcx, 60)]) m1 nt1 12 wM1.S1 limF = true := by
  heavy_decide
theorem e_m1_x1 : edgeOk2 (σOf wM1.S0 [(.rax, 58)]) m1 x1 12 wM1.S0 limF = true := by heavy_decide
theorem e_x1_m2 : callOk2 [] [] [] x1 m2 12 wX1.S0 limF [] [] = true := by heavy_decide
theorem e_m2_m3 : callOk2 (σOf wM2.S1 [(.rbx, 62), (.r12, 63), (.r13, 64), (.r15, 65)]) [] [] m2 m3 12
    wM2.S1 limF [] [] = true := by heavy_decide
theorem e_m3_nt2 : edgeOk2 (σOf wM3.S1 [(.rax, 66), (.rcx, 67), (.rsi, 68), (.rdx, 69)]) m3 nt2 12 wM3.S1
    limF = true := by heavy_decide
theorem e_m3_x2 : edgeOk2 (σOf wM3.S0 [(.rax, 66)]) m3 x2 12 wM3.S0 limF = true := by heavy_decide
theorem e_x2_m4 : callOk2 [] [] [] x2 m4 12 wX2.S0 limF [] [] = true := by heavy_decide
theorem e_m4_m5 : callOk2 (σOf wM4.S1 [(.rbx, 71), (.rbp, 72), (.r13, 73), (.r15, 74)]) [] [] m4 m5 12
    wM4.S1 limF [] [] = true := by heavy_decide
theorem e_m5_nt3 : edgeOk2 (σOf wM5.S1 [(.rax, 75), (.rcx, 76), (.rsi, 77), (.rdx, 78)]) m5 nt3 12 wM5.S1
    limF = true := by heavy_decide
theorem e_m5_x3 : edgeOk2 (σOf wM5.S0 [(.rax, 75)]) m5 x3 12 wM5.S0 limF = true := by heavy_decide
theorem e_x3_m6 : callOk2 [] [] [] x3 m6 12 wX3.S0 limF [] [] = true := by heavy_decide
theorem e_m6_tend : edgeOk2 [] m6 tend 6 wM6.S0 limF = true := by heavy_decide
theorem e_m6_chunk : edgeOk2 σN m6 chunk 10 wM6.S0 limF = true := by heavy_decide
theorem e_m6_block : edgeOk2 σB' m6 block 11 wM6.S1 limF = true := by heavy_decide

end

end ProverX64V3Clmul.Pool.Leaves
