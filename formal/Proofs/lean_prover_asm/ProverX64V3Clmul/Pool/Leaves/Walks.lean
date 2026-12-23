module

public import ProverX64V3Clmul.Pool.Leaves.Cuts
public meta import ProverX64V3Clmul.Pool.Leaves.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd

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
sym_walk wOnes4 := run code (jumpTable code) cuts ones4.i ones4.S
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

theorem e_entry_exit : exitOk fsz entry.toCut wEntry.S0 (.var 16) limF = true := by decide +kernel
theorem e_entry_k21 : edgeOk2 [(20, .load 1 0 8)] entry k21 4 wEntry.S1 limF = true := by decide +kernel
theorem e_k21_k24 : edgeOk2 σK k21 k24 5 wK21.S0 limF = true := by decide +kernel
theorem e_k24_head : edgeOk2 σH0 k24 head 6 wK24.S0 limF = true := by decide +kernel
theorem e_head_tend : edgeOk2 [] head tend 6 wHead.S1 limF = true := by decide +kernel
theorem e_head_chunk : edgeOk2 σC head chunk 7 wHead.S2 limF = true := by decide +kernel
theorem e_tend_exit : exitOk fsz tend.toCut wTend.S0 (.var 16) limF = true := by decide +kernel
theorem e_tend_head : edgeOk2 σH tend head 6 wTend.S1 limF = true := by decide +kernel
theorem e_chunk_grp : edgeOk2 σG chunk grp 10 wChunk.S0 limF = true := by decide +kernel
theorem e_grp_tend : edgeOk2 [] grp tend 6 wGrp.S0 limF = true := by decide +kernel
theorem e_grp_chunk : edgeOk2 σN grp chunk 10 wGrp.S0 limF = true := by decide +kernel
theorem e_grp_block : edgeOk2 σB grp block 11 wGrp.S1 limF = true := by decide +kernel
theorem e_block_filled :
    callOk2 [] [(.rax, 40), (.rdx, 41)] [] block filled 12 wBlock.S0 limF [(0, 15552, 64704)] [] = true := by
  decide +kernel
theorem e_filled_prod1 :
    callOk2 σP [(.rax, 42), (.rdx, 43)] [] filled prod1 12 wFilled.S2 limF [(0, 3264, 15552)] [] = true := by
  decide +kernel
theorem e_prod1_prod2 : callOk2 [] [] [] prod1 prod2 12 wProd1.S1 limF [(0, 192, 3264)] [] = true := by
  decide +kernel
theorem e_prod2_ones4 : edgeOk2 [] prod2 ones4 12 wProd2.S0 limF = true := by decide +kernel
theorem e_prod2_pad4 : edgeOk2 (σOf wProd2.S1 [(.rax, 48)]) prod2 pad4 12 wProd2.S1 limF = true := by
  decide +kernel
theorem e_ones4_ones16 : edgeOk2 [] ones4 ones16 12 wOnes4.S0 limF = true := by decide +kernel
theorem e_ones4_pad16 : edgeOk2 (σOf wOnes4.S1 [(.rax, 49)]) ones4 pad16 12 wOnes4.S1 limF = true := by
  decide +kernel
theorem e_ones16_side : edgeOk2 σS ones16 side 12 wOnes16.S1 limF = true := by decide +kernel
theorem e_side_m1 : callOk2 (σOf wSide.S1 [(.rbx, 53), (.r12, 54), (.r14, 55), (.r15, 56), (.rbp, 57)]) []
    [] side m1 12 wSide.S1 limF [] [] = true := by decide +kernel
theorem e_m1_nt1 : edgeOk2 (σOf wM1.S1 [(.rax, 58), (.rbp, 59), (.rcx, 60)]) m1 nt1 12 wM1.S1 limF = true := by
  decide +kernel
theorem e_m1_x1 : edgeOk2 (σOf wM1.S0 [(.rax, 58)]) m1 x1 12 wM1.S0 limF = true := by decide +kernel
theorem e_x1_m2 : callOk2 [] [] [] x1 m2 12 wX1.S0 limF [] [] = true := by decide +kernel
theorem e_m2_m3 : callOk2 (σOf wM2.S1 [(.rbx, 62), (.r12, 63), (.r13, 64), (.r15, 65)]) [] [] m2 m3 12
    wM2.S1 limF [] [] = true := by decide +kernel
theorem e_m3_nt2 : edgeOk2 (σOf wM3.S1 [(.rax, 66), (.rcx, 67), (.rsi, 68), (.rdx, 69)]) m3 nt2 12 wM3.S1
    limF = true := by decide +kernel
theorem e_m3_x2 : edgeOk2 (σOf wM3.S0 [(.rax, 66)]) m3 x2 12 wM3.S0 limF = true := by decide +kernel
theorem e_x2_m4 : callOk2 [] [] [] x2 m4 12 wX2.S0 limF [] [] = true := by decide +kernel
theorem e_m4_m5 : callOk2 (σOf wM4.S1 [(.rbx, 71), (.rbp, 72), (.r13, 73), (.r15, 74)]) [] [] m4 m5 12
    wM4.S1 limF [] [] = true := by decide +kernel
theorem e_m5_nt3 : edgeOk2 (σOf wM5.S1 [(.rax, 75), (.rcx, 76), (.rsi, 77), (.rdx, 78)]) m5 nt3 12 wM5.S1
    limF = true := by decide +kernel
theorem e_m5_x3 : edgeOk2 (σOf wM5.S0 [(.rax, 75)]) m5 x3 12 wM5.S0 limF = true := by decide +kernel
theorem e_x3_m6 : callOk2 [] [] [] x3 m6 12 wX3.S0 limF [] [] = true := by decide +kernel
theorem e_m6_tend : edgeOk2 [] m6 tend 6 wM6.S0 limF = true := by decide +kernel
theorem e_m6_chunk : edgeOk2 σN m6 chunk 10 wM6.S0 limF = true := by decide +kernel
theorem e_m6_block : edgeOk2 σB' m6 block 11 wM6.S1 limF = true := by decide +kernel

/-! ## The leaves' writes, stack and arguments -/

/-- The frame's words below the stages: what a walk's leaf writes. -/
abbrev limW : List (Nat × Nat × Nat) := [(0, 0, 192)]

/-- **Every leaf at a cut or a call but the entry's writes only the frame's words below the stages.** -/
theorem low_wK21_S0 : writesWithin wK21.S0 limW = true := by decide +kernel
theorem low_wK24_S0 : writesWithin wK24.S0 limW = true := by decide +kernel
theorem low_wHead_S1 : writesWithin wHead.S1 limW = true := by decide +kernel
theorem low_wHead_S2 : writesWithin wHead.S2 limW = true := by decide +kernel
theorem low_wTend_S1 : writesWithin wTend.S1 limW = true := by decide +kernel
theorem low_wChunk_S0 : writesWithin wChunk.S0 limW = true := by decide +kernel
theorem low_wGrp_S0 : writesWithin wGrp.S0 limW = true := by decide +kernel
theorem low_wGrp_S1 : writesWithin wGrp.S1 limW = true := by decide +kernel
theorem low_wBlock_S0 : writesWithin wBlock.S0 limW = true := by decide +kernel
theorem low_wFilled_S2 : writesWithin wFilled.S2 limW = true := by decide +kernel
theorem low_wProd1_S1 : writesWithin wProd1.S1 limW = true := by decide +kernel
theorem low_wProd2_S0 : writesWithin wProd2.S0 limW = true := by decide +kernel
theorem low_wProd2_S1 : writesWithin wProd2.S1 limW = true := by decide +kernel
theorem low_wOnes4_S0 : writesWithin wOnes4.S0 limW = true := by decide +kernel
theorem low_wOnes4_S1 : writesWithin wOnes4.S1 limW = true := by decide +kernel
theorem low_wOnes16_S1 : writesWithin wOnes16.S1 limW = true := by decide +kernel
theorem low_wSide_S1 : writesWithin wSide.S1 limW = true := by decide +kernel
theorem low_wM1_S0 : writesWithin wM1.S0 limW = true := by decide +kernel
theorem low_wM1_S1 : writesWithin wM1.S1 limW = true := by decide +kernel
theorem low_wX1_S0 : writesWithin wX1.S0 limW = true := by decide +kernel
theorem low_wM2_S1 : writesWithin wM2.S1 limW = true := by decide +kernel
theorem low_wM3_S0 : writesWithin wM3.S0 limW = true := by decide +kernel
theorem low_wM3_S1 : writesWithin wM3.S1 limW = true := by decide +kernel
theorem low_wX2_S0 : writesWithin wX2.S0 limW = true := by decide +kernel
theorem low_wM4_S1 : writesWithin wM4.S1 limW = true := by decide +kernel
theorem low_wM5_S0 : writesWithin wM5.S0 limW = true := by decide +kernel
theorem low_wM5_S1 : writesWithin wM5.S1 limW = true := by decide +kernel
theorem low_wX3_S0 : writesWithin wX3.S0 limW = true := by decide +kernel
theorem low_wM6_S0 : writesWithin wM6.S0 limW = true := by decide +kernel
theorem low_wM6_S1 : writesWithin wM6.S1 limW = true := by decide +kernel

/-- **The leaves at a panic's block**: RSP the frame's word `8`. -/
theorem stops_rsp :
    (wHead.S0.reg .rsp == some (.ptr 0 8) && wChunk.S0.reg .rsp == some (.ptr 0 8) &&
      wFilled.S0.reg .rsp == some (.ptr 0 8) && wFilled.S1.reg .rsp == some (.ptr 0 8) &&
      wProd1.S0.reg .rsp == some (.ptr 0 8) && wOnes16.S0.reg .rsp == some (.ptr 0 8) &&
      wSide.S0.reg .rsp == some (.ptr 0 8) && wM2.S0.reg .rsp == some (.ptr 0 8) &&
      wM4.S0.reg .rsp == some (.ptr 0 8)) = true := by decide +kernel

/-- **`fill`'s arguments**: the block, `z0`, the stage, `len`, the columns. -/
theorem fill_args :
    (wBlock.S0.reg .rsp == some (.ptr 0 0) && wBlock.S0.reg .rdi == some (.var 31) &&
      wBlock.S0.reg .rsi == some (.var 29) && wBlock.S0.reg .rdx == some (.ptr 0 15552) &&
      wBlock.S0.reg .rcx == some (.var 33) && wBlock.S0.reg .r8 == some (.load 8 0 8) &&
      wBlock.S0.reg .r9 == some (.load 8 8 8)) = true := by decide +kernel

/-- **The products' arguments**: the leaves' `live` first slots into the stage of four, then the
fours' `live / 4` into the stage of sixteen. -/
theorem prod_args :
    (wFilled.S2.reg .rsp == some (.ptr 0 0) && wFilled.S2.reg .rdi == some (.var 40) &&
      wFilled.S2.reg .rsi == some (liveOf rowsS) && wFilled.S2.reg .rdx == some (.ptr 0 3264) &&
      wFilled.S2.reg .rcx == some (.bin .shr .W64 (liveOf rowsS) (.lit 2)) &&
      wProd1.S1.reg .rsp == some (.ptr 0 0) && wProd1.S1.reg .rdi == some (.var 42) &&
      wProd1.S1.reg .rsi == some (.var 43) && wProd1.S1.reg .rdx == some (.ptr 0 192) &&
      wProd1.S1.reg .rcx == some (.bin .shr .W64 (.var 44) (.lit 4))) = true := by decide +kernel


/-- **The copies' registers.** -/
theorem copy1_regs :
    (wSide.S1.reg .rsp == some (.ptr 0 0) && wSide.S1.reg .rdi == some dst1S && wSide.S1.reg .rsi == some (.var 40) &&
      wSide.S1.reg .rdx == some h1S && wSide.S1.reg .rbx == some dst1S &&
      wSide.S1.reg .r12 == some (.bin .sub .W64 n1S h1S) && wSide.S1.reg .r14 == some (.bin .add .W64 (.var 29) (.var 51)) &&
      wSide.S1.reg .r15 == some h1S && wSide.S1.reg .rbp == some (baseS (.var 50) 0) &&
      wM1.S0.reg .rax == some (.bin .and .W64 (.var 54) (.lit mask64)) &&
      wM1.S1.reg .rax == some (.bin .and .W64 (.var 54) (.lit mask64)) &&
      wM1.S1.reg .rbp == some (.bin .add .W64 hl1S (.bin .add .W64 (m24 (.var 55)) (.var 57))) &&
      wM1.S1.reg .rcx == some (.bin .add .W64 (.lit 32) (.bin .add .W64 hl1S (.var 40))) &&
      wX1.S0.reg .rsp == some (.ptr 0 0) &&
      wX1.S0.reg .rdi == some (.bin .add .W64 (.bin .or .W64 (.var 58) (.var 56)) (.var 53)) &&
      wX1.S0.reg .rsi == some (.bin .add .W64 (.bin .or .W64 (.var 58) (.var 56)) (.var 40)) &&
      wX1.S0.reg .rdx == some (.bin .and .W32 (.var 54) (.lit 56))) = true := by decide +kernel

theorem copy2_regs :
    (wM2.S1.reg .rsp == some (.ptr 0 0) && wM2.S1.reg .rdi == some dst2S && wM2.S1.reg .rsi == some (.ptr 0 3264) &&
      wM2.S1.reg .rdx == some h2S && wM2.S1.reg .rbx == some dst2S && wM2.S1.reg .r12 == some h2S &&
      wM2.S1.reg .r13 == some (.bin .sub .W64 n2S h2S) && wM2.S1.reg .r15 == some (baseS sideS 24) &&
      wM3.S0.reg .rax == some (.bin .and .W64 (.var 64) (.lit mask64)) &&
      wM3.S1.reg .rax == some (.bin .and .W64 (.var 64) (.lit mask64)) &&
      wM3.S1.reg .rcx == some (.bin .add .W64 (.var 65) (.bin .add .W64 q2S hl2S)) &&
      wM3.S1.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 65) (.bin .add .W64 q2S hl2S))) &&
      wM3.S1.reg .rdx == some (.bin .add .W64 hl2S (.ptr 0 3296)) &&
      wX2.S0.reg .rsp == some (.ptr 0 0) &&
      wX2.S0.reg .rdi == some (.bin .add .W64 (.bin .or .W64 (.var 66) (.var 63)) (.var 62)) &&
      wX2.S0.reg .rsi == some (.bin .add .W64 (.lit 3256) (.bin .add .W64 (.ptr 0 8) (.bin .or .W64 (.var 66) (.var 63)))) &&
      wX2.S0.reg .rdx == some (.bin .and .W32 (.var 64) (.lit 56))) = true := by decide +kernel

theorem copy3_regs :
    (wM4.S1.reg .rsp == some (.ptr 0 0) && wM4.S1.reg .rdi == some dst3S && wM4.S1.reg .rsi == some (.ptr 0 192) &&
      wM4.S1.reg .rdx == some h3S && wM4.S1.reg .rbx == some dst3S && wM4.S1.reg .rbp == some h3S &&
      wM4.S1.reg .r13 == some (.bin .sub .W64 n3S h3S) && wM4.S1.reg .r15 == some (baseS sideS 48) &&
      wM5.S0.reg .rax == some (.bin .and .W64 (.var 73) (.lit mask64)) &&
      wM5.S1.reg .rax == some (.bin .and .W64 (.var 73) (.lit mask64)) &&
      wM5.S1.reg .rcx == some (.bin .add .W64 (.var 74) (.bin .add .W64 q3S hl3S)) &&
      wM5.S1.reg .rsi == some (.bin .add .W64 (.lit 32) (.bin .add .W64 (.var 74) (.bin .add .W64 q3S hl3S))) &&
      wM5.S1.reg .rdx == some (.bin .add .W64 hl3S (.ptr 0 224)) &&
      wX3.S0.reg .rsp == some (.ptr 0 0) &&
      wX3.S0.reg .rdi == some (.bin .add .W64 (.bin .or .W64 (.var 75) (.var 72)) (.var 71)) &&
      wX3.S0.reg .rsi == some (.bin .add .W64 (.lit 184) (.bin .add .W64 (.ptr 0 8) (.bin .or .W64 (.var 75) (.var 72)))) &&
      wX3.S0.reg .rdx == some (.bin .and .W32 (.var 73) (.lit 56))) = true := by decide +kernel

/-- **The paddings' first slots.** -/
theorem pad_starts : wProd2.S1.reg .rax = some pad4S ∧ wOnes4.S1.reg .rax = some pad16S := by decide +kernel

end

end ProverX64V3Clmul.Pool.Leaves
