module

public import ProverAsm.Layout.FillJob.Jump.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Jump.Cuts
public import Elf.X64.Sym.Cfg.Div
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverAsm.Layout.FillJob.Block.Mul
public import ProverAsm.Bus.X64.LayoutTables.Leaf
public meta import Elf.X64.Sym.Cfg.Div
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverAsm.Layout.FillJob.Block.Buf
public meta import ProverAsm.Layout.FillJob.Block.Mul
public meta import ProverAsm.Bus.X64.LayoutTables.Leaf

/-!
# `JUMP`'s block closure: the walks of lookup 8's cuts

The walks from `cG8`, `cZ8` and `cM8`, lookup 8's cuts, which end the row: the row's stores, then the next row's
head (`cR`) or, at the block's last row, `F64::inv`'s call (`cV`). Their checks are here, apart from `Jump.Walks`,
with the walks whose states they read: the edges (`edge_cX8_n`, `key_cX8_n`) and the row's end (`end_cX8_n`: the
row's 14 values stored at row `j`, ghost 27; the ghosts kept; the next row and the running product at `cR`; RDI the
product at `F64::inv`'s call).
-/

namespace ProverAsm.Layout.FillJob.Jump

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Contract.Layout.FillJobJump (code bufOff frameSize)
open ProverAsm.Layout.FillJob.Block (slotOk mulR mkσ ren alNew svIs svKeep)
open ProverAsm.Bus.X64.LayoutTables (untouched)

set_option Elab.async false

@[expose] public section

sym_walk wZ8 := run code jt cuts cZ8.i cZ8.S
sym_walk wG8 := run code jt cuts cG8.i cG8.S
sym_walk wM8 := run code jt cuts cM8.i cM8.S
theorem edge_cZ8_cV_0 :
    callOk2 (mkσ edgeCap [100] cZ8 cV wZ8.S0) [(.rax, 100)] [] cZ8 cV 10 wZ8.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cZ8_cR_1 : edgeOk2 (mkσ edgeCap [] cZ8 cR wZ8.S1) cZ8 cR 10 wZ8.S1 dirtyAll = true := by
  decide +kernel
theorem key_cZ8_cR_1 : keysOk (mkσ edgeCap [] cZ8 cR wZ8.S1) = true := by decide +kernel
theorem edge_cZ8_cV_2 :
    callOk2 (mkσ edgeCap [100] cZ8 cV wZ8.S2) [(.rax, 100)] [] cZ8 cV 10 wZ8.S2 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cZ8_cR_3 : edgeOk2 (mkσ edgeCap [] cZ8 cR wZ8.S3) cZ8 cR 10 wZ8.S3 dirtyAll = true := by
  decide +kernel
theorem key_cZ8_cR_3 : keysOk (mkσ edgeCap [] cZ8 cR wZ8.S3) = true := by decide +kernel
theorem edge_cG8_cV_0 :
    callOk2 (mkσ edgeCap [100] cG8 cV wG8.S0) [(.rax, 100)] [] cG8 cV 10 wG8.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cG8_cR_1 : edgeOk2 (mkσ edgeCap [] cG8 cR wG8.S1) cG8 cR 10 wG8.S1 dirtyAll = true := by
  decide +kernel
theorem key_cG8_cR_1 : keysOk (mkσ edgeCap [] cG8 cR wG8.S1) = true := by decide +kernel
theorem edge_cG8_cV_2 :
    callOk2 (mkσ edgeCap [100] cG8 cV wG8.S2) [(.rax, 100)] [] cG8 cV 10 wG8.S2 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cG8_cR_3 : edgeOk2 (mkσ edgeCap [] cG8 cR wG8.S3) cG8 cR 10 wG8.S3 dirtyAll = true := by
  decide +kernel
theorem key_cG8_cR_3 : keysOk (mkσ edgeCap [] cG8 cR wG8.S3) = true := by decide +kernel
theorem edge_cM8_cV_0 :
    callOk2 (mkσ edgeCap [100] cM8 cV wM8.S0) [(.rax, 100)] [] cM8 cV 10 wM8.S0 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM8_cR_1 : edgeOk2 (mkσ edgeCap [] cM8 cR wM8.S1) cM8 cR 10 wM8.S1 dirtyAll = true := by
  decide +kernel
theorem key_cM8_cR_1 : keysOk (mkσ edgeCap [] cM8 cR wM8.S1) = true := by decide +kernel
theorem edge_cM8_cV_2 :
    callOk2 (mkσ edgeCap [100] cM8 cV wM8.S2) [(.rax, 100)] [] cM8 cV 10 wM8.S2 dirtyAll [] [] = true := by
  decide +kernel
theorem edge_cM8_cR_3 : edgeOk2 (mkσ edgeCap [] cM8 cR wM8.S3) cM8 cR 10 wM8.S3 dirtyAll = true := by
  decide +kernel
theorem key_cM8_cR_3 : keysOk (mkσ edgeCap [] cM8 cR wM8.S3) = true := by decide +kernel
theorem end_cG8_0 : svKeep (mkσ edgeCap [100] cG8 cV wG8.S0) (17 :: keepG ++ [220]) = true ∧
    wG8.S0.reg .rdi = some (.var 229) ∧ wG8.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG8.S0 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cG8_1 : svKeep (mkσ edgeCap [] cG8 cR wG8.S1) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cG8 cR wG8.S1) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, .var 229)] = true ∧
    writesWithin wG8.S1 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cG8_2 : svKeep (mkσ edgeCap [100] cG8 cV wG8.S2) (17 :: keepG ++ [220]) = true ∧
    wG8.S2.reg .rdi = some (mulR 9 (.var 229) (.var 228)) ∧ wG8.S2.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wG8.S2 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cG8_3 : svKeep (mkσ edgeCap [] cG8 cR wG8.S3) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cG8 cR wG8.S3) [(27, .bin .add .W64 (.var 27) (.lit 1)),
      (28, mulR 9 (.var 229) (.var 228))] = true ∧
    writesWithin wG8.S3 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cZ8_0 : svKeep (mkσ edgeCap [100] cZ8 cV wZ8.S0) (17 :: keepG ++ [220]) = true ∧
    wZ8.S0.reg .rdi = some (.var 229) ∧ wZ8.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ8.S0 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cZ8_1 : svKeep (mkσ edgeCap [] cZ8 cR wZ8.S1) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cZ8 cR wZ8.S1) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, .var 229)] = true ∧
    writesWithin wZ8.S1 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cZ8_2 : svKeep (mkσ edgeCap [100] cZ8 cV wZ8.S2) (17 :: keepG ++ [220]) = true ∧
    wZ8.S2.reg .rdi = some (mulR 9 (.var 229) (.var 228)) ∧ wZ8.S2.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wZ8.S2 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cZ8_3 : svKeep (mkσ edgeCap [] cZ8 cR wZ8.S3) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cZ8 cR wZ8.S3) [(27, .bin .add .W64 (.var 27) (.lit 1)),
      (28, mulR 9 (.var 229) (.var 228))] = true ∧
    writesWithin wZ8.S3 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cM8_0 : svKeep (mkσ edgeCap [100] cM8 cV wM8.S0) (17 :: keepG ++ [220]) = true ∧
    wM8.S0.reg .rdi = some (.var 229) ∧ wM8.S0.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM8.S0 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cM8_1 : svKeep (mkσ edgeCap [] cM8 cR wM8.S1) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cM8 cR wM8.S1) [(27, .bin .add .W64 (.var 27) (.lit 1)), (28, .var 229)] = true ∧
    writesWithin wM8.S1 [(0, 8, frameSize + 8)] = true := by
  decide +kernel
theorem end_cM8_2 : svKeep (mkσ edgeCap [100] cM8 cV wM8.S2) (17 :: keepG ++ [220]) = true ∧
    wM8.S2.reg .rdi = some (mulR 9 (.var 229) (.var 228)) ∧ wM8.S2.reg .rsp = some (.ptr 0 0) ∧
    writesWithin wM8.S2 [(0, 0, frameSize + 8)] = true := by
  decide +kernel
theorem end_cM8_3 : svKeep (mkσ edgeCap [] cM8 cR wM8.S3) (17 :: keepG ++ [220, 225]) = true ∧
    svIs (mkσ edgeCap [] cM8 cR wM8.S3) [(27, .bin .add .W64 (.var 27) (.lit 1)),
      (28, mulR 9 (.var 229) (.var 228))] = true ∧
    writesWithin wM8.S3 [(0, 8, frameSize + 8)] = true := by
  decide +kernel

/-! ## The row's stores, one column at a time

`col_cX8_n_c`: leaf `n` of lookup 8's cut stores column `c` of the row (`colOk`); `stores_cX8_n` assembles the 14. -/

/-- Column `c` of the row's stores: its 32 slots at `352 + 256 c` of the frame region, indexed by ghost 27. -/
def colOk (ws : List Write) (v : Sym) (c : Nat) : Bool :=
  (List.range 32).all fun k => Block.slotOk ws 0 (352 + 256 * c) (.var 27) ((rowVals v).getD c (.lit 0)) k

theorem storesOk_of_cols {ws : List Write} {v : Sym} (h : ∀ c < 14, colOk ws v c = true) :
    Block.storesOk ws 0 352 (.var 27) (rowVals v) = true := by
  unfold Block.storesOk
  exact List.all_eq_true.mpr fun c hc => h c (List.mem_range.mp hc)

theorem col_cG8_0_0 : colOk wG8.S0.mem (.load 13 0 8) 0 = true := by decide +kernel
theorem col_cG8_0_1 : colOk wG8.S0.mem (.load 13 0 8) 1 = true := by decide +kernel
theorem col_cG8_0_2 : colOk wG8.S0.mem (.load 13 0 8) 2 = true := by decide +kernel
theorem col_cG8_0_3 : colOk wG8.S0.mem (.load 13 0 8) 3 = true := by decide +kernel
theorem col_cG8_0_4 : colOk wG8.S0.mem (.load 13 0 8) 4 = true := by decide +kernel
theorem col_cG8_0_5 : colOk wG8.S0.mem (.load 13 0 8) 5 = true := by decide +kernel
theorem col_cG8_0_6 : colOk wG8.S0.mem (.load 13 0 8) 6 = true := by decide +kernel
theorem col_cG8_0_7 : colOk wG8.S0.mem (.load 13 0 8) 7 = true := by decide +kernel
theorem col_cG8_0_8 : colOk wG8.S0.mem (.load 13 0 8) 8 = true := by decide +kernel
theorem col_cG8_0_9 : colOk wG8.S0.mem (.load 13 0 8) 9 = true := by decide +kernel
theorem col_cG8_0_10 : colOk wG8.S0.mem (.load 13 0 8) 10 = true := by decide +kernel
theorem col_cG8_0_11 : colOk wG8.S0.mem (.load 13 0 8) 11 = true := by decide +kernel
theorem col_cG8_0_12 : colOk wG8.S0.mem (.load 13 0 8) 12 = true := by decide +kernel
theorem col_cG8_0_13 : colOk wG8.S0.mem (.load 13 0 8) 13 = true := by decide +kernel
theorem stores_cG8_0 : Block.storesOk wG8.S0.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cG8_0_0
    | 1, _ => col_cG8_0_1
    | 2, _ => col_cG8_0_2
    | 3, _ => col_cG8_0_3
    | 4, _ => col_cG8_0_4
    | 5, _ => col_cG8_0_5
    | 6, _ => col_cG8_0_6
    | 7, _ => col_cG8_0_7
    | 8, _ => col_cG8_0_8
    | 9, _ => col_cG8_0_9
    | 10, _ => col_cG8_0_10
    | 11, _ => col_cG8_0_11
    | 12, _ => col_cG8_0_12
    | 13, _ => col_cG8_0_13
    | _ + 14, h => absurd h (by omega)
theorem col_cG8_1_0 : colOk wG8.S1.mem (.load 13 0 8) 0 = true := by decide +kernel
theorem col_cG8_1_1 : colOk wG8.S1.mem (.load 13 0 8) 1 = true := by decide +kernel
theorem col_cG8_1_2 : colOk wG8.S1.mem (.load 13 0 8) 2 = true := by decide +kernel
theorem col_cG8_1_3 : colOk wG8.S1.mem (.load 13 0 8) 3 = true := by decide +kernel
theorem col_cG8_1_4 : colOk wG8.S1.mem (.load 13 0 8) 4 = true := by decide +kernel
theorem col_cG8_1_5 : colOk wG8.S1.mem (.load 13 0 8) 5 = true := by decide +kernel
theorem col_cG8_1_6 : colOk wG8.S1.mem (.load 13 0 8) 6 = true := by decide +kernel
theorem col_cG8_1_7 : colOk wG8.S1.mem (.load 13 0 8) 7 = true := by decide +kernel
theorem col_cG8_1_8 : colOk wG8.S1.mem (.load 13 0 8) 8 = true := by decide +kernel
theorem col_cG8_1_9 : colOk wG8.S1.mem (.load 13 0 8) 9 = true := by decide +kernel
theorem col_cG8_1_10 : colOk wG8.S1.mem (.load 13 0 8) 10 = true := by decide +kernel
theorem col_cG8_1_11 : colOk wG8.S1.mem (.load 13 0 8) 11 = true := by decide +kernel
theorem col_cG8_1_12 : colOk wG8.S1.mem (.load 13 0 8) 12 = true := by decide +kernel
theorem col_cG8_1_13 : colOk wG8.S1.mem (.load 13 0 8) 13 = true := by decide +kernel
theorem stores_cG8_1 : Block.storesOk wG8.S1.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cG8_1_0
    | 1, _ => col_cG8_1_1
    | 2, _ => col_cG8_1_2
    | 3, _ => col_cG8_1_3
    | 4, _ => col_cG8_1_4
    | 5, _ => col_cG8_1_5
    | 6, _ => col_cG8_1_6
    | 7, _ => col_cG8_1_7
    | 8, _ => col_cG8_1_8
    | 9, _ => col_cG8_1_9
    | 10, _ => col_cG8_1_10
    | 11, _ => col_cG8_1_11
    | 12, _ => col_cG8_1_12
    | 13, _ => col_cG8_1_13
    | _ + 14, h => absurd h (by omega)
theorem col_cG8_2_0 : colOk wG8.S2.mem (.load 13 0 8) 0 = true := by decide +kernel
theorem col_cG8_2_1 : colOk wG8.S2.mem (.load 13 0 8) 1 = true := by decide +kernel
theorem col_cG8_2_2 : colOk wG8.S2.mem (.load 13 0 8) 2 = true := by decide +kernel
theorem col_cG8_2_3 : colOk wG8.S2.mem (.load 13 0 8) 3 = true := by decide +kernel
theorem col_cG8_2_4 : colOk wG8.S2.mem (.load 13 0 8) 4 = true := by decide +kernel
theorem col_cG8_2_5 : colOk wG8.S2.mem (.load 13 0 8) 5 = true := by decide +kernel
theorem col_cG8_2_6 : colOk wG8.S2.mem (.load 13 0 8) 6 = true := by decide +kernel
theorem col_cG8_2_7 : colOk wG8.S2.mem (.load 13 0 8) 7 = true := by decide +kernel
theorem col_cG8_2_8 : colOk wG8.S2.mem (.load 13 0 8) 8 = true := by decide +kernel
theorem col_cG8_2_9 : colOk wG8.S2.mem (.load 13 0 8) 9 = true := by decide +kernel
theorem col_cG8_2_10 : colOk wG8.S2.mem (.load 13 0 8) 10 = true := by decide +kernel
theorem col_cG8_2_11 : colOk wG8.S2.mem (.load 13 0 8) 11 = true := by decide +kernel
theorem col_cG8_2_12 : colOk wG8.S2.mem (.load 13 0 8) 12 = true := by decide +kernel
theorem col_cG8_2_13 : colOk wG8.S2.mem (.load 13 0 8) 13 = true := by decide +kernel
theorem stores_cG8_2 : Block.storesOk wG8.S2.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cG8_2_0
    | 1, _ => col_cG8_2_1
    | 2, _ => col_cG8_2_2
    | 3, _ => col_cG8_2_3
    | 4, _ => col_cG8_2_4
    | 5, _ => col_cG8_2_5
    | 6, _ => col_cG8_2_6
    | 7, _ => col_cG8_2_7
    | 8, _ => col_cG8_2_8
    | 9, _ => col_cG8_2_9
    | 10, _ => col_cG8_2_10
    | 11, _ => col_cG8_2_11
    | 12, _ => col_cG8_2_12
    | 13, _ => col_cG8_2_13
    | _ + 14, h => absurd h (by omega)
theorem col_cG8_3_0 : colOk wG8.S3.mem (.load 13 0 8) 0 = true := by decide +kernel
theorem col_cG8_3_1 : colOk wG8.S3.mem (.load 13 0 8) 1 = true := by decide +kernel
theorem col_cG8_3_2 : colOk wG8.S3.mem (.load 13 0 8) 2 = true := by decide +kernel
theorem col_cG8_3_3 : colOk wG8.S3.mem (.load 13 0 8) 3 = true := by decide +kernel
theorem col_cG8_3_4 : colOk wG8.S3.mem (.load 13 0 8) 4 = true := by decide +kernel
theorem col_cG8_3_5 : colOk wG8.S3.mem (.load 13 0 8) 5 = true := by decide +kernel
theorem col_cG8_3_6 : colOk wG8.S3.mem (.load 13 0 8) 6 = true := by decide +kernel
theorem col_cG8_3_7 : colOk wG8.S3.mem (.load 13 0 8) 7 = true := by decide +kernel
theorem col_cG8_3_8 : colOk wG8.S3.mem (.load 13 0 8) 8 = true := by decide +kernel
theorem col_cG8_3_9 : colOk wG8.S3.mem (.load 13 0 8) 9 = true := by decide +kernel
theorem col_cG8_3_10 : colOk wG8.S3.mem (.load 13 0 8) 10 = true := by decide +kernel
theorem col_cG8_3_11 : colOk wG8.S3.mem (.load 13 0 8) 11 = true := by decide +kernel
theorem col_cG8_3_12 : colOk wG8.S3.mem (.load 13 0 8) 12 = true := by decide +kernel
theorem col_cG8_3_13 : colOk wG8.S3.mem (.load 13 0 8) 13 = true := by decide +kernel
theorem stores_cG8_3 : Block.storesOk wG8.S3.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cG8_3_0
    | 1, _ => col_cG8_3_1
    | 2, _ => col_cG8_3_2
    | 3, _ => col_cG8_3_3
    | 4, _ => col_cG8_3_4
    | 5, _ => col_cG8_3_5
    | 6, _ => col_cG8_3_6
    | 7, _ => col_cG8_3_7
    | 8, _ => col_cG8_3_8
    | 9, _ => col_cG8_3_9
    | 10, _ => col_cG8_3_10
    | 11, _ => col_cG8_3_11
    | 12, _ => col_cG8_3_12
    | 13, _ => col_cG8_3_13
    | _ + 14, h => absurd h (by omega)
theorem col_cZ8_0_0 : colOk wZ8.S0.mem (.load 13 0 8) 0 = true := by decide +kernel
theorem col_cZ8_0_1 : colOk wZ8.S0.mem (.load 13 0 8) 1 = true := by decide +kernel
theorem col_cZ8_0_2 : colOk wZ8.S0.mem (.load 13 0 8) 2 = true := by decide +kernel
theorem col_cZ8_0_3 : colOk wZ8.S0.mem (.load 13 0 8) 3 = true := by decide +kernel
theorem col_cZ8_0_4 : colOk wZ8.S0.mem (.load 13 0 8) 4 = true := by decide +kernel
theorem col_cZ8_0_5 : colOk wZ8.S0.mem (.load 13 0 8) 5 = true := by decide +kernel
theorem col_cZ8_0_6 : colOk wZ8.S0.mem (.load 13 0 8) 6 = true := by decide +kernel
theorem col_cZ8_0_7 : colOk wZ8.S0.mem (.load 13 0 8) 7 = true := by decide +kernel
theorem col_cZ8_0_8 : colOk wZ8.S0.mem (.load 13 0 8) 8 = true := by decide +kernel
theorem col_cZ8_0_9 : colOk wZ8.S0.mem (.load 13 0 8) 9 = true := by decide +kernel
theorem col_cZ8_0_10 : colOk wZ8.S0.mem (.load 13 0 8) 10 = true := by decide +kernel
theorem col_cZ8_0_11 : colOk wZ8.S0.mem (.load 13 0 8) 11 = true := by decide +kernel
theorem col_cZ8_0_12 : colOk wZ8.S0.mem (.load 13 0 8) 12 = true := by decide +kernel
theorem col_cZ8_0_13 : colOk wZ8.S0.mem (.load 13 0 8) 13 = true := by decide +kernel
theorem stores_cZ8_0 : Block.storesOk wZ8.S0.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cZ8_0_0
    | 1, _ => col_cZ8_0_1
    | 2, _ => col_cZ8_0_2
    | 3, _ => col_cZ8_0_3
    | 4, _ => col_cZ8_0_4
    | 5, _ => col_cZ8_0_5
    | 6, _ => col_cZ8_0_6
    | 7, _ => col_cZ8_0_7
    | 8, _ => col_cZ8_0_8
    | 9, _ => col_cZ8_0_9
    | 10, _ => col_cZ8_0_10
    | 11, _ => col_cZ8_0_11
    | 12, _ => col_cZ8_0_12
    | 13, _ => col_cZ8_0_13
    | _ + 14, h => absurd h (by omega)
theorem col_cZ8_1_0 : colOk wZ8.S1.mem (.load 13 0 8) 0 = true := by decide +kernel
theorem col_cZ8_1_1 : colOk wZ8.S1.mem (.load 13 0 8) 1 = true := by decide +kernel
theorem col_cZ8_1_2 : colOk wZ8.S1.mem (.load 13 0 8) 2 = true := by decide +kernel
theorem col_cZ8_1_3 : colOk wZ8.S1.mem (.load 13 0 8) 3 = true := by decide +kernel
theorem col_cZ8_1_4 : colOk wZ8.S1.mem (.load 13 0 8) 4 = true := by decide +kernel
theorem col_cZ8_1_5 : colOk wZ8.S1.mem (.load 13 0 8) 5 = true := by decide +kernel
theorem col_cZ8_1_6 : colOk wZ8.S1.mem (.load 13 0 8) 6 = true := by decide +kernel
theorem col_cZ8_1_7 : colOk wZ8.S1.mem (.load 13 0 8) 7 = true := by decide +kernel
theorem col_cZ8_1_8 : colOk wZ8.S1.mem (.load 13 0 8) 8 = true := by decide +kernel
theorem col_cZ8_1_9 : colOk wZ8.S1.mem (.load 13 0 8) 9 = true := by decide +kernel
theorem col_cZ8_1_10 : colOk wZ8.S1.mem (.load 13 0 8) 10 = true := by decide +kernel
theorem col_cZ8_1_11 : colOk wZ8.S1.mem (.load 13 0 8) 11 = true := by decide +kernel
theorem col_cZ8_1_12 : colOk wZ8.S1.mem (.load 13 0 8) 12 = true := by decide +kernel
theorem col_cZ8_1_13 : colOk wZ8.S1.mem (.load 13 0 8) 13 = true := by decide +kernel
theorem stores_cZ8_1 : Block.storesOk wZ8.S1.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cZ8_1_0
    | 1, _ => col_cZ8_1_1
    | 2, _ => col_cZ8_1_2
    | 3, _ => col_cZ8_1_3
    | 4, _ => col_cZ8_1_4
    | 5, _ => col_cZ8_1_5
    | 6, _ => col_cZ8_1_6
    | 7, _ => col_cZ8_1_7
    | 8, _ => col_cZ8_1_8
    | 9, _ => col_cZ8_1_9
    | 10, _ => col_cZ8_1_10
    | 11, _ => col_cZ8_1_11
    | 12, _ => col_cZ8_1_12
    | 13, _ => col_cZ8_1_13
    | _ + 14, h => absurd h (by omega)
theorem col_cZ8_2_0 : colOk wZ8.S2.mem (.load 13 0 8) 0 = true := by decide +kernel
theorem col_cZ8_2_1 : colOk wZ8.S2.mem (.load 13 0 8) 1 = true := by decide +kernel
theorem col_cZ8_2_2 : colOk wZ8.S2.mem (.load 13 0 8) 2 = true := by decide +kernel
theorem col_cZ8_2_3 : colOk wZ8.S2.mem (.load 13 0 8) 3 = true := by decide +kernel
theorem col_cZ8_2_4 : colOk wZ8.S2.mem (.load 13 0 8) 4 = true := by decide +kernel
theorem col_cZ8_2_5 : colOk wZ8.S2.mem (.load 13 0 8) 5 = true := by decide +kernel
theorem col_cZ8_2_6 : colOk wZ8.S2.mem (.load 13 0 8) 6 = true := by decide +kernel
theorem col_cZ8_2_7 : colOk wZ8.S2.mem (.load 13 0 8) 7 = true := by decide +kernel
theorem col_cZ8_2_8 : colOk wZ8.S2.mem (.load 13 0 8) 8 = true := by decide +kernel
theorem col_cZ8_2_9 : colOk wZ8.S2.mem (.load 13 0 8) 9 = true := by decide +kernel
theorem col_cZ8_2_10 : colOk wZ8.S2.mem (.load 13 0 8) 10 = true := by decide +kernel
theorem col_cZ8_2_11 : colOk wZ8.S2.mem (.load 13 0 8) 11 = true := by decide +kernel
theorem col_cZ8_2_12 : colOk wZ8.S2.mem (.load 13 0 8) 12 = true := by decide +kernel
theorem col_cZ8_2_13 : colOk wZ8.S2.mem (.load 13 0 8) 13 = true := by decide +kernel
theorem stores_cZ8_2 : Block.storesOk wZ8.S2.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cZ8_2_0
    | 1, _ => col_cZ8_2_1
    | 2, _ => col_cZ8_2_2
    | 3, _ => col_cZ8_2_3
    | 4, _ => col_cZ8_2_4
    | 5, _ => col_cZ8_2_5
    | 6, _ => col_cZ8_2_6
    | 7, _ => col_cZ8_2_7
    | 8, _ => col_cZ8_2_8
    | 9, _ => col_cZ8_2_9
    | 10, _ => col_cZ8_2_10
    | 11, _ => col_cZ8_2_11
    | 12, _ => col_cZ8_2_12
    | 13, _ => col_cZ8_2_13
    | _ + 14, h => absurd h (by omega)
theorem col_cZ8_3_0 : colOk wZ8.S3.mem (.load 13 0 8) 0 = true := by decide +kernel
theorem col_cZ8_3_1 : colOk wZ8.S3.mem (.load 13 0 8) 1 = true := by decide +kernel
theorem col_cZ8_3_2 : colOk wZ8.S3.mem (.load 13 0 8) 2 = true := by decide +kernel
theorem col_cZ8_3_3 : colOk wZ8.S3.mem (.load 13 0 8) 3 = true := by decide +kernel
theorem col_cZ8_3_4 : colOk wZ8.S3.mem (.load 13 0 8) 4 = true := by decide +kernel
theorem col_cZ8_3_5 : colOk wZ8.S3.mem (.load 13 0 8) 5 = true := by decide +kernel
theorem col_cZ8_3_6 : colOk wZ8.S3.mem (.load 13 0 8) 6 = true := by decide +kernel
theorem col_cZ8_3_7 : colOk wZ8.S3.mem (.load 13 0 8) 7 = true := by decide +kernel
theorem col_cZ8_3_8 : colOk wZ8.S3.mem (.load 13 0 8) 8 = true := by decide +kernel
theorem col_cZ8_3_9 : colOk wZ8.S3.mem (.load 13 0 8) 9 = true := by decide +kernel
theorem col_cZ8_3_10 : colOk wZ8.S3.mem (.load 13 0 8) 10 = true := by decide +kernel
theorem col_cZ8_3_11 : colOk wZ8.S3.mem (.load 13 0 8) 11 = true := by decide +kernel
theorem col_cZ8_3_12 : colOk wZ8.S3.mem (.load 13 0 8) 12 = true := by decide +kernel
theorem col_cZ8_3_13 : colOk wZ8.S3.mem (.load 13 0 8) 13 = true := by decide +kernel
theorem stores_cZ8_3 : Block.storesOk wZ8.S3.mem 0 352 (.var 27) (rowVals (.load 13 0 8)) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cZ8_3_0
    | 1, _ => col_cZ8_3_1
    | 2, _ => col_cZ8_3_2
    | 3, _ => col_cZ8_3_3
    | 4, _ => col_cZ8_3_4
    | 5, _ => col_cZ8_3_5
    | 6, _ => col_cZ8_3_6
    | 7, _ => col_cZ8_3_7
    | 8, _ => col_cZ8_3_8
    | 9, _ => col_cZ8_3_9
    | 10, _ => col_cZ8_3_10
    | 11, _ => col_cZ8_3_11
    | 12, _ => col_cZ8_3_12
    | 13, _ => col_cZ8_3_13
    | _ + 14, h => absurd h (by omega)
theorem col_cM8_0_0 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 0 = true := by decide +kernel
theorem col_cM8_0_1 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 1 = true := by decide +kernel
theorem col_cM8_0_2 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 2 = true := by decide +kernel
theorem col_cM8_0_3 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 3 = true := by decide +kernel
theorem col_cM8_0_4 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 4 = true := by decide +kernel
theorem col_cM8_0_5 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 5 = true := by decide +kernel
theorem col_cM8_0_6 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 6 = true := by decide +kernel
theorem col_cM8_0_7 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 7 = true := by decide +kernel
theorem col_cM8_0_8 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 8 = true := by decide +kernel
theorem col_cM8_0_9 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 9 = true := by decide +kernel
theorem col_cM8_0_10 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 10 = true := by decide +kernel
theorem col_cM8_0_11 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 11 = true := by decide +kernel
theorem col_cM8_0_12 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 12 = true := by decide +kernel
theorem col_cM8_0_13 : colOk wM8.S0.mem (redS (.var 100) (.var 102)) 13 = true := by decide +kernel
theorem stores_cM8_0 : Block.storesOk wM8.S0.mem 0 352 (.var 27) (rowVals (redS (.var 100) (.var 102))) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cM8_0_0
    | 1, _ => col_cM8_0_1
    | 2, _ => col_cM8_0_2
    | 3, _ => col_cM8_0_3
    | 4, _ => col_cM8_0_4
    | 5, _ => col_cM8_0_5
    | 6, _ => col_cM8_0_6
    | 7, _ => col_cM8_0_7
    | 8, _ => col_cM8_0_8
    | 9, _ => col_cM8_0_9
    | 10, _ => col_cM8_0_10
    | 11, _ => col_cM8_0_11
    | 12, _ => col_cM8_0_12
    | 13, _ => col_cM8_0_13
    | _ + 14, h => absurd h (by omega)
theorem col_cM8_1_0 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 0 = true := by decide +kernel
theorem col_cM8_1_1 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 1 = true := by decide +kernel
theorem col_cM8_1_2 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 2 = true := by decide +kernel
theorem col_cM8_1_3 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 3 = true := by decide +kernel
theorem col_cM8_1_4 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 4 = true := by decide +kernel
theorem col_cM8_1_5 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 5 = true := by decide +kernel
theorem col_cM8_1_6 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 6 = true := by decide +kernel
theorem col_cM8_1_7 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 7 = true := by decide +kernel
theorem col_cM8_1_8 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 8 = true := by decide +kernel
theorem col_cM8_1_9 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 9 = true := by decide +kernel
theorem col_cM8_1_10 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 10 = true := by decide +kernel
theorem col_cM8_1_11 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 11 = true := by decide +kernel
theorem col_cM8_1_12 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 12 = true := by decide +kernel
theorem col_cM8_1_13 : colOk wM8.S1.mem (redS (.var 100) (.var 102)) 13 = true := by decide +kernel
theorem stores_cM8_1 : Block.storesOk wM8.S1.mem 0 352 (.var 27) (rowVals (redS (.var 100) (.var 102))) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cM8_1_0
    | 1, _ => col_cM8_1_1
    | 2, _ => col_cM8_1_2
    | 3, _ => col_cM8_1_3
    | 4, _ => col_cM8_1_4
    | 5, _ => col_cM8_1_5
    | 6, _ => col_cM8_1_6
    | 7, _ => col_cM8_1_7
    | 8, _ => col_cM8_1_8
    | 9, _ => col_cM8_1_9
    | 10, _ => col_cM8_1_10
    | 11, _ => col_cM8_1_11
    | 12, _ => col_cM8_1_12
    | 13, _ => col_cM8_1_13
    | _ + 14, h => absurd h (by omega)
theorem col_cM8_2_0 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 0 = true := by decide +kernel
theorem col_cM8_2_1 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 1 = true := by decide +kernel
theorem col_cM8_2_2 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 2 = true := by decide +kernel
theorem col_cM8_2_3 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 3 = true := by decide +kernel
theorem col_cM8_2_4 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 4 = true := by decide +kernel
theorem col_cM8_2_5 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 5 = true := by decide +kernel
theorem col_cM8_2_6 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 6 = true := by decide +kernel
theorem col_cM8_2_7 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 7 = true := by decide +kernel
theorem col_cM8_2_8 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 8 = true := by decide +kernel
theorem col_cM8_2_9 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 9 = true := by decide +kernel
theorem col_cM8_2_10 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 10 = true := by decide +kernel
theorem col_cM8_2_11 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 11 = true := by decide +kernel
theorem col_cM8_2_12 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 12 = true := by decide +kernel
theorem col_cM8_2_13 : colOk wM8.S2.mem (redS (.var 100) (.var 102)) 13 = true := by decide +kernel
theorem stores_cM8_2 : Block.storesOk wM8.S2.mem 0 352 (.var 27) (rowVals (redS (.var 100) (.var 102))) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cM8_2_0
    | 1, _ => col_cM8_2_1
    | 2, _ => col_cM8_2_2
    | 3, _ => col_cM8_2_3
    | 4, _ => col_cM8_2_4
    | 5, _ => col_cM8_2_5
    | 6, _ => col_cM8_2_6
    | 7, _ => col_cM8_2_7
    | 8, _ => col_cM8_2_8
    | 9, _ => col_cM8_2_9
    | 10, _ => col_cM8_2_10
    | 11, _ => col_cM8_2_11
    | 12, _ => col_cM8_2_12
    | 13, _ => col_cM8_2_13
    | _ + 14, h => absurd h (by omega)
theorem col_cM8_3_0 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 0 = true := by decide +kernel
theorem col_cM8_3_1 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 1 = true := by decide +kernel
theorem col_cM8_3_2 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 2 = true := by decide +kernel
theorem col_cM8_3_3 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 3 = true := by decide +kernel
theorem col_cM8_3_4 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 4 = true := by decide +kernel
theorem col_cM8_3_5 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 5 = true := by decide +kernel
theorem col_cM8_3_6 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 6 = true := by decide +kernel
theorem col_cM8_3_7 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 7 = true := by decide +kernel
theorem col_cM8_3_8 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 8 = true := by decide +kernel
theorem col_cM8_3_9 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 9 = true := by decide +kernel
theorem col_cM8_3_10 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 10 = true := by decide +kernel
theorem col_cM8_3_11 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 11 = true := by decide +kernel
theorem col_cM8_3_12 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 12 = true := by decide +kernel
theorem col_cM8_3_13 : colOk wM8.S3.mem (redS (.var 100) (.var 102)) 13 = true := by decide +kernel
theorem stores_cM8_3 : Block.storesOk wM8.S3.mem 0 352 (.var 27) (rowVals (redS (.var 100) (.var 102))) = true :=
  storesOk_of_cols fun c hc => match c, hc with
    | 0, _ => col_cM8_3_0
    | 1, _ => col_cM8_3_1
    | 2, _ => col_cM8_3_2
    | 3, _ => col_cM8_3_3
    | 4, _ => col_cM8_3_4
    | 5, _ => col_cM8_3_5
    | 6, _ => col_cM8_3_6
    | 7, _ => col_cM8_3_7
    | 8, _ => col_cM8_3_8
    | 9, _ => col_cM8_3_9
    | 10, _ => col_cM8_3_10
    | 11, _ => col_cM8_3_11
    | 12, _ => col_cM8_3_12
    | 13, _ => col_cM8_3_13
    | _ + 14, h => absurd h (by omega)

end

end ProverAsm.Layout.FillJob.Jump
