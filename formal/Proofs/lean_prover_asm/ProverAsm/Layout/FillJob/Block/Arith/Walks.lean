module

public import ProverAsm.Layout.FillJob.Block.Arith.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Layout.FillJob.Block.Buf
public import ProverAsm.Layout.FillJob.Block.Reduce
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.Rt
public meta import ProverAsm.Layout.FillJob.Block.Arith.Cuts

/-!
# `Arith`'s block closure: the walks between its cuts (`Block.Arith.Cuts`)

`wHd` from the start: the guard (`32 t ≥ nRows` or an empty block, to the end, 730), else the row count and the
first row's head (127). `wLoop` from a row's head: the chunk and the row's offset (`rowC`, a panic for an index out
of bounds); `wRow` the row's `pc` and its `Op`'s address (`opC`, a panic past the program); `wOp` the tag (a panic
if neither `XOR`'s nor `MUL`'s), the operands, the first cell's page (`pgA`), or with no such page the second's
(`pgB`) or the cell `Cell::UNWRITTEN` (`celA`); `wPgA`, `wPgB` the pages' cells; `wCelA`, `wCelB` the cells' limbs,
then site 1. From each site's cuts, `wG s`, `wC s`, `wI s`, `wR s`, `wLo s`: the site's value, then the next site
(its `gpow[x]` load, its `Once` read and `OnceLock::initialize`'s call), or after site 9 the row's fifteen words
stored and the next row's head or the end. `wC s` also reaches `clmul`'s call and the `TABLES` length checks'
panics.

Every edge check (`edgeOk2`, `callOk2`), every leaf's writes (`frameOk1`) and every stop's RSP is decided here, by
the kernel, in the walks' own module.
-/

namespace ProverAsm.Layout.FillJob.Block.Arith

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk wHd := run code (jumpTable code) [127, 730] hd.i hd.S
sym_walk wLoop := run code (jumpTable code) cuts loopC.i loopC.S
sym_walk wRow := run code (jumpTable code) cuts rowC.i rowC.S
sym_walk wOp := run code (jumpTable code) cuts opC.i opC.S
sym_walk wPgA := run code (jumpTable code) cuts pgA.i pgA.S
sym_walk wPgB := run code (jumpTable code) cuts pgB.i pgB.S
sym_walk wCelA := run code (jumpTable code) cuts celA.i celA.S
sym_walk wCelB := run code (jumpTable code) cuts celB.i celB.S

sym_walk wG1 := run code (jumpTable code) cuts (gC 1).i (gC 1).S
sym_walk wC1 := run code (jumpTable code) cuts (cC 1).i (cC 1).S
sym_walk wI1 := run code (jumpTable code) cuts (iC 1).i (iC 1).S
sym_walk wR1 := run code (jumpTable code) cuts (rC 1).i (rC 1).S
sym_walk wLo1 := run code (jumpTable code) cuts (loC 1).i (loC 1).S

sym_walk wG2 := run code (jumpTable code) cuts (gC 2).i (gC 2).S
sym_walk wC2 := run code (jumpTable code) cuts (cC 2).i (cC 2).S
sym_walk wI2 := run code (jumpTable code) cuts (iC 2).i (iC 2).S
sym_walk wR2 := run code (jumpTable code) cuts (rC 2).i (rC 2).S
sym_walk wLo2 := run code (jumpTable code) cuts (loC 2).i (loC 2).S

sym_walk wG3 := run code (jumpTable code) cuts (gC 3).i (gC 3).S
sym_walk wC3 := run code (jumpTable code) cuts (cC 3).i (cC 3).S
sym_walk wI3 := run code (jumpTable code) cuts (iC 3).i (iC 3).S
sym_walk wR3 := run code (jumpTable code) cuts (rC 3).i (rC 3).S
sym_walk wLo3 := run code (jumpTable code) cuts (loC 3).i (loC 3).S

sym_walk wG4 := run code (jumpTable code) cuts (gC 4).i (gC 4).S
sym_walk wC4 := run code (jumpTable code) cuts (cC 4).i (cC 4).S
sym_walk wI4 := run code (jumpTable code) cuts (iC 4).i (iC 4).S
sym_walk wR4 := run code (jumpTable code) cuts (rC 4).i (rC 4).S
sym_walk wLo4 := run code (jumpTable code) cuts (loC 4).i (loC 4).S

sym_walk wG5 := run code (jumpTable code) cuts (gC 5).i (gC 5).S
sym_walk wC5 := run code (jumpTable code) cuts (cC 5).i (cC 5).S
sym_walk wI5 := run code (jumpTable code) cuts (iC 5).i (iC 5).S
sym_walk wR5 := run code (jumpTable code) cuts (rC 5).i (rC 5).S
sym_walk wLo5 := run code (jumpTable code) cuts (loC 5).i (loC 5).S

sym_walk wG6 := run code (jumpTable code) cuts (gC 6).i (gC 6).S
sym_walk wC6 := run code (jumpTable code) cuts (cC 6).i (cC 6).S
sym_walk wI6 := run code (jumpTable code) cuts (iC 6).i (iC 6).S
sym_walk wR6 := run code (jumpTable code) cuts (rC 6).i (rC 6).S
sym_walk wLo6 := run code (jumpTable code) cuts (loC 6).i (loC 6).S

sym_walk wG7 := run code (jumpTable code) cuts (gC 7).i (gC 7).S
sym_walk wC7 := run code (jumpTable code) cuts (cC 7).i (cC 7).S
sym_walk wI7 := run code (jumpTable code) cuts (iC 7).i (iC 7).S
sym_walk wR7 := run code (jumpTable code) cuts (rC 7).i (rC 7).S
sym_walk wLo7 := run code (jumpTable code) cuts (loC 7).i (loC 7).S

sym_walk wG8 := run code (jumpTable code) cuts (gC 8).i (gC 8).S
sym_walk wC8 := run code (jumpTable code) cuts (cC 8).i (cC 8).S
sym_walk wI8 := run code (jumpTable code) cuts (iC 8).i (iC 8).S
sym_walk wR8 := run code (jumpTable code) cuts (rC 8).i (rC 8).S
sym_walk wLo8 := run code (jumpTable code) cuts (loC 8).i (loC 8).S

sym_walk wG9 := run code (jumpTable code) cuts (gC 9).i (gC 9).S
sym_walk wC9 := run code (jumpTable code) cuts (cC 9).i (cC 9).S
sym_walk wI9 := run code (jumpTable code) cuts (iC 9).i (iC 9).S
sym_walk wR9 := run code (jumpTable code) cuts (rC 9).i (rC 9).S
sym_walk wLo9 := run code (jumpTable code) (loCuts 9) (loC 9).i (loC 9).S

/-! ## The calls of stop entries, each walked from `stopS` -/

sym_walk wStop841 := run code (jumpTable code) [] 841 stopS
sym_walk wStop861 := run code (jumpTable code) [] 861 stopS
sym_walk wStop877 := run code (jumpTable code) [] 877 stopS

/-- A leaf's writes lie in the frame region and miss the live slots, and the buffer when `buf` (`Shape.frameOk`). -/
def frameOk1 (buf : Bool) (S : SState) : Bool := (shape true).frameOk buf S

/-! ## RSP at the end and at the calls: the frame's, `8` into region 0, or the callees' return slot -/

/-- The end's RSP, past the guard. -/
theorem wHd_rsp : wHd.S0.reg .rsp = some (.ptr 0 8) := by decide +kernel

/-! ## The edges: every leaf at a cut passes `edgeOk2` or `callOk2` (the calls: `OnceLock::initialize`, writing
`TABLES`' 56 bytes, and `clmul`, its product's words in RAX and RDX the ghosts 44, 45) -/

/-- `wHd`'s leaf 2 to `loopC`. -/
def σHd_2 : List (Nat × Sym) := [(26, (.lit 0)), (27, (.var 27)), (36, (NativeRustcX64.Sym.ite
  (NativeRustcX64.SBool.not
    (NativeRustcX64.SBool.cmp
      (NativeRustcX64.CmpOp.ult)
      (Width.W64)
      (NativeRustcX64.Sym.ite
        (NativeRustcX64.SBool.cmp
          (NativeRustcX64.CmpOp.ult)
          (Width.W64)
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.var 47)
            (NativeRustcX64.Sym.var 46))
          (NativeRustcX64.Sym.bin
            (NativeRustcX64.BinOp.add)
            (Width.W64)
            (NativeRustcX64.Sym.var 47)
            (NativeRustcX64.Sym.var 49)))
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.add)
          (Width.W64)
          (NativeRustcX64.Sym.var 47)
          (NativeRustcX64.Sym.var 46))
        (NativeRustcX64.Sym.bin
          (NativeRustcX64.BinOp.add)
          (Width.W64)
          (NativeRustcX64.Sym.var 47)
          (NativeRustcX64.Sym.var 49)))
      (NativeRustcX64.Sym.lit 32)))
  (NativeRustcX64.Sym.lit 32)
  (NativeRustcX64.Sym.ite
    (NativeRustcX64.SBool.cmp
      (NativeRustcX64.CmpOp.ult)
      (Width.W64)
      (NativeRustcX64.Sym.bin
        (NativeRustcX64.BinOp.add)
        (Width.W64)
        (NativeRustcX64.Sym.var 47)
        (NativeRustcX64.Sym.var 46))
      (NativeRustcX64.Sym.bin
        (NativeRustcX64.BinOp.add)
        (Width.W64)
        (NativeRustcX64.Sym.var 47)
        (NativeRustcX64.Sym.var 49)))
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.add)
      (Width.W64)
      (NativeRustcX64.Sym.var 47)
      (NativeRustcX64.Sym.var 46))
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.add)
      (Width.W64)
      (NativeRustcX64.Sym.var 47)
      (NativeRustcX64.Sym.var 49))))), (24, (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 0) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.lit 0) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wHd_edges :
    (edgeOk2 σHd_2 hd loopC 6 wHd.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLoop`'s leaf 2 to `rowC`. -/
def σLoop_2 : List (Nat × Sym) := [(37, (.load 6 8 8)), (51, (.bin .add .W64 (.bin .and .W32 (.bin .add .W64 (.var 26) (.var 27)) (.lit 16383)) (.bin .mul .W64 (.bin .and .W32 (.bin .add .W64 (.var 26) (.var 27)) (.lit 16383)) (.lit 2)))), (26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (23, (.bin .add .W64 (.load 6 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .and .W32 (.bin .add .W64 (.var 26) (.var 27)) (.lit 16383)) (.bin .mul .W64 (.bin .and .W32 (.bin .add .W64 (.var 26) (.var 27)) (.lit 16383)) (.lit 2))) (.lit 8))))]

theorem wLoop_edges :
    (edgeOk2 σLoop_2 loopC rowC 7 wLoop.S2 dirtyAll) = true := by
  decide +kernel

/-- `wRow`'s leaf 1 to `opC`. -/
def σRow_1 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 7 0 4)), (37, (.var 37)), (51, (.var 51)), (52, (.load 3 56 8)), (53, (.bin .shl .W64 (.bin .add .W64 (.load 7 0 4) (.bin .mul .W64 (.load 7 0 4) (.lit 2))) (.lit 4))), (54, (.bin .add .W64 (.load 3 56 8) (.bin .shl .W64 (.bin .add .W64 (.load 7 0 4) (.bin .mul .W64 (.load 7 0 4) (.lit 2))) (.lit 4)))), (27, (.var 27)), (36, (.var 36)), (25, (.bin .add .W64 (.load 3 56 8) (.bin .shl .W64 (.bin .add .W64 (.load 7 0 4) (.bin .mul .W64 (.load 7 0 4) (.lit 2))) (.lit 4)))), (59, (.load 3 32 8))]

theorem wRow_edges :
    (edgeOk2 σRow_1 rowC opC 7 wRow.S1 dirtyAll) = true := by
  decide +kernel

/-- `wOp`'s leaf 1 to `celA`. -/
def σOp_1 : List (Nat × Sym) := [(26, (.var 26)), (38, (.var 38)), (55, (.load 6 4 4)), (56, (.load 7 4 4)), (57, (.load 7 8 4)), (86, (NativeRustcX64.Sym.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")), (89, (.lit 0)), (88, (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.load 6 4 4) (.load 7 8 4)))), (27, (.var 27)), (36, (.var 36)), (90, (.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 51) (.lit 8)))), (58, (.load 7 12 4)), (86, (NativeRustcX64.Sym.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178"))]

/-- `wOp`'s leaf 2 to `pgB`. -/
def σOp_2 : List (Nat × Sym) := [(26, (.var 26)), (38, (.var 38)), (54, (.var 54)), (55, (.load 6 4 4)), (56, (.load 7 4 4)), (77, (.load 8 16 8)), (57, (.load 7 8 4)), (86, (NativeRustcX64.Sym.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")), (88, (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.load 6 4 4) (.load 7 8 4)))), (79, (.load 8 8 8)), (81, (.bin .shr .W32 (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.load 6 4 4) (.load 7 8 4))) (.lit 16))), (27, (.var 27)), (36, (.var 36)), (90, (.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 51) (.lit 8)))), (85, (.bin .add .W64 (.load 8 8 8) (.bin .mul .W64 (.bin .shr .W32 (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.load 6 4 4) (.load 7 8 4))) (.lit 16)) (.lit 8))))]

/-- `wOp`'s leaf 3 to `pgA`. -/
def σOp_3 : List (Nat × Sym) := [(26, (.var 26)), (38, (.var 38)), (54, (.var 54)), (55, (.load 6 4 4)), (56, (.load 7 4 4)), (77, (.load 8 16 8)), (83, (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.load 6 4 4) (.load 7 4 4)))), (78, (.load 3 32 8)), (79, (.load 8 8 8)), (80, (.bin .shr .W32 (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.load 6 4 4) (.load 7 4 4))) (.lit 16))), (27, (.var 27)), (36, (.var 36)), (90, (.bin .add .W64 (.var 37) (.bin .mul .W64 (.var 51) (.lit 8)))), (84, (.bin .add .W64 (.load 8 8 8) (.bin .mul .W64 (.bin .shr .W32 (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.load 6 4 4) (.load 7 4 4))) (.lit 16)) (.lit 8))))]

theorem wOp_edges :
    (edgeOk2 σOp_1 opC celA 7 wOp.S1 dirtyAll &&
      edgeOk2 σOp_2 opC pgB 9 wOp.S2 dirtyAll &&
      edgeOk2 σOp_3 opC pgA 9 wOp.S3 dirtyAll) = true := by
  decide +kernel

/-- `wPgA`'s leaf 0 to `celA`. -/
def σPgA_0 : List (Nat × Sym) := [(26, (.var 26)), (38, (.var 38)), (55, (.var 55)), (56, (.var 56)), (57, (.load 7 8 4)), (86, (NativeRustcX64.Sym.ite
  (NativeRustcX64.SBool.cmp
    (NativeRustcX64.CmpOp.eq)
    (Width.W64)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.and)
      (Width.W64)
      (NativeRustcX64.Sym.load 9 0 8)
      (NativeRustcX64.Sym.load 9 0 8))
    (NativeRustcX64.Sym.lit 0))
  (NativeRustcX64.Sym.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")
  (NativeRustcX64.Sym.bin
    (NativeRustcX64.BinOp.add)
    (Width.W64)
    (NativeRustcX64.Sym.load 9 0 8)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.shl)
      (Width.W32)
      (NativeRustcX64.Sym.un (NativeRustcX64.UnOp.zext (Width.W16)) (Width.W32) (NativeRustcX64.Sym.var 83))
      (NativeRustcX64.Sym.lit 5))))), (89, (.lit 0)), (88, (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.var 55) (.load 7 8 4)))), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (58, (.load 7 12 4)), (86, (NativeRustcX64.Sym.ite
  (NativeRustcX64.SBool.cmp
    (NativeRustcX64.CmpOp.eq)
    (Width.W64)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.and)
      (Width.W64)
      (NativeRustcX64.Sym.load 9 0 8)
      (NativeRustcX64.Sym.load 9 0 8))
    (NativeRustcX64.Sym.lit 0))
  (NativeRustcX64.Sym.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")
  (NativeRustcX64.Sym.bin
    (NativeRustcX64.BinOp.add)
    (Width.W64)
    (NativeRustcX64.Sym.load 9 0 8)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.shl)
      (Width.W32)
      (NativeRustcX64.Sym.un (NativeRustcX64.UnOp.zext (Width.W16)) (Width.W32) (NativeRustcX64.Sym.var 83))
      (NativeRustcX64.Sym.lit 5)))))]

/-- `wPgA`'s leaf 1 to `pgB`. -/
def σPgA_1 : List (Nat × Sym) := [(26, (.var 26)), (38, (.var 38)), (54, (.var 54)), (55, (.var 55)), (56, (.var 56)), (77, (.var 77)), (57, (.load 7 8 4)), (86, (NativeRustcX64.Sym.ite
  (NativeRustcX64.SBool.cmp
    (NativeRustcX64.CmpOp.eq)
    (Width.W64)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.and)
      (Width.W64)
      (NativeRustcX64.Sym.load 9 0 8)
      (NativeRustcX64.Sym.load 9 0 8))
    (NativeRustcX64.Sym.lit 0))
  (NativeRustcX64.Sym.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")
  (NativeRustcX64.Sym.bin
    (NativeRustcX64.BinOp.add)
    (Width.W64)
    (NativeRustcX64.Sym.load 9 0 8)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.shl)
      (Width.W32)
      (NativeRustcX64.Sym.un (NativeRustcX64.UnOp.zext (Width.W16)) (Width.W32) (NativeRustcX64.Sym.var 83))
      (NativeRustcX64.Sym.lit 5))))), (88, (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.var 55) (.load 7 8 4)))), (79, (.load 8 8 8)), (81, (.bin .shr .W32 (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.var 55) (.load 7 8 4))) (.lit 16))), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (85, (.bin .add .W64 (.load 8 8 8) (.bin .mul .W64 (.bin .shr .W32 (.un NativeRustcX64.UnOp.trunc .W32 (.bin .add .W64 (.var 55) (.load 7 8 4))) (.lit 16)) (.lit 8))))]

theorem wPgA_edges :
    (edgeOk2 σPgA_0 pgA celA 7 wPgA.S0 dirtyAll &&
      edgeOk2 σPgA_1 pgA pgB 9 wPgA.S1 dirtyAll) = true := by
  decide +kernel

/-- `wPgB`'s leaf 0 to `celA`. -/
def σPgB_0 : List (Nat × Sym) := [(26, (.var 26)), (38, (.var 38)), (55, (.var 55)), (56, (.var 56)), (57, (.var 57)), (86, (.var 86)), (89, (.load 9 0 8)), (88, (.var 88)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (58, (.load 7 12 4)), (86, (.var 86))]

theorem wPgB_edges :
    (edgeOk2 σPgB_0 pgB celA 7 wPgB.S0 dirtyAll) = true := by
  decide +kernel

/-- `wCelA`'s leaf 0 to `celB`. -/
def σCelA_0 : List (Nat × Sym) := [(26, (.var 26)), (38, (.var 38)), (55, (.var 55)), (56, (.var 56)), (57, (.var 57)), (87, (NativeRustcX64.Sym.ite
  (NativeRustcX64.SBool.cmp
    (NativeRustcX64.CmpOp.eq)
    (Width.W64)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.and)
      (Width.W64)
      (NativeRustcX64.Sym.var 89)
      (NativeRustcX64.Sym.var 89))
    (NativeRustcX64.Sym.lit 0))
  (NativeRustcX64.Sym.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")
  (NativeRustcX64.Sym.bin
    (NativeRustcX64.BinOp.add)
    (Width.W64)
    (NativeRustcX64.Sym.var 89)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.shl)
      (Width.W32)
      (NativeRustcX64.Sym.un (NativeRustcX64.UnOp.zext (Width.W16)) (Width.W32) (NativeRustcX64.Sym.var 88))
      (NativeRustcX64.Sym.lit 5))))), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (58, (.var 58)), (70, (.load 7 0 8)), (71, (.load 7 8 8)), (72, (.load 7 16 8)), (87, (NativeRustcX64.Sym.ite
  (NativeRustcX64.SBool.cmp
    (NativeRustcX64.CmpOp.eq)
    (Width.W64)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.and)
      (Width.W64)
      (NativeRustcX64.Sym.var 89)
      (NativeRustcX64.Sym.var 89))
    (NativeRustcX64.Sym.lit 0))
  (NativeRustcX64.Sym.label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178")
  (NativeRustcX64.Sym.bin
    (NativeRustcX64.BinOp.add)
    (Width.W64)
    (NativeRustcX64.Sym.var 89)
    (NativeRustcX64.Sym.bin
      (NativeRustcX64.BinOp.shl)
      (Width.W32)
      (NativeRustcX64.Sym.un (NativeRustcX64.UnOp.zext (Width.W16)) (Width.W32) (NativeRustcX64.Sym.var 88))
      (NativeRustcX64.Sym.lit 5)))))]

theorem wCelA_edges :
    (edgeOk2 σCelA_0 celA celB 7 wCelA.S0 dirtyAll) = true := by
  decide +kernel

/-- `wCelB`'s leaf 0 to `iC1`. -/
def σCelB_0 : List (Nat × Sym) := [(26, (.var 26)), (55, (.var 55)), (56, (.var 56)), (57, (.var 57)), (38, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.load 7 0 8)), (74, (.load 7 8 8)), (75, (.load 7 16 8)), (58, (.var 58))]

/-- `wCelB`'s leaf 1 to `cC1`. -/
def σCelB_1 : List (Nat × Sym) := [(26, (.var 26)), (55, (.var 55)), (56, (.var 56)), (57, (.var 57)), (38, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.load 7 0 8)), (74, (.load 7 8 8)), (75, (.load 7 16 8)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wCelB`'s leaf 2 to `gC1`. -/
def σCelB_2 : List (Nat × Sym) := [(26, (.var 26)), (55, (.var 55)), (56, (.var 56)), (57, (.var 57)), (38, (.var 38)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.load 7 0 8)), (74, (.load 7 8 8)), (75, (.load 7 16 8)), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 38) (.lit 8))))]

theorem wCelB_edges :
    (callOk2 σCelB_0 [] [] celB (iC 1) 7 wCelB.S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σCelB_1 celB (cC 1) 7 wCelB.S1 dirtyAll &&
      edgeOk2 σCelB_2 celB (gC 1) 7 wCelB.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG1`'s leaf 0 to `iC2`. -/
def σG1_0 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.load 7 0 8)), (58, (.var 58))]

/-- `wG1`'s leaf 1 to `cC2`. -/
def σG1_1 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.load 7 0 8)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG1`'s leaf 2 to `gC2`. -/
def σG1_2 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (42, (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.load 7 0 8)), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 55) (.lit 8))))]

theorem wG1_edges :
    (callOk2 σG1_0 [] [] (gC 1) (iC 2) 7 wG1.S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σG1_1 (gC 1) (cC 2) 7 wG1.S1 dirtyAll &&
      edgeOk2 σG1_2 (gC 1) (gC 2) 7 wG1.S2 dirtyAll) = true := by
  decide +kernel

/-- `wC1`'s leaf 1 to `loC1`. -/
def σC1_1 : List (Nat × Sym) := [(26, (.var 26)), (55, (.var 55)), (56, (.var 56)), (57, (.var 57)), (50, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (58, (.var 58))]

/-- `wC1`'s leaf 4 to `rC1`. -/
def σC1_4 : List (Nat × Sym) := [(26, (.var 26)), (55, (.var 55)), (56, (.var 56)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (58, (.var 58))]

theorem wC1_edges :
    (edgeOk2 σC1_1 (cC 1) (loC 1) 8 wC1.S1 dirtyAll &&
      callOk2 σC1_4 [(.rax, 44), (.rdx, 45)] [] (cC 1) (rC 1) 7 wC1.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI1`'s leaf 0 to `cC1`. -/
def σI1_0 : List (Nat × Sym) := [(26, (.var 26)), (55, (.var 55)), (56, (.var 56)), (57, (.var 57)), (38, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI1_edges :
    (edgeOk2 σI1_0 (iC 1) (cC 1) 7 wI1.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR1`'s leaf 0 to `gC2`. -/
def σR1_0 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 55) (.lit 8))))]

/-- `wR1`'s leaf 1 to `iC2`. -/
def σR1_1 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58))]

/-- `wR1`'s leaf 2 to `cC2`. -/
def σR1_2 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR1_edges :
    (edgeOk2 σR1_0 (rC 1) (gC 2) 7 wR1.S0 dirtyAll &&
      callOk2 σR1_1 [] [] (rC 1) (iC 2) 7 wR1.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σR1_2 (rC 1) (cC 2) 7 wR1.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLo1`'s leaf 0 to `gC2`. -/
def σLo1_0 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 55) (.lit 8))))]

/-- `wLo1`'s leaf 1 to `iC2`. -/
def σLo1_1 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58))]

/-- `wLo1`'s leaf 2 to `cC2`. -/
def σLo1_2 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58)), (41, (.load 5 32 8))]

theorem wLo1_edges :
    (edgeOk2 σLo1_0 (loC 1) (gC 2) 7 wLo1.S0 dirtyAll &&
      callOk2 σLo1_1 [] [] (loC 1) (iC 2) 7 wLo1.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σLo1_2 (loC 1) (cC 2) 8 wLo1.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG2`'s leaf 0 to `iC3`. -/
def σG2_0 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.load 7 0 8)), (58, (.var 58))]

/-- `wG2`'s leaf 1 to `cC3`. -/
def σG2_1 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.load 7 0 8)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG2`'s leaf 2 to `gC3`. -/
def σG2_2 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (42, (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.load 7 0 8)), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 56) (.lit 8))))]

theorem wG2_edges :
    (callOk2 σG2_0 [] [] (gC 2) (iC 3) 7 wG2.S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σG2_1 (gC 2) (cC 3) 7 wG2.S1 dirtyAll &&
      edgeOk2 σG2_2 (gC 2) (gC 3) 7 wG2.S2 dirtyAll) = true := by
  decide +kernel

/-- `wC2`'s leaf 1 to `loC2`. -/
def σC2_1 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (50, (.var 55)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (58, (.var 58))]

/-- `wC2`'s leaf 4 to `rC2`. -/
def σC2_4 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (58, (.var 58))]

theorem wC2_edges :
    (edgeOk2 σC2_1 (cC 2) (loC 2) 8 wC2.S1 dirtyAll &&
      callOk2 σC2_4 [(.rax, 44), (.rdx, 45)] [] (cC 2) (rC 2) 7 wC2.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI2`'s leaf 0 to `cC2`. -/
def σI2_0 : List (Nat × Sym) := [(26, (.var 26)), (56, (.var 56)), (57, (.var 57)), (55, (.var 55)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI2_edges :
    (edgeOk2 σI2_0 (iC 2) (cC 2) 7 wI2.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR2`'s leaf 0 to `gC3`. -/
def σR2_0 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 56) (.lit 8))))]

/-- `wR2`'s leaf 1 to `iC3`. -/
def σR2_1 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58))]

/-- `wR2`'s leaf 2 to `cC3`. -/
def σR2_2 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR2_edges :
    (edgeOk2 σR2_0 (rC 2) (gC 3) 7 wR2.S0 dirtyAll &&
      callOk2 σR2_1 [] [] (rC 2) (iC 3) 7 wR2.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σR2_2 (rC 2) (cC 3) 7 wR2.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLo2`'s leaf 0 to `gC3`. -/
def σLo2_0 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 56) (.lit 8))))]

/-- `wLo2`'s leaf 1 to `iC3`. -/
def σLo2_1 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58))]

/-- `wLo2`'s leaf 2 to `cC3`. -/
def σLo2_2 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58)), (41, (.load 5 32 8))]

theorem wLo2_edges :
    (edgeOk2 σLo2_0 (loC 2) (gC 3) 7 wLo2.S0 dirtyAll &&
      callOk2 σLo2_1 [] [] (loC 2) (iC 3) 7 wLo2.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σLo2_2 (loC 2) (cC 3) 8 wLo2.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG3`'s leaf 0 to `iC4`. -/
def σG3_0 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.load 7 0 8)), (58, (.var 58))]

/-- `wG3`'s leaf 1 to `cC4`. -/
def σG3_1 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.load 7 0 8)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG3`'s leaf 2 to `gC4`. -/
def σG3_2 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (42, (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.load 7 0 8)), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 57) (.lit 8))))]

theorem wG3_edges :
    (callOk2 σG3_0 [] [] (gC 3) (iC 4) 7 wG3.S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σG3_1 (gC 3) (cC 4) 7 wG3.S1 dirtyAll &&
      edgeOk2 σG3_2 (gC 3) (gC 4) 7 wG3.S2 dirtyAll) = true := by
  decide +kernel

/-- `wC3`'s leaf 1 to `loC3`. -/
def σC3_1 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (50, (.var 56)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (58, (.var 58))]

/-- `wC3`'s leaf 4 to `rC3`. -/
def σC3_4 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (58, (.var 58))]

theorem wC3_edges :
    (edgeOk2 σC3_1 (cC 3) (loC 3) 8 wC3.S1 dirtyAll &&
      callOk2 σC3_4 [(.rax, 44), (.rdx, 45)] [] (cC 3) (rC 3) 7 wC3.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI3`'s leaf 0 to `cC3`. -/
def σI3_0 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (56, (.var 56)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI3_edges :
    (edgeOk2 σI3_0 (iC 3) (cC 3) 7 wI3.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR3`'s leaf 0 to `gC4`. -/
def σR3_0 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 57) (.lit 8))))]

/-- `wR3`'s leaf 1 to `iC4`. -/
def σR3_1 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58))]

/-- `wR3`'s leaf 2 to `cC4`. -/
def σR3_2 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR3_edges :
    (edgeOk2 σR3_0 (rC 3) (gC 4) 7 wR3.S0 dirtyAll &&
      callOk2 σR3_1 [] [] (rC 3) (iC 4) 7 wR3.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σR3_2 (rC 3) (cC 4) 7 wR3.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLo3`'s leaf 0 to `gC4`. -/
def σLo3_0 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 57) (.lit 8))))]

/-- `wLo3`'s leaf 1 to `iC4`. -/
def σLo3_1 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58))]

/-- `wLo3`'s leaf 2 to `cC4`. -/
def σLo3_2 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58)), (41, (.load 5 32 8))]

theorem wLo3_edges :
    (edgeOk2 σLo3_0 (loC 3) (gC 4) 7 wLo3.S0 dirtyAll &&
      callOk2 σLo3_1 [] [] (loC 3) (iC 4) 7 wLo3.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σLo3_2 (loC 3) (cC 4) 8 wLo3.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG4`'s leaf 0 to `iC5`. -/
def σG4_0 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.load 7 0 8)), (58, (.var 58))]

/-- `wG4`'s leaf 1 to `cC5`. -/
def σG4_1 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.load 7 0 8)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG4`'s leaf 2 to `gC5`. -/
def σG4_2 : List (Nat × Sym) := [(26, (.var 26)), (58, (.var 58)), (42, (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.load 7 0 8)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 58) (.lit 8))))]

theorem wG4_edges :
    (callOk2 σG4_0 [] [] (gC 4) (iC 5) 7 wG4.S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σG4_1 (gC 4) (cC 5) 7 wG4.S1 dirtyAll &&
      edgeOk2 σG4_2 (gC 4) (gC 5) 7 wG4.S2 dirtyAll) = true := by
  decide +kernel

/-- `wC4`'s leaf 1 to `loC4`. -/
def σC4_1 : List (Nat × Sym) := [(26, (.var 26)), (50, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (58, (.var 58))]

/-- `wC4`'s leaf 4 to `rC4`. -/
def σC4_4 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (58, (.var 58))]

theorem wC4_edges :
    (edgeOk2 σC4_1 (cC 4) (loC 4) 8 wC4.S1 dirtyAll &&
      callOk2 σC4_4 [(.rax, 44), (.rdx, 45)] [] (cC 4) (rC 4) 7 wC4.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI4`'s leaf 0 to `cC4`. -/
def σI4_0 : List (Nat × Sym) := [(26, (.var 26)), (57, (.var 57)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI4_edges :
    (edgeOk2 σI4_0 (iC 4) (cC 4) 7 wI4.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR4`'s leaf 0 to `gC5`. -/
def σR4_0 : List (Nat × Sym) := [(26, (.var 26)), (58, (.var 58)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 58) (.lit 8))))]

/-- `wR4`'s leaf 1 to `iC5`. -/
def σR4_1 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58))]

/-- `wR4`'s leaf 2 to `cC5`. -/
def σR4_2 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR4_edges :
    (edgeOk2 σR4_0 (rC 4) (gC 5) 7 wR4.S0 dirtyAll &&
      callOk2 σR4_1 [] [] (rC 4) (iC 5) 7 wR4.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σR4_2 (rC 4) (cC 5) 7 wR4.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLo4`'s leaf 0 to `gC5`. -/
def σLo4_0 : List (Nat × Sym) := [(26, (.var 26)), (58, (.var 58)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.var 58) (.lit 8))))]

/-- `wLo4`'s leaf 1 to `iC5`. -/
def σLo4_1 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58))]

/-- `wLo4`'s leaf 2 to `cC5`. -/
def σLo4_2 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (58, (.var 58)), (41, (.load 5 32 8))]

theorem wLo4_edges :
    (edgeOk2 σLo4_0 (loC 4) (gC 5) 7 wLo4.S0 dirtyAll &&
      callOk2 σLo4_1 [] [] (loC 4) (iC 5) 7 wLo4.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σLo4_2 (loC 4) (cC 5) 8 wLo4.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG5`'s leaf 0 to `iC6`. -/
def σG5_0 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.load 7 0 8))]

/-- `wG5`'s leaf 1 to `cC6`. -/
def σG5_1 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.load 7 0 8)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG5`'s leaf 2 to `gC6`. -/
def σG5_2 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (42, (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.load 7 0 8)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 8 4) (.lit 8))))]

theorem wG5_edges :
    (callOk2 σG5_0 [] [] (gC 5) (iC 6) 7 wG5.S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σG5_1 (gC 5) (cC 6) 7 wG5.S1 dirtyAll &&
      edgeOk2 σG5_2 (gC 5) (gC 6) 7 wG5.S2 dirtyAll) = true := by
  decide +kernel

/-- `wC5`'s leaf 1 to `loC5`. -/
def σC5_1 : List (Nat × Sym) := [(26, (.var 26)), (50, (.var 58)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (58, (.var 58))]

/-- `wC5`'s leaf 4 to `rC5`. -/
def σC5_4 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (58, (.var 58))]

theorem wC5_edges :
    (edgeOk2 σC5_1 (cC 5) (loC 5) 8 wC5.S1 dirtyAll &&
      callOk2 σC5_4 [(.rax, 44), (.rdx, 45)] [] (cC 5) (rC 5) 7 wC5.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI5`'s leaf 0 to `cC5`. -/
def σI5_0 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (58, (.var 58)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI5_edges :
    (edgeOk2 σI5_0 (iC 5) (cC 5) 7 wI5.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR5`'s leaf 0 to `gC6`. -/
def σR5_0 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 8 4) (.lit 8))))]

/-- `wR5`'s leaf 1 to `iC6`. -/
def σR5_1 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))))]

/-- `wR5`'s leaf 2 to `cC6`. -/
def σR5_2 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR5_edges :
    (edgeOk2 σR5_0 (rC 5) (gC 6) 7 wR5.S0 dirtyAll &&
      callOk2 σR5_1 [] [] (rC 5) (iC 6) 7 wR5.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σR5_2 (rC 5) (cC 6) 7 wR5.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLo5`'s leaf 0 to `gC6`. -/
def σLo5_0 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 8 4) (.lit 8))))]

/-- `wLo5`'s leaf 1 to `iC6`. -/
def σLo5_1 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8))]

/-- `wLo5`'s leaf 2 to `cC6`. -/
def σLo5_2 : List (Nat × Sym) := [(26, (.var 26)), (38, (.load 6 8 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (41, (.load 5 32 8))]

theorem wLo5_edges :
    (edgeOk2 σLo5_0 (loC 5) (gC 6) 7 wLo5.S0 dirtyAll &&
      callOk2 σLo5_1 [] [] (loC 5) (iC 6) 7 wLo5.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σLo5_2 (loC 5) (cC 6) 8 wLo5.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG6`'s leaf 0 to `iC7`. -/
def σG6_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.load 7 0 8)), (38, (.load 6 12 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wG6`'s leaf 1 to `cC7`. -/
def σG6_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.load 7 0 8)), (38, (.load 6 12 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG6`'s leaf 2 to `gC7`. -/
def σG6_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.load 7 0 8)), (38, (.load 6 12 4)), (42, (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 12 4) (.lit 8))))]

theorem wG6_edges :
    (callOk2 σG6_0 [] [] (gC 6) (iC 7) 7 wG6.S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σG6_1 (gC 6) (cC 7) 7 wG6.S1 dirtyAll &&
      edgeOk2 σG6_2 (gC 6) (gC 7) 7 wG6.S2 dirtyAll) = true := by
  decide +kernel

/-- `wC6`'s leaf 1 to `loC6`. -/
def σC6_1 : List (Nat × Sym) := [(26, (.var 26)), (50, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wC6`'s leaf 4 to `rC6`. -/
def σC6_4 : List (Nat × Sym) := [(26, (.var 26)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

theorem wC6_edges :
    (edgeOk2 σC6_1 (cC 6) (loC 6) 8 wC6.S1 dirtyAll &&
      callOk2 σC6_4 [(.rax, 44), (.rdx, 45)] [] (cC 6) (rC 6) 7 wC6.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI6`'s leaf 0 to `cC6`. -/
def σI6_0 : List (Nat × Sym) := [(26, (.var 26)), (38, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI6_edges :
    (edgeOk2 σI6_0 (iC 6) (cC 6) 7 wI6.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR6`'s leaf 0 to `gC7`. -/
def σR6_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 12 4)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 12 4) (.lit 8))))]

/-- `wR6`'s leaf 1 to `iC7`. -/
def σR6_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 12 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wR6`'s leaf 2 to `cC7`. -/
def σR6_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 12 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR6_edges :
    (edgeOk2 σR6_0 (rC 6) (gC 7) 7 wR6.S0 dirtyAll &&
      callOk2 σR6_1 [] [] (rC 6) (iC 7) 7 wR6.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σR6_2 (rC 6) (cC 7) 7 wR6.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLo6`'s leaf 0 to `gC7`. -/
def σLo6_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 12 4)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 12 4) (.lit 8))))]

/-- `wLo6`'s leaf 1 to `iC7`. -/
def σLo6_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 12 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wLo6`'s leaf 2 to `cC7`. -/
def σLo6_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 12 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (41, (.load 5 32 8))]

theorem wLo6_edges :
    (edgeOk2 σLo6_0 (loC 6) (gC 7) 7 wLo6.S0 dirtyAll &&
      callOk2 σLo6_1 [] [] (loC 6) (iC 7) 7 wLo6.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σLo6_2 (loC 6) (cC 7) 8 wLo6.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG7`'s leaf 0 to `iC8`. -/
def σG7_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.load 7 0 8)), (38, (.load 6 16 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wG7`'s leaf 1 to `cC8`. -/
def σG7_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.load 7 0 8)), (38, (.load 6 16 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

/-- `wG7`'s leaf 2 to `gC8`. -/
def σG7_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.load 7 0 8)), (38, (.load 6 16 4)), (42, (.load 3 40 8)), (43, (.var 43)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 16 4) (.lit 8))))]

theorem wG7_edges :
    (callOk2 σG7_0 [] [] (gC 7) (iC 8) 7 wG7.S0 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σG7_1 (gC 7) (cC 8) 7 wG7.S1 dirtyAll &&
      edgeOk2 σG7_2 (gC 7) (gC 8) 7 wG7.S2 dirtyAll) = true := by
  decide +kernel

/-- `wC7`'s leaf 1 to `loC7`. -/
def σC7_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (50, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wC7`'s leaf 4 to `rC7`. -/
def σC7_4 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

theorem wC7_edges :
    (edgeOk2 σC7_1 (cC 7) (loC 7) 8 wC7.S1 dirtyAll &&
      callOk2 σC7_4 [(.rax, 44), (.rdx, 45)] [] (cC 7) (rC 7) 7 wC7.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI7`'s leaf 0 to `cC7`. -/
def σI7_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (38, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI7_edges :
    (edgeOk2 σI7_0 (iC 7) (cC 7) 7 wI7.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR7`'s leaf 0 to `gC8`. -/
def σR7_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 16 4)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 16 4) (.lit 8))))]

/-- `wR7`'s leaf 1 to `iC8`. -/
def σR7_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 16 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wR7`'s leaf 2 to `cC8`. -/
def σR7_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 16 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR7_edges :
    (edgeOk2 σR7_0 (rC 7) (gC 8) 7 wR7.S0 dirtyAll &&
      callOk2 σR7_1 [] [] (rC 7) (iC 8) 7 wR7.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σR7_2 (rC 7) (cC 8) 7 wR7.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLo7`'s leaf 0 to `gC8`. -/
def σLo7_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 16 4)), (42, (.load 3 40 8)), (43, (.load 3 48 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 16 4) (.lit 8))))]

/-- `wLo7`'s leaf 1 to `iC8`. -/
def σLo7_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 16 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wLo7`'s leaf 2 to `cC8`. -/
def σLo7_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 16 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (41, (.load 5 32 8))]

theorem wLo7_edges :
    (edgeOk2 σLo7_0 (loC 7) (gC 8) 7 wLo7.S0 dirtyAll &&
      callOk2 σLo7_1 [] [] (loC 7) (iC 8) 7 wLo7.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σLo7_2 (loC 7) (cC 8) 8 wLo7.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG8`'s leaf 0 to `gC9`. -/
def σG8_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.load 7 0 8)), (38, (.load 6 20 4)), (42, (.load 3 40 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 20 4) (.lit 8))))]

/-- `wG8`'s leaf 1 to `iC9`. -/
def σG8_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.load 7 0 8)), (38, (.load 6 20 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wG8`'s leaf 2 to `cC9`. -/
def σG8_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.load 7 0 8)), (38, (.load 6 20 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wG8_edges :
    (edgeOk2 σG8_0 (gC 8) (gC 9) 7 wG8.S0 dirtyAll &&
      callOk2 σG8_1 [] [] (gC 8) (iC 9) 7 wG8.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σG8_2 (gC 8) (cC 9) 7 wG8.S2 dirtyAll) = true := by
  decide +kernel

/-- `wC8`'s leaf 1 to `loC8`. -/
def σC8_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (50, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wC8`'s leaf 4 to `rC8`. -/
def σC8_4 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

theorem wC8_edges :
    (edgeOk2 σC8_1 (cC 8) (loC 8) 8 wC8.S1 dirtyAll &&
      callOk2 σC8_4 [(.rax, 44), (.rdx, 45)] [] (cC 8) (rC 8) 7 wC8.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI8`'s leaf 0 to `cC8`. -/
def σI8_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (38, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI8_edges :
    (edgeOk2 σI8_0 (iC 8) (cC 8) 7 wI8.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR8`'s leaf 0 to `gC9`. -/
def σR8_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 20 4)), (42, (.load 3 40 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 20 4) (.lit 8))))]

/-- `wR8`'s leaf 1 to `iC9`. -/
def σR8_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 20 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wR8`'s leaf 2 to `cC9`. -/
def σR8_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.bin .xor .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .add .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45))) (.var 44)) (.bin .xor .W64 (.bin .shl .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 4)) (.bin .mul .W64 (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)) (.lit 8)))) (.bin .xor .W64 (.bin .xor .W64 (.bin .shr .W64 (.var 45) (.lit 60)) (.bin .shr .W64 (.var 45) (.lit 61))) (.var 45)))), (38, (.load 6 20 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wR8_edges :
    (edgeOk2 σR8_0 (rC 8) (gC 9) 7 wR8.S0 dirtyAll &&
      callOk2 σR8_1 [] [] (rC 8) (iC 9) 7 wR8.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σR8_2 (rC 8) (cC 9) 7 wR8.S2 dirtyAll) = true := by
  decide +kernel

/-- `wLo8`'s leaf 0 to `gC9`. -/
def σLo8_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 20 4)), (42, (.load 3 40 8)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (39, (.bin .add .W64 (.load 3 40 8) (.bin .mul .W64 (.load 6 20 4) (.lit 8))))]

/-- `wLo8`'s leaf 1 to `iC9`. -/
def σLo8_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 20 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wLo8`'s leaf 2 to `cC9`. -/
def σLo8_2 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)), (38, (.load 6 20 4)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (41, (.load 5 32 8))]

theorem wLo8_edges :
    (edgeOk2 σLo8_0 (loC 8) (gC 9) 7 wLo8.S0 dirtyAll &&
      callOk2 σLo8_1 [] [] (loC 8) (iC 9) 7 wLo8.S1 dirtyAll [(5, 0, 56)] [] &&
      edgeOk2 σLo8_2 (loC 8) (cC 9) 8 wLo8.S2 dirtyAll) = true := by
  decide +kernel

/-- `wG9`'s leaf 1 to `loopC`. -/
def σG9_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24, (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wG9_edges :
    (edgeOk2 σG9_1 (gC 9) loopC 6 wG9.S0 dirtyAll) = true := by
  decide +kernel

/-- `wC9`'s leaf 1 to `loC9`. -/
def σC9_1 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.var 67)), (50, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

/-- `wC9`'s leaf 4 to `rC9`. -/
def σC9_4 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.var 67)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64))]

theorem wC9_edges :
    (edgeOk2 σC9_1 (cC 9) (loC 9) 8 wC9.S1 dirtyAll &&
      callOk2 σC9_4 [(.rax, 44), (.rdx, 45)] [] (cC 9) (rC 9) 7 wC9.S4 dirtyAll [] []) = true := by
  decide +kernel

/-- `wI9`'s leaf 0 to `cC9`. -/
def σI9_0 : List (Nat × Sym) := [(26, (.var 26)), (65, (.var 65)), (66, (.var 66)), (67, (.var 67)), (38, (.var 38)), (27, (.var 27)), (36, (.var 36)), (90, (.var 90)), (70, (.var 70)), (71, (.var 71)), (72, (.var 72)), (73, (.var 73)), (74, (.var 74)), (75, (.var 75)), (60, (.var 60)), (61, (.var 61)), (62, (.var 62)), (63, (.var 63)), (64, (.var 64)), (40, (.load 5 8 8)), (41, (.load 5 32 8))]

theorem wI9_edges :
    (edgeOk2 σI9_0 (iC 9) (cC 9) 7 wI9.S0 dirtyAll) = true := by
  decide +kernel

/-- `wR9`'s leaf 1 to `loopC`. -/
def σR9_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24, (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wR9_edges :
    (edgeOk2 σR9_1 (rC 9) loopC 6 wR9.S0 dirtyAll) = true := by
  decide +kernel

/-- `wLo9`'s leaf 1 to `loopC`. -/
def σLo9_1 : List (Nat × Sym) := [(26, (.bin .add .W64 (.var 26) (.lit 1))), (27, (.var 27)), (36, (.var 36)), (24, (.bin .add .W64 (.load 4 8 8) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .add .W64 (.var 26) (.lit 1)) (.var 27)) (.lit 14)) (.lit 2))) (.lit 8))))]

theorem wLo9_edges :
    (edgeOk2 σLo9_1 (loC 9) loopC 6 wLo9.S0 dirtyAll) = true := by
  decide +kernel

theorem wHd_frame :
    (frameOk1 true wHd.S0 &&
      frameOk1 true wHd.S1 &&
      frameOk1 true wHd.S2) = true := by
  decide +kernel

theorem wLoop_frame :
    (frameOk1 true wLoop.S0 &&
      frameOk1 true wLoop.S1 &&
      frameOk1 true wLoop.S2) = true := by
  decide +kernel

theorem wLoop_stops :
    wLoop.S0.reg .rsp = some (.ptr 0 8) ∧
      wLoop.S1.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wRow_frame :
    (frameOk1 true wRow.S0 &&
      frameOk1 true wRow.S1) = true := by
  decide +kernel

theorem wRow_stops :
    wRow.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wOp_frame :
    (frameOk1 true wOp.S0 &&
      frameOk1 true wOp.S1 &&
      frameOk1 true wOp.S2 &&
      frameOk1 true wOp.S3) = true := by
  decide +kernel

theorem wOp_stops :
    wOp.S0.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wPgA_frame :
    (frameOk1 true wPgA.S0 &&
      frameOk1 true wPgA.S1) = true := by
  decide +kernel

theorem wPgB_frame :
    (frameOk1 true wPgB.S0) = true := by
  decide +kernel

theorem wCelA_frame :
    (frameOk1 true wCelA.S0) = true := by
  decide +kernel

theorem wCelB_frame :
    (frameOk1 true wCelB.S0 &&
      frameOk1 true wCelB.S1 &&
      frameOk1 true wCelB.S2) = true := by
  decide +kernel

theorem wG1_frame :
    (frameOk1 true wG1.S0 &&
      frameOk1 true wG1.S1 &&
      frameOk1 true wG1.S2) = true := by
  decide +kernel

theorem wC1_frame :
    (frameOk1 true wC1.S0 &&
      frameOk1 true wC1.S1 &&
      frameOk1 true wC1.S2 &&
      frameOk1 true wC1.S3 &&
      frameOk1 true wC1.S4) = true := by
  decide +kernel

theorem wC1_stops :
    wC1.S0.reg .rsp = some (.ptr 0 8) ∧
      wC1.S2.reg .rsp = some (.ptr 0 8) ∧
      wC1.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI1_frame :
    (frameOk1 true wI1.S0) = true := by
  decide +kernel

theorem wR1_frame :
    (frameOk1 true wR1.S0 &&
      frameOk1 true wR1.S1 &&
      frameOk1 true wR1.S2) = true := by
  decide +kernel

theorem wLo1_frame :
    (frameOk1 true wLo1.S0 &&
      frameOk1 true wLo1.S1 &&
      frameOk1 true wLo1.S2) = true := by
  decide +kernel

theorem wG2_frame :
    (frameOk1 true wG2.S0 &&
      frameOk1 true wG2.S1 &&
      frameOk1 true wG2.S2) = true := by
  decide +kernel

theorem wC2_frame :
    (frameOk1 true wC2.S0 &&
      frameOk1 true wC2.S1 &&
      frameOk1 true wC2.S2 &&
      frameOk1 true wC2.S3 &&
      frameOk1 true wC2.S4) = true := by
  decide +kernel

theorem wC2_stops :
    wC2.S0.reg .rsp = some (.ptr 0 8) ∧
      wC2.S2.reg .rsp = some (.ptr 0 8) ∧
      wC2.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI2_frame :
    (frameOk1 true wI2.S0) = true := by
  decide +kernel

theorem wR2_frame :
    (frameOk1 true wR2.S0 &&
      frameOk1 true wR2.S1 &&
      frameOk1 true wR2.S2) = true := by
  decide +kernel

theorem wLo2_frame :
    (frameOk1 true wLo2.S0 &&
      frameOk1 true wLo2.S1 &&
      frameOk1 true wLo2.S2) = true := by
  decide +kernel

theorem wG3_frame :
    (frameOk1 true wG3.S0 &&
      frameOk1 true wG3.S1 &&
      frameOk1 true wG3.S2) = true := by
  decide +kernel

theorem wC3_frame :
    (frameOk1 true wC3.S0 &&
      frameOk1 true wC3.S1 &&
      frameOk1 true wC3.S2 &&
      frameOk1 true wC3.S3 &&
      frameOk1 true wC3.S4) = true := by
  decide +kernel

theorem wC3_stops :
    wC3.S0.reg .rsp = some (.ptr 0 8) ∧
      wC3.S2.reg .rsp = some (.ptr 0 8) ∧
      wC3.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI3_frame :
    (frameOk1 true wI3.S0) = true := by
  decide +kernel

theorem wR3_frame :
    (frameOk1 true wR3.S0 &&
      frameOk1 true wR3.S1 &&
      frameOk1 true wR3.S2) = true := by
  decide +kernel

theorem wLo3_frame :
    (frameOk1 true wLo3.S0 &&
      frameOk1 true wLo3.S1 &&
      frameOk1 true wLo3.S2) = true := by
  decide +kernel

theorem wG4_frame :
    (frameOk1 true wG4.S0 &&
      frameOk1 true wG4.S1 &&
      frameOk1 true wG4.S2) = true := by
  decide +kernel

theorem wC4_frame :
    (frameOk1 true wC4.S0 &&
      frameOk1 true wC4.S1 &&
      frameOk1 true wC4.S2 &&
      frameOk1 true wC4.S3 &&
      frameOk1 true wC4.S4) = true := by
  decide +kernel

theorem wC4_stops :
    wC4.S0.reg .rsp = some (.ptr 0 8) ∧
      wC4.S2.reg .rsp = some (.ptr 0 8) ∧
      wC4.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI4_frame :
    (frameOk1 true wI4.S0) = true := by
  decide +kernel

theorem wR4_frame :
    (frameOk1 true wR4.S0 &&
      frameOk1 true wR4.S1 &&
      frameOk1 true wR4.S2) = true := by
  decide +kernel

theorem wLo4_frame :
    (frameOk1 true wLo4.S0 &&
      frameOk1 true wLo4.S1 &&
      frameOk1 true wLo4.S2) = true := by
  decide +kernel

theorem wG5_frame :
    (frameOk1 true wG5.S0 &&
      frameOk1 true wG5.S1 &&
      frameOk1 true wG5.S2) = true := by
  decide +kernel

theorem wC5_frame :
    (frameOk1 true wC5.S0 &&
      frameOk1 true wC5.S1 &&
      frameOk1 true wC5.S2 &&
      frameOk1 true wC5.S3 &&
      frameOk1 true wC5.S4) = true := by
  decide +kernel

theorem wC5_stops :
    wC5.S0.reg .rsp = some (.ptr 0 8) ∧
      wC5.S2.reg .rsp = some (.ptr 0 8) ∧
      wC5.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI5_frame :
    (frameOk1 true wI5.S0) = true := by
  decide +kernel

theorem wR5_frame :
    (frameOk1 true wR5.S0 &&
      frameOk1 true wR5.S1 &&
      frameOk1 true wR5.S2) = true := by
  decide +kernel

theorem wLo5_frame :
    (frameOk1 true wLo5.S0 &&
      frameOk1 true wLo5.S1 &&
      frameOk1 true wLo5.S2) = true := by
  decide +kernel

theorem wG6_frame :
    (frameOk1 true wG6.S0 &&
      frameOk1 true wG6.S1 &&
      frameOk1 true wG6.S2) = true := by
  decide +kernel

theorem wC6_frame :
    (frameOk1 true wC6.S0 &&
      frameOk1 true wC6.S1 &&
      frameOk1 true wC6.S2 &&
      frameOk1 true wC6.S3 &&
      frameOk1 true wC6.S4) = true := by
  decide +kernel

theorem wC6_stops :
    wC6.S0.reg .rsp = some (.ptr 0 8) ∧
      wC6.S2.reg .rsp = some (.ptr 0 8) ∧
      wC6.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI6_frame :
    (frameOk1 true wI6.S0) = true := by
  decide +kernel

theorem wR6_frame :
    (frameOk1 true wR6.S0 &&
      frameOk1 true wR6.S1 &&
      frameOk1 true wR6.S2) = true := by
  decide +kernel

theorem wLo6_frame :
    (frameOk1 true wLo6.S0 &&
      frameOk1 true wLo6.S1 &&
      frameOk1 true wLo6.S2) = true := by
  decide +kernel

theorem wG7_frame :
    (frameOk1 true wG7.S0 &&
      frameOk1 true wG7.S1 &&
      frameOk1 true wG7.S2) = true := by
  decide +kernel

theorem wC7_frame :
    (frameOk1 true wC7.S0 &&
      frameOk1 true wC7.S1 &&
      frameOk1 true wC7.S2 &&
      frameOk1 true wC7.S3 &&
      frameOk1 true wC7.S4) = true := by
  decide +kernel

theorem wC7_stops :
    wC7.S0.reg .rsp = some (.ptr 0 8) ∧
      wC7.S2.reg .rsp = some (.ptr 0 8) ∧
      wC7.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI7_frame :
    (frameOk1 true wI7.S0) = true := by
  decide +kernel

theorem wR7_frame :
    (frameOk1 true wR7.S0 &&
      frameOk1 true wR7.S1 &&
      frameOk1 true wR7.S2) = true := by
  decide +kernel

theorem wLo7_frame :
    (frameOk1 true wLo7.S0 &&
      frameOk1 true wLo7.S1 &&
      frameOk1 true wLo7.S2) = true := by
  decide +kernel

theorem wG8_frame :
    (frameOk1 true wG8.S0 &&
      frameOk1 true wG8.S1 &&
      frameOk1 true wG8.S2) = true := by
  decide +kernel

theorem wC8_frame :
    (frameOk1 true wC8.S0 &&
      frameOk1 true wC8.S1 &&
      frameOk1 true wC8.S2 &&
      frameOk1 true wC8.S3 &&
      frameOk1 true wC8.S4) = true := by
  decide +kernel

theorem wC8_stops :
    wC8.S0.reg .rsp = some (.ptr 0 8) ∧
      wC8.S2.reg .rsp = some (.ptr 0 8) ∧
      wC8.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI8_frame :
    (frameOk1 true wI8.S0) = true := by
  decide +kernel

theorem wR8_frame :
    (frameOk1 true wR8.S0 &&
      frameOk1 true wR8.S1 &&
      frameOk1 true wR8.S2) = true := by
  decide +kernel

theorem wLo8_frame :
    (frameOk1 true wLo8.S0 &&
      frameOk1 true wLo8.S1 &&
      frameOk1 true wLo8.S2) = true := by
  decide +kernel

theorem wG9_frame :
    (frameOk1 false wG9.S0) = true := by
  decide +kernel

theorem wC9_frame :
    (frameOk1 true wC9.S0 &&
      frameOk1 true wC9.S1 &&
      frameOk1 true wC9.S2 &&
      frameOk1 true wC9.S3 &&
      frameOk1 true wC9.S4) = true := by
  decide +kernel

theorem wC9_stops :
    wC9.S0.reg .rsp = some (.ptr 0 8) ∧
      wC9.S2.reg .rsp = some (.ptr 0 8) ∧
      wC9.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem wI9_frame :
    (frameOk1 true wI9.S0) = true := by
  decide +kernel

theorem wR9_frame :
    (frameOk1 false wR9.S0) = true := by
  decide +kernel

theorem wLo9_frame :
    (frameOk1 false wLo9.S0) = true := by
  decide +kernel



/-! ## The calls' RSP and arguments, the row's stores -/

/-- RSP at the `OnceLock::initialize` calls the sites' starts may take (`TABLES` unbuilt): the callee's return slot. -/
theorem wI_rsp :
    wCelB.S0.reg .rsp = some (.ptr 0 0) ∧ wG1.S0.reg .rsp = some (.ptr 0 0) ∧ wG2.S0.reg .rsp = some (.ptr 0 0) ∧
      wG3.S0.reg .rsp = some (.ptr 0 0) ∧ wG4.S0.reg .rsp = some (.ptr 0 0) ∧ wG5.S0.reg .rsp = some (.ptr 0 0) ∧
      wG6.S0.reg .rsp = some (.ptr 0 0) ∧ wG7.S0.reg .rsp = some (.ptr 0 0) ∧ wG8.S1.reg .rsp = some (.ptr 0 0) := by
  decide +kernel

/-- Site 1's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC1_call :
    wC1.S4.reg .rsp = some (.ptr 0 0) ∧
      wC1.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 1)) (.lit 8)) 8) ∧
      wC1.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 1)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-- Site 2's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC2_call :
    wC2.S4.reg .rsp = some (.ptr 0 0) ∧
      wC2.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 2)) (.lit 8)) 8) ∧
      wC2.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 2)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-- Site 3's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC3_call :
    wC3.S4.reg .rsp = some (.ptr 0 0) ∧
      wC3.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 3)) (.lit 8)) 8) ∧
      wC3.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 3)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-- Site 4's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC4_call :
    wC4.S4.reg .rsp = some (.ptr 0 0) ∧
      wC4.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 4)) (.lit 8)) 8) ∧
      wC4.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 4)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-- Site 5's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC5_call :
    wC5.S4.reg .rsp = some (.ptr 0 0) ∧
      wC5.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 5)) (.lit 8)) 8) ∧
      wC5.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 5)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-- Site 6's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC6_call :
    wC6.S4.reg .rsp = some (.ptr 0 0) ∧
      wC6.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 6)) (.lit 8)) 8) ∧
      wC6.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 6)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-- Site 7's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC7_call :
    wC7.S4.reg .rsp = some (.ptr 0 0) ∧
      wC7.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 7)) (.lit 8)) 8) ∧
      wC7.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 7)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-- Site 8's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC8_call :
    wC8.S4.reg .rsp = some (.ptr 0 0) ∧
      wC8.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 8)) (.lit 8)) 8) ∧
      wC8.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 8)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-- Site 9's `clmul` call: RSP the return slot, the arguments `TABLES[0][x mod 2^16]`, `TABLES[1][x / 2^16]`. -/
theorem wC9_call :
    wC9.S4.reg .rsp = some (.ptr 0 0) ∧
      wC9.S4.reg .rdi = some (.loadx 7 0 (.bin .mul .W64 (.un (.zext .W16) .W32 (idxS 9)) (.lit 8)) 8) ∧
      wC9.S4.reg .rsi = some (.loadx 8 0 (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (idxS 9)) (.lit 16))
        (.lit 8)) 8) := by
  decide +kernel

/-! ## Site 9's row stores, column by column (one kernel check each) -/

/-- Fifteen columns' facts. -/
theorem cols15 {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6)
    (h7 : P 7) (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) :
    ∀ c < 15, P c := by
  intro c hc
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨
    c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

theorem wG9_c0 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 0) (.var 26)
      ((rowS (.load 7 0 8)).getD 0 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c1 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 1) (.var 26)
      ((rowS (.load 7 0 8)).getD 1 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c2 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 2) (.var 26)
      ((rowS (.load 7 0 8)).getD 2 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c3 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 3) (.var 26)
      ((rowS (.load 7 0 8)).getD 3 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c4 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 4) (.var 26)
      ((rowS (.load 7 0 8)).getD 4 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c5 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 5) (.var 26)
      ((rowS (.load 7 0 8)).getD 5 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c6 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 6) (.var 26)
      ((rowS (.load 7 0 8)).getD 6 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c7 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 7) (.var 26)
      ((rowS (.load 7 0 8)).getD 7 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c8 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 8) (.var 26)
      ((rowS (.load 7 0 8)).getD 8 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c9 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 9) (.var 26)
      ((rowS (.load 7 0 8)).getD 9 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c10 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 10) (.var 26)
      ((rowS (.load 7 0 8)).getD 10 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c11 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 11) (.var 26)
      ((rowS (.load 7 0 8)).getD 11 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c12 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 12) (.var 26)
      ((rowS (.load 7 0 8)).getD 12 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c13 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 13) (.var 26)
      ((rowS (.load 7 0 8)).getD 13 (.lit 0)) k) = true := by
  decide +kernel

theorem wG9_c14 :
    ((List.range 32).all fun k => Block.slotOk wG9.S0.mem 0 (352 + 256 * 14) (.var 26)
      ((rowS (.load 7 0 8)).getD 14 (.lit 0)) k) = true := by
  decide +kernel

/-- **Site 9's walk from `gpow[x]`'s load stores the row's fifteen values** at `344(%rsp)` (region 0's `352`), column
`c`'s at `256 c + 8 j`; RSP the frame's. -/
theorem wG9_stores :
    Block.storesOk wG9.S0.mem 0 352 (.var 26) (rowS (.load 7 0 8)) = true ∧
      wG9.S0.reg .rsp = some (.ptr 0 8) :=
  ⟨Block.storesOk_of_cols (cols15 wG9_c0 wG9_c1 wG9_c2 wG9_c3 wG9_c4 wG9_c5 wG9_c6 wG9_c7
    wG9_c8 wG9_c9 wG9_c10 wG9_c11 wG9_c12 wG9_c13 wG9_c14), by decide +kernel⟩

theorem wR9_c0 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 0) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 0 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c1 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 1) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 1 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c2 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 2) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 2 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c3 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 3) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 3 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c4 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 4) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 4 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c5 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 5) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 5 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c6 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 6) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 6 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c7 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 7) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 7 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c8 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 8) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 8 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c9 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 9) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 9 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c10 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 10) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 10 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c11 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 11) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 11 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c12 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 12) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 12 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c13 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 13) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 13 (.lit 0)) k) = true := by
  decide +kernel

theorem wR9_c14 :
    ((List.range 32).all fun k => Block.slotOk wR9.S0.mem 0 (352 + 256 * 14) (.var 26)
      ((rowS (Block.redS (.var 44) (.var 45))).getD 14 (.lit 0)) k) = true := by
  decide +kernel

/-- **Site 9's walk after `clmul` stores the row's fifteen values** at `344(%rsp)` (region 0's `352`), column
`c`'s at `256 c + 8 j`; RSP the frame's. -/
theorem wR9_stores :
    Block.storesOk wR9.S0.mem 0 352 (.var 26) (rowS (Block.redS (.var 44) (.var 45))) = true ∧
      wR9.S0.reg .rsp = some (.ptr 0 8) :=
  ⟨Block.storesOk_of_cols (cols15 wR9_c0 wR9_c1 wR9_c2 wR9_c3 wR9_c4 wR9_c5 wR9_c6 wR9_c7
    wR9_c8 wR9_c9 wR9_c10 wR9_c11 wR9_c12 wR9_c13 wR9_c14), by decide +kernel⟩

theorem wLo9_c0 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 0) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 0 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c1 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 1) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 1 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c2 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 2) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 2 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c3 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 3) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 3 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c4 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 4) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 4 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c5 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 5) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 5 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c6 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 6) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 6 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c7 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 7) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 7 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c8 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 8) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 8 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c9 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 9) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 9 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c10 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 10) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 10 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c11 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 11) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 11 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c12 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 12) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 12 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c13 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 13) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 13 (.lit 0)) k) = true := by
  decide +kernel

theorem wLo9_c14 :
    ((List.range 32).all fun k => Block.slotOk wLo9.S0.mem 0 (352 + 256 * 14) (.var 26)
      ((rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)).getD 14 (.lit 0)) k) = true := by
  decide +kernel

/-- **Site 9's walk from `TABLES[0][x]`'s load stores the row's fifteen values** at `344(%rsp)` (region 0's `352`),
column `c`'s at `256 c + 8 j`; RSP the frame's. -/
theorem wLo9_stores :
    Block.storesOk wLo9.S0.mem 0 352 (.var 26) (rowS (.loadx 7 0 (.bin .mul .W64 (.var 50) (.lit 8)) 8)) = true ∧
      wLo9.S0.reg .rsp = some (.ptr 0 8) :=
  ⟨Block.storesOk_of_cols (cols15 wLo9_c0 wLo9_c1 wLo9_c2 wLo9_c3 wLo9_c4 wLo9_c5 wLo9_c6 wLo9_c7
    wLo9_c8 wLo9_c9 wLo9_c10 wLo9_c11 wLo9_c12 wLo9_c13 wLo9_c14), by decide +kernel⟩

end

end ProverAsm.Layout.FillJob.Block.Arith
