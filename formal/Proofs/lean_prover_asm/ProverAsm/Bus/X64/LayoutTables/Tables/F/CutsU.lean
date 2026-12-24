module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsT
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.CutsT

/-!
# `tables`' phase F: the cuts of `bytecode`'s operands

From `fS` (2570), the operands' buffer from `malloc(120)` (ghost 52, region 10, R15), then `col(2, 0)` to
`col(5, 0)` built inline (each key's buffer region 11, its leaf region 12) and records at the frame's 56, 24, 280
and 200 (`opsF`), each record's height word `0` kept on the frame (`htW`); then `col(6, 0)`'s key and leaf, which
the leaf from `u5Bk` writes into the buffer at 96, copying the four forms in and writing the vector's header at the
frame's 280 (`fV`); `bytecode` returns to `fBC`. Then `memory_cols(prod(1, 2, 0), cnt_ptr, &[7])`: the address built
inline (its key `[1, 2]` in region 10, its leaf region 11), a record at the frame's 200 (`fD12`, its height word `0`
known), the column at the frame's 24.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- The cut directives of the operands and `bytecode`. -/
def cutsU : List Nat :=
  [2573, 2575, 2578, 2580, 2584, 2586, 2597, 2599, 2601, 2605, 2607, 2618, 2620, 2622, 2626, 2628, 2639, 2641, 2643,
    2647, 2649, 2660, 2662, 2664, 2668, 2670, 2700, 2706, 2709, 2711, 2716, 2718, 2729, 2736]

/-- The frame offsets of the four operands built as records: `col(2, 0)` to `col(5, 0)`. -/
def opsF : List Nat := [56, 24, 280, 200]

/-- The words the cuts know once `i` operands are records: F's, their height words. -/
def uW (i : Nat) : List Write := fW1 ++ htW (opsF.take i)

/-- The buffer (region 10) in R15. -/
def uR : List (Reg64 × Sym) := [(.r15, .ptr 10 0)]

/-- Before a `malloc(8)`, `i` operands records. -/
def uD (c i ret : Nat) : Cut2 := cutG c uR (uW i) [(52, 120)] (ret := ret)

/-- After `malloc(8)` for a key's buffer, its result RAX (ghost 48). -/
def uM (c i ret : Nat) : Cut2 := cutG c (uR ++ [(.rax, .var 48)]) (uW i) [(52, 120)] (ret := ret)

/-- The key's buffer (region 11). -/
def uB (c i ret : Nat) : Cut2 := cutG c (uR ++ [(.rax, .ptr 11 0)]) (uW i) [(52, 120), (48, 8)] (ret := ret)

/-- After `malloc(544)` for the leaf, its result RAX (ghost 49), the key `[v]` in its buffer (RBX). -/
def uMk (c i v ret : Nat) : Cut2 :=
  cutG c (uR ++ [(.rbx, .ptr 11 0), (.rax, .var 49)]) (uW i ++ keyW 11 [.lit v]) [(52, 120), (48, 8)] (ret := ret)

/-- The leaf (region 12). -/
def uBk (c i v : Nat) (ret : Nat := 0) : Cut2 :=
  cutG c (uR ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)]) (uW i ++ keyW 11 [.lit v]) [(52, 120), (48, 8), (49, 544)]
    (ret := ret)

/-- After `malloc(120)` for the operands' buffer; `handle_alloc_error` returns to 3784. -/
def fM11 : Cut2 := cutG 2573 [(.rax, .var 52)] fW1 (ret := 3784)

/-- The buffer (region 10); `malloc(8)` returns to 2578. -/
def fB11 : Cut2 := cutG 2575 [(.rax, .ptr 10 0)] fW1 [(52, 120)] (ret := 2578)

/-! ## `col(2, 0)` to `col(6, 0)` -/

def u1M : Cut2 := uM 2578 0 4010
def u1B : Cut2 := uB 2580 0 2584
def u1Mk : Cut2 := uMk 2584 0 2 4015
def u1Bk : Cut2 := uBk 2586 0 2
def u2D : Cut2 := uD 2597 1 2599
def u2M : Cut2 := uM 2599 1 4020
def u2B : Cut2 := uB 2601 1 2605
def u2Mk : Cut2 := uMk 2605 1 3 4025
def u2Bk : Cut2 := uBk 2607 1 3
def u3D : Cut2 := uD 2618 2 2620
def u3M : Cut2 := uM 2620 2 4030
def u3B : Cut2 := uB 2622 2 2626
def u3Mk : Cut2 := uMk 2626 2 4 4035
def u3Bk : Cut2 := uBk 2628 2 4
def u4D : Cut2 := uD 2639 3 2641
def u4M : Cut2 := uM 2641 3 4040
def u4B : Cut2 := uB 2643 3 2647
def u4Mk : Cut2 := uMk 2647 3 5 4045
def u4Bk : Cut2 := uBk 2649 3 5
def u5D : Cut2 := uD 2660 4 2662
def u5M : Cut2 := uM 2662 4 4050
def u5B : Cut2 := uB 2664 4 2668
def u5Mk : Cut2 := uMk 2668 4 6 4055
def u5Bk : Cut2 := uBk 2670 4 6

/-! ## `bytecode` -/

/-- The operands a record at the frame's 280; `bytecode` returns to 2706. -/
def fV : Cut2 := cutG 2700 [] fW1 (ret := 2706)

/-- After `bytecode(pc, cnt_bc, OP_DEREF, operands)`: the `Flushes` its second row; `malloc(16)` returns to 2709. -/
def fBC : Cut2 := cutG 2706 [] fW1 (ret := 2709)

/-! ## The first `memory_cols` -/

/-- After `malloc(16)` for `prod(1, 2, 0)`'s key; `handle_alloc_error` returns to 3784. -/
def fM12 : Cut2 := cutG 2709 [(.rax, .var 48)] fW1 (ret := 3784)

/-- The key's buffer (region 10); `malloc(544)` returns to 2716. -/
def fB12 : Cut2 := cutG 2711 [(.rax, .ptr 10 0)] fW1 [(48, 16)] (ret := 2716)

/-- After `malloc(544)`, the key `[1, 2]` in its buffer (R15); `handle_alloc_error` returns to 4060. -/
def fM13 : Cut2 := cutG 2716 [(.r15, .ptr 10 0), (.rax, .var 49)] (fW1 ++ keyW 10 [.lit 1, .lit 2]) [(48, 16)]
  (ret := 4060)

/-- The leaf (region 11). -/
def fB13 : Cut2 := cutG 2718 [(.r15, .ptr 10 0), (.rax, .ptr 11 0)] (fW1 ++ keyW 10 [.lit 1, .lit 2])
  [(48, 16), (49, 544)]

/-- `prod(1, 2, 0)` a record at the frame's 200, its height word `0`; `memory_cols` returns to 2736. -/
def fD12 : Cut2 := cutG 2729 [] (fW1 ++ [⟨0, 208, 8, .lit 0⟩]) (ret := 2736)

/-- After the first `memory_cols`; `malloc(16)` returns to 2739. -/
def fMC1 : Cut2 := cutG 2736 [] fW1 (ret := 2739)

end

end ProverAsm.Bus.X64.LayoutTables.Tables
