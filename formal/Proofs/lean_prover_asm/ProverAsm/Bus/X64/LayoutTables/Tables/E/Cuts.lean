module

public import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.F.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.G.W1

/-!
# `tables`' phase E: the cuts

Phase E (directives 1659 to 1957) is `flushes_set`, inlined: `named(SET_COLUMNS)` into the frame's 56, two `cols`
(`pc`, `fp`, `o`, `cnt`, `cnt_bc` into the frame's 88; `k_0`, `k_1`, `k_2` into the frame's 24), `Flushes::default()`
at the frame's 88, `state_step(pc, fp)` (`col(pc, 1)` into 920, `col(fp, 0)` inline at 408, `state_derived`), the
operands (their buffer from `malloc(120)`, `col(o, 0)`, `col(k_i, 0)` inline at 280, 200, 920 and 408, then
`constant(E::ZERO)` written into the buffer with the four forms, the vector's header at 920), `bytecode`,
`memory_cols(prod(fp, o, 0), cnt, &k)` (the address inline at 408), and the `Table` at the frame's 920. Its cuts are
G's (`cutG`).

Ghosts: those of G's cuts below 31; 31 to 35 the first `cols`' columns, 36 to 38 the second's (`clE`); 48 to 52 as
in F and G (a key's buffer, a leaf, a key's two columns, the operands' buffer).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- Phase E's cut directives: each call's return, each `malloc`'s null test's other side, and the cuts where an
inline form becomes a record. -/
def cutsE : List Nat :=
  [1659, 1664, 1684, 1704, 1714, 1716, 1718, 1722, 1724, 1735, 1741, 1744, 1746, 1749, 1751, 1755, 1757, 1770, 1772,
    1774, 1778, 1780, 1792, 1794, 1796, 1800, 1802, 1814, 1816, 1818, 1822, 1824, 1835, 1837, 1839, 1867, 1874, 1877,
    1879, 1888, 1890, 1901, 1908]

/-- `dEnd`: phase D done (XOR's, MUL's and KECCAK's tables at the frame's 1176, 1032 and 1832); `named` returns to
1664. -/
def eD : Cut2 := cutG 1659 [] [] (ret := 1664)

/-- After `named`: SET's columns at the frame's 56; the first `cols` returns to 1684. -/
def eN : Cut2 := cutG 1664 [] [] (ret := 1684)

/-- After the first `cols`: `pc`, `fp`, `o`, `cnt`, `cnt_bc` at the frame's 88; the second `cols` returns to 1704. -/
def eC5 : Cut2 := cutG 1684 [] (colsW 88 5 31) (ret := 1704)

/-- The registers E keeps from the second `cols` on: `pc` (RBP), `fp` (R13), `o` (R12). -/
def eR3 : List (Reg64 × Sym) := [(.rbp, .var 31), (.r13, .var 32), (.r12, .var 33)]

/-- Those and `cnt_bc` (R14), until the operands' first form. -/
def eR : List (Reg64 × Sym) := eR3 ++ [(.r14, .var 35)]

/-- The words E keeps from the second `cols` on: `cnt` at the frame's 344, `k` at 24 (the slice `memory_cols`
reads). -/
def eW : List Write := ⟨0, 344, 8, .var 34⟩ :: colsW 24 3 36

/-- After the second `cols`: `Flushes::default()` and `col(pc, 1)` returns to 1714. -/
def eC3 : Cut2 := cutG 1704 eR eW (ret := 1714)

/-! ## `state_step(pc, fp)` -/

/-- After `col(pc, 1)`: its form at the frame's 920, the `Flushes` at 88; `malloc(8)` returns to 1716. -/
def eC1 : Cut2 := cutG 1714 eR eW (ret := 1716)

/-- After `malloc(8)` for `col(fp, 0)`'s key, its result RAX (ghost 48); `handle_alloc_error` returns to 3840. -/
def eM1 : Cut2 := cutG 1716 (eR ++ [(.rax, .var 48)]) eW (ret := 3840)

/-- The key's buffer (region 10); `malloc` returns to 1722. -/
def eB1 : Cut2 := cutG 1718 (eR ++ [(.rax, .ptr 10 0)]) eW [(48, 8)] (ret := 1722)

/-- After `malloc(544)`, its result RAX (ghost 49), the key `[fp]` in its buffer (R15); `handle_alloc_error` returns
to 3845. -/
def eM2 : Cut2 := cutG 1722 (eR ++ [(.r15, .ptr 10 0), (.rax, .var 49)]) (eW ++ keyW 10 [.var 32]) [(48, 8)]
  (ret := 3845)

/-- The leaf (region 11). -/
def eB2 : Cut2 := cutG 1724 (eR ++ [(.r15, .ptr 10 0), (.rax, .ptr 11 0)]) (eW ++ keyW 10 [.var 32])
  [(48, 8), (49, 544)]

/-- `col(fp, 0)` a record at the frame's 408; `state_derived` returns to 1741. -/
def eSD : Cut2 := cutG 1735 eR eW (ret := 1741)

/-- After `state_derived`: the `Flushes` at the frame's 88 its first row; `malloc(120)` returns to 1744. -/
def eS : Cut2 := cutG 1741 eR eW (ret := 1744)

/-! ## The operands

`[col(o, 0), col(k_0, 0), col(k_1, 0), col(k_2, 0), constant(E::ZERO)]`: their buffer from `malloc(120)` (ghost 52,
region 10, R15), the four `col`s built inline (their key's buffer region 11, their leaf region 12) and records at
the frame's 280, 200, 920 and 408, each record's height word `0` kept on the frame (`htW`); the leaf from `eB12`
writes the constant's leaf (region 11) into the buffer with the four forms and the vector's header at 920 (`eV`). -/

/-- After `malloc(120)` for the operands' buffer; `handle_alloc_error` returns to 3795. -/
def eM3 : Cut2 := cutG 1744 (eR ++ [(.rax, .var 52)]) eW (ret := 3795)

/-- The buffer (region 10); `malloc(8)` returns to 1749. -/
def eB3 : Cut2 := cutG 1746 (eR ++ [(.rax, .ptr 10 0)]) eW [(52, 120)] (ret := 1749)

/-- The registers while the operands' buffer is filled, before `col(o, 0)`: `eR`, the buffer (R15). -/
def eRV : List (Reg64 × Sym) := eR ++ [(.r15, .ptr 10 0)]

/-- After `malloc(8)` for `col(o, 0)`'s key; `handle_alloc_error` returns to 3850. -/
def eM4 : Cut2 := cutG 1749 (eRV ++ [(.rax, .var 48)]) eW [(52, 120)] (ret := 3850)

/-- The key's buffer (region 11); `malloc(544)` returns to 1755. -/
def eB4 : Cut2 := cutG 1751 (eRV ++ [(.rax, .ptr 11 0)]) eW [(52, 120), (48, 8)] (ret := 1755)

/-- After `malloc(544)`, the key `[o]` in its buffer (RBX); `handle_alloc_error` returns to 3855. -/
def eM5 : Cut2 := cutG 1755 (eRV ++ [(.rbx, .ptr 11 0), (.rax, .var 49)]) (eW ++ [⟨11, 0, 8, .var 33⟩])
  [(52, 120), (48, 8)] (ret := 3855)

/-- The leaf (region 12). -/
def eB5 : Cut2 := cutG 1757 (eRV ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)]) (eW ++ [⟨11, 0, 8, .var 33⟩])
  [(52, 120), (48, 8), (49, 544)]

/-- The registers while `col(k_i, 0)` is built: `eR3`, the buffer (R15), `k_i` (R14, the ghost `j`). -/
def eRK (j : Nat) : List (Reg64 × Sym) := eR3 ++ [(.r15, .ptr 10 0), (.r14, .var j)]

/-- The words from `col(o, 0)` on: `eW`, `cnt_bc` at the frame's 48. -/
def eW1 : List Write := eW ++ [⟨0, 48, 8, .var 35⟩]

/-- `col(o, 0)` a record at the frame's 280; `malloc(8)` returns to 1772. -/
def eD1 : Cut2 := cutG 1770 (eRK 36) (eW1 ++ htW [280]) [(52, 120)] (ret := 1772)

/-- After `malloc(8)` for `col(k_0, 0)`'s key; `handle_alloc_error` returns to 3860. -/
def eM6 : Cut2 := cutG 1772 (eRK 36 ++ [(.rax, .var 48)]) (eW1 ++ htW [280]) [(52, 120)] (ret := 3860)

/-- The key's buffer (region 11); `malloc(544)` returns to 1778. -/
def eB6 : Cut2 := cutG 1774 (eRK 36 ++ [(.rax, .ptr 11 0)]) (eW1 ++ htW [280]) [(52, 120), (48, 8)] (ret := 1778)

/-- After `malloc(544)`, the key `[k_0]` in its buffer (RBX); `handle_alloc_error` returns to 3865. -/
def eM7 : Cut2 := cutG 1778 (eRK 36 ++ [(.rbx, .ptr 11 0), (.rax, .var 49)])
  (eW1 ++ htW [280] ++ [⟨11, 0, 8, .var 36⟩]) [(52, 120), (48, 8)] (ret := 3865)

/-- The leaf (region 12). -/
def eB7 : Cut2 := cutG 1780 (eRK 36 ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)])
  (eW1 ++ htW [280] ++ [⟨11, 0, 8, .var 36⟩]) [(52, 120), (48, 8), (49, 544)]

/-- `col(k_0, 0)` a record at the frame's 200; `malloc(8)` returns to 1794. -/
def eD2 : Cut2 := cutG 1792 (eRK 37) (eW1 ++ htW [280, 200]) [(52, 120)] (ret := 1794)

/-- After `malloc(8)` for `col(k_1, 0)`'s key; `handle_alloc_error` returns to 3870. -/
def eM8 : Cut2 := cutG 1794 (eRK 37 ++ [(.rax, .var 48)]) (eW1 ++ htW [280, 200]) [(52, 120)] (ret := 3870)

/-- The key's buffer (region 11); `malloc(544)` returns to 1800. -/
def eB8 : Cut2 := cutG 1796 (eRK 37 ++ [(.rax, .ptr 11 0)]) (eW1 ++ htW [280, 200]) [(52, 120), (48, 8)]
  (ret := 1800)

/-- After `malloc(544)`, the key `[k_1]` in its buffer (RBX); `handle_alloc_error` returns to 3875. -/
def eM9 : Cut2 := cutG 1800 (eRK 37 ++ [(.rbx, .ptr 11 0), (.rax, .var 49)])
  (eW1 ++ htW [280, 200] ++ [⟨11, 0, 8, .var 37⟩]) [(52, 120), (48, 8)] (ret := 3875)

/-- The leaf (region 12). -/
def eB9 : Cut2 := cutG 1802 (eRK 37 ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)])
  (eW1 ++ htW [280, 200] ++ [⟨11, 0, 8, .var 37⟩]) [(52, 120), (48, 8), (49, 544)]

/-- `col(k_1, 0)` a record at the frame's 920; `malloc(8)` returns to 1816. -/
def eD3 : Cut2 := cutG 1814 (eRK 38) (eW1 ++ htW [280, 200, 920]) [(52, 120)] (ret := 1816)

/-- After `malloc(8)` for `col(k_2, 0)`'s key; `handle_alloc_error` returns to 3880. -/
def eM10 : Cut2 := cutG 1816 (eRK 38 ++ [(.rax, .var 48)]) (eW1 ++ htW [280, 200, 920]) [(52, 120)] (ret := 3880)

/-- The key's buffer (region 11); `malloc(544)` returns to 1822. -/
def eB10 : Cut2 := cutG 1818 (eRK 38 ++ [(.rax, .ptr 11 0)]) (eW1 ++ htW [280, 200, 920]) [(52, 120), (48, 8)]
  (ret := 1822)

/-- After `malloc(544)`, the key `[k_2]` in its buffer (RBX); `handle_alloc_error` returns to 3885. -/
def eM11 : Cut2 := cutG 1822 (eRK 38 ++ [(.rbx, .ptr 11 0), (.rax, .var 49)])
  (eW1 ++ htW [280, 200, 920] ++ [⟨11, 0, 8, .var 38⟩]) [(52, 120), (48, 8)] (ret := 3885)

/-- The leaf (region 12). -/
def eB11 : Cut2 := cutG 1824 (eRK 38 ++ [(.rbx, .ptr 11 0), (.rax, .ptr 12 0)])
  (eW1 ++ htW [280, 200, 920] ++ [⟨11, 0, 8, .var 38⟩]) [(52, 120), (48, 8), (49, 544)]

/-- The registers from `col(k_2, 0)` until `bytecode`: `eR3`, the buffer (R15). -/
def eRB : List (Reg64 × Sym) := eR3 ++ [(.r15, .ptr 10 0)]

/-- `col(k_2, 0)` a record at the frame's 408; `malloc(544)` returns to 1837. -/
def eD4 : Cut2 := cutG 1835 eRB (eW1 ++ htW [280, 200, 920, 408]) [(52, 120)] (ret := 1837)

/-- After `malloc(544)` for the constant's leaf; `handle_alloc_error` returns to 3890. -/
def eM12 : Cut2 := cutG 1837 (eRB ++ [(.rax, .var 49)]) (eW1 ++ htW [280, 200, 920, 408]) [(52, 120)] (ret := 3890)

/-- The leaf (region 11). -/
def eB12 : Cut2 := cutG 1839 (eRB ++ [(.rax, .ptr 11 0)]) (eW1 ++ htW [280, 200, 920, 408]) [(52, 120), (49, 544)]

/-- The operands a record at the frame's 920; `bytecode` returns to 1874. -/
def eV : Cut2 := cutG 1867 eR3 eW1 (ret := 1874)

/-! ## `memory_cols(prod(fp, o, 0), cnt, &k)` -/

/-- After `bytecode(pc, cnt_bc, OP_SET, operands)`: SET's `Flushes` its second row; `malloc(16)` returns to 1877. -/
def eBC : Cut2 := cutG 1874 eR3 eW (ret := 1877)

/-- After `malloc(16)` for the address's key; `handle_alloc_error` returns to 3795. -/
def eM13 : Cut2 := cutG 1877 (eR3 ++ [(.rax, .var 48)]) eW (ret := 3795)

/-- The key's buffer (region 10); `malloc(544)` returns to 1888. -/
def eB13 : Cut2 := cutG 1879 (eR3 ++ [(.rax, .ptr 10 0)]) eW [(48, 16)] (ret := 1888)

/-- After `malloc(544)`, the key `[min(fp, o), max(fp, o)]` (ghosts 50, 51) in its buffer (R14); `handle_alloc_error`
returns to 3895. -/
def eM14 : Cut2 := cutG 1888 [(.r14, .ptr 10 0), (.rax, .var 49)] (eW ++ keyBdW) [(48, 16)] (ret := 3895)

/-- The leaf (region 11). -/
def eB14 : Cut2 := cutG 1890 [(.r14, .ptr 10 0), (.rax, .ptr 11 0)] (eW ++ keyBdW) [(48, 16), (49, 544)]

/-- The address a record at the frame's 408, its height word `0`; `memory_cols` returns to 1908. -/
def eD5 : Cut2 := cutG 1901 [] (eW ++ htW [408]) (ret := 1908)

/-- After `memory_cols`: SET's `Flushes` done. -/
def eMC : Cut2 := cutG 1908 [] [] (ret := 1924)

end

end ProverAsm.Bus.X64.LayoutTables.Tables
