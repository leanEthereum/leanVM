module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phase F: the cuts

Phase F (directives 1958 to 2847) is `flushes_deref`, inlined: `named(DEREF_COLUMNS)` into the frame's 848, two
`cols` (`cnt_ptr`, `cnt_target`, `cnt_local`, `cnt_bc` into the frame's 88; `v3_0`, `v3_1`, `v3_2` into the frame's
824; the first eight columns are constants, the compiler having inlined their `cols`), then the forms, `Flushes`
(at the frame's 408) and its rows, and the `Table` at the frame's 88. Its cuts are G's (`cutG`): phase H's regions,
the three label regions, the blocks the code fills from region 10 on.

Ghosts: those of G's cuts below 31; 31 to 34 the first `cols`' columns, 35 to 37 the second's (`clF`).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus

set_option Elab.async false

@[expose] public section

/-- Phase F's cut directives: each call's return, each `malloc`'s null test's other side. -/
def cutsF : List Nat := [1958, 1963, 1980, 2001, 2004, 2006, 2010, 2012, 2024, 2026, 2028, 2038, 2040, 2051, 2053, 2055, 2065, 2067, 2106, 2108, 2110, 2115, 2117, 2177, 2226]

/-- `cols`' `n` columns at the frame's `o` (ghosts from `j`). -/
def colsW (o n j : Nat) : List Write := (List.range n).map fun i => ⟨0, o + 8 * i, 8, .var (j + i)⟩

/-- `eEnd`: phase E done, SET's table at the frame's 920; `named` returns to 1963. -/
def fE : Cut2 := cutG 1958 [] [] (ret := 1963)

/-- After `named`: DEREF's columns at the frame's 848; `cols` returns to 1980. -/
def fN : Cut2 := cutG 1963 [] [] (ret := 1980)

/-- After the first `cols`: `cnt_ptr`, `cnt_target`, `cnt_local`, `cnt_bc` at the frame's 88; the second `cols`
returns to 2001. -/
def fC4 : Cut2 := cutG 1980 [] (colsW 88 4 31) (ret := 2001)

/-- The first `cols`' columns the code keeps: `cnt_ptr` at the frame's 336, `cnt_target` at 328, `cnt_bc` at 48. -/
def kept4W : List Write := [⟨0, 336, 8, .var 31⟩, ⟨0, 328, 8, .var 32⟩, ⟨0, 48, 8, .var 34⟩]

/-- After the second `cols`: `v3_0`, `v3_1`, `v3_2` at the frame's 824, `cnt_local` in R15; `malloc` returns to
2004. -/
def fC3 : Cut2 := cutG 2001 [(.r15, .var 33)] (kept4W ++ colsW 824 3 35) (ret := 2004)

/-! ## `col(v3_0, 0)`, inline

Each inline form takes the ghosts 48 to 51 (its key's buffer, its leaf, its key) and the regions 10 and 11, as in G:
once its form is written, an edge to a cut without them makes it a record. -/

/-- The words F keeps from the second `cols` on: the first `cols`' kept columns, the second's at the frame's 824. -/
def fW : List Write := kept4W ++ colsW 824 3 35

/-- After `malloc(8)` for `col(v3_0, 0)`'s key, its result RAX (ghost 48); `handle_alloc_error` returns to 3900. -/
def fM1 : Cut2 := cutG 2004 [(.r14, .var 35), (.r15, .var 33), (.rax, .var 48)] fW (ret := 3900)

/-- The key's buffer (region 10); `malloc` returns to 2010. -/
def fB1 : Cut2 := cutG 2006 [(.r14, .var 35), (.r15, .var 33), (.rax, .ptr 10 0)] fW [(48, 8)] (ret := 2010)

/-- After `malloc(544)`, its result RAX (ghost 49), the key `[v3_0]` in its buffer (RBX); `handle_alloc_error`
returns to 3905. -/
def fM2 : Cut2 := cutG 2010 [(.r14, .var 35), (.r15, .var 33), (.rbx, .ptr 10 0), (.rax, .var 49)]
  (fW ++ [⟨10, 0, 8, .var 35⟩]) [(48, 8)] (ret := 3905)

/-- The leaf (region 11). -/
def fB2 : Cut2 := cutG 2012 [(.r14, .var 35), (.r15, .var 33), (.rbx, .ptr 10 0), (.rax, .ptr 11 0)]
  (fW ++ [⟨10, 0, 8, .var 35⟩]) [(48, 8), (49, 544)]

/-- `cnt_local` kept at the frame's 360. -/
def fW1 : List Write := fW ++ [⟨0, 360, 8, .var 33⟩]

/-- `col(v3_0, 0)` a record at the frame's 200; `malloc(16)` returns to 2026. -/
def fD1 : Cut2 := cutG 2024 [(.r14, .var 35)] fW1 (ret := 2026)

/-! ## `prod(f_pc, v3_0, 0)`, inline -/

/-- After `malloc(16)` for `prod(f_pc, v3_0, 0)`'s key; `handle_alloc_error` returns to 3910. -/
def fM3 : Cut2 := cutG 2026 [(.r14, .var 35), (.rax, .var 48)] fW1 (ret := 3910)

/-- The key's buffer (region 10); `malloc` returns to 2038. -/
def fB3 : Cut2 := cutG 2028 [(.r14, .var 35), (.rax, .ptr 10 0)] fW1 [(48, 16)] (ret := 2038)

/-- After `malloc(544)`, the key `[min(v3_0, f_pc), max(v3_0, f_pc)]` (ghosts 50, 51) in its buffer (R15);
`handle_alloc_error` returns to 3915. -/
def fM4 : Cut2 := cutG 2038 [(.r14, .var 35), (.r15, .ptr 10 0), (.rax, .var 49)] (fW1 ++ keyBdW) [(48, 16)]
  (ret := 3915)

/-- The leaf (region 11). -/
def fB4 : Cut2 := cutG 2040 [(.r14, .var 35), (.r15, .ptr 10 0), (.rax, .ptr 11 0)] (fW1 ++ keyBdW)
  [(48, 16), (49, 544)]

/-- `prod(f_pc, v3_0, 0)` a record at the frame's 88; `malloc(16)` returns to 2053. -/
def fD2 : Cut2 := cutG 2051 [(.r14, .var 35)] fW1 (ret := 2053)

/-! ## `prod(f_fp, v3_0, 0)`, inline -/

/-- After `malloc(16)` for `prod(f_fp, v3_0, 0)`'s key; `handle_alloc_error` returns to 3920. -/
def fM5 : Cut2 := cutG 2053 [(.r14, .var 35), (.rax, .var 48)] fW1 (ret := 3920)

/-- The key's buffer (region 10); `malloc` returns to 2065. -/
def fB5 : Cut2 := cutG 2055 [(.r14, .var 35), (.rax, .ptr 10 0)] fW1 [(48, 16)] (ret := 2065)

/-- After `malloc(544)`, the key `[min(v3_0, f_fp), max(v3_0, f_fp)]` (ghosts 50, 51) in its buffer (R15);
`handle_alloc_error` returns to 3925. -/
def fM6 : Cut2 := cutG 2065 [(.r14, .var 35), (.r15, .ptr 10 0), (.rax, .var 49)] (fW1 ++ keyBdW) [(48, 16)]
  (ret := 3925)

/-- The leaf (region 11). -/
def fB6 : Cut2 := cutG 2067 [(.r14, .var 35), (.r15, .ptr 10 0), (.rax, .ptr 11 0)] (fW1 ++ keyBdW)
  [(48, 16), (49, 544)] (ret := 2106)

/-! ## `prod(f_pc, pc, 2)` -/

/-- An `array::IntoIter`'s alive range `0..n` at the frame's `o`. -/
def aliveW (o n : Nat) : List Write := [⟨0, o, 8, .lit 0⟩, ⟨0, o + 8, 8, .lit n⟩]

/-- After `prod(f_pc, pc, 2)`: its result at the frame's 200, `store[0]`'s three forms an `array::IntoIter` (alive
`0..3` at the frame's 88, the forms at 104, 128, 152); `malloc(16)` returns to 2108. -/
def fP : Cut2 := cutG 2106 [] (fW1 ++ aliveW 88 3) (ret := 2108)

/-! ## `prod(f_fp, fp, 0)`, inline -/

/-- The words F keeps from `fP` on: `fW1`, the array's alive range. -/
def fW2 : List Write := fW1 ++ aliveW 88 3

/-- After `malloc(16)` for `prod(f_fp, fp, 0)`'s key; `handle_alloc_error` returns to 3930. -/
def fM7 : Cut2 := cutG 2108 [(.rax, .var 48)] fW2 (ret := 3930)

/-- The key's buffer (region 10); `malloc` returns to 2115. -/
def fB7 : Cut2 := cutG 2110 [(.rax, .ptr 10 0)] fW2 [(48, 16)] (ret := 2115)

/-- The key `[fp, f_fp]` (`[1, 6]`) in its buffer. -/
def keyFpW : List Write := [⟨10, 0, 8, .lit 1⟩, ⟨10, 8, 8, .lit 6⟩]

/-- After `malloc(544)`, its result RAX (ghost 49), the key in its buffer (R14); `handle_alloc_error` returns to
3935. -/
def fM8 : Cut2 := cutG 2115 [(.r14, .ptr 10 0), (.rax, .var 49)] (fW2 ++ keyFpW) [(48, 16)] (ret := 3935)

/-- The leaf (region 11). -/
def fB8 : Cut2 := cutG 2117 [(.r14, .ptr 10 0), (.rax, .ptr 11 0)] (fW2 ++ keyFpW) [(48, 16), (49, 544)]
  (ret := 2177)

/-! ## `Form::sum`, two loops of `Form::add`

`store[0]` is `Form::sum` of a chain of two arrays: three forms (alive `0..3`, at the frame's 104, 128, 152) then two
(alive `0..2`, moved to 104 and 128). Each step copies the accumulator from 24 to 200 and the element to 224, and
`add` writes the sum at 280, which the next step copies to 24. The alive ranges are constants, so each loop's `i`-th
return is its own cut, the index a literal. -/

/-- The first loop's registers after its `i`-th `add`: RBX `i`, R13 `3`, RBP the element's address, R14 the frame's 224,
R12 280, R15 200. -/
def regsS (i : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .lit i), (.r13, .lit 3), (.rbp, .ptr 0 (80 + 24 * i)), (.r14, .ptr 0 224), (.r12, .ptr 0 280),
    (.r15, .ptr 0 200)]

/-- The words F keeps in the first loop: `fW1`, the second array's alive range `0..2` at the frame's 512. -/
def fWS : List Write := fW1 ++ aliveW 512 2

/-- After the first loop's first `add`. -/
def fS1 : Cut2 := cutG 2177 (regsS 1) fWS (ret := 2177)

/-- After its second. -/
def fS2 : Cut2 := cutG 2177 (regsS 2) fWS (ret := 2177)

/-- After its third; the second loop's first `add` returns to 2226. -/
def fS3 : Cut2 := cutG 2177 (regsS 3) fWS (ret := 2226)

/-- The second loop's registers after its `i`-th `add`: RBX `i`, R12 `2`, R13 the element's address, R14 the frame's
224, R15 280, RBP 112 (the array's first element, where `store[1]` and `store[2]` put their `add`s' operand). -/
def regsT (i : Nat) : List (Reg64 × Sym) :=
  [(.rbx, .lit i), (.r12, .lit 2), (.r13, .ptr 0 (80 + 24 * i)), (.r14, .ptr 0 224), (.r15, .ptr 0 280),
    (.rbp, .ptr 0 112)]

/-- The words F keeps in the second loop: `fW1`, the frame's 344 the address of its 200. -/
def fW3 : List Write := fW1 ++ [⟨0, 344, 8, .ptr 0 200⟩]

/-- After the second loop's first `add`. -/
def fT1 : Cut2 := cutG 2226 (regsT 1) fW3 (ret := 2226)

/-- After its second; `malloc(8)` returns to 2247. -/
def fT2 : Cut2 := cutG 2226 (regsT 2) fW3 (ret := 2247)

end

end ProverAsm.Bus.X64.LayoutTables.Tables
