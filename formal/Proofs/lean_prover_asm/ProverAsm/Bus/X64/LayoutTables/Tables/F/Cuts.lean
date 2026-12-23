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
def cutsF : List Nat := [1958, 1963, 1980, 2001]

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

end

end ProverAsm.Bus.X64.LayoutTables.Tables
