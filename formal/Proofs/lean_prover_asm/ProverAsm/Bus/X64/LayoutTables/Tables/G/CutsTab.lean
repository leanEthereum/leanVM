module

public import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.G.Cuts

/-!
# `tables`' phases E and F: the values of a `Table`'s padding

Each phase before G ends by building its `Table`: `malloc(24 · len)` for the padding, `len` the column count, then
`memset` of all but the last element and the last element zeroed. The cuts name the column count (ghost 53), the
padding's bytes (54), the block (48) and its last element (55).
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym

set_option Elab.async false

@[expose] public section

/-- A padding's bytes, `24 · len` with `len` the column count at the frame's `o`, as the code computes them
(`leaq (,%r15,8), %rax; leaq (%rax,%rax,2), %rbx`). -/
def tabBytes (o : Nat) : Sym :=
  .bin .add .W64 (.bin .mul .W64 (.load 0 o 8) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.load 0 o 8) (.lit 8)) (.lit 2))

/-- The column count (ghost 53) at the frame's `o` and the padding's bytes (54). -/
def σTab (o : Nat) : List (Nat × Sym) := [(53, .load 0 o 8), (54, tabBytes o)]

/-- A padding's last element: the block (ghost 48) plus its bytes (ghost 54) less 24. -/
def lastAt : Sym := .bin .add .W64 (.lit 18446744073709551592) (.bin .add .W64 (.var 48) (.var 54))

end

end ProverAsm.Bus.X64.LayoutTables.Tables
