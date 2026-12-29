module

public import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.B.Cuts
public import ProverAsm.Bus.X64.LayoutTables.Tables.D.Cuts
public meta import ProverAsm.Bus.X64.LayoutTables.Tables.D.Cuts

/-!
# `tables`' phase C: the cuts

Phase C (directives 1277 to 1541) builds KECCAK's `Table` at the frame's 1832 from B's columns (split: capacity at the
frame's 384, pointer at 376, length `lenB` in RBX) and `Flushes` (at 88): `malloc(24 · lenB)` for the padding, its
null test, `memset` of all but its last element, then a leaf that zeroes the last element, writes the `Table`'s
columns (joined), padding header, `Flushes` and opcode and zeroes a Keccak state at the frame's 1416, and calls
`verifier::hash::keccak_f` on it; the last leaf writes the permuted state's output words (the loop over
`OUTPUT_WINDOWS`, which the walk unrolls over its label region) into the padding's entries 43 to 78.

Every cut of C is B's (`cutB`: G's before the result's buffer, with B's label regions, regions 10 to 49); from `cL`
on the padding's whole block is region 50 (ghost 48). The length is a literal (`lenB`), so the walks fold the
branches for a length of `0` or `1`. Ghosts: 48 the block, 53 and 54 the length and the padding's bytes
(`TabG`), 101 to 125 the permuted state's lanes.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Tables

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Statement.Bus ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- KECCAK's column count, `lenB`, as a literal for the walks' checks. -/
abbrev lenC : Nat := 137

theorem lenB_eq : lenB = lenC := by decide +kernel

/-- Phase C's cut directives: each call's return, the null test's other side, the padding's last element, D's entry
`arC`. -/
def cutsC : List Nat := [1277, 1294, 1296, 1303, 1305, 1337, 1542]

/-- After `malloc(24 · lenB)`: RAX the block (ghost 48), RBX the length, R15 the padding's bytes;
`handle_error` returns to 4260. -/
def cM : Cut2 := cutB 1294 [(.rax, .var 48), (.rbx, .lit lenC), (.r15, .lit (24 * lenC))] [] (ret := 4260)

/-- The block nonzero; `memset` returns to 1303. -/
def cZ : Cut2 := cutB 1296 [(.rax, .var 48), (.rbx, .lit lenC), (.r15, .lit (24 * lenC))] [] (ret := 1303)

/-- After `memset` of the padding's first `lenC - 1` elements: R14 the block. -/
def cS : Cut2 := cutB 1303 [(.r14, .var 48), (.rbx, .lit lenC), (.r15, .lit (24 * lenC))] []

/-- The block's base as the leaf from `cS` names it: RAX, its last element, less the element's offset. -/
def laC : Sym := .bin .sub .W64 (.bin .add .W64 (.var 48) (.lit (24 * lenC - 24))) (.lit (24 * lenC - 24))

/-- `.LBB1172_147`: the padding's block region 50 (ghost 48), RAX its last element, R14 its base;
`keccak_f` returns to 1337. -/
def cL : Cut2 :=
  cutB 1305 [(.rax, .ptr 50 (24 * lenC - 24)), (.r14, .ptr 50 0), (.rbx, .lit lenC)] [] [(48, 24 * lenC)] (ret := 1337)

/-- KECCAK's `Table` at the frame's 1832, besides its columns and `Flushes`: the padding's header (`lenC`, the block,
`lenC`) at 1856 and the opcode `5` at 1928. -/
def hdK : List Write :=
  [⟨0, 1856, 8, .lit lenC⟩, ⟨0, 1864, 8, .ptr 50 0⟩, ⟨0, 1872, 8, .lit lenC⟩, ⟨0, 1928, 8, .lit opKeccakRs⟩]

/-- The padding's last element, zero. -/
def lastK : List Write := (List.range 3).map fun j => ⟨50, 24 * lenC - 24 + 8 * j, 8, .lit 0⟩

/-- The permuted state's lanes at the frame's 1416 (ghosts 101 to 125), `keccak_f`'s memory results. -/
def kRes : List (Nat × Nat × Nat) := (List.range 25).map fun i => (0, 1416 + 8 * i, 101 + i)

/-- The lanes as words. -/
def kW : List Write := kRes.map fun q => ⟨q.1, q.2.1, 8, .var q.2.2⟩

/-- After `keccak_f`: the `Table`'s header, the last element, the lanes. -/
def cK : Cut2 := cutB 1337 [(.r14, .ptr 50 0), (.rbx, .lit lenC)] (hdK ++ lastK ++ kW) [(48, 24 * lenC)]

end

end ProverAsm.Bus.X64.LayoutTables.Tables
