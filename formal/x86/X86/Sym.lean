module

public import X86.Sym.Sound
public import X86.Sym.Simp
public import X86.Sym.Run
public import X86.Sym.Tactic
public import X86.Sym.Walk
public import X86.Sym.WalkCmd
public import X86.Sym.Gf2
public import X86.Sym.Copy
public import X86.Sym.Shift

/-!
# The verified symbolic executor for Kraken's x86-64

`Sym.exec ds S` runs a basic block on a symbolic state (`X86.Sym.Exec`);
`Sym.exec_sound` makes its result a fact about the machine (`X86.Sym.Sound`);
`sym_block` computes the result as a literal, checked by the kernel (`X86.Sym.Tactic`);
`Match.read` and `sym_simp` read it (`X86.Sym.Simp`);
`run` walks a function from one cut to the next across blocks, `walk_then` its soundness, `sym_walk` its literal
leaves (`X86.Sym.Walk`, `X86.Sym.WalkCmd`);
`Gf2.norm` puts XORs, rotations and ANDs of words in normal form, the kernel deciding equalities (`X86.Sym.Gf2`).

Memory accesses: at a constant offset in a region (a region pointer, a label at a region's base, a
value with an alias), at a bounded index in an area no write touches (loads), or over the slots
`o + s * k` of an index `s * x` with `x < B` (`SState.slots`, loads and stores; a store writes each
slot, `ite (x = k) v old`). Facts a proof adds to a state, at its start or between two parts of a
block: `Match.withBound`, `Match.withAlias` (a computed pointer), `Match.withReg` (a register's
value re-expressed, e.g. a byte offset as a bounded variable times the access size). Examples:
`Sym/Test/Slots.lean`.
-/
