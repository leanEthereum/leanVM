module

public import ProverAsm.Layout.FillJob.Block.Set.Cuts
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.FillJob.Block.Set.Cuts

/-!
# `SET`'s block closure: the walks between its cuts (`Block.Set.Cuts`)

`wHd` from the start: the guard (`32 t ≥ nRows` or an empty block, to the end, 434), else the row count and the
first row's head (112). `wLoop` from a row's head: the row, its `Op` (a panic for an index out of bounds or a tag
not `SET`'s), the immediate, then site 1. From each site's cuts, `wG s`, `wC s`, `wI s`, `wR s`, `wLo s`: the
site's value, then the next site (its `gpow[x]` load, its `Once` read and `OnceLock::initialize`'s call), or after
site 5 the row's eight words stored and the next row's head or the end. `wC s` also reaches `clmul`'s call and the
`TABLES` length checks' panics.
-/

namespace ProverAsm.Layout.FillJob.Block.Set

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

sym_walk wHd := run code (jumpTable code) [112, 434] hd.i hd.S
sym_walk wLoop := run code (jumpTable code) cuts loopC.i loopC.S

sym_walk wG1 := run code (jumpTable code) cuts (gC 1).i (gC 1).S
sym_walk wC1 := run code (jumpTable code) cuts (cC 1).i (cC 1).S
sym_walk wI1 := run code (jumpTable code) cuts (iC 1).i (iC 1).S
sym_walk wR1 := run code (jumpTable code) cuts (rC 1).i (rC 1).S
sym_walk wLo1 := run code (jumpTable code) (loCuts 1) (loC 1).i (loC 1).S

sym_walk wG2 := run code (jumpTable code) cuts (gC 2).i (gC 2).S
sym_walk wC2 := run code (jumpTable code) cuts (cC 2).i (cC 2).S
sym_walk wI2 := run code (jumpTable code) cuts (iC 2).i (iC 2).S
sym_walk wR2 := run code (jumpTable code) cuts (rC 2).i (rC 2).S
sym_walk wLo2 := run code (jumpTable code) (loCuts 2) (loC 2).i (loC 2).S

sym_walk wG3 := run code (jumpTable code) cuts (gC 3).i (gC 3).S
sym_walk wC3 := run code (jumpTable code) cuts (cC 3).i (cC 3).S
sym_walk wI3 := run code (jumpTable code) cuts (iC 3).i (iC 3).S
sym_walk wR3 := run code (jumpTable code) cuts (rC 3).i (rC 3).S
sym_walk wLo3 := run code (jumpTable code) (loCuts 3) (loC 3).i (loC 3).S

sym_walk wG4 := run code (jumpTable code) cuts (gC 4).i (gC 4).S
sym_walk wC4 := run code (jumpTable code) cuts (cC 4).i (cC 4).S
sym_walk wI4 := run code (jumpTable code) cuts (iC 4).i (iC 4).S
sym_walk wR4 := run code (jumpTable code) cuts (rC 4).i (rC 4).S
sym_walk wLo4 := run code (jumpTable code) (loCuts 4) (loC 4).i (loC 4).S

sym_walk wG5 := run code (jumpTable code) cuts (gC 5).i (gC 5).S
sym_walk wC5 := run code (jumpTable code) cuts (cC 5).i (cC 5).S
sym_walk wI5 := run code (jumpTable code) cuts (iC 5).i (iC 5).S
sym_walk wR5 := run code (jumpTable code) cuts (rC 5).i (rC 5).S
sym_walk wLo5 := run code (jumpTable code) (loCuts 5) (loC 5).i (loC 5).S

end

end ProverAsm.Layout.FillJob.Block.Set
