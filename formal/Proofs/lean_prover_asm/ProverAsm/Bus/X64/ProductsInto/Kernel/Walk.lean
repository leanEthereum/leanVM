module

public import ProverAsm.Bus.X64.ProductsInto.Kernel.Cuts
public import Elf.X64.Sym.WalkCmd
public import Bridge.ProverX64V3Clmul.Code.Bus.ProductsIntoClosure0
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.ProductsInto.Kernel.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.ProductsIntoClosure0

/-!
# `vertical::products_into`'s closure: the walks and their edges

Each product in two walks: its carry-less products (`wE` for `a·b`, `wP1` for `c·d`, `wP2` for
`(a·b)·(c·d)`), then its coefficients' reduction (`wQ1`, `wQ2`, `wQ3`, the last to the return with
the result stored). Each edge's ghosts are the leaf's lanes (`σOf`).
-/

namespace ProverAsm.Bus.X64.ProductsInto.Kernel

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.ProductsIntoClosure0 (code)

set_option Elab.async false

sym_walk wE := run code (jumpTable code) [q1.i] entry.i entry.S
sym_walk wQ1 := run code (jumpTable code) [p1.i] q1.i q1.S
sym_walk wP1 := run code (jumpTable code) [q2.i] p1.i p1.S
sym_walk wQ2 := run code (jumpTable code) [p2.i] q2.i q2.S
sym_walk wP2 := run code (jumpTable code) [q3.i] p2.i p2.S
sym_walk wQ3 := run code (jumpTable code) [] q3.i q3.S

public section

theorem okEQ1 : edgeOk2 (σOf wE.S0 q1) entry q1 7 wE.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okQ1P1 : edgeOk2 (σOf wQ1.S0 p1) q1 p1 7 wQ1.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okP1Q2 : edgeOk2 (σOf wP1.S0 q2) p1 q2 7 wP1.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okQ2P2 : edgeOk2 (σOf wQ2.S0 p2) q2 p2 7 wQ2.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okP2Q3 : edgeOk2 (σOf wP2.S0 q3) p2 q3 7 wP2.S0 [(0, 0, 392)] = true := by decide +kernel
theorem okQ3 : exitOk 392 q3.toCut wQ3.S0 (.var 16) [(0, 0, 392), (1, 0, 192)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.ProductsInto.Kernel
