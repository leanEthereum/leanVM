module

public import ProverAsm.Bus.X64.Products.Entry
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.E.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `gkr::prove_products_with`: `E`'s walks

The symbolic walks of `E` (`E/Cuts.lean`), from `f` to the layers' loop's head `bl`, each stopping
at `E.stops`.
-/

namespace ProverAsm.Bus.X64.Products.E

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

sym_walk wkF := run code jumpTargets stops f.i f.S

sym_walk wkPm0 := run code jumpTargets stops c0.pmC.i c0.pmC.S
sym_walk wkV0 := run code jumpTargets stops c0.vC.i c0.vC.S
sym_walk wkT0 := run code jumpTargets stops c0.tC.i c0.tC.S
sym_walk wkB0 := run code jumpTargets stops c0.bC.i c0.bC.S
sym_walk wkJ0 := run code jumpTargets stops j0.i j0.S

sym_walk wkPm1 := run code jumpTargets stops c1.pmC.i c1.pmC.S
sym_walk wkV1 := run code jumpTargets stops c1.vC.i c1.vC.S
sym_walk wkT1 := run code jumpTargets stops c1.tC.i c1.tC.S
sym_walk wkB1 := run code jumpTargets stops c1.bC.i c1.bC.S
sym_walk wkJ1 := run code jumpTargets stops j1.i j1.S

sym_walk wkPm2 := run code jumpTargets stops c2.pmC.i c2.pmC.S
sym_walk wkV2 := run code jumpTargets stops c2.vC.i c2.vC.S
sym_walk wkT2 := run code jumpTargets stops c2.tC.i c2.tC.S
sym_walk wkB2 := run code jumpTargets stops c2.bC.i c2.bC.S
sym_walk wkJ2 := run code jumpTargets stops j2.i j2.S

sym_walk wkTl := run code jumpTargets stops tl.i tl.S

end

end ProverAsm.Bus.X64.Products.E
