module

public import ProverAsm.Bus.X64.Products.Entry
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Rt
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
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

/-- The `Leaves`' ghosts 420 to 426, each edge's first: loaded from the `Leaves`. -/
def σL : List (Nat × Sym) :=
  [(420, onesLen 0), (421, onesLen 1), (422, onesLen 2), (423, valsLen), (424, onesPtr 0),
    (425, onesPtr 1), (426, onesPtr 2)]

/-- `f → j0`, the first `ones` empty: `D`, the dangling block. -/
theorem okFJ0 : edgeOk2 (σL ++ [(26, dS), (28, .lit 8)]) f j0 24 wkF.S3 [(8, 0, 3072)] = true := by
  heavy_decide

/-- At `f`'s `malloc` leaf: RSP 8 below the local area's base, RDI `16 n0`. -/
theorem wkF_S4_rsp : wkF.S4.reg .rsp = some (.ptr 8 (-8)) := by decide +kernel
theorem wkF_S4_rdi : wkF.S4.reg .rdi = some (shl4 (onesLen 0)) := by decide +kernel

/-- `f → c0.pmC`: `malloc(16 n0)`, its block (ghost 28) in RAX. -/
theorem okFPm0 :
    callOk2 (σL ++ [(26, dS)]) [(.rax, 28)] [] f c0.pmC 24 wkF.S4 [(8, 0, 3072), (9, 0, 8)] [] [] = true := by
  heavy_decide

/-- `j0 → j1`, the second `ones` empty: its dangling block. -/
theorem okJ0J1 : edgeOk2 [(421, onesLen 1), (38, .lit 8)] j0 j1 24 wkJ0.S0 [(8, 0, 3072)] = true := by
  heavy_decide

/-- At `j0`'s `malloc` leaf: RSP 8 below the local area's base, RDI `16 n1`. -/
theorem wkJ0_S1_rsp : wkJ0.S1.reg .rsp = some (.ptr 8 (-8)) := by decide +kernel
theorem wkJ0_S1_rdi : wkJ0.S1.reg .rdi = some (shl4 (onesLen 1)) := by decide +kernel

/-- `j0 → c1.pmC`: `malloc(16 n1)`, its block (ghost 38) in RAX. -/
theorem okJ0Pm1 : callOk2 [(421, onesLen 1), (425, onesPtr 1)] [(.rax, 38)] [] j0 c1.pmC 24 wkJ0.S1
    [(8, 0, 3072), (9, 0, 8)] [] [] = true := by
  heavy_decide

/-- `j1 → j2`, the third `ones` empty: its dangling block. -/
theorem okJ1J2 : edgeOk2 [(422, onesLen 2), (39, .lit 8)] j1 j2 24 wkJ1.S0 [(8, 0, 3072)] = true := by
  heavy_decide

/-- At `j1`'s `malloc` leaf: RSP 8 below the local area's base, RDI `16 n2`. -/
theorem wkJ1_S1_rsp : wkJ1.S1.reg .rsp = some (.ptr 8 (-8)) := by decide +kernel
theorem wkJ1_S1_rdi : wkJ1.S1.reg .rdi = some (shl4 (onesLen 2)) := by decide +kernel

/-- `j1 → c2.pmC`: `malloc(16 n2)`, its block (ghost 39) in RAX. -/
theorem okJ1Pm2 : callOk2 [(422, onesLen 2), (426, onesPtr 2)] [(.rax, 39)] [] j1 c2.pmC 24 wkJ1.S1
    [(8, 0, 3072), (9, 0, 8)] [] [] = true := by
  heavy_decide

end

end ProverAsm.Bus.X64.Products.E
