module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure06

/-!
# `quicksort`'s walks: the entry and the small sort's calls

From each cut to the next: the entry through `c0` to `c2`; `c2` to the partition loop (`25`) or the
small sort; the small sort to the return (below `2` words), `s4` or the 16-word presort's first
call; its calls in turn (`k1` to `k6`), then the insertions (`ia`, `ja`) or the final merge; `s4` to
`t1` or the 8-word presort's calls (`j1`, `j2`); `t1` to the insertions or the final merge; `x`
to the return. Every edge and exit check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wC0 := run code (jumpTable code) cuts c0.i c0.S

sym_walk wC1 := run code (jumpTable code) cuts c1.i c1.S

sym_walk wC2 := run code (jumpTable code) cuts c2.i c2.S

sym_walk wSs := run code (jumpTable code) cuts ss.i ss.S

sym_walk wK1 := run code (jumpTable code) cuts k1.i k1.S

sym_walk wK2 := run code (jumpTable code) cuts k2.i k2.S

sym_walk wK3 := run code (jumpTable code) cuts k3.i k3.S

sym_walk wK4 := run code (jumpTable code) cuts k4.i k4.S

sym_walk wK5 := run code (jumpTable code) cuts k5.i k5.S

sym_walk wK6 := run code (jumpTable code) cuts k6.i k6.S

sym_walk wS4 := run code (jumpTable code) cuts s4.i s4.S

sym_walk wJ1 := run code (jumpTable code) cuts j1.i j1.S

sym_walk wJ2 := run code (jumpTable code) cuts j2.i j2.S

sym_walk wT1 := run code (jumpTable code) cuts t1.i t1.S

sym_walk wX := run code (jumpTable code) cuts x.i x.S

/-! ## The edges' checks -/

theorem okEC0 : edgeOkF 18 σC0 entry c0 2 wEntry.S0 (writable entry) = true := by
  decide +kernel

theorem okC0C1 : edgeOkF 18 σC1 c0 c1 3 wC0.S0 (writable c0) = true := by
  decide +kernel

theorem okC1C2 : edgeOkF 18 σC2 c1 c2 4 wC1.S0 (writable c1) = true := by
  decide +kernel

theorem okC2Lp : edgeOkF 18 σC2Lp c2 lp 5 wC2.S0 (writable c2) = true := by
  decide +kernel

theorem okC2Ss : edgeOkF 18 σSs c2 ss 5 wC2.S1 (writable c2) = true := by
  decide +kernel

theorem okSsX : edgeOkF 18 [] ss x 1 wSs.S0 (writable ss) = true := by
  decide +kernel

theorem okSsS4 : edgeOkF 18 σSc ss s4 5 wSs.S1 (writable ss) = true := by
  decide +kernel

theorem okSsK1 : callOk2 σSc [] [] ss k1 5 wSs.S2 (writable ss) [] [] = true := by
  decide +kernel

theorem okK1K2 : callOk2 [] [] [] k1 k2 5 wK1.S0 (writable k1) [] [] = true := by
  decide +kernel

theorem okK2K3 : callOk2 [] [] [] k2 k3 5 wK2.S0 (writable k2) [] [] = true := by
  decide +kernel

theorem okK3K4 : callOk2 [] [] [] k3 k4 5 wK3.S0 (writable k3) [] [] = true := by
  decide +kernel

theorem okK4K5 : callOk2 [] [] [] k4 k5 5 wK4.S0 (writable k4) [] [] = true := by
  decide +kernel

theorem okK5K6 : callOk2 [] [] [] k5 k6 5 wK5.S0 (writable k5) [] [] = true := by
  decide +kernel

theorem okK6Ia : edgeOkF 18 (σIa 8) k6 ia 5 wK6.S0 (writable k6) = true := by
  decide +kernel

theorem okK6X : callOk2 [] [] [] k6 x 1 wK6.S1 (writable k6) [] [] = true := by
  decide +kernel

theorem okK6Ja : edgeOkF 18 (σJa (.lit 8) (.lit 64)) k6 ja 5 wK6.S2 (writable k6) = true := by
  decide +kernel

theorem okS4T1 : edgeOkF 18 σT1 s4 t1 5 wS4.S0 (writable s4) = true := by
  decide +kernel

theorem okS4J1 : callOk2 [] [] [] s4 j1 5 wS4.S1 (writable s4) [] [] = true := by
  decide +kernel

theorem okJ1J2 : callOk2 [] [] [] j1 j2 5 wJ1.S0 (writable j1) [] [] = true := by
  decide +kernel

theorem okJ2X : callOk2 [] [] [] j2 x 1 wJ2.S0 (writable j2) [] [] = true := by
  decide +kernel

theorem okJ2Ja : edgeOkF 18 (σJa (.lit 4) (.lit 32)) j2 ja 5 wJ2.S1 (writable j2) = true := by
  decide +kernel

theorem okJ2Ia : edgeOkF 18 (σIa 4) j2 ia 5 wJ2.S2 (writable j2) = true := by
  decide +kernel

theorem okT1X : callOk2 [] [] [] t1 x 1 wT1.S0 (writable t1) [(5, 0, 8), (6, 0, 8)] [] = true := by
  decide +kernel

theorem okT1Ja : edgeOkF 18 (σJa (.lit 1) (.lit 8)) t1 ja 5 wT1.S1 (writable t1) = true := by
  decide +kernel

theorem okT1Ia : edgeOkF 18 (σIa 1) t1 ia 5 wT1.S2 (writable t1) = true := by
  decide +kernel

theorem okXR : exitOk 128 x.toCut wX.S0 (.var 16) [] = true := by decide +kernel

/-! ## The leaves' writes -/

/-- Below `8` words each leaf copies `v[0]` and `v[n / 2]` to the scratch's words `0` and `n / 2`. -/
theorem wrT1 : (WritesW wT1.S0 7 0 (.load 5 0 8) ∧ WritesW wT1.S0 8 0 (.load 6 0 8) ∧
      writesWithin wT1.S0 [(0, 0, 128), (7, 0, 8), (8, 0, 8)] = true) ∧
    (WritesW wT1.S1 7 0 (.load 5 0 8) ∧ WritesW wT1.S1 8 0 (.load 6 0 8) ∧
      writesWithin wT1.S1 [(0, 0, 128), (7, 0, 8), (8, 0, 8)] = true) ∧
    (WritesW wT1.S2 7 0 (.load 5 0 8) ∧ WritesW wT1.S2 8 0 (.load 6 0 8) ∧
      writesWithin wT1.S2 [(0, 0, 128), (7, 0, 8), (8, 0, 8)] = true) := by
  decide +kernel

/-! ## The calls' arguments -/

/-- `sizes`' pointer and length, `c`'s words, as `sort4_stable` takes them. -/
abbrev spL : Sym := .load 4 0 8
abbrev slenL : Sym := .load 4 8 8

theorem argsSs : Args wSs.S2 (.var 22) scrN spL slenL := by decide +kernel
theorem argsK1 : Args wK1.S0 (add64 (.var 22) (.lit 32)) (add64 (.lit 32) scrN) spL slenL := by
  decide +kernel
theorem argsK2 : Args wK2.S0 scrN (.lit 8) (.var 3) cAddr := by decide +kernel
theorem argsK3 : Args wK3.S0 vHalf (add64 scrN (.lit 64)) spL slenL := by decide +kernel
theorem argsK4 : Args wK4.S0 (add64 (.var 22) (add64 (mul8 half) (.lit 32))) (add64 (.lit 96) scrN)
    spL slenL := by decide +kernel
theorem argsK5 : Args wK5.S0 (add64 scrN (.lit 64)) (.lit 8) scrH cAddr := by decide +kernel
theorem argsK6 : Args wK6.S1 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel
theorem argsS4 : Args wS4.S1 (.var 22) (.var 3) spL slenL := by decide +kernel
theorem argsJ1 : Args wJ1.S0 vHalf scrH spL slenL := by decide +kernel
theorem argsJ2 : Args wJ2.S0 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel
theorem argsT1 : Args wT1.S0 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
