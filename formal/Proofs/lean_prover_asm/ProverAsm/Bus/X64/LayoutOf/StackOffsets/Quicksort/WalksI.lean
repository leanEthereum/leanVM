module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure06

/-!
# `quicksort`'s walks: the insertions

The insertions of the halves' words past the presorted ones into the scratch. From each cut to the
next: the head (`ia`, `ja`) to its bounds checks' panics or after them (`ib`, `jb`); from there to
the final merge, the other half's insertion, the next word, the hole at the half's first word
(`z1`, `z2`) or the inner loop (`ic`, `jc`); the inner loop's read to its bounds check's panic or
after it (`id`, `jd`); from there back, to the hole at the first word, or as from `ib`. Every edge
check and every leaf's writes is its own theorem, by the kernel on the walk's states.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

sym_walk wIa := run code (jumpTable code) cuts ia.i ia.S

sym_walk wIb := run code (jumpTable code) cuts ib.i ib.S

sym_walk wZ1 := run code (jumpTable code) cuts z1.i z1.S

sym_walk wIc := run code (jumpTable code) cuts ic.i ic.S

sym_walk wId := run code (jumpTable code) cuts id.i id.S

sym_walk wJa := run code (jumpTable code) cuts ja.i ja.S

sym_walk wJb := run code (jumpTable code) cuts jb.i jb.S

sym_walk wZ2 := run code (jumpTable code) cuts z2.i z2.S

sym_walk wJc := run code (jumpTable code) cuts jc.i jc.S

sym_walk wJd := run code (jumpTable code) cuts jd.i jd.S

/-! ## The edges' checks -/

theorem okIaIb : edgeOkF 18 σIb ia ib 7 wIa.S1 (writable ia) = true := by
  decide +kernel

theorem okIbX : callOk2 [] [] [] ib x 1 wIb.S0 (writable ib) [(5, 0, 8)] [] = true := by
  decide +kernel

theorem okIbJa : edgeOkF 18 σJaG ib ja 5 wIb.S1 (writable ib) = true := by
  decide +kernel

theorem okIbIa : edgeOkF 18 σIaN ib ia 5 wIb.S2 (writable ib) = true := by
  decide +kernel

theorem okIbZ1 : edgeOkF 18 [] ib z1 5 wIb.S3 (writable ib) = true := by
  decide +kernel

theorem okIbIc : edgeOkF 18 σIc ib ic 5 wIb.S3 (writable ib) = true := by
  decide +kernel

theorem okZ1X : callOk2 [] [] [] z1 x 1 wZ1.S0 (writable z1) [] [] = true := by
  decide +kernel

theorem okZ1Ja : edgeOkF 18 σJaG z1 ja 5 wZ1.S1 (writable z1) = true := by
  decide +kernel

theorem okZ1Ia : edgeOkF 18 σIaN z1 ia 5 wZ1.S2 (writable z1) = true := by
  decide +kernel

theorem okIcId : edgeOkF 18 σId ic id 6 wIc.S1 (writable ic) = true := by
  decide +kernel

theorem okIdZ1 : edgeOkF 18 [] id z1 5 wId.S0 (writable id) = true := by
  decide +kernel

theorem okIdIc : edgeOkF 18 σIdc id ic 5 wId.S0 (writable id) = true := by
  decide +kernel

theorem okIdX : callOk2 [] [] [] id x 1 wId.S1 (writable id) [] [] = true := by
  decide +kernel

theorem okIdJa : edgeOkF 18 σJaG id ja 5 wId.S2 (writable id) = true := by
  decide +kernel

theorem okIdIa : edgeOkF 18 σIaN id ia 5 wId.S3 (writable id) = true := by
  decide +kernel

theorem okJaJb : edgeOkF 18 σJb ja jb 7 wJa.S1 (writable ja) = true := by
  decide +kernel

theorem okJbX : callOk2 [] [] [] jb x 1 wJb.S0 (writable jb) [(5, 0, 8)] [] = true := by
  decide +kernel

theorem okJbJa : edgeOkF 18 σJaN jb ja 5 wJb.S1 (writable jb) = true := by
  decide +kernel

theorem okJbZ2 : edgeOkF 18 σZ2 jb z2 5 wJb.S2 (writable jb) = true := by
  decide +kernel

theorem okJbJc : edgeOkF 18 σJc jb jc 5 wJb.S2 (writable jb) = true := by
  decide +kernel

theorem okZ2X : callOk2 [] [] [] z2 x 1 wZ2.S0 (writable z2) [] [] = true := by
  decide +kernel

theorem okZ2Ja : edgeOkF 18 σJaN z2 ja 5 wZ2.S1 (writable z2) = true := by
  decide +kernel

theorem okJcJd : edgeOkF 18 σJd jc jd 6 wJc.S1 (writable jc) = true := by
  decide +kernel

theorem okJdZ2 : edgeOkF 18 σZ2 jd z2 5 wJd.S0 (writable jd) = true := by
  decide +kernel

theorem okJdJc : edgeOkF 18 σJdc jd jc 5 wJd.S0 (writable jd) = true := by
  decide +kernel

theorem okJdX : callOk2 [] [] [] jd x 1 wJd.S1 (writable jd) [] [] = true := by
  decide +kernel

theorem okJdJa : edgeOkF 18 σJaN jd ja 5 wJd.S2 (writable jd) = true := by
  decide +kernel


/-! ## The leaves' writes -/

/-- The head stores `v[i]` at the scratch's word `i`. -/
theorem wrIa : WritesW wIa.S1 6 8 (.load 5 0 8) ∧ writesWithin wIa.S1 [(6, 8, 16)] = true := by
  decide +kernel

/-- After the compare: the word `i - 1` shifted to `i`; else the frame only. -/
theorem wrIb : WritesW wIb.S3 6 8 (.var 31) ∧ writesWithin wIb.S3 [(6, 8, 16)] = true ∧
    writesWithin wIb.S0 [(0, 0, 128)] = true ∧ writesWithin wIb.S1 [(0, 0, 128)] = true ∧
    writesWithin wIb.S2 [(0, 0, 128)] = true := by
  decide +kernel

/-- The hole at `0`: `v[i]` stored there. -/
theorem wrZ1 : WritesW wZ1.S0 5 0 (.var 30) ∧ writesWithin wZ1.S0 [(0, 0, 128), (5, 0, 8)] = true ∧
    WritesW wZ1.S1 5 0 (.var 30) ∧ writesWithin wZ1.S1 [(0, 0, 128), (5, 0, 8)] = true ∧
    WritesW wZ1.S2 5 0 (.var 30) ∧ writesWithin wZ1.S2 [(0, 0, 128), (5, 0, 8)] = true := by
  decide +kernel

/-- The inner read writes nothing. -/
theorem wrIc : writesWithin wIc.S1 [] = true := by decide +kernel

/-- After the inner compare: the word before the hole shifted into it, or `v[i]` stored there. -/
theorem wrId : WritesW wId.S0 5 8 (.var 37) ∧ writesWithin wId.S0 [(5, 8, 16)] = true ∧
    WritesW wId.S1 5 8 (.var 30) ∧ writesWithin wId.S1 [(0, 0, 128), (5, 8, 16)] = true ∧
    WritesW wId.S2 5 8 (.var 30) ∧ writesWithin wId.S2 [(0, 0, 128), (5, 8, 16)] = true ∧
    WritesW wId.S3 5 8 (.var 30) ∧ writesWithin wId.S3 [(0, 0, 128), (5, 8, 16)] = true := by
  decide +kernel

/-- The final merge's arguments from the insertions: the scratch, `n`, `v`, `c`. -/
theorem argsIbX : Args wIb.S0 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel
theorem argsZ1X : Args wZ1.S0 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel
theorem argsIdX : Args wId.S1 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel
theorem argsJbX : Args wJb.S0 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel
theorem argsZ2X : Args wZ2.S0 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel
theorem argsJdX : Args wJd.S1 (.var 3) (.var 23) (.var 22) cAddr := by decide +kernel

/-- The second half's head stores its word at the scratch's word `n / 2 + i`. -/
theorem wrJa : WritesW wJa.S1 6 8 (.load 5 0 8) ∧ writesWithin wJa.S1 [(6, 8, 16)] = true := by
  decide +kernel

/-- After the compare: the word before shifted into it; else the frame only. -/
theorem wrJb : WritesW wJb.S2 6 8 (.var 34) ∧ writesWithin wJb.S2 [(6, 8, 16)] = true ∧
    writesWithin wJb.S0 [(0, 0, 128)] = true ∧ writesWithin wJb.S1 [(0, 0, 128)] = true := by
  decide +kernel

/-- The hole at the second half's first word: the word stored there. -/
theorem wrZ2 : WritesW wZ2.S0 5 0 (.var 33) ∧ writesWithin wZ2.S0 [(0, 0, 128), (5, 0, 8)] = true ∧
    WritesW wZ2.S1 5 0 (.var 33) ∧ writesWithin wZ2.S1 [(0, 0, 128), (5, 0, 8)] = true := by
  decide +kernel

/-- The second half's inner read writes nothing. -/
theorem wrJc : writesWithin wJc.S1 [] = true := by decide +kernel

/-- After the inner compare: the word before the hole shifted into it, or the word stored there. -/
theorem wrJd : WritesW wJd.S0 5 8 (.var 40) ∧ writesWithin wJd.S0 [(5, 8, 16)] = true ∧
    WritesW wJd.S1 5 8 (.var 33) ∧ writesWithin wJd.S1 [(0, 0, 128), (5, 8, 16)] = true ∧
    WritesW wJd.S2 5 8 (.var 33) ∧ writesWithin wJd.S2 [(0, 0, 128), (5, 8, 16)] = true := by
  decide +kernel


end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
