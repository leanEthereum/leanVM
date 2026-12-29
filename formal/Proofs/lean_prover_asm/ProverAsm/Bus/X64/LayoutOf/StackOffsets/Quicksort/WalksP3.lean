module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure06

/-!
# `quicksort`'s walks: the equal partition

As the first partition, with the pivot to the left. Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

sym_walk wEq0 := run code (jumpTable code) cuts eq0.i eq0.S

sym_walk wE0 := run code (jumpTable code) cuts e0.i e0.S

sym_walk wE1 := run code (jumpTable code) cuts e1.i e1.S

sym_walk wR1 := run code (jumpTable code) cuts r1.i r1.S

sym_walk wR2 := run code (jumpTable code) cuts r2.i r2.S

sym_walk wR3 := run code (jumpTable code) cuts r3.i r3.S

sym_walk wR4 := run code (jumpTable code) cuts r4.i r4.S

sym_walk wF0 := run code (jumpTable code) cuts f0.i f0.S

sym_walk wF1 := run code (jumpTable code) cuts f1.i f1.S

sym_walk wF2 := run code (jumpTable code) cuts f2.i f2.S

sym_walk wEp := run code (jumpTable code) cuts ep.i ep.S

/-! ## The edges' checks -/

theorem okEq0E0 : edgeOkF 18 σEq0E0 eq0 e0 6 wEq0.S6 (writable eq0) = true := by
  decide +kernel

theorem okEq0F0 : edgeOkF 18 σEq0F0 eq0 f0 6 wEq0.S4 (writable eq0) = true := by
  decide +kernel

theorem okEq0Ep : edgeOkF 18 σEq0Ep eq0 ep 6 wEq0.S2 (writable eq0) = true := by
  decide +kernel

theorem okE0E1 : edgeOkF 18 σE0E1 e0 e1 7 wE0.S0 (writable e0) = true := by
  decide +kernel

theorem okE1R1 : edgeOkF 18 σE1R1 e1 r1 12 wE1.S0 (writable e1) = true := by
  decide +kernel

theorem okR1R2 : edgeOkF 18 σR1R2 r1 r2 12 wR1.S1 (writable r1) = true := by
  decide +kernel

theorem okR2R3 : edgeOkF 18 σR2R3 r2 r3 12 wR2.S1 (writable r2) = true := by
  decide +kernel

theorem okR3R4 : edgeOkF 18 σR3R4 r3 r4 12 wR3.S1 (writable r3) = true := by
  decide +kernel

theorem okR4E0 : edgeOkF 18 σR4E0 r4 e0 6 wR4.S0 (writable r4) = true := by
  decide +kernel

theorem okR4Cp2 : callOk2 σR4Cp2 [] [] r4 cp2 5 wR4.S1 (writable r4) [(5, 0, 8), (6, 0, 32), (12, 0, 8)] [] = true := by
  decide +kernel

theorem okR4Ep : edgeOkF 18 σR4Ep r4 ep 6 wR4.S2 (writable r4) = true := by
  decide +kernel

theorem okR4F0 : edgeOkF 18 σR4F0 r4 f0 6 wR4.S4 (writable r4) = true := by
  decide +kernel

theorem okF0F1 : edgeOkF 18 σF0F1 f0 f1 7 wF0.S0 (writable f0) = true := by
  decide +kernel

theorem okF1F20 : edgeOkF 18 σF1F20 f1 f2 9 wF1.S0 (writable f1) = true := by
  decide +kernel

theorem okF1F21 : edgeOkF 18 σF1F21 f1 f2 9 wF1.S1 (writable f1) = true := by
  decide +kernel

theorem okF2Cp2 : callOk2 σF2Cp2 [] [] f2 cp2 5 wF2.S0 (writable f2) [(5, 0, 8), (6, 0, 8), (9, 0, 8)] [] = true := by
  decide +kernel

theorem okF2Ep : edgeOkF 18 σF2Ep f2 ep 6 wF2.S1 (writable f2) = true := by
  decide +kernel

theorem okF2F0 : edgeOkF 18 σF2F0 f2 f0 6 wF2.S2 (writable f2) = true := by
  decide +kernel

theorem okEpCp2 : callOk2 σEpCp2 [] [] ep cp2 5 wEp.S0 (writable ep) [(5, 0, 8), (6, 0, 8)] [] = true := by
  decide +kernel

theorem okEpEp : edgeOkF 18 σEpEp ep ep 6 wEp.S1 (writable ep) = true := by
  decide +kernel

theorem okEpF0 : edgeOkF 18 σEpF0 ep f0 6 wEp.S3 (writable ep) = true := by
  decide +kernel

theorem okEpE0 : edgeOkF 18 σEpE0 ep e0 6 wEp.S5 (writable ep) = true := by
  decide +kernel

/-! ## The calls of `memcpy`: the left part to `cur`'s start -/

theorem argsR4Cp2 :
    CpyArgs wR4.S1 (.var 22) (mul8 (add64 (.var 32) (.un (.zext .W8) .W32 (.var 55)))) := by
  decide +kernel

theorem argsF2Cp2 :
    CpyArgs wF2.S0 (.var 22) (mul8 (add64 (.var 32) (.un (.zext .W8) .W32 (.var 55)))) := by
  decide +kernel

theorem argsEpCp2 : CpyArgs wEp.S0 (.var 22) (mul8 (add64 (.var 32) (.lit 1))) := by
  decide +kernel

/-! ## The leaves' writes: the frame and the regions each writes, and each store's word -/

theorem wrEq0 : writesWithin wEq0.S0 [(0, 0, 128)] = true ∧
    writesWithin wEq0.S1 [(0, 0, 128)] = true ∧
    writesWithin wEq0.S2 [(0, 0, 128)] = true ∧
    writesWithin wEq0.S3 [(0, 0, 128)] = true ∧
    writesWithin wEq0.S4 [(0, 0, 128)] = true ∧
    writesWithin wEq0.S5 [(0, 0, 128)] = true ∧
    writesWithin wEq0.S6 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrE0 : writesWithin wE0.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrE1 : writesWithin wE1.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrR1 : writesWithin wR1.S0 [(0, 0, 128), (12, 0, 8)] = true ∧
    writesWithin wR1.S1 [(0, 0, 128), (12, 0, 8)] = true ∧ WritesW wR1.S1 12 0 (.var 35) := by
  decide +kernel

theorem wrR2 : writesWithin wR2.S0 [(0, 0, 128), (12, 0, 8)] = true ∧
    writesWithin wR2.S1 [(0, 0, 128), (12, 0, 8)] = true ∧ WritesW wR2.S1 12 0 (.var 35) := by
  decide +kernel

theorem wrR3 : writesWithin wR3.S0 [(0, 0, 128), (12, 0, 8)] = true ∧
    writesWithin wR3.S1 [(0, 0, 128), (12, 0, 8)] = true ∧ WritesW wR3.S1 12 0 (.var 35) := by
  decide +kernel

theorem wrR4 : writesWithin wR4.S0 [(0, 0, 128), (12, 0, 8)] = true ∧
    writesWithin wR4.S1 [(0, 0, 128), (12, 0, 8)] = true ∧
    writesWithin wR4.S2 [(0, 0, 128), (12, 0, 8)] = true ∧
    writesWithin wR4.S3 [(0, 0, 128), (12, 0, 8)] = true ∧
    writesWithin wR4.S4 [(0, 0, 128), (12, 0, 8)] = true ∧ WritesW wR4.S0 12 0 (.var 35) ∧
    WritesW wR4.S1 12 0 (.var 35) ∧ WritesW wR4.S2 12 0 (.var 35) ∧ WritesW wR4.S4 12 0 (.var 35) := by
  decide +kernel

theorem wrF0 : writesWithin wF0.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrF1 : writesWithin wF1.S0 [(0, 0, 128)] = true ∧
    writesWithin wF1.S1 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrF2 : writesWithin wF2.S0 [(0, 0, 128), (9, 0, 8)] = true ∧
    writesWithin wF2.S1 [(0, 0, 128), (9, 0, 8)] = true ∧
    writesWithin wF2.S2 [(0, 0, 128), (9, 0, 8)] = true ∧ WritesW wF2.S0 9 0 (.var 35) ∧
    WritesW wF2.S1 9 0 (.var 35) ∧ WritesW wF2.S2 9 0 (.var 35) := by
  decide +kernel

theorem wrEp : writesWithin wEp.S0 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wEp.S1 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wEp.S2 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wEp.S3 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wEp.S4 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wEp.S5 [(0, 0, 128), (6, 0, 8)] = true ∧ WritesW wEp.S0 6 0 (.load 5 0 8) ∧
    WritesW wEp.S3 6 0 (.load 5 0 8) ∧ WritesW wEp.S5 6 0 (.load 5 0 8) := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
