module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure06

/-!
# `quicksort`'s walks: the first partition

The unrolled loop's head to its bounds check and its four stores; the single-word loop; the pivot's turn; each to the next, or to `memcpy`. Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

sym_walk wA0 := run code (jumpTable code) cuts a0.i a0.S

sym_walk wA1 := run code (jumpTable code) cuts a1.i a1.S

sym_walk wQ1 := run code (jumpTable code) cuts q1.i q1.S

sym_walk wQ2 := run code (jumpTable code) cuts q2.i q2.S

sym_walk wQ3 := run code (jumpTable code) cuts q3.i q3.S

sym_walk wQ4 := run code (jumpTable code) cuts q4.i q4.S

sym_walk wB0 := run code (jumpTable code) cuts b0.i b0.S

sym_walk wB1 := run code (jumpTable code) cuts b1.i b1.S

sym_walk wQ5 := run code (jumpTable code) cuts q5.i q5.S

sym_walk wPv := run code (jumpTable code) cuts pv.i pv.S

/-! ## The edges' checks -/

theorem okA0A1 : edgeOkF 18 σA0A1 a0 a1 6 wA0.S0 (writable a0) = true := by
  decide +kernel

theorem okA1Q1 : edgeOkF 18 σA1Q1 a1 q1 11 wA1.S0 (writable a1) = true := by
  decide +kernel

theorem okQ1Q2 : edgeOkF 18 σQ1Q2 q1 q2 11 wQ1.S1 (writable q1) = true := by
  decide +kernel

theorem okQ2Q3 : edgeOkF 18 σQ2Q3 q2 q3 11 wQ2.S1 (writable q2) = true := by
  decide +kernel

theorem okQ3Q4 : edgeOkF 18 σQ3Q4 q3 q4 11 wQ3.S1 (writable q3) = true := by
  decide +kernel

theorem okQ4A0 : edgeOkF 18 σQ4A0 q4 a0 5 wQ4.S0 (writable q4) = true := by
  decide +kernel

theorem okQ4Cp1 : callOk2 σQ4Cp1 [] [] q4 cp1 5 wQ4.S1 (writable q4) [(5, 0, 32), (11, 0, 8)] [] = true := by
  decide +kernel

theorem okQ4Pv : edgeOkF 18 σQ4Pv q4 pv 5 wQ4.S2 (writable q4) = true := by
  decide +kernel

theorem okQ4B0 : edgeOkF 18 σQ4B0 q4 b0 5 wQ4.S4 (writable q4) = true := by
  decide +kernel

theorem okB0B1 : edgeOkF 18 σB0B1 b0 b1 6 wB0.S0 (writable b0) = true := by
  decide +kernel

theorem okB1Q5 : edgeOkF 18 σB1Q5 b1 q5 8 wB1.S0 (writable b1) = true := by
  decide +kernel

theorem okQ5B0 : edgeOkF 18 σQ5B0 q5 b0 5 wQ5.S0 (writable q5) = true := by
  decide +kernel

theorem okQ5Cp1 : callOk2 σQ5Cp1 [] [] q5 cp1 5 wQ5.S1 (writable q5) [(5, 0, 8), (8, 0, 8)] [] = true := by
  decide +kernel

theorem okQ5Pv : edgeOkF 18 σQ5Pv q5 pv 5 wQ5.S2 (writable q5) = true := by
  decide +kernel

theorem okPvCp1 : callOk2 [] [] [] pv cp1 5 wPv.S0 (writable pv) [(5, 0, 8), (6, 0, 8)] [] = true := by
  decide +kernel

theorem okPvPv : edgeOkF 18 σPvPv pv pv 5 wPv.S1 (writable pv) = true := by
  decide +kernel

theorem okPvB0 : edgeOkF 18 σPvB0 pv b0 5 wPv.S3 (writable pv) = true := by
  decide +kernel

theorem okPvA0 : edgeOkF 18 σPvA0 pv a0 5 wPv.S5 (writable pv) = true := by
  decide +kernel

/-! ## The calls of `memcpy`: the left part to `cur`'s start -/

theorem argsQ4Cp1 :
    CpyArgs wQ4.S1 (.var 22) (mul8 (add64 (.var 32) (.un (.zext .W8) .W32 (.var 55)))) := by
  decide +kernel

theorem argsQ5Cp1 :
    CpyArgs wQ5.S1 (.var 22) (mul8 (add64 (.un (.zext .W8) .W32 (.var 55)) (.var 32))) := by
  decide +kernel

theorem argsPvCp1 : CpyArgs wPv.S0 (.var 22) (mul8 (.var 32)) := by
  decide +kernel

/-! ## The leaves' writes: the frame and the regions each writes, and each store's word -/

theorem wrA0 : writesWithin wA0.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrA1 : writesWithin wA1.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrQ1 : writesWithin wQ1.S0 [(0, 0, 128), (11, 0, 8)] = true ∧
    writesWithin wQ1.S1 [(0, 0, 128), (11, 0, 8)] = true ∧ WritesW wQ1.S1 11 0 (.var 35) := by
  decide +kernel

theorem wrQ2 : writesWithin wQ2.S0 [(0, 0, 128), (11, 0, 8)] = true ∧
    writesWithin wQ2.S1 [(0, 0, 128), (11, 0, 8)] = true ∧ WritesW wQ2.S1 11 0 (.var 35) := by
  decide +kernel

theorem wrQ3 : writesWithin wQ3.S0 [(0, 0, 128), (11, 0, 8)] = true ∧
    writesWithin wQ3.S1 [(0, 0, 128), (11, 0, 8)] = true ∧ WritesW wQ3.S1 11 0 (.var 35) := by
  decide +kernel

theorem wrQ4 : writesWithin wQ4.S0 [(0, 0, 128), (11, 0, 8)] = true ∧
    writesWithin wQ4.S1 [(0, 0, 128), (11, 0, 8)] = true ∧
    writesWithin wQ4.S2 [(0, 0, 128), (11, 0, 8)] = true ∧
    writesWithin wQ4.S3 [(0, 0, 128), (11, 0, 8)] = true ∧
    writesWithin wQ4.S4 [(0, 0, 128), (11, 0, 8)] = true ∧ WritesW wQ4.S0 11 0 (.var 35) ∧
    WritesW wQ4.S1 11 0 (.var 35) ∧ WritesW wQ4.S2 11 0 (.var 35) ∧ WritesW wQ4.S4 11 0 (.var 35) := by
  decide +kernel

theorem wrB0 : writesWithin wB0.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrB1 : writesWithin wB1.S0 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrQ5 : writesWithin wQ5.S0 [(0, 0, 128), (8, 0, 8)] = true ∧
    writesWithin wQ5.S1 [(0, 0, 128), (8, 0, 8)] = true ∧
    writesWithin wQ5.S2 [(0, 0, 128), (8, 0, 8)] = true ∧ WritesW wQ5.S0 8 0 (.var 35) ∧
    WritesW wQ5.S1 8 0 (.var 35) ∧ WritesW wQ5.S2 8 0 (.var 35) := by
  decide +kernel

theorem wrPv : writesWithin wPv.S0 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wPv.S1 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wPv.S2 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wPv.S3 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wPv.S4 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wPv.S5 [(0, 0, 128), (6, 0, 8)] = true ∧ WritesW wPv.S0 6 0 (.load 5 0 8) ∧
    WritesW wPv.S3 6 0 (.load 5 0 8) ∧ WritesW wPv.S5 6 0 (.load 5 0 8) := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
