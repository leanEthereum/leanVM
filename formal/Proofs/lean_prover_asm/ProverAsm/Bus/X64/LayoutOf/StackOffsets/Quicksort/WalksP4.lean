module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort.CutsP
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure06

/-!
# `quicksort`'s walks: the copies and the recursion

`memcpy`'s return to the reversed copies, each to itself, to the next or out: to the equal partition, the recursion, the loop's head or the small sort. Every edge check is its own theorem, by the kernel on the walk's states.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure06

set_option Elab.async false

@[expose] public section

sym_walk wCp1 := run code (jumpTable code) cuts cp1.i cp1.S

sym_walk wW16 := run code (jumpTable code) cuts w16.i w16.S

sym_walk wW4 := run code (jumpTable code) cuts w4.i w4.S

sym_walk wW1 := run code (jumpTable code) cuts w1.i w1.S

sym_walk wRq := run code (jumpTable code) cuts rq.i rq.S

sym_walk wCp2 := run code (jumpTable code) cuts cp2.i cp2.S

sym_walk wX16 := run code (jumpTable code) cuts x16.i x16.S

sym_walk wX4 := run code (jumpTable code) cuts x4.i x4.S

sym_walk wX1 := run code (jumpTable code) cuts x1.i x1.S

/-! ## The edges' checks -/

theorem okCp1Eq0 : edgeOkF 18 [] cp1 eq0 5 wCp1.S0 (writable cp1) = true := by
  decide +kernel

theorem okCp1Rq : callOk2 [] [] [] cp1 rq 5 wCp1.S2 (writable cp1) [] [] = true := by
  decide +kernel

theorem okCp1W16 : edgeOkF 18 σCp1W16 cp1 w16 5 wCp1.S3 (writable cp1) = true := by
  decide +kernel

theorem okCp1W4 : edgeOkF 18 σCp1W4 cp1 w4 5 wCp1.S4 (writable cp1) = true := by
  decide +kernel

theorem okCp1W1 : edgeOkF 18 σCp1W1 cp1 w1 5 wCp1.S5 (writable cp1) = true := by
  decide +kernel

theorem okW16W16 : edgeOkF 18 σW16W16 w16 w16 5 wW16.S0 (writable w16) = true := by
  decide +kernel

theorem okW16Eq0 : edgeOkF 18 [] w16 eq0 5 wW16.S1 (writable w16) = true := by
  decide +kernel

theorem okW16Rq : callOk2 [] [] [] w16 rq 5 wW16.S3 (writable w16) [(5, 0, 128), (6, 0, 128)] [] = true := by
  decide +kernel

theorem okW16W4 : edgeOkF 18 σW16W4 w16 w4 5 wW16.S5 (writable w16) = true := by
  decide +kernel

theorem okW16W1 : edgeOkF 18 σW16W1 w16 w1 5 wW16.S4 (writable w16) = true := by
  decide +kernel

theorem okW4W4 : edgeOkF 18 σW4W4 w4 w4 5 wW4.S0 (writable w4) = true := by
  decide +kernel

theorem okW4Eq0 : edgeOkF 18 [] w4 eq0 5 wW4.S1 (writable w4) = true := by
  decide +kernel

theorem okW4Rq : callOk2 [] [] [] w4 rq 5 wW4.S3 (writable w4) [(5, 0, 32), (6, 0, 32)] [] = true := by
  decide +kernel

theorem okW4W1 : edgeOkF 18 σW4W1 w4 w1 5 wW4.S4 (writable w4) = true := by
  decide +kernel

theorem okW1W1 : edgeOkF 18 σW1W1 w1 w1 5 wW1.S0 (writable w1) = true := by
  decide +kernel

theorem okW1Eq0 : edgeOkF 18 [] w1 eq0 5 wW1.S1 (writable w1) = true := by
  decide +kernel

theorem okW1Rq : callOk2 [] [] [] w1 rq 5 wW1.S3 (writable w1) [(5, 0, 8), (6, 0, 8)] [] = true := by
  decide +kernel

theorem okRqLp : edgeOkF 18 σRqLp rq lp 5 wRq.S0 (writable rq) = true := by
  decide +kernel

theorem okRqSs : edgeOkF 18 σRqSs rq ss 5 wRq.S1 (writable rq) = true := by
  decide +kernel

theorem okCp2X : edgeOkF 18 [] cp2 x 1 wCp2.S0 (writable cp2) = true := by
  decide +kernel

theorem okCp2X16 : edgeOkF 18 σCp2X16 cp2 x16 5 wCp2.S1 (writable cp2) = true := by
  decide +kernel

theorem okCp2X4 : edgeOkF 18 σCp2X4 cp2 x4 5 wCp2.S2 (writable cp2) = true := by
  decide +kernel

theorem okCp2X1 : edgeOkF 18 σCp2X1 cp2 x1 5 wCp2.S3 (writable cp2) = true := by
  decide +kernel

theorem okX16X16 : edgeOkF 18 σX16X16 x16 x16 5 wX16.S0 (writable x16) = true := by
  decide +kernel

theorem okX16Lp : edgeOkF 18 σX16Lp x16 lp 5 wX16.S2 (writable x16) = true := by
  decide +kernel

theorem okX16Ss : edgeOkF 18 σX16Ss x16 ss 5 wX16.S3 (writable x16) = true := by
  decide +kernel

theorem okX16X4 : edgeOkF 18 σX16X4 x16 x4 5 wX16.S5 (writable x16) = true := by
  decide +kernel

theorem okX16X1 : edgeOkF 18 σX16X1 x16 x1 5 wX16.S4 (writable x16) = true := by
  decide +kernel

theorem okX4X4 : edgeOkF 18 σX4X4 x4 x4 5 wX4.S0 (writable x4) = true := by
  decide +kernel

theorem okX4Lp : edgeOkF 18 σX4Lp x4 lp 5 wX4.S2 (writable x4) = true := by
  decide +kernel

theorem okX4Ss : edgeOkF 18 σX4Ss x4 ss 5 wX4.S3 (writable x4) = true := by
  decide +kernel

theorem okX4X1 : edgeOkF 18 σX4X1 x4 x1 5 wX4.S4 (writable x4) = true := by
  decide +kernel

theorem okX1X1 : edgeOkF 18 σX1X1 x1 x1 5 wX1.S0 (writable x1) = true := by
  decide +kernel

theorem okX1Lp : edgeOkF 18 σX1Lp x1 lp 5 wX1.S2 (writable x1) = true := by
  decide +kernel

theorem okX1Ss : edgeOkF 18 σX1Ss x1 ss 5 wX1.S3 (writable x1) = true := by
  decide +kernel

/-! ## The leaves' writes: the frame and the regions each writes -/

/-- A copy's leaf wrote region 6's `w` words with region 5's in reverse order. -/
def RevW (Sy : SState) (w : Nat) : Prop := ∀ j < w, WritesW Sy 6 (8 * j) (.load 5 (8 * (w - 1 - j)) 8)

instance (Sy : SState) (w : Nat) : Decidable (RevW Sy w) := inferInstanceAs (Decidable (∀ j < w, _))

theorem revW16 : RevW wW16.S0 16 ∧ RevW wW16.S1 16 ∧ RevW wW16.S2 16 ∧ RevW wW16.S3 16 ∧
    RevW wW16.S4 16 ∧ RevW wW16.S5 16 := by
  decide +kernel

theorem revW4 : RevW wW4.S0 4 ∧ RevW wW4.S1 4 ∧ RevW wW4.S2 4 ∧ RevW wW4.S3 4 ∧ RevW wW4.S4 4 := by
  decide +kernel

theorem revW1 : RevW wW1.S0 1 ∧ RevW wW1.S1 1 ∧ RevW wW1.S2 1 ∧ RevW wW1.S3 1 := by
  decide +kernel

theorem revX16 : RevW wX16.S0 16 ∧ RevW wX16.S1 16 ∧ RevW wX16.S2 16 ∧ RevW wX16.S3 16 ∧
    RevW wX16.S4 16 ∧ RevW wX16.S5 16 := by
  decide +kernel

theorem revX4 : RevW wX4.S0 4 ∧ RevW wX4.S1 4 ∧ RevW wX4.S2 4 ∧ RevW wX4.S3 4 ∧ RevW wX4.S4 4 := by
  decide +kernel

theorem revX1 : RevW wX1.S0 1 ∧ RevW wX1.S1 1 ∧ RevW wX1.S2 1 ∧ RevW wX1.S3 1 := by
  decide +kernel

/-- **A call of the recursion on the right part**: RDI `v`'s word after the left part, RSI the right
part's length (ghost 66), the scratch and its length, R8 the limit less one, R9 the pivot's frame word
(the ancestor), `e` stored as the stack argument; the pivot's frame word not overwritten. -/
def RecCall (Sy : SState) : Prop :=
  Args Sy (add64 (.var 22) (mul8 (.var 32))) (.var 66) (.var 3) (.var 2) ∧ Sy.reg .r8 = some lim1S ∧
    Sy.reg .r9 = some (.ptr 0 72) ∧ WritesW Sy 0 8 (.load 2 0 8) ∧
    ∀ t < 8, findWrite 0 (72 + t) Sy.mem = none

instance (Sy : SState) : Decidable (RecCall Sy) := inferInstanceAs (Decidable (_ ∧ _))

theorem recCall : RecCall wW16.S3 ∧ RecCall wW4.S3 ∧ RecCall wW1.S3 := by
  decide +kernel

theorem wrCp1 : writesWithin wCp1.S0 [(0, 0, 128)] = true ∧
    writesWithin wCp1.S1 [(0, 0, 128)] = true ∧
    writesWithin wCp1.S2 [(0, 0, 128)] = true ∧
    writesWithin wCp1.S3 [(0, 0, 128)] = true ∧
    writesWithin wCp1.S4 [(0, 0, 128)] = true ∧
    writesWithin wCp1.S5 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrW16 : writesWithin wW16.S0 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wW16.S1 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wW16.S2 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wW16.S3 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wW16.S4 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wW16.S5 [(0, 0, 128), (6, 0, 128)] = true := by
  decide +kernel

theorem wrW4 : writesWithin wW4.S0 [(0, 0, 128), (6, 0, 32)] = true ∧
    writesWithin wW4.S1 [(0, 0, 128), (6, 0, 32)] = true ∧
    writesWithin wW4.S2 [(0, 0, 128), (6, 0, 32)] = true ∧
    writesWithin wW4.S3 [(0, 0, 128), (6, 0, 32)] = true ∧
    writesWithin wW4.S4 [(0, 0, 128), (6, 0, 32)] = true := by
  decide +kernel

theorem wrW1 : writesWithin wW1.S0 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wW1.S1 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wW1.S2 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wW1.S3 [(0, 0, 128), (6, 0, 8)] = true := by
  decide +kernel

theorem wrRq : writesWithin wRq.S0 [(0, 0, 128)] = true ∧
    writesWithin wRq.S1 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrCp2 : writesWithin wCp2.S0 [(0, 0, 128)] = true ∧
    writesWithin wCp2.S1 [(0, 0, 128)] = true ∧
    writesWithin wCp2.S2 [(0, 0, 128)] = true ∧
    writesWithin wCp2.S3 [(0, 0, 128)] = true := by
  decide +kernel

theorem wrX16 : writesWithin wX16.S0 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wX16.S1 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wX16.S2 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wX16.S3 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wX16.S4 [(0, 0, 128), (6, 0, 128)] = true ∧
    writesWithin wX16.S5 [(0, 0, 128), (6, 0, 128)] = true := by
  decide +kernel

theorem wrX4 : writesWithin wX4.S0 [(0, 0, 128), (6, 0, 32)] = true ∧
    writesWithin wX4.S1 [(0, 0, 128), (6, 0, 32)] = true ∧
    writesWithin wX4.S2 [(0, 0, 128), (6, 0, 32)] = true ∧
    writesWithin wX4.S3 [(0, 0, 128), (6, 0, 32)] = true ∧
    writesWithin wX4.S4 [(0, 0, 128), (6, 0, 32)] = true := by
  decide +kernel

theorem wrX1 : writesWithin wX1.S0 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wX1.S1 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wX1.S2 [(0, 0, 128), (6, 0, 8)] = true ∧
    writesWithin wX1.S3 [(0, 0, 128), (6, 0, 8)] = true := by
  decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Quicksort
