module

public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Cuts
public import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Sort4.Cuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Verifier.StackOffsetsClosure0Closure03

/-!
# `bidirectional_merge`'s walks

From each cut to the next: the entry to `lh`; `lh` to `lb` or a bounds check's panic; `lb` to `lh`,
`x` or a bounds check's panic; `x` to `o`, the return or `panic_on_ord_violation`; `o` to the return
or `panic_on_ord_violation`.
-/

namespace ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Verifier.StackOffsetsClosure0Closure03

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

sym_walk wL := run code (jumpTable code) cuts lh.i lh.S

sym_walk wLs := run code (jumpTable code) cuts lb.i lb.S

sym_walk wX := run code (jumpTable code) cuts x.i x.S

sym_walk wO := run code (jumpTable code) cuts o.i o.S

/-! ## The edges' ghosts -/

/-- `len / 2`, as the code computes it. -/
def half : Sym := .bin .shr .W64 (.var 4) (.lit 1)

/-- `-8`. -/
def m8 : Sym := .lit 18446744073709551608

/-- The edge from the entry to `l`: `left = v`, `right = v + 8 (len / 2)`, `left_rev = right - 8`,
`right_rev = v + 8 len - 8`, `dst`, `i = 0`, the back's first word `dst + 8 len - 8`,
`-(len / 2)`, and the back's word, the first. -/
def σEL : List (Nat × Sym) :=
  [(19, .var 5), (20, .bin .add .W64 (.var 5) (.bin .mul .W64 half (.lit 8))),
    (21, .bin .add .W64 (.bin .add .W64 (.var 5) (.bin .mul .W64 half (.lit 8))) m8),
    (22, .bin .add .W64 m8 (.bin .add .W64 (.var 5) (.bin .mul .W64 (.var 4) (.lit 8)))),
    (23, .var 3), (24, .lit 0),
    (25, .bin .add .W64 m8 (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 4) (.lit 8)))),
    (26, .un .neg .W64 half),
    (31, .bin .add .W64 m8 (.bin .add .W64 (.var 3) (.bin .mul .W64 (.var 4) (.lit 8))))]

/-- The edge from `l` to `ls`: the four words' sizes' addresses, `*right`, `*left`. -/
def σLS : List (Nat × Sym) :=
  [(27, sizeAt (.load 2 0 8)), (28, sizeAt (.load 3 0 8)), (29, sizeAt (.load 4 0 8)),
    (30, sizeAt (.load 5 0 8)), (33, .load 3 0 8), (34, .load 2 0 8)]

/-- A bit's byte as an index. -/
def zx (b : Sym) : Sym := .un (.zext .W8) .W32 b

/-- The front's comparison, `is_less(*right, *left)`. -/
def fb : Sym := Sort4.lessBit (.load 8 0 8) (.load 9 0 8) (.var 33) (.var 34)

/-- The back's comparison, `is_less(*right_rev, *left_rev)`. -/
def bb : Sym := Sort4.lessBit (.load 10 0 8) (.load 11 0 8) (.load 5 0 8) (.load 4 0 8)

/-- One iteration's pointers: `left + 8 !fb`, `right + 8 fb`, `left_rev - 8 bb`,
`right_rev - 8 !bb`, `dst + 8`. -/
def σStep : List (Nat × Sym) :=
  [(19, .bin .add .W64 (.ptr 2 0)
      (.bin .mul .W64 (zx (.bin .merge .W8 fb (.bin .xor .W8 fb (.lit 1)))) (.lit 8))),
    (20, .bin .add .W64 (.ptr 3 0) (.bin .mul .W64 (zx fb) (.lit 8))),
    (21, .bin .sub .W64 (.ptr 4 0) (.bin .shl .W32 (zx bb) (.lit 3))),
    (22, .bin .add .W64 m8 (.bin .add .W64 (.bin .shl .W32 (zx bb) (.lit 3)) (.ptr 5 0))),
    (23, .ptr 6 8)]

/-- The edge from `ls` to `l`: one iteration's pointers, `i + 1`, the back's next word. -/
def σSL : List (Nat × Sym) :=
  σStep ++ [(24, .bin .sub .W64 (.var 24) (.lit 1)),
    (31, .bin .add .W64 (.var 25) (.bin .mul .W64 (.bin .sub .W64 (.var 24) (.lit 1)) (.lit 8)))]

/-- The edge from `x` to `o`: the ends of the runs, `left_rev + 8` and `right_rev + 8`. -/
def σXO : List (Nat × Sym) :=
  [(21, .bin .add .W64 (.lit 8) (.var 21)), (22, .bin .add .W64 (.lit 8) (.var 22))]

/-! ## The edges' checks, by the kernel on the walks' states -/

theorem okEL : edgeOkF 18 σEL entry lh 2 wEntry.S0 [(0, 0, 72)] = true := by decide +kernel

theorem okLS : edgeOkF 18 σLS lh lb 8 wL.S1 [] = true := by decide +kernel

theorem okSL : edgeOkF 18 σSL lb lh 2 wLs.S2 [(6, 0, 8), (7, 0, 8)] = true := by decide +kernel

theorem okSX : edgeOkF 18 σStep lb x 1 wLs.S2 [(6, 0, 8), (7, 0, 8)] = true := by decide +kernel

theorem okXO : edgeOkF 18 σXO x o 1 wX.S0 [] = true := by decide +kernel

theorem okX1 : exitOk 72 x.toCut wX.S1 (.var 16) [] = true := by decide +kernel

theorem okX4 : exitOk 72 x.toCut wX.S4 (.var 16) [] = true := by decide +kernel

theorem okO1 : exitOk 72 o.toCut wO.S1 (.var 16) [(3, 0, 8)] = true := by decide +kernel

/-! ## The words the walks write -/

/-- The front's word, at RDX: `*right` if `is_less(*right, *left)`, else `*left`. -/
def frontW : Sym := .ite (Sort4.tst fb) (.var 33) (.var 34)

/-- The back's word: `*left_rev` if `is_less(*right_rev, *left_rev)`, else `*right_rev`. -/
def backW : Sym := .ite (Sort4.tst bb) (.load 4 0 8) (.load 5 0 8)

/-- An odd `len`'s middle word: `*left` if the left run is not done, else `*right`. -/
def midW : Sym := .ite (.cmp .ult .W64 (.ptr 1 0) (.var 21)) (.load 1 0 8) (.load 2 0 8)

theorem wrF : ∀ t < 8, findWrite 6 (0 + t) wLs.S2.mem = some (frontW, t) := by decide +kernel

theorem wrB : ∀ t < 8, findWrite 7 (0 + t) wLs.S2.mem = some (backW, t) := by decide +kernel

theorem wrO1 : ∀ t < 8, findWrite 3 (0 + t) wO.S1.mem = some (midW, t) := by decide +kernel

theorem wwE0 : writesWithin wEntry.S0 [(0, 0, 72)] = true := by decide +kernel

theorem wwL1 : writesWithin wL.S1 [] = true := by decide +kernel

theorem wwLs2 : writesWithin wLs.S2 [(6, 0, 8), (7, 0, 8)] = true := by decide +kernel

theorem wwX0 : writesWithin wX.S0 [] = true := by decide +kernel

theorem wwX1 : writesWithin wX.S1 [] = true := by decide +kernel

theorem wwX4 : writesWithin wX.S4 [] = true := by decide +kernel

theorem wwO1 : writesWithin wO.S1 [(3, 0, 8)] = true := by decide +kernel

end

end ProverAsm.Bus.X64.LayoutOf.StackOffsets.Merge
