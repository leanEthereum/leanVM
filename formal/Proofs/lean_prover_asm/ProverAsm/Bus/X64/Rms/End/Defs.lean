module

public import ProverAsm.Bus.X64.Rms.Ctl
public import ProverAsm.Bus.X64.Rms.EndArith
public import ProverAsm.Bus.X64.Rms.EndRed

/-!
# `round_message_scalar`'s window: the block's end, its cuts

From `x802` (the block's sums reduced, `hi[block]` new) the code multiplies the four sums by
`hi[block]` and adds them to the run's sums: cut after each half's unreduced products (834, 875:
their vector registers' lanes ghosts, from 300). Generated from the walks' leaves
(`Closure.absCut`, `Closure.deriveFacts` over `EndArith`'s atoms); each walk's module (`End.W1`,
`W2`, `W3`) checks its edges and facts.

- `Fx802`: the block's sums' limbs (`redAt`), the run's sums' (`runSumAt`, the words at 512) and
  the totals' (`totAt`, at 416);
- `Fk142e`: the run's sums after the block, `t k + p k`; `Ftot`: the totals after the run,
  `u k + t k + p k`.
-/

namespace ProverAsm.Bus.X64.Rms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Bus.X64.Products.Closure

@[expose] public section

/-- The run's sums' words (ghost `j` limb `c` of sum `k`, `(j, k, c)`), as the totals store them
(`f923`: YMM0 the message's first four words). -/
def runSumAt : List (Nat × Nat × Nat) :=
  [(140, 0, 0), (141, 0, 1), (142, 0, 2), (143, 1, 0), (136, 1, 1), (137, 1, 2), (138, 2, 0), (139, 2, 1),
    (132, 2, 2), (133, 3, 0), (134, 3, 1), (135, 3, 2)]

/-- The totals' words. -/
def totAt : List (Nat × Nat × Nat) := runSumAt.map fun q => (q.1 - 12, q.2)

/-- `x802`'s facts. -/
def Fx802 : List (Nat × Fact RB) :=
  redAt.map (fun q => (q.1, .lim [.s q.2.1] q.2.2 0)) ++
    runSumAt.map (fun q => (q.1, .lim [.t q.2.1] q.2.2 0)) ++ totAt.map fun q => (q.1, .lim [.u q.2.1] q.2.2 0)

/-- After the first products (directive 834): their unreduced words in YMM4, YMM2, YMM11. -/
def c834 : Cut2 := mkL 834 []
  [(.rsi, .var 62), (.r9, .var 43)]
  [(.mm0, [.var 150, .var 151]), (.mm1, [.var 152, .var 153]), (.mm2, [.var 314, .var 315, .var 316, .var 317]), (.mm3, [.var 156, .var 157]), (.mm4, [.var 318, .var 319, .var 320, .var 321]), (.mm5, [.var 322, .lit 0, .var 322, .lit 0]), (.mm6, [.var 323, .lit 0, .var 323, .lit 0]), (.mm7, [.var 324, .lit 0, .var 324, .lit 0]), (.mm8, [.var 325, .lit 0, .var 325, .lit 0]), (.mm9, [.var 326, .lit 0, .var 326, .lit 0]), (.mm10, [.var 327, .lit 0, .var 327, .lit 0]), (.mm11, [.var 328, .var 329, .var 330, .var 331]), (.mm12, [.var 332, .var 333, .var 334, .var 335]), (.mm13, [.var 336, .var 337, .var 338, .var 339]), (.mm14, [.bin .xor .W64 ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 158))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 158) (.lit 32))) (.lit 32))))) (.var 154), .bin .xor .W64 (.lit 0) (.var 155), .bin .xor .W64 ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 160))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 160) (.lit 32))) (.lit 32))))) (.var 155), .lit 0]), (.mm15, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407])]
  []

/-- `c834`'s facts. -/
def Fc834 : List (Nat × Fact RB) :=
  [(150, .lim [.s 2] 2 0), (151, .lim [.s 3] 2 0), (152, .lim [.s 2] 0 0), (153, .lim [.s 2] 1 0), (154, .lim [.s 0] 2 0), (155, .lim [.s 1] 2 0), (156, .lim [.s 3] 0 0), (157, .lim [.s 3] 1 0), (158, .lim [.s 0] 0 0), (160, .lim [.s 1] 0 0), (140, .lim [.t 0] 0 0), (141, .lim [.t 0] 1 0), (142, .lim [.t 0] 2 0), (143, .lim [.t 1] 0 0), (136, .lim [.t 1] 1 0), (137, .lim [.t 1] 2 0), (138, .lim [.t 2] 0 0), (139, .lim [.t 2] 1 0), (132, .lim [.t 2] 2 0), (133, .lim [.t 3] 0 0), (134, .lim [.t 3] 1 0), (135, .lim [.t 3] 2 0), (128, .lim [.u 0] 0 0), (129, .lim [.u 0] 1 0), (130, .lim [.u 0] 2 0), (131, .lim [.u 1] 0 0), (124, .lim [.u 1] 1 0), (125, .lim [.u 1] 2 0), (126, .lim [.u 2] 0 0), (127, .lim [.u 2] 1 0), (120, .lim [.u 2] 2 0), (121, .lim [.u 3] 0 0), (122, .lim [.u 3] 1 0), (123, .lim [.u 3] 2 0), (314, .net (.p 0) 1 0 false), (315, .net (.p 0) 1 0 true), (316, .net (.p 1) 1 0 false), (317, .net (.p 1) 1 0 true), (318, .net (.p 0) 0 0 false), (319, .net (.p 0) 0 0 true), (320, .net (.p 1) 0 0 false), (321, .net (.p 1) 0 0 true), (322, .xs [(.h, 1, 0), (.h, 0, 0)]), (322, .xs [(.h, 1, 0), (.h, 0, 0)]), (323, .lim [.h] 0 0), (323, .lim [.h] 0 0), (324, .lim [.h] 1 0), (324, .lim [.h] 1 0), (325, .lim [.h] 2 0), (325, .lim [.h] 2 0), (326, .xs [(.h, 2, 0), (.h, 1, 0)]), (326, .xs [(.h, 2, 0), (.h, 1, 0)]), (327, .xs [(.h, 2, 0), (.h, 0, 0)]), (327, .xs [(.h, 2, 0), (.h, 0, 0)]), (328, .net (.p 0) 2 0 false), (329, .net (.p 0) 2 0 true), (330, .net (.p 1) 2 0 false), (331, .net (.p 1) 2 0 true)]

/-- After the second products (directive 875): their unreduced words in YMM1, YMM0, YMM3, the first
reduced. -/
def c875 : Cut2 := mkL 875 []
  [(.rsi, .var 62), (.r9, .var 43)]
  [(.mm0, [.var 340, .var 341, .var 342, .var 343]), (.mm1, [.var 344, .var 345, .var 346, .var 347]), (.mm2, [.var 348, .var 349, .var 350, .var 351]), (.mm3, [.var 352, .var 353, .var 354, .var 355]), (.mm4, [.var 356, .var 357, .var 358, .var 359]), (.mm5, [.bin .clmul .W64 (.var 323) ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 152))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 152) (.lit 32))) (.lit 32))))), .bin .clmulhi .W64 (.var 323) ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 152))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 152) (.lit 32))) (.lit 32))))), .bin .clmul .W64 (.var 323) ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 156))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 156) (.lit 32))) (.lit 32))))), .bin .clmulhi .W64 (.var 323) ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 156))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 156) (.lit 32))) (.lit 32)))))]), (.mm6, [.bin .clmul .W64 (.var 327) (.bin .xor .W64 ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 152))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 152) (.lit 32))) (.lit 32))))) (.var 150)), .bin .clmulhi .W64 (.var 327) (.bin .xor .W64 ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 152))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 152) (.lit 32))) (.lit 32))))) (.var 150)), .bin .clmul .W64 (.var 327) (.bin .xor .W64 ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 156))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 156) (.lit 32))) (.lit 32))))) (.var 151)), .bin .clmulhi .W64 (.var 327) (.bin .xor .W64 ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 156))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 156) (.lit 32))) (.lit 32))))) (.var 151))]), (.mm7, [.bin .clmul .W64 (.var 324) ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 153))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 153) (.lit 32))) (.lit 32))))), .bin .clmulhi .W64 (.var 324) ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 153))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 153) (.lit 32))) (.lit 32))))), .bin .clmul .W64 (.var 324) ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 157))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 157) (.lit 32))) (.lit 32))))), .bin .clmulhi .W64 (.var 324) ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 157))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 157) (.lit 32))) (.lit 32)))))]), (.mm8, [.bin .clmul .W64 (.var 325) (.var 150), .bin .clmulhi .W64 (.var 325) (.var 150), .bin .clmul .W64 (.var 325) (.var 151), .bin .clmulhi .W64 (.var 325) (.var 151)]), (.mm9, [.var 326, .lit 0, .var 326, .lit 0]), (.mm10, [.var 327, .lit 0, .var 327, .lit 0]), (.mm11, [(.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 152))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 152) (.lit 32))) (.lit 32)))), .lit 0, (.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 156))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 156) (.lit 32))) (.lit 32)))), .lit 0]), (.mm12, [.var 156, .var 156, .var 156, .var 156]), (.mm13, [.var 336, .var 337, .var 338, .var 339]), (.mm14, [.bin .xor .W64 ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 158))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 158) (.lit 32))) (.lit 32))))) (.var 154), .bin .xor .W64 (.lit 0) (.var 155), .bin .xor .W64 ((.bin NativeRustcX64.BinOp.or Width.W64 ((.un NativeRustcX64.UnOp.trunc Width.W32 (.var 160))) ((.bin NativeRustcX64.BinOp.shl Width.W64 ((.bin NativeRustcX64.BinOp.shr Width.W64 (.var 160) (.lit 32))) (.lit 32))))) (.var 155), .lit 0]), (.mm15, [.lit 7815787534036572928, .lit 14112292170975327407, .lit 7815787534036572928, .lit 14112292170975327407])]
  []

/-- `c875`'s facts. -/
def Fc875 : List (Nat × Fact RB) :=
  [(150, .lim [.s 2] 2 0), (151, .lim [.s 3] 2 0), (152, .lim [.s 2] 0 0), (153, .lim [.s 2] 1 0), (154, .lim [.s 0] 2 0), (155, .lim [.s 1] 2 0), (156, .lim [.s 3] 0 0), (157, .lim [.s 3] 1 0), (158, .lim [.s 0] 0 0), (160, .lim [.s 1] 0 0), (140, .lim [.t 0] 0 0), (141, .lim [.t 0] 1 0), (142, .lim [.t 0] 2 0), (143, .lim [.t 1] 0 0), (136, .lim [.t 1] 1 0), (137, .lim [.t 1] 2 0), (138, .lim [.t 2] 0 0), (139, .lim [.t 2] 1 0), (132, .lim [.t 2] 2 0), (133, .lim [.t 3] 0 0), (134, .lim [.t 3] 1 0), (135, .lim [.t 3] 2 0), (128, .lim [.u 0] 0 0), (129, .lim [.u 0] 1 0), (130, .lim [.u 0] 2 0), (131, .lim [.u 1] 0 0), (124, .lim [.u 1] 1 0), (125, .lim [.u 1] 2 0), (126, .lim [.u 2] 0 0), (127, .lim [.u 2] 1 0), (120, .lim [.u 2] 2 0), (121, .lim [.u 3] 0 0), (122, .lim [.u 3] 1 0), (123, .lim [.u 3] 2 0), (323, .lim [.h] 0 0), (323, .lim [.h] 0 0), (324, .lim [.h] 1 0), (324, .lim [.h] 1 0), (325, .lim [.h] 2 0), (325, .lim [.h] 2 0), (326, .xs [(.h, 2, 0), (.h, 1, 0)]), (326, .xs [(.h, 2, 0), (.h, 1, 0)]), (327, .xs [(.h, 2, 0), (.h, 0, 0)]), (327, .xs [(.h, 2, 0), (.h, 0, 0)]), (340, .net (.p 2) 1 0 false), (341, .net (.p 2) 1 0 true), (342, .net (.p 3) 1 0 false), (343, .net (.p 3) 1 0 true), (344, .net (.p 2) 0 0 false), (345, .net (.p 2) 0 0 true), (346, .net (.p 3) 0 0 false), (347, .net (.p 3) 0 0 true), (348, .lim [.p 0] 0 0), (349, .lim [.p 0] 1 0), (350, .lim [.p 1] 0 0), (351, .lim [.p 1] 1 0), (352, .net (.p 2) 2 0 false), (353, .net (.p 2) 2 0 true), (354, .net (.p 3) 2 0 false), (355, .net (.p 3) 2 0 true), (356, .lim [.p 0] 2 0), (358, .lim [.p 1] 2 0)]

/-- The run's sums at `k142` after a block: each the old plus the product. -/
def Fk142e : List (Nat × Fact RB) :=
  [(132, .lim [.p 2, .t 2] 2 0), (133, .lim [.p 3, .t 3] 0 0), (134, .lim [.p 3, .t 3] 1 0), (135, .lim [.p 3, .t 3] 2 0), (136, .lim [.p 1, .t 1] 1 0), (137, .lim [.p 1, .t 1] 2 0), (138, .lim [.p 2, .t 2] 0 0), (139, .lim [.p 2, .t 2] 1 0), (140, .lim [.p 0, .t 0] 0 0), (141, .lim [.p 0, .t 0] 1 0), (142, .lim [.p 0, .t 0] 2 0), (143, .lim [.p 1, .t 1] 0 0), (120, .lim [.u 2] 2 0), (121, .lim [.u 3] 0 0), (122, .lim [.u 3] 1 0), (123, .lim [.u 3] 2 0), (124, .lim [.u 1] 1 0), (125, .lim [.u 1] 2 0), (126, .lim [.u 2] 0 0), (127, .lim [.u 2] 1 0), (128, .lim [.u 0] 0 0), (129, .lim [.u 0] 1 0), (130, .lim [.u 0] 2 0), (131, .lim [.u 1] 0 0)]

/-- The totals after a run (at `r103` and `f923`): each the old plus the run's sums. -/
def Ftot : List (Nat × Fact RB) :=
  [(120, .lim [.p 2, .t 2, .u 2] 2 0), (121, .lim [.p 3, .t 3, .u 3] 0 0), (122, .lim [.p 3, .t 3, .u 3] 1 0), (123, .lim [.p 3, .t 3, .u 3] 2 0), (124, .lim [.p 1, .t 1, .u 1] 1 0), (125, .lim [.p 1, .t 1, .u 1] 2 0), (126, .lim [.p 2, .t 2, .u 2] 0 0), (127, .lim [.p 2, .t 2, .u 2] 1 0), (128, .lim [.p 0, .t 0, .u 0] 0 0), (129, .lim [.p 0, .t 0, .u 0] 1 0), (130, .lim [.p 0, .t 0, .u 0] 2 0), (131, .lim [.p 1, .t 1, .u 1] 0 0)]

end

end ProverAsm.Bus.X64.Rms
