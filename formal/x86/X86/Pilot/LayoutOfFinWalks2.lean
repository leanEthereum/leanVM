module

public import X86.Pilot.LayoutOfFinWalks
public meta import X86.Pilot.LayoutOfFinWalks
public import X86.Spec.CallFrame

/-!
# `cpu::layout::layout_of`: the walks from `stack_offsets` to the return

Back from `stack_offsets` to `__rust_alloc` (`f407`), back from it to the placements' loop (`f426`), a column of the
loop (`f438`: regions 1 its kappa entry at `RBP + R14 - 8`, 2 its placement at `RAX + R14 - 8`; `f443`, a committed
column, region 3 its offset at RSI), the three `free`s (`f463`, `f473`, `f478`), the shape, the result and the return
(`f483`: region 1 the result at frame word 224, region 2 `rows` at frame word 128).
-/

namespace X86.Pilot.LayoutOfFinWalks

open X86.Sym X86.Code.F.Layout_layout_of_b7fbef7d

@[expose] public section

def S438 : SState := (((init [960, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rbp) (.reg .r14)) 1 8).withAlias (.bin .add .W64 (.reg .rax) (.reg .r14)) 2 8
def S443 : SState := ((((init [960, 16, 16, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rbp) (.reg .r14)) 1 8).withAlias (.bin .add .W64 (.reg .rax) (.reg .r14)) 2 8).withAlias
  (.reg .rsi) 3 0
def S483 : SState := (((init [960, 208, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.load 0 240 8) 1 0).withAlias (.load 0 144 8) 2 0

/-! ## The shape's symbols -/

/-- `mu = max(rbx, 16)` as the walk computes it. -/
def muS : Sym := .ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17))) (.reg .rbx) (.lit 16)
/-- `mu + 58` truncated to 32 bits: the shift count. -/
def shS : Sym := .un .trunc .W32 (.ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17)))
  (.bin .add .W64 (.reg .rbx) (.lit 58)) (.bin .add .W64 (.lit 16) (.lit 58)))
/-- `placed >> (mu - 6)`. -/
def qS : Sym := .bin .shr .W64 (.load 0 32 8) shS
/-- `placed`'s low `mu - 6` bits nonzero, as a byte. -/
def rS : Sym := .bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64
  (.bin .bzhi .W64 (.load 0 32 8) (.bin .and .W32 shS (.lit 63))) (.lit 0))) (.lit 1) (.lit 0))
/-- `n_lanes`: `q + r`, at least 1. -/
def lanesS : Sym := .bin .add .W64 (.bin .add .W64 rS qS)
  (.ite (.cmp .ult .W64 (.bin .add .W64 qS rS) (.lit 1)) (.lit 1) (.lit 0))

/-- The result's words: frame offsets (region 0) copied to the result (region 1), `rows`' words (region 2). -/
def outW : List (Nat × Sym) :=
  [(0, .load 0 288 8), (8, .load 0 296 8), (16, .load 0 304 8), (24, .load 0 312 8), (32, .load 0 320 8),
    (40, .load 0 328 8), (48, .load 0 336 8), (56, .load 0 344 8), (64, .load 0 352 8), (72, .load 0 256 8),
    (80, .load 0 264 8), (88, .load 0 272 8), (96, muS), (104, lanesS), (112, .load 0 472 8), (120, .load 0 480 8),
    (128, .load 0 488 8), (136, .load 0 496 8), (144, .load 0 504 8), (152, .load 0 512 8), (160, .load 2 0 8),
    (168, .load 2 8 8), (176, .load 2 16 8), (184, .load 2 24 8), (192, .load 2 32 8), (200, .load 2 40 8)]

end

end X86.Pilot.LayoutOfFinWalks
