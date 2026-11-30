module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_f0940e8a
public meta import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Code.F.New_call_f0940e8a
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `cpu::layout::build`: the walks of the memory columns' checks (directive 562 to 707)

Region 0 is the stack as in `LayoutBuildGenWalks` (frame offset `o` at `o + 8`), region 1 the windows' first three
entries (`Wp`, the frame's word 56). The loops have constant trip counts and run unrolled; the three `DIV`s by 4096
(directive 657) cut the run into four walks over one environment: `wH0` from 562 (the checks: three column indices
below `ncol`, `Wp` nonnull, three window lengths `cells`; the `DIV` at leaf 4), `wH1`, `wH2` from 658 past the first two
`DIV`s, `wH3` past the third to the `callq` at 707.

`ceilS a`: the binary's `a.div_ceil(4096)`; `iteLeaves`: the values a nest of conditionals picks from (the `max` of
the chunk counts).
-/

namespace X86.Pilot.LayoutBuildHWalks

open X86 X86.Sym X86.Code.F.Layout_build_449cb0cf

@[expose] public section

def SH : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 64 8) 1 0
def SH1 : SState := (divState .W64 .rdi (leafState (run code jumps [657] 562 SH) 4 SH)).getD SH
def SH2 : SState := (divState .W64 .rdi (leafState (run code jumps [657] 658 SH1) 0 SH1)).getD SH
def SH3 : SState := (divState .W64 .rdi (leafState (run code jumps [657] 658 SH2) 0 SH2)).getD SH

/-- `a.div_ceil(4096)` as the binary computes it. -/
def ceilS (a : Sym) : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.bin .udiv .W64 a (.lit 4096)) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.bin .umod .W64 a (.lit 4096)) (.lit 1)) (.lit 1) (.lit 0))

/-- The values a nest of conditionals (to depth `n`) picks from. -/
def iteLeaves : Nat → Sym → List Sym
  | n + 1, .ite _ a b => iteLeaves n a ++ iteLeaves n b
  | _, s => [s]

/-- The chunk count of window `k`. -/
def cS (k : Nat) : Sym := ceilS (.load 1 (16 * k + 8) 8)

end

end X86.Pilot.LayoutBuildHWalks
