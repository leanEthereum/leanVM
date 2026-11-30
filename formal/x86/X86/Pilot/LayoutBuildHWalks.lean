module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Code.F.Layout_build
public import X86.Code.F.New_call_16
public meta import X86.Code.F.Layout_build
public meta import X86.Code.F.New_call_16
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

open X86 X86.Sym X86.Code.F.Layout_build

@[expose] public section

def SH : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 64 8) 1 0
def SH1 : SState := (divState .W64 .rdi (leafState (run code jumps [657] 562 SH) 4 SH)).getD SH
def SH2 : SState := (divState .W64 .rdi (leafState (run code jumps [657] 658 SH1) 0 SH1)).getD SH
def SH3 : SState := (divState .W64 .rdi (leafState (run code jumps [657] 658 SH2) 0 SH2)).getD SH

sym_walk wH0 := run code jumps [657] 562 SH
sym_walk wH1 := run code jumps [657] 658 SH1
sym_walk wH2 := run code jumps [657] 658 SH2
sym_walk wH3 := run code jumps [707] 658 SH3

theorem l0 : leafState (run code jumps [657] 562 SH) 4 SH = wH0.S4 := by rw [wH0]; rfl
theorem l1 : leafState (run code jumps [657] 658 SH1) 0 SH1 = wH1.S0 := by rw [wH1]; rfl
theorem l2 : leafState (run code jumps [657] 658 SH2) 0 SH2 = wH2.S0 := by rw [wH2]; rfl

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

theorem wH_div : (divState .W64 .rdi wH0.S4).isSome = true ∧ (divState .W64 .rdi wH1.S0).isSome = true ∧
    (divState .W64 .rdi wH2.S0).isSome = true := by
  decide +kernel

theorem wH_regs : (wH0.S4.reg .rdx == some (.lit 0) && wH0.S4.reg .rdi == some (.lit 4096) &&
    wH1.S0.reg .rdx == some (.lit 0) && wH1.S0.reg .rdi == some (.lit 4096) &&
    wH2.S0.reg .rdx == some (.lit 0) && wH2.S0.reg .rdi == some (.lit 4096)) = true := by
  decide +kernel

theorem wH3_ok : (wH3.S0.reg .rsp == some (.ptr 0 8) && wH3.S0.reg .rdx == some (.ptr 0 272) &&
    wH3.S0.reg .rbx == some (.ptr 0 272) && wH3.S0.reg .r12 == some (.lit 1) &&
    wH3.S0.reg .r13 == some (.ptr 0 440) && wH3.S0.reg .r14 == some (.ptr 0 376) &&
    wH3.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_16.sym)) &&
    wH3.S0.reg .rdi == some (loadSym wH3.S0.mem 0 128 8) &&
    writesWithin wH3.S0 [(0, 112, 192), (0, 248, 368), (0, 416, 536), (0, 632, 664)] &&
    wH3.S0.regions == [760, 48]) = true := by
  decide +kernel

theorem wH3_mem : (loadSym wH3.S0.mem 0 272 8 == .ptr 0 23 && loadSym wH3.S0.mem 0 280 8 == .ptr 0 656 &&
    loadSym wH3.S0.mem 0 288 8 == .ptr 0 128 && loadSym wH3.S0.mem 0 296 8 == .ptr 0 144 &&
    loadSym wH3.S0.mem 0 304 8 == .lit 1 && loadSym wH3.S0.mem 0 144 8 == .ptr 0 440 &&
    loadSym wH3.S0.mem 0 152 8 == .ptr 0 112 && loadSym wH3.S0.mem 0 112 8 == .load 0 72 8 &&
    loadSym wH3.S0.mem 0 120 8 == .ptr 0 376 &&
    loadSym wH3.S0.mem 0 128 8 == .ite (.cmp .ult .W64 (loadSym wH3.S0.mem 0 656 8) (.lit 128))
      (loadSym wH3.S0.mem 0 656 8) (.lit 128) &&
    (iteLeaves 4 (loadSym wH3.S0.mem 0 656 8)).all (fun x => x == cS 0 || x == cS 1 || x == cS 2) &&
    (List.range 3).all fun k => loadSym wH3.S0.mem 0 (440 + 32 * k) 8 == .load 1 (16 * k) 8 &&
      loadSym wH3.S0.mem 0 (448 + 32 * k) 8 == .lit 4096 &&
      loadSym wH3.S0.mem 0 (456 + 32 * k) 8 == .load 1 (16 * k + 8) 8 &&
      loadSym wH3.S0.mem 0 (464 + 32 * k) 8 == cS k) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildHWalks
