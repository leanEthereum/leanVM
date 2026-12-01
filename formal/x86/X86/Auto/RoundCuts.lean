module

public import X86.Auto.Cuts
public import X86.Auto.BornInfer
public meta import X86.Auto.BornInfer
public import X86.Code.F.Round_2cec2052
public import X86.Code.Loc.Round_2cec2052
public import X86.Code.F.Inv_26c87f07
public import X86.Code.F.Field_mul_34eb0621
public import X86.Code.F.Add_round_poly_7884dce4
public import X86.Code.F.Sample_373eccbb
public import X86.Code.F.Multilinear_poly_eval_b6010970
public import X86.Code.F.Grow_one_24935e26
public meta import X86.Code.F.Round_2cec2052
public meta import X86.Code.Loc.Round_2cec2052
public meta import X86.Code.F.Inv_26c87f07
public meta import X86.Code.F.Field_mul_34eb0621
public meta import X86.Code.F.Add_round_poly_7884dce4
public meta import X86.Code.F.Sample_373eccbb
public meta import X86.Code.F.Multilinear_poly_eval_b6010970
public meta import X86.Code.F.Grow_one_24935e26
public meta import X86.Sym
public meta import X86.Auto.Cuts

/-!
# `Sumcheck::round` (`Round_2cec2052`): the skeleton
-/

namespace X86.Auto.Rnd

open X86 X86.Sym X86.Cfg X86.Code.F.Round_2cec2052

@[expose] public section

/-- Regions: `self` (RDI, header and `value`), the stack arguments (ghost 18), `one` (R8, read-only, last:
`Sep.toOwn` makes the entry's one read-only cell owned). -/
def regs : List (Nat × Nat) := [(5, 40), (18, 24), (8, 24)]

def jL3 : Nat := labelAt code ".LRound_2cec2052_3"
def jL5 : Nat := labelAt code ".LRound_2cec2052_5"
/-- The store of the challenge. -/
def jS : Nat := jL5 + 4

/-- The caller's stack arguments (above the return address): region 2 (ghost 18, `rsp + 8` at the entry), reached
through the frame's pointer. -/
def stkAl : List (Sym × Nat × Int) := [(.ptr 0 120, 2, 0), (.ptr 0 128, 2, 8), (.ptr 0 136, 2, 16)]

/-- The entry template, its walk allowed the stack arguments (`entryCut`'s call return needs them). -/
def cE0 : Cut2H := { toCut2 := { Cut2.entry 112 regs [] [] with aliases := stkAl } }

/-- The entry. -/
def cE : Cut2H := { toCut2 := { Cut2.entry 112 regs [] [] (retOf code jumps (stopsOf code jumps [jL3, jL5, jS]) cE0 0)
  with aliases := stkAl } }

/-- A cut's walk state with the stack arguments reachable. -/
def wSA (S : SState) : SState := { S with aliases := stkAl ++ S.aliases }

/-- The slot `ptr + 16 len`. -/
def elX : Sym := .bin .add .W64 (.var 36) (.bin .mul .W64 (.var 33) (.lit 16))

def sk : Skel where
  code := code
  jumps := jumps
  fsz := 112
  entry := cE
  named := []
  regions := regs
  dirty := [(1, 0, 40)]
  unlocs := [(2, [.rbp, .rsi, .rdi, .r8, .r9, .r10, .r11])]
  cuts := [
    .callRet (callAt code locFiles locs X86.Code.F.Inv_26c87f07.sym) [(.rax, 20), (.rdx, 21)],
    .callRet (callAt code locFiles locs X86.Code.F.Field_mul_34eb0621.sym) [(.rax, 22), (.rdx, 23)],
    .stop jL3,
    .callRet (callAt code locFiles locs X86.Code.F.Add_round_poly_7884dce4.sym) [],
    .callRet (callAt code locFiles locs X86.Code.F.Sample_373eccbb.sym) [(.rax, 24), (.rdx, 25)],
    .callRet (callAt code locFiles locs X86.Code.F.Multilinear_poly_eval_b6010970.sym) [(.rax, 26), (.rdx, 27)],
    .stop jL5,
    .callRet (callAt code locFiles locs X86.Code.F.Grow_one_24935e26.sym) [] none [] [(1, 0, 41), (1, 8, 42)],
    .stop jS (init := [(36, .load 1 8 8), (37, .load 1 0 8)]),
    .heapAdd 9 (.var 36, .bin .shl .W64 (.var 37) (.lit 4)),
    .carve 10 38 elX 16 0]

auto_cuts [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11] := sk.autoBorn 28

end

end X86.Auto.Rnd
