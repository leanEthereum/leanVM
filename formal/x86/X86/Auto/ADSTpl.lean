module

public import X86.Auto.ADSCuts
public meta import X86.Auto.ADSCuts

/-!
# `aggregate_deferred_claims`: the interface's templates, frozen

The templates of the interface's cuts (the steps' sources and targets, `ADSInv*`), fixed here so that no step's
skeleton changes another's: each is the inferred template (`ADSCuts`' `sk`, `sk2`) with the registers the step out of
it reads and the frame's scalars (`scalarW`: the stack arguments, the public inputs' and claims' pointers, the table's
length and `vars`, the result's slot, the table, the saves, the return address). The vectors' headers are left to the
invariants (views); the loops' counters are ghosts from 26 on, which the invariants pin.

Ghosts: 26 the child (`c77`), 28 the children's count; 40 to 49 the low weights' loop (`c239`, `c279`); 27 the low
rounds left (`c295`); 50 to 55 the weights' loop (`c418`); 56 the rows' length at the high rounds; 34 the high rounds
left (`c458`); 37 the rows' length at the exit (`c468`).
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- A frame word or a stack argument the interface keeps. -/
def scalarW (w : Write) : Bool := w.r != 0 || 752 ≤ w.off || [40, 48, 56, 72, 176, 184].contains w.off

/-- `c` frozen: its registers `regs` (RSP first), its scalar words with `ws` replacing those at their offsets. -/
def frz (c : Cut2H) (regs : List (Reg64 × Sym)) (ws : List Write := []) : Cut2H :=
  { c with regs := (.rsp, .ptr 0 8) :: regs,
           words := (c.words.filter fun w => scalarW w && !ws.any (fun v => v.r == w.r && v.off == w.off)) ++ ws }

def fw (o g : Nat) : Write := ⟨0, o, 8, .var g⟩

/-- The children's loop (`.L_5`): the child (26) in RAX, the transcript's pointer in R14, the count (28). -/
def t77 : Cut2H := frz k9 [(.rax, .var 26), (.r14, .ptr 0 520)] [fw 24 28]
/-- After the children (`.L_14`). -/
def t158 : Cut2H := frz k18 []
/-- The low weights' loop (`.L_20`): `16 (len - i)` (40), `40 i` (41), `1024 i` (42), the powers' pointer (43) in
R12, R14, RBP, R15; the low weights' pointer (44), `40 nc` (45), the rest (46), their length (47), `powers`' pointer
(48) and capacity (49) in the frame. -/
def t239 : Cut2H := frz k26 [(.r12, .var 40), (.r14, .var 41), (.rbp, .var 42), (.r15, .var 43)]
  [fw 16 44, fw 24 45, fw 32 46, fw 40 47, fw 48 48, fw 64 49]
/-- After the low weights (`.L_27`): `powers`' pointer and capacity. -/
def t279 : Cut2H := frz k30 [] [fw 48 48, fw 64 49]
/-- The low rounds' loop (`.L_30`): the transcript, the messages, the challenges, the low weights, `sums`, the
rounds left (27). -/
def t295 : Cut2H := frz k32 [(.rbx, .ptr 0 520), (.rbp, .var 20), (.r12, .ptr 0 128), (.r13, .ptr 0 80),
  (.r14, .ptr 0 192), (.r15, .var 27)] [fw 48 57]
/-- After the low rounds. -/
def t304 : Cut2H := frz k34 [] [fw 48 57]
/-- The weights' loop (`.L_45`): the claims (9) in RBP, `40 i` (50) in R12, the low weight's address (51) in R13; the
weights' length (52) and pointer (53), the low weights' pointer (55), `40 min(len, nc)` (54) in the frame. -/
def t418 : Cut2H := frz q5 [(.rbp, .var 9), (.r12, .var 50), (.r13, .var 51)]
  [fw 16 52, fw 24 55, fw 32 53, fw 40 54, fw 48 57]
/-- After the weights (`.L_49`): the rows' length (56). -/
def t447 : Cut2H := frz q9 [] [fw 48 57, fw 56 56]
/-- The high rounds' loop (`.L_51`): the transcript, the messages, the challenges, the rows, the weights, the rounds
left (34). -/
def t458 : Cut2H := frz q10 [(.rbx, .ptr 0 520), (.rbp, .var 34), (.r12, .ptr 0 152), (.r13, .ptr 0 104),
  (.r14, .ptr 0 192), (.r15, .ptr 0 80)] [fw 48 57]
/-- After the high rounds (`.L_53`): the rows' length (37) in RAX. -/
def t468 : Cut2H := frz q12 [(.rax, .var 37)] [fw 48 57]

end

end X86.Auto.ADS
