module

public import X86.Pilot.NC35TurnRingTW
public meta import X86.Pilot.NC35TurnRingTW

/-!
# `Terms::project`'s pool task (`New_call_35`): the fold's walks

From the fold's start (537: the tables' count tested, their pointer read, `w537`) to the outer loop's head (542); one
walk per outer turn `i` (`fT i`, the tables region 1, the column bytes' table indices bounded), each storing the
fold's words `2 i` and `2 i + 1` at frame `1696 + 16 i`, to the head (542) or past the last turn (562); from 562 to
`memcpy(G + 3744, G + 1696, 1024)` (`w562`). The turns' checks are decided in `NC35TurnRingTWFA`.
-/

namespace X86.Pilot.NC35TurnRingTWF

open X86.Sym X86.Code.F.New_call_35 X86.Pilot.NC35BodyWalks X86.Pilot.NC35TurnWalks X86.Pilot.NC35TurnRingTW

@[expose] public section

def fcuts : List Nat := [542, 562]

/-- From 537: the ring at R14 (1). -/
def S537 : SState := (init [5920, 88] [(.rsp, .ptr 0 32), (.r14, .ptr 1 0)]).withAlign 0 5

/-- From 562. -/
def S562 : SState := (init [5920] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w537 := run code jumps fcuts 537 S537
sym_walk w562 := run code jumps fcuts 562 S562

/-- Past the tables' count: their pointer in RAX, column 0 in RCX, nothing written. -/
theorem w537_ok : (w537.S1.reg .rax == some (.load 1 8 8) && w537.S1.reg .rcx == some (.ptr 0 4800) &&
    w537.S1.reg .rdx == some (.lit 0) && w537.S1.reg .rsp == some (.ptr 0 32) &&
    kps w537.S1 [.rbx, .rbp, .r12, .r13, .r15] && writesWithin w537.S1 [] && w537.S1.regions == [5920, 88]) =
    true := by
  decide +kernel

/-- The call `memcpy(G + 3744, G + 1696, 1024)`. -/
theorem w562_ok : (w562.S0.reg .rdi == some (.ptr 0 3776) && w562.S0.reg .rsi == some (.ptr 0 1728) &&
    w562.S0.reg .rdx == some (.lit 1024) && w562.S0.reg .r12 == some (.ptr 0 1728) &&
    w562.S0.reg .r14 == some (.ptr 0 3776) && w562.S0.reg .rsp == some (.ptr 0 24) &&
    kps w562.S0 [.rbx, .rbp, .r13, .r15] && writesWithin w562.S0 [(0, 24, 32)] && w562.S0.regions == [5920]) =
    true := by
  decide +kernel

/-- Outer turn `i`'s start: the tables (1) from RAX, column byte `i` at RCX, RDX `16 i`, the eight table indices
bounded. -/
def S542 (i : Nat) : SState := (List.range 8).foldl (fun S j => S.withBound (idxS (4800 + 64 * j + i)) 4081)
  ((init [5920, 32768] [(.rsp, .ptr 0 32), (.rcx, .ptr 0 (4800 + (i : Int))), (.rdx, .lit (16 * i)),
    (.rax, .ptr 1 0)]).withAlign 0 5)

/-- Outer turn `i`'s walk. -/
def fT (i : Nat) : Option (List Leaf) := run code jumps fcuts 542 (S542 i)

/-- Word `2 i + c` of the fold after `n` tables, as the walk builds it. -/
def foldF (i c : Nat) : Nat → Sym
  | 0 => .lit 0
  | j + 1 => .bin .xor .W64 (foldF i c j) (.loadx 1 (4096 * j + 8 * c) (idxS (4800 + 64 * j + i)) 8)

/-- Turn `i`'s leaf: at the next head (542, or 562 after the last), the two words stored. -/
def fLeaf (i : Nat) (lf : Leaf) : Bool :=
  lf.stop == .at (if i < 63 then 542 else 562) && lf.S.regions == [5920, 32768] &&
    lf.S.reg .rsp == some (.ptr 0 32) && lf.S.reg .rax == some (.ptr 1 0) &&
    lf.S.reg .rcx == some (.ptr 0 (4800 + ((i + 1 : Nat) : Int))) && lf.S.reg .rdx == some (.lit (16 * (i + 1))) &&
    kps lf.S [.rbx, .rbp, .r12, .r13, .r15] && loadSym lf.S.mem 0 (1728 + 16 * i) 8 == foldF i 0 8 &&
    loadSym lf.S.mem 0 (1736 + 16 * i) 8 == foldF i 1 8 && writesWithin lf.S [(0, 1728 + 16 * i, 1744 + 16 * i)]

/-- Turn `i`'s walk has one leaf, `fLeaf`'s. -/
def fOk (i : Nat) : Bool :=
  match fT i with
  | some [lf] => fLeaf i lf
  | _ => false

end

end X86.Pilot.NC35TurnRingTWF
