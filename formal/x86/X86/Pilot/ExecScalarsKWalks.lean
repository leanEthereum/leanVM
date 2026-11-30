module

public import X86.Pilot.ExecScalarsXorWalks
public import X86.Pilot.LanesOfCells
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars_3f9f3033
public meta import X86.Spec.Kit
public meta import X86.Pilot.LanesOfCells

/-!
# `cpu::execute::execute_scalars`: the `KECCAK` arm's walks

Region 0 is the frame from its return slot (`ExecScalarsXor.SF`, a frame offset `o` at `o + 8`). `wK0` to `wK2` (540,
one per `OutCells` byte in R13, `OutCells::cells` (region 1) and `KECCAK_CELLS` (region 2) known): the record's fields
spilled, the cells' addresses (each bound check's `OutOfMemory` (734) a cut), the first `Mem::read` (back at 583).
`wR0` to `wR11` (583, RBP `4 i`): read `i`'s word stored, read `i + 1`. `wR12`: the last word stored, the words
copied to 64, `memcpy(1072, 64, 208)` (back at 600). `wL` (600): `lanes_of_cells(1280, in_odd, 1072)` (back at
605). `wF` (605): `keccak_f(1280)` (back at 607). `wO0`, `wO1` (607, `out_odd` at frame word 8 known, `CELL_LANES`
(region 1) known): the output cells at 64, `memcpy(1072, 64, 208)` (back at 643). `wP` (643): the `put` loop's head
(645). `wH0` to `wH13` (645, R15 `4 j`): to the counts (724) when RBX is `4 j`, else `put` of output cell `j` (back at
653). `wB` (724): `bump_access_counts` (back at 730). `wQ` (653): the head (645), or the fault (815). `wE` (730):
the row (869).
-/

namespace X86.Pilot.ExecScalarsKW

open X86 X86.Sym X86.Code.F.Execute_execute_scalars_3f9f3033

@[expose] public section

/-- `OutCells::cells`' table. -/
def swL : Label := ".Lswitch.4c146abcf72c"
/-- `KECCAK_CELLS`. -/
def kcL : Label := ".Lanon.f689912efc3e"

/-- `KECCAK_CELLS[c]` (`KOp.cellOp`). -/
def kcOp (c : Nat) : Nat × Nat :=
  if c < 4 then (c, 0) else if c < 8 then (4, c - 4) else if c = 8 then (5, 0) else if c < 13 then (6, c - 9)
  else (7, c - 13)

def swKnown : List Write := [⟨1, 0, 1, .lit 1⟩, ⟨1, 1, 1, .lit 2⟩, ⟨1, 2, 1, .lit 13⟩]
def kcKnown : List Write :=
  (List.range 26).flatMap fun c => [⟨2, 16 * c, 8, .lit (kcOp c).1⟩, ⟨2, 16 * c + 8, 4, .lit (kcOp c).2⟩]
/-- `CELL_LANES` in region 1. -/
def lcKnown : List Write := LanesOfCells.cellKnown.map fun w => { w with r := 1 }

/-- The arm, `OutCells`' byte `b`. -/
def SK (b : Nat) : SState :=
  ((init [1752, 3, 416] [(.rsp, .ptr 0 8), (.r13, .lit b)] [(swL, 1), (kcL, 2)]).withKnownList swKnown).withKnownList
    kcKnown
/-- After read `i`. -/
def SR (i : Nat) : SState := init [1752] [(.rsp, .ptr 0 8), (.rbp, .lit (4 * i))]
/-- After `keccak_f`, `out_odd` `o`. -/
def SO (o : Nat) : SState :=
  ((init [1752, 832] [(.rsp, .ptr 0 8)] [(LanesOfCells.tL, 1)]).withKnownBytes 0 16 8 (.lit o)).withKnownList lcKnown
/-- The `put` loop's head at output cell `j`. -/
def SP (j : Nat) : SState := init [1752] [(.rsp, .ptr 0 8), (.r15, .lit (4 * j))]

sym_walk wK0 := run code jumps [734] 540 (SK 0)
sym_walk wK1 := run code jumps [734] 540 (SK 1)
sym_walk wK2 := run code jumps [734] 540 (SK 2)
/-- The registers a walk keeps. -/
def keepsK (S : SState) (l : List Reg64) : Bool := l.all fun q => S.reg q == some (.reg q)

/-- Operand `o` as the arm's registers hold it (`ArmAt`). -/
def offSym : Nat → Sym
  | 0 => .un .trunc .W32 (.reg .rax)
  | 1 => .un (.bytes 0 4) .W64 (.reg .r12)
  | 2 => .un (.bytes 4 4) .W64 (.reg .r12)
  | 3 => .un (.bytes 0 4) .W64 (.reg .rcx)
  | 4 => .un (.bytes 4 4) .W64 (.reg .rcx)
  | 5 => .un .trunc .W32 (.reg .rsi)
  | 6 => .un .trunc .W32 (.reg .rdi)
  | _ => .un .trunc .W32 (.reg .r8)

/-- Cell `c`'s address: `fp` (RBP) plus its operand plus its step. -/
def cellSym (c : Nat) : Sym :=
  .un .trunc .W32 (if (kcOp c).2 = 0 then .bin .add .W64 (.reg .rbp) (offSym (kcOp c).1)
    else .bin .add .W64 (.lit (kcOp c).2) (.bin .add .W64 (.reg .rbp) (offSym (kcOp c).1)))

/-- `OutCells::cells` of byte `b`. -/
def nOf (b : Nat) : Nat := if b = 0 then 1 else if b = 1 then 2 else 13

/-- `wK b`'s call: the fields spilled, `out_odd` at frame word 8, the cells' count at 16, the bytecode read at 48, the
cells at 960, `read(fp + cell 0)`. -/
def kLeaf (b : Nat) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752, 3, 416] &&
    writesWithin S [(0, 0, 8), (0, 16, 32), (0, 56, 64), (0, 460, 495), (0, 968, 1072)] &&
    loadSym S.mem 0 16 8 == .un (.zext .W8) .W32 (.reg .rdx) && loadSym S.mem 0 24 8 == .lit (13 + nOf b) &&
    loadSym S.mem 0 56 8 == .reg .r11 &&
    ((List.range (13 + nOf b)).all fun c => loadSym S.mem 0 (968 + 4 * c) 4 == cellSym c) &&
    S.reg .rsi == some (cellSym 0) && S.reg .rdi == some (.ptr 0 280) && S.reg .rbp == some (.lit 0) &&
    S.reg .r12 == some (.ptr 0 280) && S.reg .rbx == some (.lit (nOf b)) && keepsK S [.r14, .r15]

/-- `wR i`'s call: read `i`'s word at 1480, `read(cell i + 1)`. -/
def rLeaf (i : Nat) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] &&
    writesWithin S [(0, 0, 8), (0, 1488 + 16 * i, 1504 + 16 * i)] &&
    loadSym S.mem 0 (1488 + 16 * i) 8 == .reg .rax && loadSym S.mem 0 (1496 + 16 * i) 8 == .reg .rdx &&
    S.reg .rsi == some (.load 0 (972 + 4 * i) 4) && S.reg .rdi == some (.reg .r12) &&
    S.reg .rbp == some (.lit (4 * (i + 1))) && keepsK S [.rbx, .r12, .r14, .r15]

/-- `wR12`'s call: the last word at 1672, the thirteen words copied to 64, `memcpy(1072, 64, 208)`. -/
def r12Leaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] &&
    writesWithin S [(0, 0, 8), (0, 72, 280), (0, 1680, 1696)] &&
    ((List.range 12).all fun c => loadSym S.mem 0 (72 + 16 * c) 8 == .load 0 (1488 + 16 * c) 8 &&
      loadSym S.mem 0 (80 + 16 * c) 8 == .load 0 (1496 + 16 * c) 8) &&
    loadSym S.mem 0 264 8 == .reg .rax && loadSym S.mem 0 272 8 == .reg .rdx &&
    S.reg .rdi == some (.ptr 0 1080) && S.reg .rsi == some (.ptr 0 72) && S.reg .rdx == some (.lit 208) &&
    S.reg .r12 == some (.ptr 0 1080) && keepsK S [.rbx, .r14, .r15]

/-- `wL`'s call: `lanes_of_cells(1280, in_odd, 1072)`. -/
def lLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] && writesWithin S [(0, 0, 8)] &&
    S.reg .rsi == some (.un (.zext .W8) .W32 (.reg .r15)) && S.reg .rdi == some (.ptr 0 1288) &&
    S.reg .rdx == some (.reg .r12) && S.reg .r13 == some (.ptr 0 1288) && keepsK S [.rbx, .r12, .r14, .r15]

/-- `wF`'s call: `keccak_f(1280)`. -/
def fLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] && writesWithin S [(0, 0, 8)] &&
    S.reg .rdi == some (.reg .r13) && keepsK S [.rbx, .r12, .r13, .r14, .r15]

/-- A lane of the permuted state, or zero. -/
def lSym : Option Nat → Sym
  | some l => .load 0 (1288 + 8 * l) 8
  | none => .lit 0

/-- `wO o`'s call: the output cells at 64 in layout `o`, `memcpy(1072, 64, 208)`. -/
def oLeaf (o : Nat) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752, 832] && writesWithin S [(0, 0, 8), (0, 72, 280)] &&
    ((List.range 13).all fun c =>
      loadSym S.mem 0 (72 + 16 * c) 8 == lSym ((LanesOfCells.cellLanes (o == 1)).getD c (none, none)).1 &&
      loadSym S.mem 0 (80 + 16 * c) 8 == lSym ((LanesOfCells.cellLanes (o == 1)).getD c (none, none)).2) &&
    S.reg .rdi == some (.ptr 0 1080) && S.reg .rsi == some (.ptr 0 72) && S.reg .rdx == some (.lit 208) &&
    keepsK S [.rbx, .r12, .r13, .r14, .r15]

/-- `wP`: the head, RBX `4 n`, R15 zero. -/
def pLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.regions == [1752] && S.mem.isEmpty &&
    S.reg .rbx == some (.bin .shl .W32 (.reg .rbx) (.lit 2)) && S.reg .r15 == some (.lit 0) &&
    keepsK S [.r12, .r13, .r14]

/-- `wH j`: to the counts (724) when RBX is `4 j`, else `put(cell 13 + j, output j)`. -/
def hLeaf (j : Nat) (S0 S1 : SState) : Bool :=
  S0.reg .rsp == some (.ptr 0 8) && S0.regions == [1752] && writesWithin S0 [] && keepsK S0 [.r14] &&
    S1.reg .rsp == some (.ptr 0 0) && S1.regions == [1752] && writesWithin S1 [(0, 0, 8)] &&
    S1.reg .rsi == some (.load 0 (1020 + 4 * j) 4) && S1.reg .rdi == some (.ptr 0 280) &&
    S1.reg .rdx == some (.load 0 (1080 + 16 * j) 8) && S1.reg .rcx == some (.load 0 (1088 + 16 * j) 8) &&
    S1.reg .r15 == some (.lit (4 * j)) && keepsK S1 [.rbx, .r14]

/-- `wB`'s call: `bump_access_counts(&mem, 960, n, 520)`. -/
def bLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] && writesWithin S [(0, 0, 8)] &&
    S.reg .rsi == some (.ptr 0 968) && S.reg .rdi == some (.ptr 0 280) && S.reg .rdx == some (.load 0 24 8) &&
    S.reg .rcx == some (.ptr 0 528) && keepsK S [.r14]

/-- `wH j`'s branch: the counts when RBX is `4 j`. -/
def hCond (j : Nat) : SBool := .cmp .eq .W64 (.reg .rbx) (.lit (4 * j))

/-- `wQ`: back to the head, R15 four more. -/
def qLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.regions == [1752] && S.mem.isEmpty &&
    S.reg .r15 == some (.bin .add .W64 (.lit 4) (.reg .r15)) && keepsK S [.rbx, .r12, .r13, .r14]

/-- `wE`: the row, table 5, its 26 counts. -/
def eLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.regions == [1752] && S.mem.isEmpty && S.reg .rax == some (.ptr 0 624) &&
    S.reg .r15 == some (.ptr 0 636) && S.reg .rbx == some (.lit 5) &&
    S.reg .rbp == some (.un .trunc .W32 (.reg .r14)) && keepsK S [.r14]

/-- `CELL_LANES`' lanes are below 25. -/
theorem lanes_lt : ([false, true].all fun b => (LanesOfCells.cellLanes b).all fun p =>
    p.1.all (· < 25) && p.2.all (· < 25)) = true ∧ (LanesOfCells.cellLanes false).length = 13 ∧
    (LanesOfCells.cellLanes true).length = 13 := by
  decide +kernel

end

end X86.Pilot.ExecScalarsKW
