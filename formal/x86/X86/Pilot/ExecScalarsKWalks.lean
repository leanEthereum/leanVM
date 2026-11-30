module

public import X86.Pilot.ExecScalarsXorWalks
public import X86.Pilot.LanesOfCells
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars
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

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- `OutCells::cells`' table. -/
def swL : Label := ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu7execute15execute_scalars"
/-- `KECCAK_CELLS`. -/
def kcL : Label := ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.34"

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
sym_walk wR0 := run code jumps [] 583 (SR 0)
sym_walk wR1 := run code jumps [] 583 (SR 1)
sym_walk wR2 := run code jumps [] 583 (SR 2)
sym_walk wR3 := run code jumps [] 583 (SR 3)
sym_walk wR4 := run code jumps [] 583 (SR 4)
sym_walk wR5 := run code jumps [] 583 (SR 5)
sym_walk wR6 := run code jumps [] 583 (SR 6)
sym_walk wR7 := run code jumps [] 583 (SR 7)
sym_walk wR8 := run code jumps [] 583 (SR 8)
sym_walk wR9 := run code jumps [] 583 (SR 9)
sym_walk wR10 := run code jumps [] 583 (SR 10)
sym_walk wR11 := run code jumps [] 583 (SR 11)
sym_walk wR12 := run code jumps [] 583 (SR 12)
sym_walk wL := run code jumps [] 600 ExecScalarsXor.SF
sym_walk wF := run code jumps [] 605 ExecScalarsXor.SF
sym_walk wO0 := run code jumps [] 607 (SO 0)
sym_walk wO1 := run code jumps [] 607 (SO 1)
sym_walk wP := run code jumps [645] 643 ExecScalarsXor.SF
sym_walk wH0 := run code jumps [724] 645 (SP 0)
sym_walk wH1 := run code jumps [724] 645 (SP 1)
sym_walk wH2 := run code jumps [724] 645 (SP 2)
sym_walk wH3 := run code jumps [724] 645 (SP 3)
sym_walk wH4 := run code jumps [724] 645 (SP 4)
sym_walk wH5 := run code jumps [724] 645 (SP 5)
sym_walk wH6 := run code jumps [724] 645 (SP 6)
sym_walk wH7 := run code jumps [724] 645 (SP 7)
sym_walk wH8 := run code jumps [724] 645 (SP 8)
sym_walk wH9 := run code jumps [724] 645 (SP 9)
sym_walk wH10 := run code jumps [724] 645 (SP 10)
sym_walk wH11 := run code jumps [724] 645 (SP 11)
sym_walk wH12 := run code jumps [724] 645 (SP 12)
sym_walk wH13 := run code jumps [724] 645 (SP 13)
sym_walk wB := run code jumps [] 724 ExecScalarsXor.SF
sym_walk wQ := run code jumps [645, 815] 653 ExecScalarsXor.SF
sym_walk wE := run code jumps [869] 730 ExecScalarsXor.SF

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

theorem wK_f : kLeaf 0 wK0.S28 = true ∧ kLeaf 1 wK1.S30 = true ∧ kLeaf 2 wK2.S52 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- `wR i`'s call: read `i`'s word at 1480, `read(cell i + 1)`. -/
def rLeaf (i : Nat) (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] &&
    writesWithin S [(0, 0, 8), (0, 1488 + 16 * i, 1504 + 16 * i)] &&
    loadSym S.mem 0 (1488 + 16 * i) 8 == .reg .rax && loadSym S.mem 0 (1496 + 16 * i) 8 == .reg .rdx &&
    S.reg .rsi == some (.load 0 (972 + 4 * i) 4) && S.reg .rdi == some (.reg .r12) &&
    S.reg .rbp == some (.lit (4 * (i + 1))) && keepsK S [.rbx, .r12, .r14, .r15]

theorem wR_f : rLeaf 0 wR0.S0 = true ∧ rLeaf 1 wR1.S0 = true ∧ rLeaf 2 wR2.S0 = true ∧ rLeaf 3 wR3.S0 = true ∧
    rLeaf 4 wR4.S0 = true ∧ rLeaf 5 wR5.S0 = true ∧ rLeaf 6 wR6.S0 = true ∧ rLeaf 7 wR7.S0 = true ∧
    rLeaf 8 wR8.S0 = true ∧ rLeaf 9 wR9.S0 = true ∧ rLeaf 10 wR10.S0 = true ∧ rLeaf 11 wR11.S0 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `wR12`'s call: the last word at 1672, the thirteen words copied to 64, `memcpy(1072, 64, 208)`. -/
def r12Leaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] &&
    writesWithin S [(0, 0, 8), (0, 72, 280), (0, 1680, 1696)] &&
    ((List.range 12).all fun c => loadSym S.mem 0 (72 + 16 * c) 8 == .load 0 (1488 + 16 * c) 8 &&
      loadSym S.mem 0 (80 + 16 * c) 8 == .load 0 (1496 + 16 * c) 8) &&
    loadSym S.mem 0 264 8 == .reg .rax && loadSym S.mem 0 272 8 == .reg .rdx &&
    S.reg .rdi == some (.ptr 0 1080) && S.reg .rsi == some (.ptr 0 72) && S.reg .rdx == some (.lit 208) &&
    S.reg .r12 == some (.ptr 0 1080) && keepsK S [.rbx, .r14, .r15]

theorem wR12_f : r12Leaf wR12.S0 = true := by decide +kernel

/-- `wL`'s call: `lanes_of_cells(1280, in_odd, 1072)`. -/
def lLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] && writesWithin S [(0, 0, 8)] &&
    S.reg .rsi == some (.un (.zext .W8) .W32 (.reg .r15)) && S.reg .rdi == some (.ptr 0 1288) &&
    S.reg .rdx == some (.reg .r12) && S.reg .r13 == some (.ptr 0 1288) && keepsK S [.rbx, .r12, .r14, .r15]

theorem wL_f : lLeaf wL.S0 = true := by decide +kernel

/-- `wF`'s call: `keccak_f(1280)`. -/
def fLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 0) && S.regions == [1752] && writesWithin S [(0, 0, 8)] &&
    S.reg .rdi == some (.reg .r13) && keepsK S [.rbx, .r12, .r13, .r14, .r15]

theorem wF_f : fLeaf wF.S0 = true := by decide +kernel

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

theorem wO_f : oLeaf 0 wO0.S0 = true ∧ oLeaf 1 wO1.S0 = true := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- `wP`: the head, RBX `4 n`, R15 zero. -/
def pLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.regions == [1752] && S.mem.isEmpty &&
    S.reg .rbx == some (.bin .shl .W32 (.reg .rbx) (.lit 2)) && S.reg .r15 == some (.lit 0) &&
    keepsK S [.r12, .r13, .r14]

theorem wP_f : pLeaf wP.S0 = true := by decide +kernel
theorem wP_w : writesWithin wP.S0 [] = true := by decide +kernel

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

theorem wB_f : bLeaf wB.S0 = true := by decide +kernel

/-- `wH j`'s branch: the counts when RBX is `4 j`. -/
def hCond (j : Nat) : SBool := .cmp .eq .W64 (.reg .rbx) (.lit (4 * j))

theorem wH_f : hLeaf 0 wH0.S0 wH0.S1 = true ∧ hLeaf 1 wH1.S0 wH1.S1 = true ∧ hLeaf 2 wH2.S0 wH2.S1 = true ∧
    hLeaf 3 wH3.S0 wH3.S1 = true ∧ hLeaf 4 wH4.S0 wH4.S1 = true ∧ hLeaf 5 wH5.S0 wH5.S1 = true ∧
    hLeaf 6 wH6.S0 wH6.S1 = true ∧ hLeaf 7 wH7.S0 wH7.S1 = true ∧ hLeaf 8 wH8.S0 wH8.S1 = true ∧
    hLeaf 9 wH9.S0 wH9.S1 = true ∧ hLeaf 10 wH10.S0 wH10.S1 = true ∧ hLeaf 11 wH11.S0 wH11.S1 = true ∧
    hLeaf 12 wH12.S0 wH12.S1 = true ∧ hLeaf 13 wH13.S0 wH13.S1 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- `wQ`: back to the head, R15 four more. -/
def qLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.regions == [1752] && S.mem.isEmpty &&
    S.reg .r15 == some (.bin .add .W64 (.lit 4) (.reg .r15)) && keepsK S [.rbx, .r12, .r13, .r14]

theorem wQ_f : qLeaf wQ.S0 = true := by decide +kernel
theorem wQ_w : writesWithin wQ.S0 [] = true := by decide +kernel

/-- `wE`: the row, table 5, its 26 counts. -/
def eLeaf (S : SState) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.regions == [1752] && S.mem.isEmpty && S.reg .rax == some (.ptr 0 624) &&
    S.reg .r15 == some (.ptr 0 636) && S.reg .rbx == some (.lit 5) &&
    S.reg .rbp == some (.un .trunc .W32 (.reg .r14)) && keepsK S [.r14]

theorem wE_f : eLeaf wE.S0 = true := by decide +kernel
theorem wE_w : writesWithin wE.S0 [] = true := by decide +kernel

/-- `CELL_LANES`' lanes are below 25. -/
theorem lanes_lt : ([false, true].all fun b => (LanesOfCells.cellLanes b).all fun p =>
    p.1.all (· < 25) && p.2.all (· < 25)) = true ∧ (LanesOfCells.cellLanes false).length = 13 ∧
    (LanesOfCells.cellLanes true).length = 13 := by
  decide +kernel

end

end X86.Pilot.ExecScalarsKW
