module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.New_call_d408634f
public import X86.Code.F.Leaves_4f5325c5
public meta import X86.Code.F.New_call_d408634f
public meta import X86.Sym

/-!
# Walks of `build_leaves`' pool task

Region 0 is the stack: 360 bytes from `leaves`' return slot (RSP 352 below the entry's) up to the end of the return
address (the columns at 16, `hi` at 24, the output's base at 32, `leaves`' output at 40 to 168, the lanes at 176 to
304, the pushes at 304 to 352). Cuts: the row head (20), the two searches' heads (31, 81), their last steps (46, 100),
the dispatches (54, 108), the lane head (68). The lane walks (`wL j`, `wC j`) are one per lane `j`, R15 the literal
`j`, decided together (`wL_some`, `wC_some`).
-/

namespace X86.Pilot.NC18Walks

open X86.Sym X86.Code.F.New_call_d408634f

@[expose] public section

/-- `stable_lean_vm_core::leaf::Formula::leaves`. -/
def leavesL : Label := X86.Code.F.Leaves_4f5325c5.sym

def cuts : List Nat := [20, 31, 46, 54, 68, 81, 100, 108]

/-- The first search's probe, its last step's element, the dispatch's (two terms). -/
def midS : Sym :=
  .bin .add .W64 (.reg .rsi)
    (.bin .shl .W64 (.bin .add .W64 (.bin .shr .W64 (.reg .rdx) (.lit 1)) (.reg .rcx)) (.lit 6))
def baseS : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .rcx) (.lit 6))
def base2S : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .rcx) (.lit 6)) (.reg .rsi)
/-- The second search's probe and element. -/
def mid2S : Sym :=
  .bin .add .W64 (.reg .rax)
    (.bin .shl .W64 (.bin .add .W64 (.bin .shr .W64 (.reg .rsi) (.lit 1)) (.reg .rdx)) (.lit 6))
def b2S : Sym := .bin .add .W64 (.reg .rax) (.bin .shl .W64 (.reg .rdx) (.lit 6))
/-- The output's row `R14`. -/
def rowS : Sym := .bin .add .W64 (.load 0 32 8) (.bin .shl .W64 (.reg .r14) (.lit 7))

/-- The entry: the stack, the closure (1). -/
def SA : SState := init [360, 40] [(.rsp, .ptr 0 352), (.rdi, .ptr 1 0)]
/-- The row head: the stack, `at`'s word (1), the formulas' header (2). -/
def SR : SState := (init [360, 8, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withAlias (.load 1 0 8) 2 0
/-- A search step, the last step, the dispatch: the stack, the formula (1). -/
def S31 : SState := (init [360, 64] [(.rsp, .ptr 0 8)]).withAlias midS 1 0
def S46 : SState := (init [360, 64] [(.rsp, .ptr 0 8)]).withAlias baseS 1 0
def S54 : SState := ((init [360, 64] [(.rsp, .ptr 0 8)]).withAlias baseS 1 0).withAlias base2S 1 0
/-- Back from the row's call: the stack, the row (1). -/
def S65 : SState := (init [360, 128] [(.rsp, .ptr 0 8)]).withAlias rowS 1 0
/-- Lane `j`'s head: the stack, `at`'s word (1), the header (2), `len` (3), the row (4). -/
def SL (j : Nat) : SState :=
  ((init [360, 8, 24, 8, 128] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.r13, .ptr 3 0), (.r15, .lit j)]).withAlias
    (.load 1 0 8) 2 0).withAlias rowS 4 0
def S81 : SState := (init [360, 64] [(.rsp, .ptr 0 8)]).withAlias mid2S 1 0
def S100 : SState := (init [360, 64] [(.rsp, .ptr 0 8)]).withAlias b2S 1 0
def S108 : SState := (init [360, 64] [(.rsp, .ptr 0 8)]).withAlias b2S 1 0
/-- Back from lane `j`'s call: the stack, the row (1). -/
def SC (j : Nat) : SState := (init [360, 128] [(.rsp, .ptr 0 8), (.r15, .lit j)]).withAlias rowS 1 0

sym_walk wA := run code jumps cuts 0 SA
sym_walk wR := run code jumps cuts 20 SR
sym_walk wS := run code jumps cuts 31 S31
sym_walk wF := run code jumps cuts 46 S46
sym_walk wG := run code jumps cuts 54 S54
sym_walk wB := run code jumps cuts 65 S65
sym_walk wS2 := run code jumps cuts 81 S81
sym_walk wF2 := run code jumps cuts 100 S100
sym_walk wG2 := run code jumps cuts 108 S108

def wL (j : Nat) : Option (List Leaf) := run code jumps cuts 68 (SL j)
def wC (j : Nat) : Option (List Leaf) := run code jumps cuts 116 (SC j)

def regsAre (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p => S.reg p.1 == some p.2
def memIs (S : SState) (r : Nat) (l : List (Nat × Sym)) : Bool := l.all fun p => loadSym S.mem r p.1 8 == p.2
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pushes' slots. -/
def pushL : List (Reg64 × Nat) := [(.rbx, 304), (.r12, 312), (.r13, 320), (.r14, 328), (.r15, 336), (.rbp, 344)]

def k1 : Sym := .bin .add .W64 (.reg .r14) (.lit 1)
def eightK : Sym := .bin .mul .W64 (.reg .r14) (.lit 8)

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 360) && csOk wA.S0 && writesWithin wA.S0 [(0, 304, 352)] &&
    wA.S0.regions == [360, 40] &&
    regsAre wA.S1 [(.rbx, .load 1 0 8), (.rsp, .ptr 0 8), (.r12, .load 1 16 8), (.r13, .load 1 24 8),
      (.r14, .reg .rsi), (.r15, .reg .rdx)] && keeps wA.S1 [.rbp] &&
    memIs wA.S1 0 [(16, .load 1 8 8), (24, .reg .rdx), (32, .load 1 32 8)] &&
    pushL.all (fun p => loadSym wA.S1.mem 0 p.2 8 == .reg p.1) && writesWithin wA.S1 [(0, 16, 40), (0, 304, 352)] &&
    wA.S1.regions == [360, 40]) = true := by decide +kernel

theorem wA_r352 : (loadSym wA.S1.mem 0 352 8 == .load 0 352 8) = true := by decide +kernel

theorem wR_ok : (regsAre wR.S0 [(.rax, .load 2 16 8), (.rcx, .lit 0), (.rsi, .load 2 8 8), (.rbp, eightK),
      (.rsp, .ptr 0 8)] && wR.S0.reg .rbx == some (.ptr 1 0) && keeps wR.S0 [.r12, .r13, .r14, .r15] &&
    wR.S0.mem == [] &&
    regsAre wR.S2 [(.rax, .load 2 16 8), (.rcx, .lit 0), (.rdx, .load 2 16 8), (.rsi, .load 2 8 8), (.rbp, eightK),
      (.rsp, .ptr 0 8)] && wR.S2.reg .rbx == some (.ptr 1 0) && keeps wR.S2 [.r12, .r13, .r14, .r15] &&
    wR.S2.mem == []) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rax, .rsi, .rbp, .rbx, .r12, .r13, .r14, .r15] && wS.S0.reg .rsp == some (.ptr 0 8) &&
    wS.S0.mem == []) = true := by decide +kernel

theorem wF_ok : (keeps wF.S0 [.rax, .rsi, .rbp, .rbx, .r12, .r13, .r14, .r15] && wF.S0.reg .rsp == some (.ptr 0 8) &&
    wF.S0.mem == []) = true := by decide +kernel

theorem wG_ok : (keeps wG.S0 [.rsi, .rbp, .rbx, .r12, .r13, .r14] && wG.S0.reg .rsp == some (.ptr 0 8) &&
    wG.S0.reg .r15 == some (.lit 0) && wG.S0.mem == [] &&
    regsAre wG.S1 [(.rcx, .reg .r12), (.rdx, .load 0 16 8), (.rdi, .ptr 0 40), (.rsp, .ptr 0 0),
      (.r8, .bin .sub .W64 (.reg .rbp) (.load 1 24 8))] && keeps wG.S1 [.rbx, .r12, .r13, .r14, .r15] &&
    writesWithin wG.S1 [(0, 0, 8)]) = true := by decide +kernel

/-- The row from words `src`. -/
def rowOk (S : SState) (r : Nat) (src : Nat → Sym) : Bool :=
  (List.range 16).all fun i => loadSym S.mem r (8 * i) 8 == src i

theorem wB_ok : (regsAre wB.S0 [(.r14, k1), (.rsp, .ptr 0 8)] && keeps wB.S0 [.rbx, .r12, .r13, .r15] &&
    rowOk wB.S0 1 (fun i => .load 0 (40 + 8 * i) 8) && writesWithin wB.S0 [(1, 0, 128)] &&
    wB.S0.regions == [360, 128] &&
    wB.S1.reg .rsp == some (.ptr 0 360) && popsOk wB.S1 0 pushL &&
    rowOk wB.S1 1 (fun i => .load 0 (40 + 8 * i) 8) && writesWithin wB.S1 [(1, 0, 128)] &&
    wB.S1.regions == [360, 128]) = true := by decide +kernel

theorem wS2_ok : (keeps wS2.S0 [.rax, .rcx, .r8, .rbp, .rbx, .r12, .r13, .r14, .r15] &&
    wS2.S0.reg .rsp == some (.ptr 0 8) && wS2.S0.mem == []) = true := by decide +kernel

theorem wF2_ok : (keeps wF2.S0 [.rax, .rcx, .r8, .rbp, .rbx, .r12, .r13, .r14, .r15] &&
    wF2.S0.reg .rsp == some (.ptr 0 8) && wF2.S0.mem == []) = true := by decide +kernel

theorem wG2_ok : (regsAre wG2.S0 [(.rcx, .reg .r12), (.rdx, .load 0 16 8), (.rsi, b2S), (.rdi, .ptr 0 40),
      (.rsp, .ptr 0 0), (.r8, .bin .sub .W64 (.reg .r8) (.load 1 24 8))] &&
    keeps wG2.S0 [.rbp, .rbx, .r12, .r13, .r14, .r15] && writesWithin wG2.S0 [(0, 0, 8)]) = true := by decide +kernel

/-- The searches' new bases and sizes, the last steps' indices. -/
def gtS (x y : Sym) : SBool := .and (.not (.cmp .ult .W64 x y)) (.not (.cmp .eq .W64 x y))
def szS : Sym := .bin .sub .W64 (.reg .rdx) (.bin .shr .W64 (.reg .rdx) (.lit 1))
def nbS : Sym :=
  .ite (gtS (.load 1 24 8) (.reg .rbp)) (.reg .rcx) (.bin .add .W64 (.bin .shr .W64 (.reg .rdx) (.lit 1)) (.reg .rcx))
def lastS : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.reg .rbp) (.load 1 24 8)) (.lit 1) (.lit 0))) (.lit 1)
def sz2S : Sym := .bin .sub .W64 (.reg .rsi) (.bin .shr .W64 (.reg .rsi) (.lit 1))
def nb2S : Sym :=
  .ite (gtS (.load 1 24 8) (.reg .r8)) (.reg .rdx) (.bin .add .W64 (.bin .shr .W64 (.reg .rsi) (.lit 1)) (.reg .rdx))
def last2S : Sym := .bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rdx) (.lit 18446744073709551615))
  (.ite (.cmp .ult .W64 (.reg .r8) (.load 1 24 8)) (.lit 1) (.lit 0))) (.lit 1)

theorem wS_regs : (wS.S0.reg .rcx == some nbS && wS.S0.reg .rdx == some szS) = true := by decide +kernel
theorem wF_regs : (wF.S0.reg .rcx == some lastS) = true := by decide +kernel
theorem wG_rsi : (wG.S1.reg .rsi == some base2S) = true := by decide +kernel
theorem wS2_regs : (wS2.S0.reg .rdx == some nb2S && wS2.S0.reg .rsi == some sz2S) = true := by decide +kernel
theorem wF2_regs : (wF2.S0.reg .rdx == some last2S) = true := by decide +kernel

/-! ## The lanes -/

/-- `ONE`'s word `c`; the call's word `c`. -/
def oneS (c : Nat) : Sym := .lit (if c = 0 then 1 else 0)
def callS (c : Nat) : Sym := .load 0 (40 + 8 * c) 8
/-- The row from the slots, lane 7's words `v`. -/
def lanesRow (v : Nat → Sym) (i : Nat) : Sym := if i < 14 then .load 0 (176 + 8 * i) 8 else v (i - 14)

/-- The registers a lane walk keeps, from `SL` (`at`'s word and `len` as regions) or `SC`. -/
def keptL : List (Reg64 × Sym) := [(.rbp, .reg .rbp), (.rbx, .ptr 1 0), (.r12, .reg .r12), (.r13, .ptr 3 0),
  (.r14, .reg .r14)]
def keptC : List (Reg64 × Sym) := [(.rbp, .reg .rbp), (.rbx, .reg .rbx), (.r12, .reg .r12), (.r13, .reg .r13),
  (.r14, .reg .r14)]

/-- Lane `j`'s index `8r + j`; `len` passed; the row's end. -/
def laneZ (j : Nat) : Sym := if j = 0 then .reg .rbp else .bin .add .W64 (.lit j) (.reg .rbp)
def pastS (j : Nat) : SBool := .not (.cmp .ult .W64 (laneZ j) (.load 3 0 8))
def endS (y : Sym) : SBool := .not (.cmp .eq .W64 k1 y)
def oneF : SBool := .cmp .eq .W64 (.load 2 16 8) (.lit 1)
def zeroF : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 16 8) (.load 2 16 8)) (.lit 0)

/-- Lane `j`'s value stored (`v`), back to the head with `j + 1`. -/
def nextOk (cs : List (SBool × Bool)) (ks : List (Reg64 × Sym)) (j : Nat) (v : Nat → Sym) (lf : Leaf) : Bool :=
  lf.conds == cs && lf.stop == .at 68 && lf.S.regions[0]? == some 360 &&
    regsAre lf.S [(.rsp, .ptr 0 8), (.r15, .lit (j + 1))] && regsAre lf.S ks &&
    memIs lf.S 0 [(176 + 16 * j, v 0), (184 + 16 * j, v 1)] && writesWithin lf.S [(0, 176 + 16 * j, 192 + 16 * j)]

/-- Lane 7's value stored and the row out: to the next row's head, region `r` the row. -/
def rowNext (cs : List (SBool × Bool)) (ks : List (Reg64 × Sym)) (r : Nat) (v : Nat → Sym) (lf : Leaf) : Bool :=
  lf.conds == cs && lf.stop == .at 20 && lf.S.regions[0]? == some 360 && lf.S.regions[r]? == some 128 &&
    regsAre lf.S [(.rsp, .ptr 0 8), (.r14, k1), (.r15, .load 0 24 8)] && regsAre lf.S (ks.take 4).tail &&
    rowOk lf.S r (lanesRow v) && writesWithin lf.S [(0, 40, 168), (0, 288, 304), (r, 0, 128)]

/-- Lane 7's value stored and the row out: the return. -/
def rowRet (cs : List (SBool × Bool)) (r : Nat) (v : Nat → Sym) (lf : Leaf) : Bool :=
  lf.conds == cs && lf.stop == .ret (.load 0 352 8) && lf.S.regions[r]? == some 128 &&
    lf.S.reg .rsp == some (.ptr 0 360) && popsOk lf.S 0 pushL && rowOk lf.S r (lanesRow v) &&
    writesWithin lf.S [(0, 40, 168), (0, 288, 304), (r, 0, 128)]

/-- The search's start: one formula (to 100), none (a trap), more (to 81). -/
def srch (j : Nat) (l1 l2 l3 : Leaf) : Bool :=
  l1.conds == [(oneF, true), (pastS j, false)] && l2.conds == [(zeroF, true), (oneF, false), (pastS j, false)] &&
  l3.conds == [(zeroF, false), (oneF, false), (pastS j, false)] && l1.stop == .at 100 &&
    regsAre l1.S [(.rax, .load 2 8 8), (.rcx, .load 2 16 8), (.rdx, .lit 0), (.rsp, .ptr 0 8), (.r8, laneZ j),
      (.r15, .lit j)] &&
    regsAre l1.S keptL && l1.S.mem == [] &&
    l2.stop == .stuck 161 &&
    l3.stop == .at 81 && regsAre l3.S [(.rax, .load 2 8 8), (.rcx, .load 2 16 8), (.rdx, .lit 0),
      (.rsi, .load 2 16 8), (.rsp, .ptr 0 8), (.r8, laneZ j), (.r15, .lit j)] && regsAre l3.S keptL && l3.S.mem == []

/-- Lane `j`'s head walk: past `len` its slot `ONE` (and, for lane 7, the row out), else the search started. -/
def wLOk (j : Nat) : Bool :=
  match wL j with
  | some [l0, l1, l2, l3] => j < 7 && nextOk [(pastS j, true)] keptL j oneS l0 && srch j l1 l2 l3
  | some [l0, l0', l1, l2, l3] => j == 7 && rowNext [(endS (.load 0 24 8), true), (pastS 7, true)] keptL 4 oneS l0 &&
    rowRet [(endS (.load 0 24 8), false), (pastS 7, true)] 4 oneS l0' && srch j l1 l2 l3
  | _ => false

/-- Back from lane `j`'s call: its slot the call's leaf (and, for lane 7, the row out). -/
def wCOk (j : Nat) : Bool :=
  match wC j with
  | some [l0] => j < 7 && nextOk [] keptC j callS l0
  | some [l0, l0'] => j == 7 && rowNext [(endS (.load 0 24 8), true)] keptC 1 callS l0 &&
    rowRet [(endS (.load 0 24 8), false)] 1 callS l0'
  | _ => false

theorem wL_ok : ∀ j < 8, wLOk j = true := by decide +kernel
theorem wC_ok : ∀ j < 8, wCOk j = true := by decide +kernel

end

end X86.Pilot.NC18Walks
