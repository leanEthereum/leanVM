module

public import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Pilot.ExecScalarsXorWalks
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Spec.Kit

/-!
# `cpu::execute::execute_scalars`: the link's walks

`Mem::link(a2, a3)`, inlined (927 to 999), a loop of two turns over the pairs `(a2, a3)`, `(a3, a2)` at frame offsets
80 to 96, RBX and RAX the turn. Region 0 is the frame from its return slot (`ExecScalarsXor.SF`). `wL0` (927): the
pairs, `a2` at frame word 16, to the turn's head (935). `wT0`, `wT1` (935, turn 0 and 1): `Mem::at(x)` (back at 941).
`wA` (941, the cell region 1 at RAX): its state byte `1` if it was `0`, to 944. `wB` (944): `get_or_insert(x, n)`
(back at 950). `wC` (950): a new chain (958), full (`grow_one`, back at 958), or an old one (963). `wD` (958, the slot
region 1): the chain pushed, to 963. `wE` (963): the edges full (`grow_one`, back at 969) or not (969). `wF` (969,
the edge's slot region 1, the chain's region 2): the edge pushed, the chain's bound (228) and its last edge: none
(989) or one past the edges (228) or not (986). `wG` (989, the chain region 1): its head and tail; `wH` (986, the
chain region 1, its last edge region 2): that edge's next and the tail; both to the next turn (935) or out (851).
-/

namespace X86.Pilot.ExecScalarsLink

open X86 X86.Sym X86.Code.F.Execute_execute_scalars

@[expose] public section

/-- The turn's head, RAX and RBX the turn. -/
def ST (j : Nat) : SState := init [1752] [(.rsp, .ptr 0 8), (.rax, .lit j), (.rbx, .lit j)]

/-- The cell at RAX. -/
def SA : SState := (init [1752, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0

/-- The chains' slot at their length (R12). -/
def SD : SState := (init [1752, 8] [(.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.load 0 344 8) (.bin .mul .W64 (.reg .r12) (.lit 8))) 1 0

/-- The edges' slot at their length (R12), the chain at EBP. -/
def SE : SState := ((init [1752, 8, 8] [(.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.load 0 368 8) (.bin .mul .W64 (.reg .r12) (.lit 8))) 1 0).withAlias
  (.bin .add .W64 (.load 0 344 8) (.bin .mul .W64 (.un .trunc .W32 (.reg .rbp)) (.lit 8))) 2 0

/-- The chain at RCX, RAX. -/
def SG : SState := (init [1752, 8] [(.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 8))) 1 0

/-- The chain at RCX, RAX, its last edge at RDX. -/
def SH : SState := ((init [1752, 8, 8] [(.rsp, .ptr 0 8)]).withAlias
  (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .rax) (.lit 8))) 1 0).withAlias
  (.bin .add .W64 (.load 0 368 8) (.bin .mul .W64 (.reg .rdx) (.lit 8))) 2 0

sym_walk wL0 := run code jumps [935] 927 ExecScalarsXor.SF
sym_walk wT0 := run code jumps [] 935 (ST 0)
sym_walk wT1 := run code jumps [] 935 (ST 1)
sym_walk wA := run code jumps [944] 941 SA
sym_walk wB := run code jumps [] 944 ExecScalarsXor.SF
sym_walk wC := run code jumps [958, 963] 950 ExecScalarsXor.SF
sym_walk wD := run code jumps [963] 958 SD
sym_walk wE := run code jumps [969] 963 ExecScalarsXor.SF
sym_walk wF := run code jumps [986, 989] 969 SE
sym_walk wG := run code jumps [935, 851] 989 SG
sym_walk wH := run code jumps [935, 851] 986 SH

/-- The registers a walk keeps. -/
def keeps (S : SState) (l : List Reg64) : Bool := l.all fun q => S.reg q == some (.reg q)

theorem wL0_f : (wL0.S0.reg .rsp == some (.ptr 0 8) && wL0.S0.regions == [1752] &&
    writesWithin wL0.S0 [(0, 24, 32), (0, 88, 104)] && loadSym wL0.S0.mem 0 24 8 == .reg .r12 &&
    loadSym wL0.S0.mem 0 88 4 == .un .trunc .W32 (.reg .r12) &&
    loadSym wL0.S0.mem 0 92 4 == .un .trunc .W32 (.reg .rbx) &&
    loadSym wL0.S0.mem 0 96 4 == .un .trunc .W32 (.reg .rbx) &&
    loadSym wL0.S0.mem 0 100 4 == .un .trunc .W32 (.reg .r12) &&
    wL0.S0.reg .rax == some (.lit 0) && wL0.S0.reg .rbx == some (.lit 0) &&
    keeps wL0.S0 [.rbp, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

theorem wT0_f : (wT0.S0.reg .rsp == some (.ptr 0 0) && wT0.S0.regions == [1752] &&
    writesWithin wT0.S0 [(0, 0, 8)] && wT0.S0.reg .rdi == some (.reg .rbp) &&
    wT0.S0.reg .rsi == some (.load 0 88 4) && wT0.S0.reg .r12 == some (.load 0 88 4) &&
    wT0.S0.reg .r15 == some (.load 0 92 4) && wT0.S0.reg .rbx == some (.lit 0) &&
    keeps wT0.S0 [.rbp, .r13, .r14]) = true := by
  decide +kernel

theorem wT1_f : (wT1.S0.reg .rsp == some (.ptr 0 0) && wT1.S0.regions == [1752] &&
    writesWithin wT1.S0 [(0, 0, 8)] && wT1.S0.reg .rdi == some (.reg .rbp) &&
    wT1.S0.reg .rsi == some (.load 0 96 4) && wT1.S0.reg .r12 == some (.load 0 96 4) &&
    wT1.S0.reg .r15 == some (.load 0 100 4) && wT1.S0.reg .rbx == some (.lit 1) &&
    keeps wT1.S0 [.rbp, .r13, .r14]) = true := by
  decide +kernel

theorem wA_f : (wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.regions == [1752, 24] && wA.S0.mem == [] &&
    keeps wA.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wA.S1.reg .rsp == some (.ptr 0 8) && wA.S1.regions == [1752, 24] && writesWithin wA.S1 [(1, 20, 21)] &&
    loadSym wA.S1.mem 1 20 1 == .lit 1 && keeps wA.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

theorem wB_f : (wB.S0.reg .rsp == some (.ptr 0 0) && wB.S0.regions == [1752] && writesWithin wB.S0 [(0, 0, 8)] &&
    wB.S0.reg .rdi == some (.ptr 0 304) && wB.S0.reg .rsi == some (.reg .r12) &&
    wB.S0.reg .rdx == some (.load 0 352 4) && wB.S0.reg .r13 == some (.load 0 352 4) &&
    keeps wB.S0 [.rbx, .rbp, .r12, .r14, .r15]) = true := by
  decide +kernel

theorem wC_f : (wC.S0.reg .rsp == some (.ptr 0 8) && wC.S0.regions == [1752] && wC.S0.mem == [] &&
    wC.S0.reg .rbp == some (.un .trunc .W32 (.reg .rax)) && keeps wC.S0 [.rbx, .r12, .r13, .r14, .r15] &&
    wC.S1.reg .rsp == some (.ptr 0 8) && wC.S1.regions == [1752] && wC.S1.mem == [] &&
    wC.S1.reg .rbp == some (.un .trunc .W32 (.reg .rax)) && wC.S1.reg .r12 == some (.load 0 352 8) &&
    keeps wC.S1 [.rbx, .r13, .r14, .r15] &&
    wC.S2.reg .rsp == some (.ptr 0 0) && wC.S2.regions == [1752] && writesWithin wC.S2 [(0, 0, 8)] &&
    wC.S2.reg .rdi == some (.ptr 0 336) && wC.S2.reg .rbp == some (.un .trunc .W32 (.reg .rax)) &&
    wC.S2.reg .r12 == some (.load 0 352 8) && keeps wC.S2 [.rbx, .r13, .r14, .r15]) = true := by
  decide +kernel

theorem wD_f : (wD.S0.reg .rsp == some (.ptr 0 8) && wD.S0.regions == [1752, 8] &&
    writesWithin wD.S0 [(0, 352, 360), (1, 0, 8)] &&
    loadSym wD.S0.mem 0 352 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym wD.S0.mem 1 0 4 == .lit 4294967295 && loadSym wD.S0.mem 1 4 4 == .lit 4294967295 &&
    keeps wD.S0 [.rbx, .rbp, .r13, .r14, .r15]) = true := by
  decide +kernel

theorem wE_f : (wE.S0.reg .rsp == some (.ptr 0 8) && wE.S0.regions == [1752] && wE.S0.mem == [] &&
    wE.S0.reg .r12 == some (.load 0 376 8) && keeps wE.S0 [.rbx, .rbp, .r13, .r14, .r15] &&
    wE.S1.reg .rsp == some (.ptr 0 0) && wE.S1.regions == [1752] && writesWithin wE.S1 [(0, 0, 8)] &&
    wE.S1.reg .rdi == some (.ptr 0 360) && wE.S1.reg .r12 == some (.load 0 376 8) &&
    keeps wE.S1 [.rbx, .rbp, .r13, .r14, .r15]) = true := by
  decide +kernel

theorem wF_f1 : (wF.S1.reg .rsp == some (.ptr 0 8) && wF.S1.regions == [1752, 8, 8] &&
    writesWithin wF.S1 [(0, 376, 384), (1, 0, 8)] &&
    loadSym wF.S1.mem 0 376 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym wF.S1.mem 1 0 4 == .un .trunc .W32 (.reg .r15) && loadSym wF.S1.mem 1 4 4 == .lit 4294967295 &&
    wF.S1.reg .rax == some (.un .trunc .W32 (.reg .rbp)) && wF.S1.reg .rcx == some (.load 0 344 8) &&
    wF.S1.reg .rdx == some (.load 2 4 4) && wF.S1.reg .rbp == some (.ptr 0 280) &&
    keeps wF.S1 [.rbx, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

theorem wF_f2 : (wF.S2.reg .rsp == some (.ptr 0 8) && wF.S2.regions == [1752, 8, 8] &&
    writesWithin wF.S2 [(0, 376, 384), (1, 0, 8)] &&
    loadSym wF.S2.mem 0 376 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym wF.S2.mem 1 0 4 == .un .trunc .W32 (.reg .r15) && loadSym wF.S2.mem 1 4 4 == .lit 4294967295 &&
    wF.S2.reg .rax == some (.un .trunc .W32 (.reg .rbp)) && wF.S2.reg .rcx == some (.load 0 344 8) &&
    wF.S2.reg .rdx == some (.load 2 4 4) && wF.S2.reg .rbp == some (.ptr 0 280) &&
    keeps wF.S2 [.rbx, .r12, .r13, .r14, .r15]) = true := by
  decide +kernel

theorem wG_f : (wG.S0.reg .rsp == some (.ptr 0 8) && wG.S0.regions == [1752, 8] && writesWithin wG.S0 [(1, 0, 8)] &&
    loadSym wG.S0.mem 1 0 4 == .un .trunc .W32 (.reg .r12) && loadSym wG.S0.mem 1 4 4 == .un .trunc .W32 (.reg .r12) &&
    wG.S0.reg .rax == some (.lit 1) && wG.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    keeps wG.S0 [.rbp, .r12, .r13, .r14, .r15] &&
    wG.S1.reg .rsp == some (.ptr 0 8) && wG.S1.regions == [1752, 8] && writesWithin wG.S1 [(1, 0, 8)] &&
    loadSym wG.S1.mem 1 0 4 == .un .trunc .W32 (.reg .r12) && loadSym wG.S1.mem 1 4 4 == .un .trunc .W32 (.reg .r12) &&
    wG.S1.reg .r12 == some (.load 0 24 8) && wG.S1.reg .r15 == some (.ptr 0 72) &&
    keeps wG.S1 [.rbp, .r13, .r14]) = true := by
  decide +kernel

theorem wH_f : (wH.S0.reg .rsp == some (.ptr 0 8) && wH.S0.regions == [1752, 8, 8] &&
    writesWithin wH.S0 [(1, 4, 8), (2, 4, 8)] &&
    loadSym wH.S0.mem 1 4 4 == .un .trunc .W32 (.reg .r12) && loadSym wH.S0.mem 2 4 4 == .un .trunc .W32 (.reg .r12) &&
    wH.S0.reg .rax == some (.lit 1) && wH.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    keeps wH.S0 [.rbp, .r12, .r13, .r14, .r15] &&
    wH.S1.reg .rsp == some (.ptr 0 8) && wH.S1.regions == [1752, 8, 8] && writesWithin wH.S1 [(1, 4, 8), (2, 4, 8)] &&
    loadSym wH.S1.mem 1 4 4 == .un .trunc .W32 (.reg .r12) && loadSym wH.S1.mem 2 4 4 == .un .trunc .W32 (.reg .r12) &&
    wH.S1.reg .r12 == some (.load 0 24 8) && wH.S1.reg .r15 == some (.ptr 0 72) &&
    keeps wH.S1 [.rbp, .r13, .r14]) = true := by
  decide +kernel

end

end X86.Pilot.ExecScalarsLink
