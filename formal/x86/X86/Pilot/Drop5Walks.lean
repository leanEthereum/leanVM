module

public import X86.Pilot.Drop5
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Drop_01ade6b1
public meta import X86.Code.F.Drop_01ade6b1
public meta import X86.Sym

/-!
# `<Vec<(String, Vec<Vec<E>>)> as Drop>::drop`: the walks

Region 0 is the frame (72 bytes from 64 below the return address: the pushes at 8 to 64, a call's return address at
0), region 1 the current element (at the alias of R14 plus 48 R15), region 2 the current inner vector. Cuts: the outer
head (13), after the string (21), the inner head (27), after an inner vector (32), after the inner loop (36), after
the outer buffer (41).
-/

namespace X86.Pilot.Drop5

open X86.Sym X86.Code.F.Drop_01ade6b1

@[expose] public section

def cuts : List Nat := [13, 21, 27, 32, 36, 41]

/-- The element's address as the binary computes it. -/
def eT : Sym :=
  .bin .add .W64 (.reg .r14) (.bin .shl .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15) (.lit 2)))
    (.lit 4))

def eS : SState := init [72] [(.rsp, .ptr 0 64)]
def hS : SState := init [72, 48] [(.rsp, .ptr 0 8)] [] [] [(eT, 1, 0)]
def sS : SState := init [72, 48] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]
def iS : SState := init [72, 48, 24] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.rbp, .ptr 2 8)]
def uS : SState := init [72] [(.rsp, .ptr 0 8)]

sym_walk wE := run code jumps cuts 0 eS
sym_walk wH := run code jumps cuts 13 hS
sym_walk wS := run code jumps cuts 21 sS
sym_walk wI := run code jumps cuts 27 iS
sym_walk wB := run code jumps cuts 32 iS
sym_walk wT := run code jumps cuts 36 sS
sym_walk wU := run code jumps cuts 41 uS

/-- The saves: offsets in region 0. -/
def saves : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

/-- What every point knows: the pointer in R14, the count in RBX. -/
def com (S : SState) : Bool := S.reg .r14 == some (.reg .r14) && S.reg .rbx == some (.reg .rbx)

def savesOk (S : SState) : Bool := saves.all fun p => loadSym S.mem 0 p.2 8 == .reg p.1

/-- A walk between points: RSP above the call slot, at most a call's return address written. -/
def mid (S : SState) : Bool := com S && S.reg .rsp == some (.ptr 0 8) && writesWithin S [(0, 0, 8)]

/-- A call leaf: RSP at the call slot. -/
def cl (S : SState) : Bool := com S && S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)]

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 72) && wE.S0.mem == [] && popsOk wE.S0 0 [] &&
    wE.S1.reg .rsp == some (.ptr 0 8) && wE.S1.reg .rbx == some (.reg .rsi) && wE.S1.reg .r14 == some (.reg .rdi) &&
    wE.S1.reg .r15 == some (.lit 0) && writesWithin wE.S1 [(0, 8, 64)] && savesOk wE.S1 &&
    wE.S0.regions == [72] && wE.S1.regions == [72]) = true := by decide +kernel

theorem wH_ok : (mid wH.S0 && cl wH.S1 && wH.S0.reg .r12 == some eT && wH.S1.reg .r12 == some eT &&
    wH.S0.reg .r15 == some (.reg .r15) && wH.S1.reg .r15 == some (.reg .r15) &&
    wH.S1.reg .rdi == some (.load 1 8 8) && wH.S0.regions == [72, 48] && wH.S1.regions == [72, 48]) = true := by
  decide +kernel

theorem wS_ok : (mid wS.S0 && mid wS.S1 && wS.S0.reg .r12 == some (.ptr 1 0) && wS.S1.reg .r12 == some (.ptr 1 0) &&
    wS.S0.reg .r15 == some (.reg .r15) && wS.S1.reg .r15 == some (.reg .r15) &&
    wS.S1.reg .r13 == some (.load 1 40 8) && wS.S1.reg .rbp == some (.bin .add .W64 (.lit 8) (.load 1 32 8)) &&
    wS.S0.regions == [72, 48] && wS.S1.regions == [72, 48]) = true := by decide +kernel

theorem wI_ok : (mid wI.S0 && cl wI.S1 && wI.S0.reg .r12 == some (.ptr 1 0) && wI.S1.reg .r12 == some (.ptr 1 0) &&
    wI.S0.reg .r15 == some (.reg .r15) && wI.S1.reg .r15 == some (.reg .r15) &&
    wI.S0.reg .r13 == some (.reg .r13) && wI.S1.reg .r13 == some (.reg .r13) &&
    wI.S0.reg .rbp == some (.ptr 2 8) && wI.S1.reg .rbp == some (.ptr 2 8) &&
    wI.S1.reg .rdi == some (.load 2 8 8) && wI.S0.regions == [72, 48, 24] && wI.S1.regions == [72, 48, 24]) = true := by
  decide +kernel

theorem wB_ok : (mid wB.S0 && wB.S0.reg .r12 == some (.ptr 1 0) && wB.S0.reg .r15 == some (.reg .r15) &&
    wB.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) && wB.S0.reg .rbp == some (.ptr 2 32) &&
    wB.S0.regions == [72, 48, 24]) = true := by decide +kernel

theorem wT_ok : (mid wT.S0 && cl wT.S1 && wT.S0.reg .r15 == some (.reg .r15) && wT.S1.reg .r15 == some (.reg .r15) &&
    wT.S1.reg .rdi == some (.load 1 32 8) && wT.S0.regions == [72, 48] && wT.S1.regions == [72, 48]) = true := by
  decide +kernel

theorem wU_ok : (mid wU.S0 && wU.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    wU.S1.reg .rsp == some (.ptr 0 72) && wU.S1.mem == [] && popsOk wU.S1 0 saves &&
    wU.S0.regions == [72] && wU.S1.regions == [72]) = true := by decide +kernel

end

end X86.Pilot.Drop5
