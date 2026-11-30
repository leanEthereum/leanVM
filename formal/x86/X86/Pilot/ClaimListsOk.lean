module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Statement_claim_lists_04e726e0
public meta import X86.Code.F.Statement_claim_lists_04e726e0
public meta import X86.Sym

/-!
# `statement::claim_lists`'s walks, decided

`ClaimListsWalks`' walks again (a walk's states unfold only in its own module), with the facts of each walk's
leaves the proof needs: registers, the frame's and `out`'s words, a turn's element copied word by word, the writes'
ranges.
-/

namespace X86.Pilot.ClaimListsOk

open X86.Sym X86.Code.F.Statement_claim_lists_04e726e0

@[expose] public section

def SA : SState := (init [192, 48, 48] [(.rsp, .ptr 0 184), (.rdi, .ptr 1 0), (.rsi, .ptr 2 0)]).withAlign 0 4
sym_walk wA := run code jumps [63] 0 SA

def SB : SState := (init [192, 48, 48] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]).withAlign 0 4
sym_walk wB := run code jumps [42, 63] 23 SB

def ST1 : SState := (((init [192, 48, 48, 64, 64] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r14, .ptr 2 0),
  (.rdx, .ptr 0 112), (.rsi, .ptr 0 64)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r12) (.reg .rdi)) 3
  32).withAlias (.bin .add .W64 (.reg .rax) (.reg .rdi)) 4 0
sym_walk wT1 := run code jumps [42, 63] 42 ST1

def SM : SState := (init [192, 48, 48] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.r14, .ptr 2 0)]).withAlign 0 4
sym_walk wM := run code jumps [104] 63 SM

def SC : SState := (init [192, 48, 48] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0)]).withAlign 0 4
sym_walk wC := run code jumps [104] 86 SC

def ST2 : SState := (((init [192, 48, 64, 64] [(.rsp, .ptr 0 16), (.rbx, .ptr 1 0), (.rcx, .ptr 0 112),
  (.rdx, .ptr 0 64)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r14) (.reg .rsi)) 2 32).withAlias
  (.bin .add .W64 (.reg .rax) (.reg .rsi)) 3 0
sym_walk wT2 := run code jumps [104] 104 ST2

/-- The callee-saved registers no walk touches. -/
def kept2 : List Reg64 := [.rbp, .r13]

/-- The pushes, at the frame's 152 to 184, and the return address at 184. -/
def pushOk (S : SState) : Bool :=
  loadSym S.mem 0 152 8 == .reg .rbx && loadSym S.mem 0 160 8 == .reg .r12 && loadSym S.mem 0 168 8 == .reg .r14 &&
    loadSym S.mem 0 176 8 == .reg .r15 && loadSym S.mem 0 184 8 == .load 0 184 8

/-- The pops at the return, from the frame. -/
def pops : List (Reg64 × Nat) := [(.rbx, 152), (.r12, 160), (.r14, 168), (.r15, 176)]

/-- A turn's element: the destination's eight words the source's. -/
def elemOk (S : SState) (src dst : Nat) : Bool :=
  (List.range 8).all fun j => loadSym S.mem dst (8 * j) 8 == .load src (8 * j) 8

def k2 (S : SState) : Bool := kept2.all fun q => S.reg q == some (.reg q)

def lim58 : Sym := .lit 288230376151711743

theorem wA_ok : (wA.S1.reg .rbx == some (.ptr 1 0) && wA.S1.reg .rcx == some lim58 &&
    wA.S1.reg .rsp == some (.ptr 0 16) && wA.S1.reg .r14 == some (.ptr 2 0) && wA.S1.reg .r15 == some (.lit 0) &&
    k2 wA.S1 && pushOk wA.S1 && loadSym wA.S1.mem 0 24 8 == .lit 0 && loadSym wA.S1.mem 0 32 8 == .lit 1 &&
    writesWithin wA.S1 [(0, 8, 184)] && wA.S1.regions == [192, 48, 48] &&
    wA.S3.reg .rdi == some (.bin .shl .W64 (.load 2 16 8) (.lit 6)) && wA.S3.reg .rsi == some (.lit 1) &&
    wA.S3.reg .rsp == some (.ptr 0 8) && wA.S3.reg .rbx == some (.ptr 1 0) &&
    wA.S3.reg .r12 == some (.load 2 8 8) && wA.S3.reg .r14 == some (.ptr 2 0) &&
    wA.S3.reg .r15 == some (.load 2 16 8) && k2 wA.S3 && pushOk wA.S3 && writesWithin wA.S3 [(0, 8, 184)] &&
    wA.S3.regions == [192, 48, 48]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rbx == some (.ptr 1 0) && wB.S1.reg .rcx == some lim58 &&
    wB.S1.reg .rdx == some (.ptr 0 112) && wB.S1.reg .rsi == some (.ptr 0 64) && wB.S1.reg .rdi == some (.lit 0) &&
    wB.S1.reg .rsp == some (.ptr 0 16) && wB.S1.reg .r8 == some (.reg .r15) &&
    wB.S1.reg .r12 == some (.bin .add .W64 (.lit 32) (.reg .r12)) && wB.S1.reg .r14 == some (.ptr 2 0) &&
    wB.S1.reg .r15 == some (.reg .r15) && wB.S1.reg .rax == some (.reg .rax) && k2 wB.S1 &&
    loadSym wB.S1.mem 0 24 8 == .reg .r15 && loadSym wB.S1.mem 0 32 8 == .reg .rax &&
    writesWithin wB.S1 [(0, 24, 48)] && wB.S1.regions == [192, 48, 48]) = true := by decide +kernel

theorem wT1_ok : (wT1.S0.reg .rbx == some (.ptr 1 0) && wT1.S0.reg .rdx == some (.ptr 0 112) &&
    wT1.S0.reg .rsi == some (.ptr 0 64) && wT1.S0.reg .rdi == some (.bin .add .W64 (.lit 64) (.reg .rdi)) &&
    wT1.S0.reg .rsp == some (.ptr 0 16) && wT1.S0.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) &&
    wT1.S0.reg .r14 == some (.ptr 2 0) && wT1.S0.reg .rax == some (.reg .rax) &&
    wT1.S0.reg .rcx == some (.reg .rcx) && wT1.S0.reg .r12 == some (.reg .r12) &&
    wT1.S0.reg .r15 == some (.reg .r15) && k2 wT1.S0 && elemOk wT1.S0 3 4 &&
    loadSym wT1.S0.mem 0 24 8 == .load 0 24 8 && loadSym wT1.S0.mem 0 32 8 == .load 0 32 8 &&
    writesWithin wT1.S0 [(0, 48, 144), (4, 0, 64)] && wT1.S0.regions == [192, 48, 48, 64, 64]) = true := by
  decide +kernel

theorem wM_ok : (wM.S0.reg .rsp == some (.ptr 0 192) && popsOk wM.S0 0 pops &&
    loadSym wM.S0.mem 1 0 8 == .load 0 24 8 && loadSym wM.S0.mem 1 8 8 == .load 0 32 8 &&
    loadSym wM.S0.mem 1 16 8 == .reg .r15 && loadSym wM.S0.mem 1 24 8 == .lit 0 &&
    loadSym wM.S0.mem 1 32 8 == .lit 1 && loadSym wM.S0.mem 1 40 8 == .lit 0 &&
    writesWithin wM.S0 [(0, 24, 48), (1, 0, 48)] && wM.S0.regions == [192, 48, 48] &&
    wM.S2.reg .rdi == some (.bin .shl .W64 (.load 2 40 8) (.lit 6)) && wM.S2.reg .rsi == some (.lit 1) &&
    wM.S2.reg .rsp == some (.ptr 0 8) && wM.S2.reg .rbx == some (.ptr 1 0) &&
    wM.S2.reg .r12 == some (.load 2 40 8) && wM.S2.reg .r14 == some (.load 2 32 8) && k2 wM.S2 &&
    loadSym wM.S2.mem 1 0 8 == .load 0 24 8 && loadSym wM.S2.mem 1 8 8 == .load 0 32 8 &&
    loadSym wM.S2.mem 1 16 8 == .reg .r15 && writesWithin wM.S2 [(0, 8, 48), (1, 0, 24)] &&
    wM.S2.regions == [192, 48, 48]) = true := by decide +kernel

theorem wC_ok : (wC.S2.reg .rbx == some (.ptr 1 0) && wC.S2.reg .rcx == some (.ptr 0 112) &&
    wC.S2.reg .rdx == some (.ptr 0 64) && wC.S2.reg .rsi == some (.lit 0) && wC.S2.reg .rdi == some (.reg .r12) &&
    wC.S2.reg .rsp == some (.ptr 0 16) && wC.S2.reg .r14 == some (.bin .add .W64 (.lit 32) (.reg .r14)) &&
    wC.S2.reg .r12 == some (.reg .r12) && wC.S2.reg .rax == some (.reg .rax) && k2 wC.S2 &&
    loadSym wC.S2.mem 0 24 8 == .reg .r12 && loadSym wC.S2.mem 0 32 8 == .reg .rax &&
    writesWithin wC.S2 [(0, 24, 48)] && wC.S2.regions == [192, 48, 48]) = true := by decide +kernel

theorem wT2_ok : (wT2.S0.reg .rbx == some (.ptr 1 0) && wT2.S0.reg .rcx == some (.ptr 0 112) &&
    wT2.S0.reg .rdx == some (.ptr 0 64) && wT2.S0.reg .rsi == some (.bin .add .W64 (.lit 64) (.reg .rsi)) &&
    wT2.S0.reg .rdi == some (.bin .sub .W64 (.reg .rdi) (.lit 1)) && wT2.S0.reg .rsp == some (.ptr 0 16) &&
    wT2.S0.reg .r12 == some (.reg .r12) && wT2.S0.reg .r14 == some (.reg .r14) &&
    wT2.S0.reg .rax == some (.reg .rax) && k2 wT2.S0 && elemOk wT2.S0 2 3 &&
    loadSym wT2.S0.mem 0 24 8 == .load 0 24 8 && loadSym wT2.S0.mem 0 32 8 == .load 0 32 8 &&
    writesWithin wT2.S0 [(0, 48, 144), (3, 0, 64)] && wT2.S0.regions == [192, 48, 64, 64] &&
    wT2.S1.reg .rsp == some (.ptr 0 192) && popsOk wT2.S1 0 pops && elemOk wT2.S1 2 3 &&
    loadSym wT2.S1.mem 1 24 8 == .load 0 24 8 && loadSym wT2.S1.mem 1 32 8 == .load 0 32 8 &&
    loadSym wT2.S1.mem 1 40 8 == .reg .r12 && writesWithin wT2.S1 [(0, 40, 144), (1, 24, 48), (3, 0, 64)] &&
    wT2.S1.regions == [192, 48, 64, 64]) = true := by decide +kernel

end

end X86.Pilot.ClaimListsOk
