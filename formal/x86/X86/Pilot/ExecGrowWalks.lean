module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Grow_f4b3744c
public meta import X86.Code.F.Grow_f4b3744c
public meta import X86.Sym

/-!
# The walks of `cpu::execute::Mem::grow`

Region 0 is the frame: 96 bytes up to the return address's end (RSP at offset 16 past the prologue), 16-byte
aligned. The entry (`wA`: the return, or the loop's head at 13), the head to `malloc` (`wH`), back from `malloc`
(`wM`: the null trap, or the fill's head at 23 with RCX zero and XMM0 zero), one fill turn (`wF`, the cell region 1:
the head again or the fill done at 29), the push's capacity test (`wE`: `grow_one`, or the store at 36), the store
(`wS`: the head again, or the return).
-/

namespace X86.Pilot.ExecGrowWalks

open X86 X86.Sym X86.Code.F.Grow_f4b3744c

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Zero lanes. -/
def Z : VSym := .lanes4 (.lit 0) (.lit 0) (.lit 0) (.lit 0)

def slotS : Sym := .bin .add .W64 (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r15) (.bin .mul .W64 (.reg .r15)
  (.lit 2))) (.lit 8))

def SA : SState := ((init [96, 136] [(.rsp, .ptr 0 88)]).withAlign 0 4).withAlias (.reg .rdi) 1 0
def SH : SState := (init [96] [(.rsp, .ptr 0 16)]).withAlign 0 4
def SF : SState := (((init [96, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rax)
  (.reg .rcx)) 1 0).setVReg .mm0 (some Z)
def SE : SState := ((init [96, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0
def SS : SState := (((init [96, 24, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r14) 1 0).withAlias
  slotS 2 0

def cuts : List Nat := [13, 23, 29, 36]

sym_walk wA := run code jumps cuts 0 SA
sym_walk wH := run code jumps cuts 13 SH
sym_walk wM := run code jumps cuts 16 SH
sym_walk wF := run code jumps cuts 23 SF
sym_walk wE := run code jumps cuts 29 SE
sym_walk wS := run code jumps cuts 36 SS

def pops : List (Reg64 × Nat) := [(.rbx, 64), (.r14, 72), (.r15, 80)]

theorem wA_ok : (csOk wA.S0 && wA.S0.reg .rsp == some (.ptr 0 96) &&
    loadSym wA.S0.mem 1 128 8 == .bin .add .W64 (.reg .rsi) (.lit 1) &&
    writesWithin wA.S0 [(0, 64, 88), (1, 128, 136)] && wA.S0.regions == [96, 136] &&
    keeps wA.S1 [.rbp, .r12, .r13] && wA.S1.reg .rbx == some (.bin .shr .W64 (.reg .rsi) (.lit 16)) &&
    wA.S1.reg .rsp == some (.ptr 0 16) && wA.S1.reg .r14 == some (.reg .rdi) &&
    wA.S1.reg .r15 == some (.load 1 16 8) && loadSym wA.S1.mem 1 128 8 == .bin .add .W64 (.reg .rsi) (.lit 1) &&
    loadSym wA.S1.mem 0 64 8 == .reg .rbx && loadSym wA.S1.mem 0 72 8 == .reg .r14 &&
    loadSym wA.S1.mem 0 80 8 == .reg .r15 && writesWithin wA.S1 [(0, 64, 88), (1, 128, 136)] &&
    wA.S1.regions == [96, 136]) = true := by
  decide +kernel

theorem wA_ret : (loadSym wA.S1.mem 0 88 8 == .load 0 88 8) = true := by decide +kernel

theorem wH_ok : (csOk wH.S0 && wH.S0.reg .rdi == some (.lit 1572864) && wH.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym wH.S0.mem 0 8 8 == .retAddr && writesWithin wH.S0 [(0, 8, 16)] && wH.S0.regions == [96]) = true := by
  decide +kernel

theorem wM_ok : (csOk wM.S1 && keeps wM.S1 [.rax] && wM.S1.reg .rcx == some (.lit 0) &&
    wM.S1.vreg .mm0 == some Z && wM.S1.reg .rsp == some (.ptr 0 16) && loadSym wM.S1.mem 0 56 8 == .lit 0 &&
    loadSym wM.S1.mem 0 48 8 == .reg .rax && loadSym wM.S1.mem 0 40 8 == .lit 65536 &&
    writesWithin wM.S1 [(0, 40, 64)] && wM.S1.regions == [96]) = true := by
  decide +kernel

theorem wF_ok : (csOk wF.S0 && keeps wF.S0 [.rax] && wF.S0.vreg .mm0 == some Z &&
    wF.S0.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) && wF.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym wF.S0.mem 1 16 8 == .lit 0 && loadSym wF.S0.mem 1 8 8 == .lit 0 && loadSym wF.S0.mem 1 0 8 == .lit 0 &&
    writesWithin wF.S0 [(1, 0, 24)] && wF.S0.regions == [96, 24]) = true := by
  decide +kernel

theorem wF_fill : ((List.range 24).all fun j => (findWrite 1 j wF.S0.mem).map Prod.fst == some (.lit 0)) = true := by
  decide +kernel

theorem wE_ok : (csOk wE.S0 && wE.S0.reg .rsp == some (.ptr 0 16) && loadSym wE.S0.mem 0 32 8 == .lit 65536 &&
    loadSym wE.S0.mem 0 24 8 == .load 0 48 8 && loadSym wE.S0.mem 0 16 8 == .load 0 40 8 &&
    writesWithin wE.S0 [(0, 16, 40)] && wE.S0.regions == [96, 24] && csOk wE.S1 &&
    wE.S1.reg .rdi == some (.reg .r14) && wE.S1.reg .rsp == some (.ptr 0 8) && loadSym wE.S1.mem 0 8 8 == .retAddr &&
    loadSym wE.S1.mem 0 32 8 == .lit 65536 && loadSym wE.S1.mem 0 24 8 == .load 0 48 8 &&
    loadSym wE.S1.mem 0 16 8 == .load 0 40 8 && writesWithin wE.S1 [(0, 8, 40)] &&
    wE.S1.regions == [96, 24]) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rbx, .rbp, .r12, .r13, .r14] && wS.S0.reg .rsp == some (.ptr 0 16) &&
    wS.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym wS.S0.mem 1 16 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym wS.S0.mem 2 8 8 == .load 0 24 8 &&
    loadSym wS.S0.mem 2 0 8 == .load 0 16 8 && loadSym wS.S0.mem 2 16 8 == .load 0 32 8 &&
    writesWithin wS.S0 [(1, 16, 24), (2, 0, 24)] && wS.S0.regions == [96, 24, 24] &&
    keeps wS.S1 [.rbp, .r12, .r13] && wS.S1.reg .rsp == some (.ptr 0 96) && popsOk wS.S1 0 pops &&
    loadSym wS.S1.mem 1 16 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym wS.S1.mem 2 8 8 == .load 0 24 8 &&
    loadSym wS.S1.mem 2 0 8 == .load 0 16 8 && loadSym wS.S1.mem 2 16 8 == .load 0 32 8 &&
    writesWithin wS.S1 [(1, 16, 24), (2, 0, 24)] && wS.S1.regions == [96, 24, 24]) = true := by
  decide +kernel

end

end X86.Pilot.ExecGrowWalks
