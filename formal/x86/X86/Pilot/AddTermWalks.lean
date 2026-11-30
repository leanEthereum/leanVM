module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Code.F.Constraints_add_term_8066f1a7
public meta import X86.Sym

/-!
# The walks of `constraints::add_term`

Region 0 is the frame: 56 bytes up to the return address's end. The entry to the scan's head (`wA`); the head's test
(`wL`: the scan done, or an element to compare); one comparison (`wT`, element `j` region 1: the next head, or the
match's XOR and the return); the push's capacity test (`wP`: the call to `grow_one`, or the store); back from
`grow_one` (`wR`); the store and the return (`wS`, the header region 1, the slot region 2).
-/

namespace X86.Pilot.AddTermWalks

open X86 X86.Sym X86.Code.F.Constraints_add_term_8066f1a7

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def slotS : Sym := .bin .add .W64 (.reg .rax)
  (.bin .mul .W64 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13) (.lit 2))) (.lit 8))

def SA : SState := (init [56, 24] [(.rsp, .ptr 0 48)]).withAlias (.reg .rdi) 1 0
def SL : SState := init [56] [(.rsp, .ptr 0 8)]
def ST : SState := (init [56, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rdx) 1 (-24)
def SP : SState := (init [56, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0
def SS : SState := ((init [56, 24, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias slotS 2 0

sym_walk wA := run code jumps [15] 0 SA
sym_walk wL := run code jumps [15, 18, 26] 15 SL
sym_walk wT := run code jumps [15, 18, 26] 18 ST
sym_walk wP := run code jumps [15, 32] 26 SP
sym_walk wR := run code jumps [32] 31 SP
sym_walk wS := run code jumps [32] 32 SS

def all9 : List Reg64 := [.rax, .rbx, .rcx, .rdx, .rbp, .r12, .r13, .r14, .r15]
def pops : List (Reg64 × Nat) := [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]
def len24 : Sym := .load 1 16 8

theorem wA_ok : (keeps wA.S0 [.rbp] && wA.S0.reg .rax == some (.load 1 8 8) && wA.S0.reg .rbx == some (.reg .rcx) &&
    wA.S0.reg .rcx == some (.bin .add .W64 (.bin .mul .W64 len24 (.lit 8))
      (.bin .mul .W64 (.bin .mul .W64 len24 (.lit 8)) (.lit 2))) &&
    wA.S0.reg .rdx == some (.bin .add .W64 (.load 1 8 8) (.lit 18446744073709551592)) &&
    wA.S0.reg .rsp == some (.ptr 0 8) && wA.S0.reg .r12 == some (.reg .rsi) && wA.S0.reg .r13 == some len24 &&
    wA.S0.reg .r14 == some (.reg .rdi) && wA.S0.reg .r15 == some (.reg .rdx) &&
    loadSym wA.S0.mem 0 8 8 == .reg .rbx && loadSym wA.S0.mem 0 16 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 24 8 == .reg .r13 && loadSym wA.S0.mem 0 32 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 40 8 == .reg .r15 && writesWithin wA.S0 [(0, 8, 48)] && wA.S0.regions == [56, 24]) = true := by
  decide +kernel

theorem wA_ret : (loadSym wA.S0.mem 0 48 8 == .load 0 48 8) = true := by decide +kernel

theorem wL_ok : (keeps wL.S0 all9 && wL.S0.reg .rsp == some (.ptr 0 8) && wL.S0.mem == [] &&
    wL.S0.regions == [56]) = true := by
  decide +kernel

theorem wT_ok : (keeps wT.S0 [.rax, .rbx, .rbp, .r12, .r13, .r14, .r15] &&
    wT.S0.reg .rcx == some (.bin .add .W64 (.lit 18446744073709551592) (.reg .rcx)) &&
    wT.S0.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 24)) && wT.S0.reg .rsp == some (.ptr 0 8) &&
    wT.S0.mem == [] && wT.S0.regions == [56, 24] &&
    keeps wT.S1 [.rbp] && wT.S1.reg .rsp == some (.ptr 0 56) && popsOk wT.S1 0 pops &&
    loadSym wT.S1.mem 1 8 8 == .bin .xor .W64 (.load 1 8 8) (.reg .r15) &&
    loadSym wT.S1.mem 1 16 8 == .bin .xor .W64 (.load 1 16 8) (.reg .rbx) &&
    writesWithin wT.S1 [(1, 8, 24)] && wT.S1.regions == [56, 24]) = true := by
  decide +kernel

theorem wT_key : (loadSym wT.S1.mem 1 0 8 == .load 1 0 8) = true := by decide +kernel

theorem wP_ok : (keeps wP.S0 all9 && wP.S0.reg .rsp == some (.ptr 0 8) && wP.S0.mem == [] &&
    wP.S0.regions == [56, 24] && csOk wP.S1 && keeps wP.S1 [.rax, .r13] && wP.S1.reg .rdi == some (.reg .r14) &&
    wP.S1.reg .rsp == some (.ptr 0 0) && loadSym wP.S1.mem 0 0 8 == .retAddr && writesWithin wP.S1 [(0, 0, 8)] &&
    wP.S1.regions == [56, 24]) = true := by
  decide +kernel

theorem wR_ok : (keeps wR.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wR.S0.reg .rax == some (.load 1 8 8) &&
    wR.S0.reg .rsp == some (.ptr 0 8) && wR.S0.mem == [] && wR.S0.regions == [56, 24]) = true := by
  decide +kernel

theorem wS_ok : (keeps wS.S0 [.rbp] && wS.S0.reg .rsp == some (.ptr 0 56) && popsOk wS.S0 0 pops &&
    loadSym wS.S0.mem 1 16 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym wS.S0.mem 2 0 8 == .reg .r12 &&
    loadSym wS.S0.mem 2 8 8 == .reg .r15 && loadSym wS.S0.mem 2 16 8 == .reg .rbx &&
    writesWithin wS.S0 [(1, 16, 24), (2, 0, 24)] && wS.S0.regions == [56, 24, 24]) = true := by
  decide +kernel

end

end X86.Pilot.AddTermWalks
