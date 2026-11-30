module

public import X86.Pilot.FieldMul
public import X86.Pilot.MallocKit
public import X86.Code.F.Field_powers_c14b1e57
public meta import X86.Code.F.Field_powers_c14b1e57
public meta import X86.Sym

/-!
# Walks of `field::powers`

The frame from the callees' return address up is region 0 (the locals `ptr`, `cap`, `len`, `out` at 16 to 40, the
pushes at 48 to 88, the return address at 96), `out` region 1, read back through the local at 40 after the entry walk.
`wA` runs to `malloc` or the return of `n = 0`, `wB` from its return to the loop's head, `wL` from the head to
`field::mul`, `wC` from its return (the slot a region of its own at R14 - 8) to the head or the return.
-/

namespace X86.Pilot.FieldPowers

open X86.Sym X86.Code.F.Field_powers_c14b1e57

@[expose] public section

def mulL : Label := "_RNvNtCsfbRHrTo4UN0_17stable_primitives5field3mul"

def SA : SState := init [104, 24] [(.rsp, .ptr 0 96), (.rdi, .ptr 1 0)]
def SB : SState := (init [104, 24] [(.rsp, .ptr 0 8)]).withAlias (.load 0 40 8) 1 0
def SL : SState := init [104] [(.rsp, .ptr 0 8)]
def SC : SState := ((init [104, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.load 0 40 8) 1 0).withAlias (.reg .r14) 2 8

sym_walk wA := run code jumps [48] 0 SA
sym_walk wB := run code jumps [48] 29 SB
sym_walk wL := run code jumps [48] 48 SL
sym_walk wC := run code jumps [48] 54 SC

/-- `16 n` as the binary computes it, and its test (`n >> 60 == 0` and `16 n < isize::MAX - 6`). -/
def s16 : Sym := .bin .shl .W64 (.reg .rcx) (.lit 4)
def ok16 : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.bin .shr .W64 (.reg .rcx) (.lit 60))
    (.ite (.cmp .eq .W64 (.bin .shr .W64 (.reg .rcx) (.lit 60)) (.lit 0)) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 9223372036854775801) (.ite (.cmp .ult .W64 s16 (.lit 9223372036854775801)) (.lit 1)
    (.lit 0)))) (.lit 0))

/-- The pops of the exit. -/
def pops : List (Reg64 × Nat) := [(.rbx, 48), (.r12, 56), (.r13, 64), (.r14, 72), (.r15, 80), (.rbp, 88)]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 104) && csOk wA.S0 && loadSym wA.S0.mem 1 0 8 == .lit 0 &&
    loadSym wA.S0.mem 1 8 8 == .lit 8 && loadSym wA.S0.mem 1 16 8 == .reg .rcx &&
    writesWithin wA.S0 [(0, 16, 96), (1, 0, 24)] && wA.S0.regions == [104, 24] &&
    wA.S2.reg .rdi == some s16 && wA.S2.reg .rsp == some (.ptr 0 0) && wA.S2.reg .rbx == some (.reg .rcx) &&
    wA.S2.reg .r12 == some (.reg .rsi) && wA.S2.reg .r15 == some (.reg .rdx) &&
    wA.S2.reg .rbp == some (.reg .rbp) && wA.S2.reg .r13 == some (.reg .r13) &&
    wA.S2.reg .r14 == some (.reg .r14) && loadSym wA.S2.mem 0 40 8 == .ptr 1 0 &&
    loadSym wA.S2.mem 0 48 8 == .reg .rbx && loadSym wA.S2.mem 0 56 8 == .reg .r12 &&
    loadSym wA.S2.mem 0 64 8 == .reg .r13 && loadSym wA.S2.mem 0 72 8 == .reg .r14 &&
    loadSym wA.S2.mem 0 80 8 == .reg .r15 && loadSym wA.S2.mem 0 88 8 == .reg .rbp &&
    loadSym wA.S2.mem 0 96 8 == .load 0 96 8 && writesWithin wA.S2 [(0, 0, 96)] &&
    wA.S2.regions == [104, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S2.reg .rsp == some (.ptr 0 8) && wB.S2.reg .rbp == some (.lit 1) &&
    wB.S2.reg .r13 == some (.lit 0) && wB.S2.reg .r14 == some (.bin .add .W64 (.reg .rax) (.lit 8)) &&
    wB.S2.reg .rbx == some (.reg .rbx) && wB.S2.reg .r12 == some (.reg .r12) && wB.S2.reg .r15 == some (.reg .r15) &&
    loadSym wB.S2.mem 0 16 8 == .reg .rax && loadSym wB.S2.mem 0 24 8 == .reg .rbx &&
    loadSym wB.S2.mem 0 32 8 == .reg .rbx && writesWithin wB.S2 [(0, 16, 40)] &&
    wB.S2.regions == [104, 24]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rdi == some (.reg .rbp) && wL.S0.reg .rsi == some (.reg .r13) &&
    wL.S0.reg .rdx == some (.reg .r12) && wL.S0.reg .rcx == some (.reg .r15) && wL.S0.reg .rsp == some (.ptr 0 0) &&
    csOk wL.S0 && writesWithin wL.S0 [(0, 0, 8)] && wL.S0.regions == [104]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 8) && wC.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    wC.S0.reg .rbp == some (.reg .rax) && wC.S0.reg .r13 == some (.reg .rdx) &&
    wC.S0.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) && wC.S0.reg .r12 == some (.reg .r12) &&
    wC.S0.reg .r15 == some (.reg .r15) && loadSym wC.S0.mem 2 0 8 == .reg .rbp &&
    loadSym wC.S0.mem 2 8 8 == .reg .r13 && writesWithin wC.S0 [(2, 0, 16)] && wC.S0.regions == [104, 24, 16] &&
    wC.S1.reg .rsp == some (.ptr 0 104) && popsOk wC.S1 0 pops && loadSym wC.S1.mem 1 0 8 == .load 0 24 8 &&
    loadSym wC.S1.mem 1 8 8 == .load 0 16 8 && loadSym wC.S1.mem 1 16 8 == .load 0 32 8 &&
    loadSym wC.S1.mem 2 0 8 == .reg .rbp && loadSym wC.S1.mem 2 8 8 == .reg .r13 &&
    writesWithin wC.S1 [(1, 0, 24), (2, 0, 16)] && wC.S1.regions == [104, 24, 16]) = true := by decide +kernel

end

end X86.Pilot.FieldPowers
