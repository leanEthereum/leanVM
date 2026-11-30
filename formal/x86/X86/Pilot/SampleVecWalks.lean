module

public import X86.Pilot.VecClone
public import X86.Code.F.Sample_vec_3beaba58
public meta import X86.Code.F.Sample_vec_3beaba58
public meta import X86.Sym

/-!
# Walks of `ProverState::sample_vec`

Drafted by `scripts/walkgen.py Sample_vec`. Region 0 is the frame from the callees' return address up (the locals `cap`,
`ptr`, `len` at 16 to 40, the pushes at 40 to 80, the return address at 80), `out` the region RDI (then RBX) holds,
the slot a region of its own at R12 - 8. `wA` runs to `__rust_alloc` or the return of `n = 0`, `wB` from its return to
the loop's head, `wL` from the head to `sample`, `wC` from its return to the head or the return.
-/

namespace X86.Pilot.SampleVec

open X86.Sym X86.Code.F.Sample_vec_3beaba58

@[expose] public section

def SA : SState := (init [88, 24] [(.rsp, .ptr 0 80)]).withAlias (.reg .rdi) 1 0
def SB : SState := (init [88, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
def SL : SState := init [88] [(.rsp, .ptr 0 8)]
def SC : SState := ((init [88, 16, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 8).withAlias (.reg .rbx) 2 0

sym_walk wA := run code jumps [43] 0 SA
sym_walk wB := run code jumps [43] 27 SB
sym_walk wL := run code jumps [43] 43 SL
sym_walk wC := run code jumps [43] 46 SC

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- The pops of the exit. -/
def pops : List (Reg64 × Nat) := [(.rbx, 40), (.r12, 48), (.r13, 56), (.r14, 64), (.r15, 72)]

theorem wA_ok : (wA.S0.reg .rsp == some (.ptr 0 88) && csOk wA.S0 && loadSym wA.S0.mem 1 0 8 == .lit 0 &&
    loadSym wA.S0.mem 1 8 8 == .lit 8 && loadSym wA.S0.mem 1 16 8 == .lit 0 &&
    writesWithin wA.S0 [(0, 16, 80), (1, 0, 24)] && wA.S0.regions == [88, 24] &&
    wA.S2.reg .rdi == some VecClone.s16 && wA.S2.reg .rsi == some (.lit 8) && wA.S2.reg .rsp == some (.ptr 0 0) &&
    wA.S2.reg .rbx == some (.reg .rdi) && wA.S2.reg .r14 == some (.reg .rdx) && wA.S2.reg .r15 == some (.reg .rsi) &&
    keeps wA.S2 [.rbp, .r12, .r13] && loadSym wA.S2.mem 0 40 8 == .reg .rbx &&
    loadSym wA.S2.mem 0 48 8 == .reg .r12 && loadSym wA.S2.mem 0 56 8 == .reg .r13 &&
    loadSym wA.S2.mem 0 64 8 == .reg .r14 && loadSym wA.S2.mem 0 72 8 == .reg .r15 &&
    loadSym wA.S2.mem 0 80 8 == .load 0 80 8 && writesWithin wA.S2 [(0, 0, 8), (0, 40, 80)] &&
    wA.S2.regions == [88, 24]) = true := by
  decide +kernel

theorem wB_ok : (wB.S2.reg .rsp == some (.ptr 0 8) && wB.S2.reg .r12 == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    wB.S2.reg .r13 == some (.reg .r14) && keeps wB.S2 [.rbx, .rbp, .r14, .r15] &&
    loadSym wB.S2.mem 0 16 8 == .reg .r14 && loadSym wB.S2.mem 0 24 8 == .reg .rax &&
    loadSym wB.S2.mem 0 32 8 == .lit 0 && writesWithin wB.S2 [(0, 16, 40)] && wB.S2.regions == [88, 24]) = true := by
  decide +kernel

theorem wL_ok : (csOk wL.S0 && wL.S0.reg .rdi == some (.reg .r15) && wL.S0.reg .rsp == some (.ptr 0 0) &&
    writesWithin wL.S0 [(0, 0, 8)] && wL.S0.regions == [88]) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 8) && wC.S0.reg .r12 == some (.bin .add .W64 (.lit 16) (.reg .r12)) &&
    wC.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.lit 1)) && keeps wC.S0 [.rbx, .rbp, .r14, .r15] &&
    loadSym wC.S0.mem 1 0 8 == .reg .rax && loadSym wC.S0.mem 1 8 8 == .reg .rdx &&
    writesWithin wC.S0 [(1, 0, 16)] && wC.S0.regions == [88, 16, 24] &&
    wC.S1.reg .rsp == some (.ptr 0 88) && popsOk wC.S1 0 pops && loadSym wC.S1.mem 2 0 8 == .load 0 16 8 &&
    loadSym wC.S1.mem 2 8 8 == .load 0 24 8 && loadSym wC.S1.mem 2 16 8 == .reg .r14 &&
    loadSym wC.S1.mem 1 0 8 == .reg .rax && loadSym wC.S1.mem 1 8 8 == .reg .rdx &&
    writesWithin wC.S1 [(0, 32, 40), (1, 0, 16), (2, 0, 24)] && wC.S1.regions == [88, 16, 24]) = true := by
  decide +kernel

end

end X86.Pilot.SampleVec
