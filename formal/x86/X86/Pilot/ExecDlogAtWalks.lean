module

public import X86.Spec.CallStep
public import X86.Code.F.Execute_dlog_at_8e8a41e6
public meta import X86.Code.F.Execute_dlog_at_8e8a41e6
public meta import X86.Sym

/-!
# `cpu::execute::dlog_at`, its walks

Region 0 is the frame from the callees' return slot: 144 bytes from 112 below the return address (the locals at 8 to
64, the pushes at 64 to 112, the return address at 112, the stack arguments `nbits` at 120 and `what` at 128).
Region 1 is the result `Res<u128>` (32 bytes, RDI). A walk to `k_word_at`, a walk from it to its `Err` passed on or
to `GPow::dlog`, a walk from `dlog` to `Ok` or to `fault` (`Fault::NotAGPower`, tag 3), a walk back from `fault`.
-/

namespace X86.Pilot.ExecDlogAt

open X86.Sym X86.Code.F.Execute_dlog_at_8e8a41e6

@[expose] public section

def SA : SState := init [144] [(.rsp, .ptr 0 112)]
/-- Back from `k_word_at` or `fault`: RBX the result. -/
def SB : SState := init [144, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
/-- Back from `dlog`: RBP its result. -/
def SC : SState := init [144, 32] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0), (.rbp, .ptr 0 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 19 SB
sym_walk wC := run code jumps [] 31 SC
sym_walk wD := run code jumps [] 46 SB

def t32 (q : Reg64) : Sym := .un .trunc .W32 (.reg q)

/-- The pushes. -/
def pushes : List (Reg64 × Nat) := [(.rbx, 64), (.r12, 72), (.r13, 80), (.r14, 88), (.r15, 96), (.rbp, 104)]

theorem wA_ok : (wA.S0.reg .rdi == some (.reg .rsi) && wA.S0.reg .rsi == some (.reg .rdx) &&
    wA.S0.reg .rdx == some (t32 .r8) && wA.S0.reg .rcx == some (t32 .r9) && wA.S0.reg .rbx == some (.reg .rdi) &&
    wA.S0.reg .r12 == some (.reg .rcx) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    pushes.all (fun q => loadSym wA.S0.mem 0 q.2 8 == .reg q.1) && loadSym wA.S0.mem 0 112 8 == .load 0 112 8 &&
    writesWithin wA.S0 [(0, 0, 8), (0, 64, 112)] && wA.S0.regions == [144]) = true := by decide +kernel

theorem wB_ok0 : (wB.S0.reg .rdi == some (.ptr 0 8) && wB.S0.reg .rsi == some (.reg .r12) &&
    wB.S0.reg .rdx == some (.reg .rdx) && wB.S0.reg .rcx == some (.load 0 120 4) && wB.S0.reg .rsp == some (.ptr 0 0) &&
    wB.S0.reg .rbx == some (.ptr 1 0) && wB.S0.reg .rbp == some (.ptr 0 8) && writesWithin wB.S0 [(0, 0, 8)] &&
    wB.S0.regions == [144, 32]) = true := by decide +kernel

theorem wB_ok1 : (wB.S1.reg .rsp == some (.ptr 0 120) && popsOk wB.S1 0 pushes && wB.S1.reg .rax == some (.lit 1) &&
    loadSym wB.S1.mem 1 0 8 == .lit 1 && loadSym wB.S1.mem 1 8 8 == .reg .rdx && writesWithin wB.S1 [(1, 0, 16)] &&
    wB.S1.regions == [144, 32]) = true := by decide +kernel

theorem wC_ok0 : (wC.S0.reg .rdi == some (.ptr 0 8) && wC.S0.reg .rsp == some (.ptr 0 0) &&
    wC.S0.reg .rbx == some (.ptr 1 0) && loadSym wC.S0.mem 0 8 4 == .lit 3 &&
    writesWithin wC.S0 [(0, 0, 8), (0, 8, 40)] && wC.S0.regions == [144, 32]) = true := by decide +kernel

theorem wC_ok1 : (wC.S1.reg .rsp == some (.ptr 0 120) && popsOk wC.S1 0 pushes && wC.S1.reg .rax == some (.lit 0) &&
    loadSym wC.S1.mem 1 0 8 == .lit 0 && loadSym wC.S1.mem 1 16 8 == .load 0 24 8 &&
    loadSym wC.S1.mem 1 24 8 == .load 0 32 8 && writesWithin wC.S1 [(1, 0, 8), (1, 16, 32)] &&
    wC.S1.regions == [144, 32]) = true := by decide +kernel

theorem wD_ok : (wD.S0.reg .rsp == some (.ptr 0 120) && popsOk wD.S0 0 pushes && wD.S0.reg .rax == some (.lit 1) &&
    loadSym wD.S0.mem 1 0 8 == .lit 1 && loadSym wD.S0.mem 1 8 8 == .reg .rax && writesWithin wD.S0 [(1, 0, 16)] &&
    wD.S0.regions == [144, 32]) = true := by decide +kernel

end

end X86.Pilot.ExecDlogAt
