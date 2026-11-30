module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Push_count_d778356d
public meta import X86.Code.F.Push_count_d778356d
public meta import X86.Sym

/-!
# The walks of `Hints::push_count`

Region 0 is the frame: 88 bytes up to the return address's end (the call slot at 0, the entry's header at 16..40,
the pushes at 40..80). `wA`: the pushes, the call of `malloc(16)`. `wB`: its result tested, the call of `g_pow(n)`.
`wC`: the block (region 1) set to `[g_pow(n), 0]`, the header `[1, p, 1]` written, the call of `Hints::push`. `wD`:
the pops, the return.
-/

namespace X86.Pilot.STCountWalks

open X86 X86.Sym X86.Code.F.Push_count_d778356d

@[expose] public section

def SA : SState := init [88] [(.rsp, .ptr 0 80)]
def SB : SState := init [88] [(.rsp, .ptr 0 8)]
def SC : SState := init [88, 16] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0)]
def SD : SState := init [88] [(.rsp, .ptr 0 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 13 SB
sym_walk wC := run code jumps [] 18 SC
sym_walk wD := run code jumps [] 29 SD

def kept5 : List Reg64 := [.rbx, .rbp, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rdi == some (.lit 16) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .rbx == some (.reg .rdx) && wA.S0.reg .r13 == some (.reg .rcx) &&
    wA.S0.reg .r14 == some (.reg .rsi) && wA.S0.reg .r15 == some (.reg .rdi) && wA.S0.reg .rbp == some (.reg .rbp) &&
    loadSym wA.S0.mem 0 40 8 == .reg .rbx && loadSym wA.S0.mem 0 48 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 56 8 == .reg .r13 && loadSym wA.S0.mem 0 64 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 72 8 == .reg .r15 && loadSym wA.S0.mem 0 80 8 == .load 0 80 8 &&
    writesWithin wA.S0 [(0, 0, 80)] && wA.S0.regions == [88]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rdi == some (.reg .r13) && wB.S1.reg .rsp == some (.ptr 0 0) &&
    wB.S1.reg .r12 == some (.reg .rax) && kept5.all (fun q => wB.S1.reg q == some (.reg q)) &&
    writesWithin wB.S1 [(0, 0, 8)] && wB.S1.regions == [88]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 0) && wC.S0.reg .rcx == some (.ptr 0 16) &&
    wC.S0.reg .rdi == some (.reg .r15) && wC.S0.reg .rsi == some (.reg .r14) &&
    wC.S0.reg .rdx == some (.reg .rbx) && kept5.all (fun q => wC.S0.reg q == some (.reg q)) &&
    loadSym wC.S0.mem 0 16 8 == .lit 1 && loadSym wC.S0.mem 0 24 8 == .ptr 1 0 &&
    loadSym wC.S0.mem 0 32 8 == .lit 1 && loadSym wC.S0.mem 1 0 8 == .reg .rax &&
    loadSym wC.S0.mem 1 8 8 == .lit 0 && writesWithin wC.S0 [(0, 0, 40), (1, 0, 16)] &&
    wC.S0.regions == [88, 16]) = true := by decide +kernel

theorem wD_ok : (wD.S0.reg .rsp == some (.ptr 0 88) &&
    popsOk wD.S0 0 [(.rbx, 40), (.r12, 48), (.r13, 56), (.r14, 64), (.r15, 72)] && writesWithin wD.S0 [] &&
    wD.S0.regions == [88]) = true := by decide +kernel

end

end X86.Pilot.STCountWalks
