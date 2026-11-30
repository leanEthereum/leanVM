module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Push_packed_e3db89c8
public meta import X86.Code.F.Push_packed_e3db89c8
public meta import X86.Sym

/-!
# The walks of `Hints::push_packed`

Region 0 is the frame: 72 bytes up to the return address's end (the call slot at 0, the entry's header at 8..32, the
pushes at 32..64). `wA`: the pushes, the call of `malloc(16)`. `wB`: its result tested, the 16 bytes copied (region 1
the source, region 2 the block), the header `[1, p, 1]` written, the call of `Hints::push`. `wC`: the pops, the return.
-/

namespace X86.Pilot.STPackedWalks

open X86 X86.Sym X86.Code.F.Push_packed_e3db89c8

@[expose] public section

def SA : SState := init [72] [(.rsp, .ptr 0 64)]
def SB : SState := init [72, 16, 16] [(.rsp, .ptr 0 8), (.r12, .ptr 1 0), (.rax, .ptr 2 0)]
def SC : SState := init [72] [(.rsp, .ptr 0 8)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 12 SB
sym_walk wC := run code jumps [] 25 SC

def kept2 : List Reg64 := [.rbp, .r13]
def kept5 : List Reg64 := [.rbx, .rbp, .r13, .r14, .r15]

theorem wA_ok : (wA.S0.reg .rdi == some (.lit 16) && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .rbx == some (.reg .rdx) && wA.S0.reg .r12 == some (.reg .rcx) &&
    wA.S0.reg .r14 == some (.reg .rsi) && wA.S0.reg .r15 == some (.reg .rdi) &&
    kept2.all (fun q => wA.S0.reg q == some (.reg q)) &&
    loadSym wA.S0.mem 0 32 8 == .reg .rbx && loadSym wA.S0.mem 0 40 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 48 8 == .reg .r14 && loadSym wA.S0.mem 0 56 8 == .reg .r15 &&
    loadSym wA.S0.mem 0 64 8 == .load 0 64 8 && writesWithin wA.S0 [(0, 0, 64)] &&
    wA.S0.regions == [72]) = true := by decide +kernel

theorem wB_ok : (wB.S1.reg .rsp == some (.ptr 0 0) && wB.S1.reg .rcx == some (.ptr 0 8) &&
    wB.S1.reg .rdi == some (.reg .r15) && wB.S1.reg .rsi == some (.reg .r14) &&
    wB.S1.reg .rdx == some (.reg .rbx) && kept5.all (fun q => wB.S1.reg q == some (.reg q)) &&
    loadSym wB.S1.mem 0 8 8 == .lit 1 && loadSym wB.S1.mem 0 16 8 == .ptr 2 0 &&
    loadSym wB.S1.mem 0 24 8 == .lit 1 && copyOk wB.S1.mem 2 0 1 0 16 &&
    writesWithin wB.S1 [(0, 0, 32), (2, 0, 16)] && wB.S1.regions == [72, 16, 16]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 72) &&
    popsOk wC.S0 0 [(.rbx, 32), (.r12, 40), (.r14, 48), (.r15, 56)] && writesWithin wC.S0 [] &&
    wC.S0.regions == [72]) = true := by decide +kernel

end

end X86.Pilot.STPackedWalks
