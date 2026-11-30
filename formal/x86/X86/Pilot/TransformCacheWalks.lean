module

public import X86.Spec.CallStep
public import X86.Code.F.Transform_in_cache_c61cfb78
public meta import X86.Code.F.Transform_in_cache_c61cfb78
public meta import X86.Sym

/-!
# `transform_in_cache`, the walks

Region 0 is the frame: 96 bytes from 88 below the return address (the return address at 88, the pushes at 40 to 80,
`num_ntts` at 24, the bottom half's address at 32, a callee's return address at 8, `butterfly`'s push at 0). The loop's
head is directive 16; its turn calls `twiddle` (back at 27), `butterfly` (back at 34) and itself (back at 43).
-/

namespace X86.Pilot.TransformCache

open X86.Sym X86.Code.F.Transform_in_cache_c61cfb78

@[expose] public section

def twL : Label := "_RNvMNtCs7AEUeLLfiuW_10stable_pcs3nttNtB2_14AdditiveNttF647twiddle"
def bfL : Label := "_RNvNtCs7AEUeLLfiuW_10stable_pcs3ntt9butterfly"
def selfL : Label := "_RNvMNtCs7AEUeLLfiuW_10stable_pcs3nttNtB2_14AdditiveNttF6418transform_in_cache"

def SE : SState := init [96] [(.rsp, .ptr 0 88)]
def SL : SState := init [96] [(.rsp, .ptr 0 16)]

sym_walk wE := run code jumps [16] 0 SE
sym_walk wL := run code jumps [16] 16 SL
sym_walk wA := run code jumps [16] 27 SL
sym_walk wB := run code jumps [16] 34 SL
sym_walk wC := run code jumps [16] 43 SL

/-- Half of R13. -/
def halfS : Sym := .bin .shr .W64 (.reg .r13) (.lit 1)
/-- The bottom half's address. -/
def botS : Sym := .bin .add .W64 (.reg .rbp) (.bin .mul .W64 halfS (.lit 8))

def keepL (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 96) && csOk wE.S0 && wE.S0.mem == [] &&
    wE.S1.reg .rbx == some (.reg .r9) && wE.S1.reg .rbp == some (.reg .rsi) && wE.S1.reg .rsp == some (.ptr 0 16) &&
    wE.S1.reg .r13 == some (.reg .rdx) && wE.S1.reg .r14 == some (.reg .r8) && wE.S1.reg .r15 == some (.reg .rdi) &&
    loadSym wE.S1.mem 0 24 8 == .reg .rcx && loadSym wE.S1.mem 0 40 8 == .reg .rbx &&
    loadSym wE.S1.mem 0 48 8 == .reg .r12 && loadSym wE.S1.mem 0 56 8 == .reg .r13 &&
    loadSym wE.S1.mem 0 64 8 == .reg .r14 && loadSym wE.S1.mem 0 72 8 == .reg .r15 &&
    loadSym wE.S1.mem 0 80 8 == .reg .rbp && loadSym wE.S1.mem 0 88 8 == .load 0 88 8 &&
    writesWithin wE.S1 [(0, 24, 88)] && wE.S1.regions == [96]) = true := by decide +kernel

theorem wL_ok : (wL.S0.reg .rax == some botS && wL.S0.reg .rdx == some (.reg .rbx) &&
    wL.S0.reg .rsi == some (.reg .r14) && wL.S0.reg .rdi == some (.reg .r15) && wL.S0.reg .rsp == some (.ptr 0 8) &&
    wL.S0.reg .r12 == some halfS && wL.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) halfS) &&
    keepL wL.S0 [.rbx, .rbp, .r14, .r15] && loadSym wL.S0.mem 0 32 8 == botS &&
    writesWithin wL.S0 [(0, 8, 16), (0, 32, 40)] && wL.S0.regions == [96]) = true := by decide +kernel

theorem wA_ok : (wA.S0.reg .rcx == some (.reg .r13) &&
    wA.S0.reg .rdx == some (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .r12) (.lit 8))) &&
    wA.S0.reg .rsi == some (.reg .r12) && wA.S0.reg .rdi == some (.reg .rbp) && wA.S0.reg .rsp == some (.ptr 0 8) &&
    wA.S0.reg .r8 == some (.reg .rax) && keepL wA.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] &&
    writesWithin wA.S0 [(0, 8, 16)] && wA.S0.regions == [96]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rcx == some (.load 0 24 8) && wB.S0.reg .rdx == some (.reg .r12) &&
    wB.S0.reg .rsi == some (.reg .rbp) && wB.S0.reg .rdi == some (.reg .r15) && wB.S0.reg .rsp == some (.ptr 0 8) &&
    wB.S0.reg .r8 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    wB.S0.reg .r9 == some (.bin .add .W64 (.reg .rbx) (.reg .rbx)) && wB.S0.reg .r12 == some (.load 0 24 8) &&
    wB.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && keepL wB.S0 [.rbx, .rbp, .r13, .r15] &&
    writesWithin wB.S0 [(0, 8, 16)] && wB.S0.regions == [96]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rbx == some (.bin .add .W64 (.bin .mul .W64 (.reg .rbx) (.lit 2)) (.lit 1)) &&
    wC.S0.reg .rbp == some (.load 0 32 8) && wC.S0.reg .rsp == some (.ptr 0 16) &&
    keepL wC.S0 [.r12, .r13, .r14, .r15] && wC.S0.mem == [] && wC.S0.regions == [96] &&
    wC.S1.reg .rsp == some (.ptr 0 96) &&
    popsOk wC.S1 0 [(.rbx, 40), (.r12, 48), (.r13, 56), (.r14, 64), (.r15, 72), (.rbp, 80)] &&
    wC.S1.mem == [] && wC.S1.regions == [96]) = true := by decide +kernel

end

end X86.Pilot.TransformCache
