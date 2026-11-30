module

public import X86.Spec.Kit
public import X86.Pilot.FvPGFill
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym
public meta import X86.Pilot.FvPTail

/-!
# `leanvm_fv_prove`: the walks of the guest's header

Region 0 the stack from 16 below the frame (19680 bytes). `w0` from the entry (RSP at 19672): the pushes, the frame
(its probes), the input's pointer to 48, the reader (the guest) to 10608, the call of `Reader::fill` of three words
to 1920. `w29` (RSP at 16): `fill` failing (to 1102, RAX 0), else the header's words to 112, 104 and 32, the output
and the input's length to 256, 264 and 88, the instructions' vector `(0, 8, 0)` at 480; with no instruction to 157,
else to 49.
-/

namespace X86.Pilot.FvPG0Walks

open X86.Sym X86.Code.F.Leanvm_fv_prove

@[expose] public section

/-- The entry: RSP at 19672. -/
def SE : SState := init [19680] [(.rsp, .ptr 0 19672)]

sym_walk w0 := run code jumps [] 0 SE
sym_walk w29 := run code jumps [49, 157, 1102] 29 FvPOwn.S0

theorem f0 : (w0.S0.reg .rsp == some (Sym.ptr 0 8) && w0.S0.regions == [19680] &&
    w0.S0.reg .rdi == some (Sym.ptr 0 10624) && w0.S0.reg .rsi == some (Sym.ptr 0 1936) &&
    w0.S0.reg .rdx == some (Sym.lit 3) && w0.S0.reg .rbx == some (Sym.reg .r8) &&
    w0.S0.reg .r14 == some (Sym.reg .r9) &&
    w0.S0.reg .r15 == some (Sym.reg .rcx) && writesWithin w0.S0 [(0, 8, 19672)] &&
    loadSym w0.S0.mem 0 64 8 == .reg .rdx && loadSym w0.S0.mem 0 10624 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 10632 8 == .reg .rsi && loadSym w0.S0.mem 0 19624 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 19632 8 == .reg .r12 && loadSym w0.S0.mem 0 19640 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 19648 8 == .reg .r14 && loadSym w0.S0.mem 0 19656 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 19664 8 == .reg .rbp) = true := by decide +kernel

/-- The header's facts at 157 and 49. -/
def hdOk (S : SState) : Bool :=
  S.reg .rsp == some (Sym.ptr 0 16) && S.regions == [19680] &&
    writesWithin S [(0, 48, 520)] &&
    loadSym S.mem 0 48 8 == .load 0 1940 4 && loadSym S.mem 0 64 8 == .load 0 64 8 &&
    loadSym S.mem 0 104 8 == .reg .r15 &&
    loadSym S.mem 0 120 4 == .load 0 1944 4 && loadSym S.mem 0 128 4 == .load 0 1936 4 &&
    loadSym S.mem 0 272 8 == .reg .rbx && loadSym S.mem 0 280 8 == .reg .r14 &&
    loadSym S.mem 0 496 8 == .lit 0 && loadSym S.mem 0 504 8 == .lit 8 && loadSym S.mem 0 512 8 == .lit 0

theorem f29 : (w29.S0.reg .rax == some (Sym.lit 0) && w29.S0.reg .rsp == some (Sym.ptr 0 16) &&
    w29.S0.mem == [] && writesWithin w29.S0 [(0, 48, 520)] &&
    hdOk w29.S1 && hdOk w29.S2 && w29.S2.reg .rbp == some (Sym.lit 8) && w29.S2.reg .r12 == some (Sym.lit 32) &&
    w29.S2.reg .r13 == some (Sym.lit 0)) = true := by decide +kernel

end

end X86.Pilot.FvPG0Walks
