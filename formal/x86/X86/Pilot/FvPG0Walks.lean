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
/-- The header's facts at 157 and 49. -/
def hdOk (S : SState) : Bool :=
  S.reg .rsp == some (Sym.ptr 0 16) && S.regions == [19680] &&
    writesWithin S [(0, 48, 520)] &&
    loadSym S.mem 0 48 8 == .load 0 1940 4 && loadSym S.mem 0 64 8 == .load 0 64 8 &&
    loadSym S.mem 0 104 8 == .reg .r15 &&
    loadSym S.mem 0 120 4 == .load 0 1944 4 && loadSym S.mem 0 128 4 == .load 0 1936 4 &&
    loadSym S.mem 0 272 8 == .reg .rbx && loadSym S.mem 0 280 8 == .reg .r14 &&
    loadSym S.mem 0 496 8 == .lit 0 && loadSym S.mem 0 504 8 == .lit 8 && loadSym S.mem 0 512 8 == .lit 0

end

end X86.Pilot.FvPG0Walks
