module

public import X86.Pilot.NewCall0XChW
public meta import X86.Code.F.New_call
public meta import X86.Pilot.NewCall0XChW
public meta import X86.Sym

/-!
# `New_call`'s `chain_ends` loop: the collection's walk on a full vector

`w268f`: 268 without the element's region, for a full vector (no room for the element; the push's store, leaf 2,
is refuted by the proof): the end (342), not running (268), `grow_amortized` (back at 283).
-/

namespace X86.Pilot.NewCall0XChW2

open X86.Sym X86.Code.F.New_call X86.Pilot.NewCall0WBase X86.Pilot.NewCall0XChW

@[expose] public section

/-- 268 (RCX 58, R13 below 59), no element region. -/
def I268f : SState := ((init [3392] [(.rcx, .lit 58), (.rsp, .ptr 0 16)]).withAlign 0 4).withBound (.reg .r13) 59

sym_walk w268f := run code jumps cuts 268 I268f

theorem w268f_ok : (keeps w268f.S0 [.rax, .rbx, .rbp, .r12, .r13, .r14, .r15] &&
    w268f.S0.reg .rcx == some (.lit 58) && w268f.S0.reg .rsp == some (.ptr 0 16) && w268f.S0.mem == [] &&
    keeps w268f.S1 [.rax, .rbx, .r12, .r14, .r15] && w268f.S1.reg .rcx == some (.lit 58) &&
    w268f.S1.reg .rbp == some (.reg .r13) && w268f.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w268f.S1.reg .rsp == some (.ptr 0 16) && w268f.S1.mem == [] &&
    keeps w268f.S3 [.rbx, .r12, .r14, .r15] && w268f.S3.reg .rbp == some (.reg .r13) &&
    w268f.S3.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && w268f.S3.reg .rdi == some (.ptr 0 2256) &&
    w268f.S3.reg .rsi == some (.reg .r15) && w268f.S3.reg .rdx == some (.lit 1) &&
    w268f.S3.reg .rcx == some (.lit 8) && w268f.S3.reg .r8 == some (.lit 8) &&
    w268f.S3.reg .rsp == some (.ptr 0 8) && loadSym w268f.S3.mem 0 8 8 == .retAddr &&
    writesWithin w268f.S3 [(0, 8, 16)] && w268f.S3.regions == [3392]) = true := by
  decide +kernel

end

end X86.Pilot.NewCall0XChW2
