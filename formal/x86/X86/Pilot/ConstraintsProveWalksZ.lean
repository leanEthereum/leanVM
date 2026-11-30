module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `Constraints_prove`: the entry's walk without airs

Walk `w10z` from directive 10 with the stack alone (no region at the airs, which `nA = 0` leaves unmapped): the
arguments stored, then to 71 when RDX is zero, else stuck at 18 (the first read of the airs).
-/

namespace X86.Pilot.ConstraintsProveWalksZ

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- Walk `w10z`'s start: region 0 the aligned frame. -/
def S10z : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w10z := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 834] 10
  S10z

theorem w10z_ok : (w10z.S0.reg .rax == some (.lit 0) && w10z.S0.reg .rbx == some (.lit 0) &&
    w10z.S0.reg .rsp == some (.ptr 0 32) && w10z.S0.reg .r13 == some (.lit 8) &&
    w10z.S0.reg .r15 == some (.reg .rdx) && w10z.S0.reg .rbp == some (.reg .rbp) &&
    loadSym w10z.S0.mem 0 648 8 == .reg .rdi && loadSym w10z.S0.mem 0 312 8 == .reg .rcx &&
    loadSym w10z.S0.mem 0 200 8 == .reg .r8 && loadSym w10z.S0.mem 0 344 8 == .reg .r9 &&
    writesWithin w10z.S0 [(0, 200, 208), (0, 312, 320), (0, 344, 352), (0, 648, 656)] &&
    w10z.S0.regions == [832]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksZ
