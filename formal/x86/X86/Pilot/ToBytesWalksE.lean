module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# The walks of `AggregateProof::to_bytes`'s phase end

Drafted by `scripts/walkgen.py To_bytes --no-unroll --cuts ...` (`cuts`); see `ToBytesWalksA`.
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w501` from directive 501, `.LTo_bytes_76:`. -/
def S501 : SState := (init [288] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w507` from directive 507, `.LTo_bytes_78:`. -/
def S507 : SState := (init [288] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w501 := run code jumps cuts 501 S501
sym_walk w507 := run code jumps cuts 507 S507

theorem w501_ok : (w501.S0.reg .rax == some (.lit 0) && w501.S0.reg .rsi == some (.load 0 184 8) &&
    w501.S0.reg .rsp == some (.ptr 0 16) && w501.S0.reg .r14 == some (.ptr 0 36) && w501.S0.mem == [] &&
    w501.S0.regions == [288] && w501.S1.reg .rdi == some (.load 0 80 8) && w501.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w501.S1.mem 0 8 8 == .retAddr && writesWithin w501.S1 [(0, 8, 16)] &&
    w501.S1.regions == [288]) = true := by
  decide +kernel

theorem w507_ok : (w507.S0.reg .rax == some (.lit 0) && w507.S0.reg .rsi == some (.load 0 184 8) &&
    w507.S0.reg .rsp == some (.ptr 0 16) && w507.S0.reg .r14 == some (.ptr 0 36) && w507.S0.mem == [] &&
    w507.S0.regions == [288]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
