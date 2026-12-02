module

public import X86.Auto.ADS458Cuts
public import X86.Auto.Leaf
public import X86.Auto.Outer
public meta import X86.Auto.ADSTpl
public meta import X86.Auto.ADS458Cuts
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`, step `c458`: the walks

From the loop head to the call, and from the call's return to the loop head or the exit.
-/

namespace X86.Auto.ADS

open X86 X86.Sym X86.Cfg X86.Auto X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

auto_walk w458 := run code jumps sk2.stops t458.i t458.toCut2.S
auto_walk w465 := run code jumps sk2.stops r1.i r1.toCut2.S

/-- The call's output ranges: the return slot, the headers and the transcript. -/
def climR : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 80, 176), (0, 192, 752)]

theorem okRd : callOkO [] 800 [] [] t458 r1 w458.S0 climR = true := by decide +kernel

theorem limRd : limOf w458.S0 = [(0, 0, 8)] := by decide +kernel

theorem okFc : frameCall t458.toCut w458.S0 800 = true := by decide +kernel

theorem okFoot : footIn t458 800 (t458.dirty ++ limOf w458.S0) = true := by decide +kernel

theorem sRdi : w458.S0.reg .rdi = some (.ptr 0 520) := by decide +kernel
theorem sRsi : w458.S0.reg .rsi = some (.ptr 0 192) := by decide +kernel
theorem sRdx : w458.S0.reg .rdx = some (.ptr 0 80) := by decide +kernel
theorem sRcx : w458.S0.reg .rcx = some (.ptr 0 152) := by decide +kernel
theorem sR8 : w458.S0.reg .r8 = some (.ptr 0 104) := by decide +kernel

end

end X86.Auto.ADS
