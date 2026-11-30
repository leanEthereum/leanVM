module

public import X86.Auto.FI3Cuts
public import X86.Auto.Leaf
public meta import X86.Auto.FI3Cuts
public meta import X86.Sym

/-!
# `From_iter_3`: every edge of the inferred cuts, decided

The walks from the entry, back from `__rust_alloc`, the loop's head and slot `j`, and each edge the proof takes as one
kernel decision over `FI3Cuts`' inferred templates: the call to `__rust_alloc` (its result the buffer), the loop's
entry (`j = 0`, `base`'s word carved), the call to `coord` (its output the frame's 32 bytes at 48), slot `j` carved,
the back edge, the two returns. What is left of the proof is semantic (section 6.3 of the design notes).
-/

namespace X86.Auto.FI3

open X86 X86.Sym X86.Cfg X86.Code.F.From_iter_1798d114

@[expose] public section

auto_walk wE := run code jumps (heads code jumps) 0 cE.toCut2.S
auto_walk wA := run code jumps (heads code jumps) cA.i cA.toCut2.S
auto_walk wH := run code jumps (heads code jumps) cH.i cH.toCut2.S
auto_walk wS := run code jumps (heads code jumps) cS.i cS.toCut2.S

theorem allocOk :
    callOk2H named [(.rax, 22)] [] cE cA (relinE named cE.toCut cA.toCut wE.S2) (limOf wE.S2) [] = true := by
  decide +kernel
theorem loopOk : nextOkH [(18, .lit 0), (21, .load 1 16 8)] cA { cH with heap := cA.heap } wA.S2 = true := by
  decide +kernel
theorem coordOk : callOk2H [] [] [] cH cC (relinE [] cH.toCut cC.toCut wH.S0) (limOf wH.S0) [(0, 48, 80)] = true := by
  decide +kernel
/-- The loop's entry as `leafAddCarve` takes it: `base`'s word added as a heap range, then carved. -/
theorem loopAddOk : addOk [(18, .lit 0), (21, .load 1 16 8)] cA (preCut cH 3) wA.S2 = true := by decide +kernel
theorem loopCarveOk : carveOk (preCut cH 3) cH 21 8 1 (.var 21) = true := by decide +kernel
theorem slotOk : carveOk cC cS 23 32 0 elemX = true := by decide +kernel
theorem backOk : nextOkH [] cS cH wS.S0 = true := by decide +kernel
theorem retOk0 : retOkW 128 cE wE.S0 (.var 16) [2] = true := by decide +kernel
theorem retOk1 : retOkW 128 cS wS.S1 (.var 16) [2, 3] = true := by decide +kernel

end

end X86.Auto.FI3
