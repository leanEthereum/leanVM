module

public import X86.Spec.Kit
public import X86.Code.F.Leaf_prove_balance_bdf7219a
public meta import X86.Code.F.Leaf_prove_balance_bdf7219a
public meta import X86.Sym

/-!
# `prove_balance`: walks of the spare buffers' loop (911 to 911 or 952)

Cuts: the standard ones and the loop's exit (952). R13 literal per tree `t` (`160 + 24 t`), so the rows' length
and the spare buffer's header are frame words. Walks `wS t` (911: the length test, the truncation, or the call of
`__rust_alloc`), `wT t` (934, after `dispatch`: the old block's capacity test, the header, or the call of `free`),
`wU t` (938, after `free`: the header). Region 0 is the frame from `B - 32`.
-/

namespace X86.Pilot.LeafBalanceSW

open X86.Sym X86.Code.F.Leaf_prove_balance_bdf7219a

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Tree `t`'s rows' length; the spare buffer's length it needs. -/
def lenR (t : Nat) : Sym := .load 0 (448 + 48 * t) 8
def needS (t : Nat) : Sym := .bin .and .W64 (.bin .add .W64 (.lit 127) (.bin .shr .W64 (lenR t) (.lit 1))) (.reg .r14)

/-- The start at tree `t`. -/
def SS (t : Nat) : SState := (init [2400] [(.rsp, .ptr 0 32), (.r13, .lit (160 + 24 * t))]).withAlign 0 5
end

end X86.Pilot.LeafBalanceSW
