module

public import X86.Pilot.NC3BodyWalks1
public meta import X86.Pilot.NC3BodyWalks1
public meta import X86.Code.F.New_call_3
public meta import X86.Sym
public meta import X86.Sym.Div

/-!
# `product::polynomial`'s pool task (`New_call_3`): the walk to `layer.task(j)`'s `DIV`s

From 93 (`NC3BodyWalks1.SV`): the closure's words to `held`, then the `DIV` at 32 bits (leaf 1, at 119) or 64 bits
(leaf 2, at 112); the facts on its leaves' states, decided here.
-/

namespace X86.Pilot.NC3BodyS93Walks

open X86.Sym X86.Code.F.New_call_3 X86.Pilot.NC3Walks

@[expose] public section

sym_walk wV := run code jumps [112, 119] 93 NC3BodyWalks1.SV

theorem wV_ok : (wV.S1.reg .rax == some (.un .trunc .W32 (.load 0 96 8)) && wV.S2.reg .rax == some (.load 0 96 8) &&
    wV.S1.reg .rcx == some (.load 4 16 8) && wV.S2.reg .rcx == some (.load 4 16 8)) = true := by decide +kernel

theorem wV_dx : (wV.S1.getR (.low .rdx .W32) == some (.lit 0) && wV.S2.getR (.low .rdx .W64) == some (.lit 0)) =
    true := by decide +kernel

theorem wV_d64 : (divState .W64 .rcx wV.S2).isSome = true := by decide +kernel
theorem wV_d32 : (divState .W32 .rcx wV.S1).isSome = true := by decide +kernel
theorem lV1 : leafState (run code jumps [112, 119] 93 NC3BodyWalks1.SV) 1 NC3BodyWalks1.SV = wV.S1 := by
  rw [wV]; rfl
theorem lV2 : leafState (run code jumps [112, 119] 93 NC3BodyWalks1.SV) 2 NC3BodyWalks1.SV = wV.S2 := by
  rw [wV]; rfl

end

end X86.Pilot.NC3BodyS93Walks
