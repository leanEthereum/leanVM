module

public import X86.Pilot.StackOpenBasisKit
public import X86.Pilot.StackOpenWalksB
public import X86.Pilot.AllocZeroed

/-!
# `stack_open::open`'s basis: `lambda`'s powers (`b283`, cut 283 to 288)

Walk `w283b` (RBX and RDI frame 1128, RSI RAX, RCX the frame's `n + 1 + p` at 64), then `field::powers` by its
contract: the block fresh (`Fresh`, `Adds`), slot `t` holding `powF gS lambda t` (`lamsOf`), owned (no byte of the
erased entry); the rest by `Fix281.moveC`.
-/

namespace X86.Pilot.StackOpenBasis

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.StackOpenModel X86.Pilot.StackOpenDefs X86.Pilot.StackOpenCuts X86.Pilot.StackOpenPs
  X86.Pilot.StackOpenSpec X86.Pilot.StackOpenWalksB X86.Code.F.Stack_open_open_f2283302 X86.Pilot.StackOpenHead

@[expose] public section

/-- `field::powers`' label. -/
def powL : Label := X86.Code.F.Field_powers_c14b1e57.sym

section
variable [XHostV] [AllocModel]

/-- The terms' count is at most 512. -/
theorem nt_le {C : Callees} {K : Nat} {m : MachineData} (hpre : Pre C K m) : clN m + 1 + nPts m ≤ 512 := by
  have := hpre.ck.max
  rw [ringOf_len, claimsOf_len] at this
  omega

end

end

end X86.Pilot.StackOpenBasis
