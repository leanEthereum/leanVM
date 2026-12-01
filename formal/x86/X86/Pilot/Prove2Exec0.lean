module

public import X86.Pilot.Prove2Kit
public import X86.Pilot.Prove2WalksA
public import X86.Sym.Gf2
public meta import X86.Sym

/-!
# `StableProver::prove`: the entry to `execute_scalars`' call, or `InvalidRate`

Walk `w0` (the pushes, the frame, the statement copied to frame 856, the rate check): a rate outside `1..=4` returns
`Err(InvalidRate(log_inv_rate))` (`Ret`, the model's `whole_rate`); a valid one reaches `execute_scalars`' entry with
its arguments (`Call0`). The walk's paths that leave the copy loop after one turn are spurious (`loopBit`). `execOk_of`:
`ExecOk` from the call's step `ExecCallOk` (`execute_scalars`' contract, for an instantiation of its meaning).
-/

namespace X86.Pilot.Prove2Exec0

open X86 X86.Sym X86.Sym.Gf2 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Cfg
  X86.Pilot.Prove2Model X86.Pilot.Prove2Defs X86.Pilot.Prove2Cuts X86.Pilot.Prove2Spec X86.Pilot.Prove2Kit
  X86.Pilot.Prove2WalksA
open X86.Pilot.StackOpenDefs (at' wsAt)
open X86.Pilot.StackOpenModel hiding Callees

@[expose] public section

/-- `execute_scalars`' label. -/
def esL : Label := "_RNvNtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu7execute15execute_scalars"

/-- `log_inv_rate - 1 < 4` as numbers. -/
theorem subOne (x : Nat) (hx : x < 18446744073709551616) :
    (x + 18446744073709551615) % 18446744073709551616 < 4 ↔ 1 ≤ x ∧ x ≤ 4 := by
  rcases Nat.eq_zero_or_pos x with h0 | h0
  · subst h0
    exact ⟨fun h => absurd h (by decide), fun h => absurd h.1 (by decide)⟩
  · rw [show x + 18446744073709551615 = x - 1 + 18446744073709551616 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

section
variable [XHostV] [AllocModel]

end

end

end X86.Pilot.Prove2Exec0
