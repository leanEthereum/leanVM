module

public import X86.Pilot.EndGate

/-!
# The end statement's assumptions hold in the gate's host

`NonVacuity`'s host (`codeXHost`: libc's contracts at the allocator's traps) with its allocator (`pool`) satisfies
every field of `X86.End.Assumptions` (`assumptions_hold`): libc's allocator (`codeLibc`), the allocator's stack (none)
within `allocStackBytes`, its one live block below `2^47` and above the null page (`pool_hi`), its registry nonempty
and above the null page (`base_lo`).

With `EndGate.args_gate`, the end statement's assumptions and its precondition hold together in one host
(`assumptions_args`, `assumptions_pre`).
-/

namespace X86.Pilot.EndGateAssume

open X86 X86.Code X86.Alloc X86.AllocModel X86.NonVacuity X86.End

@[expose] public section

/-- The pool's live block ends below `2^47`. -/
theorem pool_low : letI := pool; ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 47 := by
  letI := pool
  intro d p n hl
  have h : (if d.get? regB = some 1 ∧ p = blkP then some 16 else none) = some n := hl
  by_cases hc : d.get? regB = some 1 ∧ p = blkP
  · rw [ite_eq_left hc] at h
    cases h
    rw [hc.2]
    decide
  · rw [ite_eq_right hc] at h
    exact nomatch h

/-- The pool's live block starts above the null page. -/
theorem pool_hi : letI := pool; ∀ d p n, AllocModel.live d p = some n → 4096 ≤ p.toNat := by
  letI := pool
  intro d p n hl
  have h : (if d.get? regB = some 1 ∧ p = blkP then some 16 else none) = some n := hl
  by_cases hc : d.get? regB = some 1 ∧ p = blkP
  · rw [hc.2]
    decide
  · rw [ite_eq_right hc] at h
    exact nomatch h

/-- The registry's byte is above the null page. -/
theorem base_lo : letI := pool; 4096 ≤ AllocModel.base.toNat := by
  letI := pool
  show 4096 ≤ regB.toNat
  decide

/-- **The end statement's assumptions hold** in the gate's host. -/
theorem assumptions_hold : letI := codeXHost; letI := pool; Assumptions := by
  letI := codeXHost
  letI := pool
  exact ⟨codeLibc, Nat.zero_le _, pool_low, pool_hi, Nat.one_pos, base_lo⟩

/-- **The assumptions and `Args` together**: for any target whose image and statics are the program's, guest and
input of at most `2^32` bytes and capacity up to `2^32`. -/
theorem assumptions_args (T : Target) (hT : T.image = image) (hTs : T.statics = statics)
    (hg : T.guestBytes.length ≤ 2 ^ 32) (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat)
    (hc : cap ≤ 2 ^ 32) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ Assumptions ∧ ∃ m : MachineData,
      Args T stackBytes m ∧ inputOf m = input ∧ capOf m = cap := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := EndGate.args_gate T hT hTs hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, assumptions_hold, _, ha, hin, hcap⟩

/-- **The assumptions and `Pre` together**, on every such input where the specification does not answer
`Error::Prove`. -/
theorem assumptions_pre (T : Target) (hT : T.image = image) (hTs : T.statics = statics)
    (hg : T.guestBytes.length ≤ 2 ^ 32) (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat)
    (hc : cap ≤ 2 ^ 32)
    (hne : T.fvProve input cap ≠ .error T.proveErr) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ Assumptions ∧ ∃ m : MachineData, PreS T stackBytes m := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := EndGate.args_gate T hT hTs hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, assumptions_hold, _, ⟨ha, by rw [hin, hcap]; exact hne⟩, EndGate.gate_single _ _ _⟩

end

end X86.Pilot.EndGateAssume
