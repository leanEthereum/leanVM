module

public import X86.Pilot.EndGate

/-!
# The end statement's assumptions hold in the gate's host

`NonVacuity`'s host (`codeXHost`: libc's contracts at the allocator's traps, `dispatchC` at `dispatch`'s) with its
allocator (`pool`) satisfies every field of `X86.End.Assumptions` (`assumptions_hold`): libc's allocator (`codeLibc`),
the allocator's stack (none) within `allocStackBytes`, its one live block below `2^47` and above the null page
(`pool_hi`), its registry nonempty and above the null page (`base_lo`), and the pool's contract `PoolContractK`
(`codePoolK`). `dispatch` returns there with no task (`dispatch_returns`) and aborts with some: its contract runs no
task, so with a task it has no return, which `PoolContractK` permits (Abort satisfies every goal). A `dispatch` that
returns after running the task would call back into the program, which one external step cannot.

With `EndGate.args_gate`, the end statement's assumptions and its precondition hold together in one host
(`assumptions_args`, `assumptions_pre`).
-/

namespace X86.Pilot.EndGateAssume

open X86 X86.Code X86.Alloc X86.AllocModel X86.NonVacuity X86.End

@[expose] public section

/-- `dispatch`'s contract at its label. -/
theorem dispatch_ext : letI := codeXHost; XHost.ext (Labels.label dispatchLabel) = some dispatchC := by
  letI := codeXHost
  obtain ⟨hp, hm, hr, hc, hf⟩ := labels
  have e0 := trap_next rfl X86.Code.p308_in
  have e1 := trap_next rfl X86.Code.p309_in
  have e2 := trap_next rfl X86.Code.p310_in
  have e3 := trap_next rfl X86.Code.p311_in
  have hd : Labels.label dispatchLabel = Host.addrOf p308Offset + Int64.ofNat 0 + Int64.ofNat 2 + Int64.ofNat 0 +
      Int64.ofNat 2 + Int64.ofNat 0 + Int64.ofNat 2 + Int64.ofNat 0 + Int64.ofNat 2 := by
    rw [trap_label (l := dispatchLabel) rfl X86.Code.p312_in, ← e0, ← e1, ← e2]
    exact e3
  have d : ∀ x y : Nat, x < 2 ^ 16 → y < 2 ^ 16 → x ≠ y →
      Host.addrOf p308Offset + Int64.ofNat x ≠ Host.addrOf p308Offset + Int64.ofNat y := by
    intro x y hx hy hxy e
    have := congrArg Int64.toBitVec e
    simp only [Int64.toBitVec_add, Int64.toBitVec_ofNat'] at this
    bv_omega
  have norm : ∀ (A : Int64) (x y : Nat), A + Int64.ofNat x + Int64.ofNat y = A + Int64.ofNat (x + y) := by
    intro A x y
    rw [Int64.add_assoc, Int64.ofNat_add]
  simp only [norm] at hp hm hr hc hd
  have hf' : Labels.label "free" = Host.addrOf p308Offset + Int64.ofNat 0 := hf.trans (Int64.add_zero _).symm
  show codeExt _ = _
  unfold codeExt
  rw [ite_eq_right (by rw [hd, hm]; exact d _ _ (by decide) (by decide) (by decide)),
    ite_eq_right (by rw [hd, hc]; exact d _ _ (by decide) (by decide) (by decide)),
    ite_eq_right (by rw [hd, hp]; exact d _ _ (by decide) (by decide) (by decide)),
    ite_eq_right (by rw [hd, hr]; exact d _ _ (by decide) (by decide) (by decide)),
    ite_eq_right (by rw [hd, hf']; exact d _ _ (by decide) (by decide) (by decide)), ite_eq_left rfl]

/-- **The pool's contract** in the host: `dispatch` returns only with no task, memory unchanged. -/
theorem codePoolK : letI := codeXHost; PoolContractK poolStackBytes := by
  letI := codeXHost
  intro P TQ _ _ m _
  refine Spec.of_ext (Q := fun m m' => PoolPost poolStackBytes TQ m m' ∧ WinKept poolStackBytes m m') dispatch_ext
    (fun h => absurd h (by decide)) (fun m d _ hq => ?_) m trivial
  obtain ⟨h0, hd, hcs, hdf⟩ := hq
  exact ⟨⟨fun _ p _ => by rw [hd], fun hn => absurd h0 hn, hcs, hdf⟩, fun p _ hp => by rw [hd]; exact hp⟩

/-- **`dispatch` returns** with no task: its contract has a return there, so a run reaching it goes on. -/
theorem dispatch_returns (m : MachineData) (h0 : reg m .rdi = 0) :
    ∃ d, dispatchC.post m d ∧ rspOf d = rspOf m + 8#64 :=
  ⟨ret m (reg m .rax) m.dmem, show reg m .rdi = 0 ∧ _ ∧ _ ∧ _ from ⟨h0, rfl, ret_saved m _ _, rfl⟩, ret_rsp m _ _⟩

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
  exact ⟨codeLibc, Nat.zero_le _, pool_low, pool_hi, Nat.one_pos, base_lo, codePoolK⟩

/-- **The assumptions and `Args` together**: for any target whose image is the program's, guest and input of at most
`2^32` bytes and capacity up to `2^32`. -/
theorem assumptions_args (T : Target) (hT : T.image = image) (hg : T.guestBytes.length ≤ 2 ^ 32)
    (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat) (hc : cap ≤ 2 ^ 32) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ Assumptions ∧ ∃ m : MachineData,
      Args T stackBytes m ∧ inputOf m = input ∧ capOf m = cap := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := EndGate.args_gate T hT hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, assumptions_hold, _, ha, hin, hcap⟩

/-- **The assumptions and `Pre` together**, on every such input where the specification does not answer
`Error::Prove`. -/
theorem assumptions_pre (T : Target) (hT : T.image = image) (hg : T.guestBytes.length ≤ 2 ^ 32)
    (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat) (hc : cap ≤ 2 ^ 32)
    (hne : T.fvProve input cap ≠ .error T.proveErr) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ Assumptions ∧ ∃ m : MachineData, Pre T stackBytes m := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := EndGate.args_gate T hT hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, assumptions_hold, _, ha, by rw [hin, hcap]; exact hne⟩

end

end X86.Pilot.EndGateAssume
