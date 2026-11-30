module

public import X86.Pilot.EndGateAssume
public import X86.Cfg.EndStatementMT

/-!
# The multithreaded end statement's assumptions hold in the gate's host

`EndGateAssume`'s host (`codeXHost`, `dispatchC` at `dispatch`'s label) with its allocator satisfies
`X86.EndMT.AssumptionsMT` (`assumptionsMT_hold`): its `dispatch` returns with no task, memory unchanged (the join over
the empty tiling), and aborts with some, which `PoolContractMT` permits (Abort satisfies every goal), for both the
families that allocate and those that do not (`codePoolMT`). With `EndGate.args_gate`, the assumptions and the end
statement's precondition hold together (`assumptionsMT_pre`).
-/

namespace X86.Pilot.MTGate

open X86 X86.Code X86.AllocModel X86.NonVacuity X86.EndMT X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.EndGateAssume

@[expose] public section

/-- No task: `n_tasks` zero. -/
theorem nOf_zero {m : MachineData} (h : reg m .rdi = 0) : nOf m = 0 := by
  unfold nOf
  rw [h]
  rfl

/-- **The multithreaded pool contract** in the gate's host: `dispatch` returns only with no task, memory unchanged. -/
theorem codePoolMT : letI := codeXHost; letI := pool; PoolContractMT X86.End.poolStackBytes := by
  letI := codeXHost
  letI := pool
  refine ⟨fun F m _ ↦ ?_, fun F m _ ↦ ?_⟩
  · refine Spec.of_ext (Q := DispatchKit.Post X86.End.poolStackBytes F) dispatch_ext
      (fun h => absurd h (by decide)) (fun m d _ hq => ?_) m trivial
    obtain ⟨h0, hd, hcs, hdf⟩ := hq
    exact ⟨Joined.zero (nOf_zero h0), fun p _ => by rw [hd], hcs, fun p hp => by rw [hd]; exact hp, hdf⟩
  · refine Spec.of_ext (Q := APost X86.End.poolStackBytes F) dispatch_ext
      (fun h => absurd h (by decide)) (fun m d _ hq => ?_) m trivial
    obtain ⟨h0, hd, hcs, hdf⟩ := hq
    exact ⟨AJoined.zero (nOf_zero h0), fun p _ => by rw [hd], fun q _ => by rw [hd], hcs,
      fun p hp => by rw [hd]; exact hp, hdf⟩

/-- **The multithreaded end statement's assumptions hold** in the gate's host. -/
theorem assumptionsMT_hold : letI := codeXHost; letI := pool; AssumptionsMT := by
  letI := codeXHost
  letI := pool
  exact ⟨codeLibc, Nat.zero_le _, pool_low, pool_hi, Nat.one_pos, base_lo, codePoolMT⟩

/-- **The assumptions and the precondition together**, on every input of at most `2^32` bytes, capacity up to
`2^32`, where the specification does not answer `Error::Prove`. -/
theorem assumptionsMT_pre (T : X86.End.Target) (hT : T.image = image) (hg : T.guestBytes.length ≤ 2 ^ 32)
    (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat) (hc : cap ≤ 2 ^ 32)
    (hne : T.fvProve input cap ≠ .error T.proveErr) :
    ∃ (_ : XHost) (_ : AllocModel), Host.prog = prog ∧ AssumptionsMT ∧ ∃ m : MachineData,
      X86.End.Pre T X86.End.stackBytes m := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := EndGate.args_gate T hT hg input hi cap hc
  exact ⟨codeXHost, pool, rfl, assumptionsMT_hold, _, ha, by rw [hin, hcap]; exact hne⟩

end

end X86.Pilot.MTGate
