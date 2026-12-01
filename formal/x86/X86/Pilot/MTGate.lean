module

public import X86.Pilot.EndGateAssume
public import X86.Cfg.EndStatementMT

/-!
# The multithreaded end statement's hypotheses hold together

In a host of the program (`NonVacuity.codeXHost`) with its allocator (`NonVacuity.pool`), every hypothesis of
`X86.EndMT.EndStatementMT` holds at once (`mt_hyps`): the assumptions (`AssumptionsMT`), the oracle's parameters
(`ConcEnv`: a 2 MiB stack, a 16-byte TLS image holding `IN_TASK`'s byte, no `errno` byte), and a machine whose only
thread is at the given entry and meets the precondition (`PreMT`): `EndGate`'s state as its registers and memory, the
registry the allocator model's, any spurious-wake-up budget. So the statement is not vacuous by its hypotheses, for any
input of at most `2^32` bytes and capacity up to `2^32` where the specification does not answer `Error::Prove`.
-/

namespace X86.Pilot.MTGate

open X86 X86.Code X86.Conc X86.End X86.EndMT X86.NonVacuity

@[expose] public section

/-- The gate's thread: `EndGate`'s state at `entry`, running, budget `b`. -/
noncomputable def gateThread (gb input : List UInt8) (cap : Nat) (entry : Int64) (b : Nat) : Thread :=
  ⟨EndGate.gateState gb input cap, entry, .run, b⟩

/-- The gate's machine: the gate's thread alone over its memory, the allocator model's registry. -/
noncomputable def gateMachine (gb input : List UInt8) (cap : Nat) (entry : Int64) (b : Nat) : CState :=
  letI := pool
  ⟨(EndGate.gateState gb input cap).dmem, fun j ↦ if j = 0 then some (gateThread gb input cap entry b) else none,
    AllocModel.live (EndGate.gateState gb input cap).dmem⟩

theorem gate_tdata (gb input : List UInt8) (cap : Nat) (entry : Int64) (b : Nat) :
    tdata (gateThread gb input cap entry b) (gateMachine gb input cap entry b).mem = EndGate.gateState gb input cap :=
  rfl

/-- `IN_TASK`'s offset from the thread pointer in the program. -/
theorem tpoff_inTask : letI := codeXHost; (Labels.tpoff inTaskLabel).toInt = -16 := by
  show (X86.Code.tpoffs inTaskLabel).toInt = -16
  decide +kernel

/-- **The multithreaded statement's assumptions** in the gate's host. -/
theorem assumptionsMT_hold : letI := codeXHost; letI := pool; AssumptionsMT := by
  letI := codeXHost
  letI := pool
  exact ⟨Nat.zero_le _, EndGateAssume.pool_low, EndGateAssume.pool_hi, Nat.one_pos, EndGateAssume.base_lo⟩

/-- **The oracle's parameters**: a 2 MiB stack, a 16-byte TLS image, no `errno` byte. -/
theorem concEnv_gate : letI := codeXHost; ConcEnv (2 ^ 21) (List.replicate 16 0) (fun _ _ ↦ False) := by
  letI := codeXHost
  refine ⟨by decide, ?_, fun _ _ h ↦ h.elim, fun _ _ h ↦ h.elim⟩
  rw [tpoff_inTask]
  decide

/-- **Every hypothesis of the multithreaded end statement holds together**: in a host of the program, the
assumptions, the oracle's parameters, and a machine with thread 0 alone at `entry` meeting the precondition, on
every such input where the specification does not answer `Error::Prove`. -/
theorem mt_hyps (T : Target) (hT : T.image = image) (hg : T.guestBytes.length ≤ 2 ^ 32)
    (input : List UInt8) (hi : input.length ≤ 2 ^ 32) (cap : Nat) (hc : cap ≤ 2 ^ 32)
    (hne : T.fvProve input cap ≠ .error T.proveErr) (entry : Int64) (b : Nat) :
    ∃ (_ : Host) (_ : AllocModel), Host.prog = prog ∧ AssumptionsMT ∧
      ∃ (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop), ConcEnv stk img errno ∧
        ∃ (σ : CState) (t : Thread), Single σ t ∧ t.pc = entry ∧ t.spur = b ∧ PreMT T errno σ t ∧
          inputOf (tdata t σ.mem) = input ∧ capOf (tdata t σ.mem) = cap := by
  letI := codeXHost
  letI := pool
  obtain ⟨ha, hin, hcap⟩ := EndGate.args_gate T hT hg input hi cap hc
  have h1 := EndGate.gate_single T.guestBytes input cap
  refine ⟨inferInstance, pool, rfl, assumptionsMT_hold, _, _, _, concEnv_gate,
    gateMachine T.guestBytes input cap entry b, gateThread T.guestBytes input cap entry b,
    ⟨rfl, rfl, fun j hj ↦ by simp [gateMachine, hj]⟩, rfl, rfl,
    ⟨⟨ha, by rw [gate_tdata, hin, hcap]; exact hne⟩, Nat.lt_of_le_of_lt h1 (by decide), fun _ ↦ rfl, fun _ h ↦ h.elim⟩,
    hin, hcap⟩

end

end X86.Pilot.MTGate
