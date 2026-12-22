module

public import Bridge.ProverAsm.Statement.Runtime.Pool

/-!
# The trampoline's contract with stop entries

`JobSpec` (`Bridge/ProverAsm/Statement/Runtime/Pool.lean`) asks a claim's run to return. A
trampoline that allocates cannot meet that: `CallocSpec` allows a failed allocation, after which
the code calls `alloc::raw_vec::handle_error`, a stop entry (`stopEntries`), which never returns.
`JobSpecOrStop` is `JobSpec` with `Spec` replaced by `SpecOrStop`: the run returns as `JobSpec`
says, or it reaches a stop entry. The runtime statement is to take this form (decided; the change
to `Pool.lean` is pending); until it lands, the Keccak GKR witness's trampolines are proved against
this definition.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- **The trampoline's contract, stops allowed**: `JobSpec` with `SpecOrStop`. -/
def JobSpecOrStop [Host] (rt : Runtime) (S T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (eff : Claim → DataMem → DataMem)
    (Same : DataMem → DataMem → Prop) : Prop :=
  ∀ c, ClaimOf T job.tasks c → ∀ σ lines, SpecOrStop job.entry
    (fun m ↦ ClaimPre S job cell Inv J Ready c m ∧ RtAt rt σ m.dmem ∧
      TlsScratch σ T tbs off lines m.dmem ∧
      ∀ p, J p ∨ scratchRet m S p → OffRt σ T tbs off lines p)
    (fun m m' ↦ ClaimPost S eff Same c m m' ∧ DrainRt rt T tbs off σ lines m m')

end

end ProverAsm.Runtime
