module

public import Bridge.ProverAsm.Statement.Runtime

/-!
# `drain`'s return on one job

`DrainReturnAt rt S cell off T job c w0 σ tbs lines`: `drain`, entered with `job` published for `T` threads and the counter at
`c`, returns with the job's claims done (`DrainPost`), for a job without data races. The lemmas about one dispatch site take it for
the site's own job, as a named hypothesis.

It is NOT a part of the runtime's contract. `DrainSpec` (`Statement/Runtime/Machine.lean`) states a job's memory at the end of the
site's wait, because a worker can still run its last claim when the dispatcher's `drain` returns. Thus a lemma that takes
`DrainReturnAt` is about the job's effect, not evidence about concurrent runs: only a site proof from `DrainSpec` is.
-/

namespace ProverAsm.Runtime

@[expose] public section

/-- **`drain`'s return on the job `job`**, of `T` threads, the counter at `c`, the dispatcher's index `w0`, the runtime at `σ`: for
every description of the job's claims that is free of data races (their effect, footprints, invariant, readiness and heap), `drain`
returns with `DrainPost` or stops. A hypothesis of a site's lemma; the runtime's contract does not give it (module doc). -/
def DrainReturnAt [Host] (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) (T : Nat) (job : Job) (c w0 : Nat) (σ : RtState)
    (tbs : Nat → BitVec 64) (lines : Nat → BitVec 64 × Nat) : Prop :=
  ∀ (eff : Claim → DataMem → DataMem) (Same : DataMem → DataMem → Prop) (B : DataMem → BitVec 64 → Prop) (P : BitVec 64 → Prop)
    (W R : Claim → BitVec 64 → Prop) (A : BitVec 64 → Prop) (Inv : DataMem → Prop) (J : BitVec 64 → Prop)
    (Ready : Claim → DataMem → Prop) (Free : BitVec 64 → Prop) (H : DataMem → List (BitVec 64 × Nat)) (Fresh : BitVec 64 → Prop),
    UpToBlocks eff Same B P → JobSpecIn rt S T tbs off job cell Inv J Ready eff Same H Fresh → HeapReads J H →
      Confined eff W R cell → InvFrame Inv W → ReadyFrame Ready W → InvSame Same Inv → ReadySame Same Ready →
      FreeFrame eff Inv Ready Free → RaceFree W R A → AtomicWords A → CommuteUpTo Same eff → CellsGot T tbs off →
      SpecOrStop (Kraken.label! drainLabel)
        (fun m ↦ DrainPre S T job cell c w0 m ∧ Inv m.dmem ∧ AllReady T job c Ready m.dmem ∧
          HeapPre (S + drainFrame) σ T tbs off lines H m ∧ RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
          (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
          (∀ p, scratchRet m (S + drainFrame) p → ¬ J p) ∧ ∀ p, RtMem σ T lines m.dmem p → Fresh p)
        (DrainPost S T job c eff Same Free rt σ tbs off lines H (KeepsLiveJob rt S T tbs off job cell Inv J Ready eff Same H))

end

end ProverAsm.Runtime
