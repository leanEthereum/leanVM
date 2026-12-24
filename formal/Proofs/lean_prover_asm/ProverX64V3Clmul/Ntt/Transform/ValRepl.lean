module

public import ProverX64V3Clmul.Ntt.Transform.ValDisp
public import ProverAsm.Contract.Commit.TransformJobs

/-!
# Across `replicate`'s call

`Call.DoneAt.replicate`: `replicate`'s return (`ReplicateFnPost`) keeps the facts so far and the job's heap, at
the runtime it leaves, for a window among `transform`'s writes and a stack inside `transform`'s, no block new and
kept (`ReplicateFnPost`'s `NewLiveIn` with none).
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters (K)
open ProverAsm.Model.Ntt (replicate)

@[expose] public section

section
variable [Host] {cc : Call} {σc : RtState} {lines : Nat → BitVec 64 × Nat} {bs : List Nat}

/-- **Across `replicate`'s call**, from `m` (the runtime at `σc`, the scratches at `lines`) to its return `m'`: the
facts so far and the job's heap, at the runtime it leaves. -/
theorem Call.DoneAt.replicate (h : Pre cc)
    {m m' : MachineData} (hd : cc.DoneAt bs σc lines m) (hJH : cc.HeapAt σc lines m)
    {S' numNtts firstRow held msgRows : Nat} {msgW : List K}
    (hP : ReplicateFnPost cc.rt S' σc cc.T cc.pool cc.wp cc.cell ⟨cc.sc.tbs, cc.sc.off, lines⟩ numNtts firstRow
      held msgRows msgW m m')
    (hnw : 8 * (held * numNtts) ≤ 2 ^ 64)
    (hwin : ∀ q, InRange (reg m .rdi) (8 * (held * numNtts)) q → cc.Wr q)
    (hStk : ∀ q, scratch m S' q → scratch cc.m0 cc.S q) :
    ∃ σ' lines', cc.DoneAt bs σ' lines' m' ∧ cc.HeapAt σ' lines' m' := by
  obtain ⟨σ', lines', hP, hNL⟩ := hP
  refine ⟨σ', lines', hd.dispatchPost h hJH hP hP.2.1.2 (fun q hq ↦ ?_) (fun _ h ↦ h.elim) hStk hNL⟩
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ hnw]
  split
  · next hin => exact absurd (hwin q hin) hq
  · rfl

end

end

end ProverX64V3Clmul.Ntt.Transform
