module

public import ProverX64V3Clmul.Shim.P04.EntryStatement
public import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# P.04: the runtime's precondition at a C entry

`p04_entry`: each clause comes from the caller's `ShimCall`, the runtime's state `RtAt` and the image at the call (`LoadedImage`, or `CallImage` with `ReadyState`).
-/

namespace ProverX64V3Clmul.Shim.P04

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Runtime Wave0.Runtime

public section

/-- **`WORKER_ID` is `0`** in the state between two calls. -/
theorem ready_worker [Kraken.Labels] {σ : RtState} {tb cell : BitVec 64} {off : Nat} {M : BitVec 64 → Prop} {d : DataMem}
    (h : ReadyState σ tb cell off M d) : ProverAsm.Runtime.WordAt d cell 8 0 := by
  rcases h.pool with h | ⟨T, pool, wp, sc, -, -, h, -⟩
  · exact h.worker
  · exact h.1.2.2.1

/-- **P.04, the entry**: `P04Entry`. -/
theorem p04_entry [Host] (e : Entry) (rt : Runtime) (S n : Nat) (σ : RtState) (tb cell : BitVec 64) (off : Nat)
    (x : Input) (R M : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (ret : Int64) (st : MachineState) :
    P04Entry e rt S n σ tb cell off x R M buf cap ret st := by
  intro hc hrt hown hgot _ hcell _ hS himg
  have hstk : StackOk st.data n := hc.2.2.2.1
  have hin : ∀ {q}, scratchRet st.data S q → scratchRet st.data n q := fun h => scratchRet_mono hstk hS h
  have hgo : GotOffStack st.data S := fun l hl i hi h => hgot l hl i hi (hin h)
  have key : ProverAsm.Runtime.WordAt st.data.dmem (tb + addrOf inTaskDtpoffLabel) 1 0 ∧
      ProverAsm.Runtime.WordAt st.data.dmem cell 8 0 ∧ CallImage e.image σ tb off n e.unit R buf cap st.data := by
    rcases himg with h | ⟨h, hr, -, -⟩
    · exact ⟨h.first.inTask, hcell ▸ h.first.worker, h.callImage⟩
    · exact ⟨hr.inTask, ready_worker hr, h⟩
  refine ⟨⟨StackOk.mono hstk hS, hrt.1, hrt.2.1, fun p hp => (hown p (.inr (.inr (.inr (hin hp))))).1, hrt.2.2, hgo⟩,
    key.2.2.loader.scratch, ⟨fun l hl => ⟨(hrt.2.2.1 l hl).1, (hrt.2.2.1 l hl).2.1⟩, fun q hq l hl i hi h => ?_⟩, key⟩
  refine hgo l hl i hi ?_
  have e : gotAddr l + BitVec.ofNat 64 i = q := by
    unfold InRange at h
    generalize gotAddr l + BitVec.ofNat 64 i = a at *
    bv_omega
  rw [e]
  exact hq

end

#guard_axioms ready_worker
#guard_axioms p04_entry

end ProverX64V3Clmul.Shim.P04
