module

public import ProverAsm.Bus.X64.Products.Slots.Tramp.RmsJob
public import ProverAsm.Bus.X64.Products.Slots.VMsgCode

/-!
# `vertical::message`'s job

`vmsg_taskSpec`: the task's contract (`VMessageSpec`) on the job's tasks, in the trampoline's terms
(`SlotTaskSpec`): task `i` below the job's tasks starts below the groups. `vmsg_jobSpec`: the
trampoline (`vmsgCode`) meets `VMessageJobSpec` (`slot_jobSpec`); its tasks write nothing else
(`outsOk_none`).
-/

namespace ProverAsm.Bus.X64.Products.Tramp

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit
open ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Gkr LeanVM.Parameters

public section

variable [Host]

/-- **The task's contract on the job's tasks.** -/
theorem vmsg_taskSpec {R : LaneReps} {S' : Nat} (h : VMessageSpec R S') {y : SlotView} (hk : y.k = 4)
    {values : Array E} {ones : List (Nat × Nat)} {eq : SplitEq} {inputs : BitVec 64 → Prop}
    (hsz : 24 * values.size < 2 ^ 63) (hfit : EqFits eq ((values.size + 63) / 64)) (hsort : Sorted ones) :
    SlotTaskSpec S' vMessageLabel y (((values.size + 63) / 64 + Vertical.TASK - 1) / Vertical.TASK)
      (fun d ↦ VMessageEnvAt R inputs d y.env values ones eq) inputs
      (fun i ↦ List.ofFn (Vertical.messageTask values ones eq i)) (fun _ ↦ []) (fun _ _ ↦ True) := by
  intro i hi
  refine specOrStop_mono (h values ones eq i inputs) (fun m ⟨hpre, hrsi, hrdx⟩ ↦ ?_) fun m m' _ hq ↦ ?_
  · rw [hk] at hpre
    unfold VMessagePre
    rw [hrsi]
    exact ⟨hpre, hrdx, mul_le_of_lt_ceil (by decide) hi, hsz, hfit, hsort⟩
  · unfold TaskPost at hq ⊢
    rw [hk]
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2, trivial⟩

/-- **`vertical::message`'s job** (`VMessageJobSpec`): as `rms_jobSpec`, the task's contract with
`S'` bytes of stack. -/
theorem vmsg_jobSpec {R : LaneReps} {k : Nat} (hp : Placed VMsgCode.vmsgCode.code k) {rt : Runtime}
    {S S' dtp : Nat} {cell tb : BitVec 64} (htls : TlsGetAddrSpec rt S' tb)
    (hplt : PltJmp "__tls_get_addr") (hcell : tb + addrOf dtpoff = cell)
    (hcellNW : cell.toNat + 8 ≤ 2 ^ 64) (hS : S' + fr 3 ≤ S) (hv : VMessageSpec R S') :
    VMessageJobSpec R rt S dtp cell := by
  intro y vt values ones eq inputs hst hk hsz hfit hsort
  have hcl := vmsg_taskSpec (inputs := inputs) hv hk hsz hfit hsort
  rw [← VMsgCode.vmsgCode_cl] at hcl
  exact slot_jobSpec (tc := VMsgCode.vmsgCode) hp VMsgCode.vmsgCode_entry htls hplt hcell hcellNW
    (by rw [VMsgCode.vmsgCode_m3]; exact hS) (by rw [hst, VMsgCode.vmsgCode_stride])
    (by rw [hk, VMsgCode.vmsgCode_m3]) hcl
    (outsOk_none _ _ _ _ fun _ ↦ by rw [hk]; exact List.length_ofFn)

end

#guard_axioms vmsg_jobSpec

end ProverAsm.Bus.X64.Products.Tramp
