module

public import ProverX64V3Clmul.Pool.FinishCall.FixPre
public import ProverX64V3Clmul.Pool.FinishCall.FixLock
public import ProverX64V3Clmul.Pool.FinishCall.PassPool
public import ProverX64V3Clmul.Pool.Fixups.Local

/-!
# The first pass of `finish`: its job for the pool (x86-64)

The fixups' instance of the passes' dispatch (`PassPool`): `Fix.passCode`, `FinG.fixJob`, its bytes (`FixPre.job`), and its dispatch theorem (`FixPre.runs`),
from `ClaimDrains` and the trampoline's confined walk (`fixups_dispatch`).
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.Runtime

@[expose] public section

/-- The first pass's dispatch code. -/
def Fix.passCode : PassCode := ⟨Fix.fixLock, fixWin, Fix.fixUnlock, rfl, rfl, rfl, rfl⟩

namespace FinG

variable [Kraken.Labels] (F : FinG)

/-- The task count. -/
abbrev nT : Nat := Fix.nTasksOf F.L F.T

/-- The fixups' job. -/
abbrev fixJob (sb : BitVec 64 → Prop) : PassJob where
  vt := Fix.fixVt
  entry := finishFixupsTrampoline
  n := F.nT
  ed := 704
  J := (F.fixF sb).J F.fx
  Rd := (F.fixF sb).Reads
  Wr := F.FixWrites
  W := fixupsW F.fx (Fix.chunkW F.L F.T) F.L

/-- The fixups run in order. -/
abbrev fixRun (d : DataMem) : DataMem := tasksRun (fixupsTask F.fx (Fix.chunkW F.L F.T) F.L) F.nT d

end FinG

end

namespace FinG

public section

section
variable [Kraken.Labels] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop}

omit [Kraken.Labels] in
/-- The fixups write only their counts. -/
theorem fixRun_off (d : DataMem) {q : BitVec 64} (hq : ¬ F.FixWrites q) : (F.fixRun d).get? q = d.get? q := by
  rw [fixRun, ← regionsEff_whole _ F.nT 0]
  exact Fixups.tasks_same F.fx (F.fixF fun _ ↦ False) _ d q hq

/-- **The fixups' job, for the pool.** -/
theorem FixPre.job (hx : F.FixPre sb) (h : F.FinPre rt) : F.JobPre (F.fixJob sb) where
  at_ q hq := (fixF_J hq).imp (fun hq ↦ by
    have ha := h.env_above hq
    have hh := h.stack.frame.hi
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [h.stack.frame.off_toNat (by decide)]; omega), h.stack.frame.off_toNat (by decide)]
    omega) fun hq ↦ hx.still q hq
  free hT q hq hs := (fixF_J hq).elim (fun hq ↦ absurd (h.env_stk hq) hs.stk) fun hq ↦ hx.pool hT q hq
  rd _ hq := .inl hq
  wr _ _ := fun ⟨_, _, _, _, e, _, _, he, hr⟩ ↦ ⟨e, he, hr⟩
  wrJ q hw := ⟨.inr hw, hx.still q (.inr hw), fun hs ↦ (h.stat hs).2 (.inl hw), fun hT hro ↦ h.pool.roPass hT q hro (.inl hw)⟩
  vt := hx.vt
  vtNw := hx.vtNw
  vtOff q hq := ⟨(hx.vtOff q hq).1, fun hw ↦ (hx.vtOff q hq).2.1 (.inl hw), (hx.vtOff q hq).2.2⟩
  tasks := Nat.lt_of_le_of_lt (Fixups.nTasks_le (F.fixF sb)) h.stack.L55
  ed := show (704 : Nat) < 2448 by decide

end

/-- **The fixups' dispatch.** -/
theorem FixPre.runs [Host] {F : FinG} {rt : Runtime} {sb : BitVec 64 → Prop} {kt : Nat} {e : DataMem}
    (hpT : NativeRustcX64.Placed Execute.ExecuteRunClosure02.code kt) (hd : ClaimDrains rt F.Sd F.cell F.off) (h208 : 208 ≤ F.Sd)
    (hx : F.FixPre sb) (h : F.FinPre rt) (hT : 2 ≤ F.T) (henv : FinishFixupsEnvAt (F.fixF sb) e) :
    F.JobRuns rt (F.fixJob sb) 80 e (F.Effect (fixupsTask F.fx (Fix.chunkW F.L F.T) F.L) F.nT) := fun {o m slot priv out J₀ I} P _ hrdi hA hJ ↦ by
  have henv1 : FinishFixupsEnvAt (F.fixF sb) m.dmem := env_keep henv fun q hq ↦ by
    have ha := h.env_above hq
    have eq : q = F.R + BitVec.ofNat 64 (q.toNat - F.R.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [h.stack.frame.off_toNat (by omega)]
      omega
    rw [eq]
    exact P.fr _ (by omega) (by omega)
  have hcell : ∀ i < 8, ¬ (F.fixF sb).Reads (F.cell + BitVec.ofNat 64 i) := fun i hi hr ↦
    (hx.job h).wide.job_free h.ctx hT (.inl hr) (.inl (.inr (.inr (.inr (.inl (inRange_ofLt hi))))))
  refine Eventually.mono (Fixups.fixups_dispatch hpT hd h208 (stop := AtStop) (F := F.fixF sb) (fx := F.fx) (vt := addrOf Fix.fixVt) (fun _ h ↦ h) hA (hx.inv h P.near henv1) (hx.fixApart h.cell_fix) hcell hJ)
    fun _ h1 ↦ h1.imp_right fun ⟨hpc, hI, hw, ⟨σ', l', hE⟩, hk⟩ ↦ ⟨hpc, hI, hw, ⟨σ', l', P.effect hrdi (fun d _ hq ↦ fixRun_off d hq) hE⟩, hk⟩

end

end FinG

end ProverX64V3Clmul.Pool.FinishCall
