module

public import ProverAsm.Runtime.ClaimIn

/-!
# A dispatch's result, for claims that call nothing of the runtime (x86-64)

`ClaimDrains rt S cell off`: the result of `ClaimRunIn.dispatch` for every site and every such job. The pool's contract gives it
(`DrainSpecMachine.claims`). A proof whose dispatches are all of this kind takes it in place of `DrainSpecMachine`: it says nothing of the
runtime's calls that a claim makes, so it also holds at a runtime that owns more memory
(`ProverX64V3Clmul/Runtime/HoleClaims.lean`), where `DrainSpecMachine` does not follow. `TaskDrains` is the same for the
jobs with a task.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

section
variable [Host]

/-- **The pool's dispatches of claims that call nothing of the runtime**: what `ClaimRunIn.dispatch` gives, for every site and job. -/
@[expose] public def ClaimDrains (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ ⦃T : Nat⦄ ⦃tbs : Nat → BitVec 64⦄ ⦃job : Job⦄ ⦃wp : BitVec 64⦄ ⦃σ : RtState⦄ ⦃lines : Nat → BitVec 64 × Nat⦄ ⦃o : MachineState⦄
    ⦃m : MachineData⦄ ⦃slot priv : BitVec 64 → Prop⦄ ⦃out : Int64⦄ ⦃J₀ I stop : MachineState → Prop⦄,
    DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop →
    ∀ ⦃Inv : DataMem → Prop⦄ ⦃J : BitVec 64 → Prop⦄ ⦃eff : Claim → DataMem → DataMem⦄ ⦃W R : Claim → BitVec 64 → Prop⦄,
    ClaimRunIn rt S T job cell Inv J eff W R stop → Confined eff W R cell →
    (∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q) →
    (∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W) →
    (∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) →
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o

/-- **`ClaimDrains` for the jobs with a task.** A `drain` that makes one claim of all tasks meets it too. -/
@[expose] public def TaskDrains (rt : Runtime) (S : Nat) (cell : BitVec 64) (off : Nat) : Prop :=
  ∀ ⦃T : Nat⦄ ⦃tbs : Nat → BitVec 64⦄ ⦃job : Job⦄ ⦃wp : BitVec 64⦄ ⦃σ : RtState⦄ ⦃lines : Nat → BitVec 64 × Nat⦄ ⦃o : MachineState⦄
    ⦃m : MachineData⦄ ⦃slot priv : BitVec 64 → Prop⦄ ⦃out : Int64⦄ ⦃J₀ I stop : MachineState → Prop⦄, 0 < job.tasks →
    DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop →
    ∀ ⦃Inv : DataMem → Prop⦄ ⦃J : BitVec 64 → Prop⦄ ⦃eff : Claim → DataMem → DataMem⦄ ⦃W R : Claim → BitVec 64 → Prop⦄,
    ClaimRunIn rt S T job cell Inv J eff W R stop → Confined eff W R cell →
    (∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q) →
    (∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W) →
    (∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) →
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o

/-- `ClaimDrains` holds for the jobs with a task. -/
public theorem ClaimDrains.tasks {rt : Runtime} {S off : Nat} {cell : BitVec 64} (h : ClaimDrains rt S cell off) :
    TaskDrains rt S cell off := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA ↦ h hA

variable {rt : Runtime} {S T off : Nat} {tbs : Nat → BitVec 64} {job : Job} {cell wp : BitVec 64} {σ : RtState}
  {lines : Nat → BitVec 64 × Nat} {o : MachineState} {m : MachineData} {slot priv : BitVec 64 → Prop} {out : Int64}
  {J₀ I stop : MachineState → Prop}

/-- The pool's contract gives its dispatches of such claims. -/
public theorem DrainSpecMachine.claims (hd : DrainSpecMachine rt S cell off) : ClaimDrains rt S cell off :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA _ _ _ _ _ hrun hc hap hJ hInv ↦ ClaimRunIn.dispatch hd hA hrun hc hap hJ hInv

/-- `ClaimRunIn.dispatch` from `ClaimDrains`. -/
public theorem ClaimRunIn.drained (hd : ClaimDrains rt S cell off)
    (hA : DispatchAt rt S T tbs off job cell σ lines wp o m slot priv out J₀ I stop)
    {Inv : DataMem → Prop} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {W R : Claim → BitVec 64 → Prop}
    (hrun : ClaimRunIn rt S T job cell Inv J eff W R stop) (hc : Confined eff W R cell)
    (hap : ∀ c c', ClaimOf T job.tasks c → ClaimOf T job.tasks c' → RangesApart c c' → ∀ q, W c q → ¬ W c' q ∧ ¬ R c' q)
    (hJ : ∀ stk mem, JobOk (dispOf rt S T tbs off job cell σ lines 0 m slot priv stop stk mem) J R W)
    (hInv : ∀ c d, ClaimOf T job.tasks c → (∀ q, R c q ∨ W c q → d.get? q = m.dmem.get? q) → (∀ q, J q → (d.get? q).isSome) → Inv d) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' lines', DrainEnd S T job 0 eff (LateFree σ wp T tbs) rt σ tbs off lines m { m with dmem := st.data.dmem } σ' lines') ∧
        Woken T wp σ.thr m.dmem st.data.dmem) o :=
  hd hA hrun hc hap hJ hInv

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.DrainSpecMachine.claims
#guard_axioms ProverAsm.Runtime.ClaimRunIn.drained
