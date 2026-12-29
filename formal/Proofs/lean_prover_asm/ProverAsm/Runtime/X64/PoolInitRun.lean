module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.X64.PoolInitReady
public import ProverAsm.Contract.Runtime.PoolSetup
import ProverAsm.Heavy

/-!
# A run of `POOL`'s setup leaves the pool ready

`pool_init_ready`: from the setup's entry, under its contract `PoolInitSpec`, the run returns with `PoolSetUp` and `PoolReady`, or reaches a stop entry.

`PoolInitPost.setUp`: the contract's postcondition has the clauses of `PoolSetUp`.

`PoolInitSpec`, its precondition and `ColdPool` at the entry are hypotheses. No theorem here gives them at a call of the prover, and none shows that the two
facts of the entry hold together for some state. The stop can be any of `stopEntries`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Statement.Commit.X64

public section

/-- The two names of the bytes that the setup writes are one set. -/
theorem poolWrites_eq [Kraken.Labels] {tb : BitVec 64} {T : Nat} : PoolWrites tb T = PoolInitWrites T tb := rfl

/-- **The postcondition has the clauses that make the pool ready.** -/
theorem PoolInitPost.setUp [Kraken.Labels] {rt : Runtime} {S off T : Nat} {σ σ' : RtState} {tb p wp : BitVec 64} {m m' : MachineData}
    (htb : σ.tls 0 = tb) (h : PoolInitPost rt S off σ T m m' σ' p wp) : PoolSetUp rt S σ σ' T tb p wp off m m' := by
  subst htb
  obtain ⟨hpost, hmain, -, hkeeps, hpool, halign, hclosed, -, hfresh, hlive, hworkers, ⟨-, hthreads⟩, -, hnew⟩ := h
  exact ⟨hpost, hmain, hkeeps, hnew, hpool, halign, hclosed, hfresh, hlive, hworkers, hthreads⟩

/-- **The setup's run ends with the pool ready, or at a stop entry.** -/
theorem pool_init_ready [Host] {rt : Runtime} {S off T : Nat} {σ : RtState} {tb cell : BitVec 64} {line : BitVec 64 × Nat} {m : MachineData}
    (h : PoolInitSpec rt S tb off) (hpre : PoolInitPre rt S σ T tb off m) (hc : ColdPool S σ T tb cell off line m) :
    Eventually (step1 Host.exe)
      (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ ∃ σ' p wp, PoolSetUp rt S σ σ' T tb p wp off m st.data ∧
        PoolReady σ' T p wp cell (setUpScratches σ' off line) st.data.dmem) ∨ AtStop st)
      ⟨m, Kraken.label! poolInitLabel⟩ :=
  (poolInitSpec_iff.mp h σ T m hpre).mono fun _ hst ↦ hst.imp_left fun ⟨hpc, hrsp, σ', p, wp, hp⟩ ↦
    have hs := hp.setUp hpre.2.1
    ⟨hpc, hrsp, σ', p, wp, hs, poolReady_of_init hc hs⟩

end

#guard_axioms PoolInitPost.setUp
#guard_axioms pool_init_ready

end ProverAsm.Runtime
