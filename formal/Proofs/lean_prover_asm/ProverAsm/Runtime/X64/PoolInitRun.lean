module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.X64.PoolInitReady
import ProverAsm.Heavy

/-!
# A run of `POOL`'s setup leaves the pool ready

`pool_init_ready`: from the setup's entry, under its contract `PoolInitSpec`, the run returns with `PoolSetUp` and `PoolReady`, or reaches a stop entry.

- `PoolInitPre`, `PoolInitPost`: the two sides of `PoolInitSpec` by name (`poolInitSpec_iff`, by unfolding).
- `PoolInitPost.setUp`: the contract's postcondition has the clauses of `PoolSetUp`.

`PoolInitSpec`, its precondition and `ColdPool` at the entry are hypotheses. No theorem here gives them at a call of the prover, and none shows that the two
facts of the entry hold together for some state. The stop can be any of `stopEntries`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 ProverAsm.Statement.Commit.X64

@[expose] public section

variable [Kraken.Labels]

/-- `PoolInitSpec`'s precondition, with `T` threads and the runtime at `σ`. -/
def PoolInitPre (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (tb : BitVec 64) (off : Nat) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ σ.tls 0 = tb ∧ (∀ i, 0 < i → σ.tls i = 0) ∧
    (∀ q, InRange (tb + addrOf workerIdDtpoffLabel) 8 q →
      (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ∀ l ∈ startStatics, ¬ InRange (addrOf l.1) l.2 q) ∧
    TopologyAt T m.dmem ∧ T < 2 ^ 64 ∧ PoolUninit m.dmem ∧ NoPanic m.dmem ∧ PoolInitSep S σ m ∧
    OnceVtable S σ poolOnceVtableLabel poolOnceClosureLabel (addrOf poolLabel + 8#64) m ∧
    Mapped m.dmem (addrOf poolLabel) 16 ∧ NoWrap (addrOf poolLabel) 16 ∧
    (∀ p, InRange (addrOf poolLabel) 16 p → ¬ scratchRet m S p ∧ ¬ σ.own p) ∧
    GotApart (addrOf poolLabel) 16 ∧
    (2 ≤ T → CxaThreadAtexitLinked ∧ ScratchDtpoff off ∧ StdUsable (σ.tls 0) m.dmem ∧
      StaticsReady S σ (spawnStatics (σ.tls 0)) (fun p ↦ InRange (addrOf poolLabel) 16 p ∨
        InRange (addrOf topologyLabel) 24 p ∨ InRange (addrOf globalPanicCountLabel) 8 p ∨
          InRange (addrOf poolOnceVtableLabel + 32#64) 8 p) m ∧
      SpawnHooksIndex S σ (σ.tls 0) m ∧ PoolSlots S σ (σ.tls 0) m ∧ PoolImage S σ (σ.tls 0) m ∧
      WorkerImage S σ (σ.tls 0) m) ∧
    OnceErrnoSlot S m ∧ Apart (addrOf poolLabel) 16 (gotAddr "__errno_location") 8 ∧ m.df = false ∧
    (rspOf m).toNat % 16 = 8

/-- `PoolInitSpec`'s postcondition at the runtime `σ'`, the pool `p` and its workers `wp`. The workers' blocks of
thread-local storage are `σ'.tls`. -/
def PoolInitPost (rt : Runtime) (S off : Nat) (σ : RtState) (T : Nat) (m m' : MachineData) (σ' : RtState)
    (p wp : BitVec 64) : Prop :=
  RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ' (PoolInitWrites T (σ.tls 0)) m m' ∧
    σ'.tls 0 = σ.tls 0 ∧
    NoGift σ σ' m ∧ KeepsLive σ σ' ∧ PoolAt p wp T m'.dmem ∧ p.toNat % 128 = 0 ∧
    (∃ v, entryClosed ≤ v ∧ WordAt m'.dmem (p + BitVec.ofNat 64 poolEntry) 8 v) ∧
    (2 ≤ T → StdUsable (σ.tls 0) m'.dmem) ∧
    (∀ q, PoolMem p wp T m'.dmem q ∨ (∃ i, 0 < i ∧ i < T ∧ InRange (σ'.thr i) threadBytes q) →
      (σ.own q ∨ (m.dmem.get? q).isNone) ∧ ¬ σ'.own q ∧ ¬ scratchRet m S q) ∧
    PoolLive σ' p wp T m'.dmem ∧ WorkersFresh S σ σ' p wp T σ'.tls off m m' ∧
    (StartApart σ' T σ'.tls ∧ ∀ i, 0 < i → i < T → σ'.tls i ≠ 0) ∧ HoleKept m m' ∧ NewFromRt σ σ' m

end

public section

/-- The contract's two sides by name. -/
theorem poolInitSpec_iff [Host] {rt : Runtime} {S off : Nat} {tb : BitVec 64} :
    PoolInitSpec rt S tb off ↔ ∀ σ T, SpecOrStop (Kraken.label! poolInitLabel) (PoolInitPre rt S σ T tb off)
      (fun m m' ↦ ∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) := Iff.rfl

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
