module

public import Bridge.ProverAsm.Statement.Runtime
public import ProverAsm.Runtime.CallPost
import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# `POOL`'s setup, as its callers use it

The first dispatch sets the thread pool up. `PoolInitSpec` states the setup's contract. This module names its parts,
once
for all callers (the inline dispatches' kit, `execute_once`, the segment's run and the build):

- `PoolInitPre`, `PoolInitPost`: the contract's two sides (`poolInitSpec_iff`);
- `PoolWrites`: the statics that the setup writes.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

variable [Kraken.Labels]

/-- **The statics that `POOL`'s setup writes**, on the thread with thread-local storage at `tb`: `POOL`'s 16 bytes
and, with two
threads or more, `spawnStatics`. -/
def PoolWrites (tb : BitVec 64) (T : Nat) (q : BitVec 64) : Prop :=
  InRange (addrOf poolLabel) 16 q ∨ (2 ≤ T ∧ InStatics (spawnStatics tb) q)

/-- `PoolInitSpec`'s precondition, with `T` threads and the runtime at `σ`. -/
def PoolInitPre (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (tb : BitVec 64) (off : Nat) (m : MachineData) :
    Prop :=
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
  RtPost rt S { σ with tls := σ'.tls, thr := σ'.thr } σ' (PoolWrites (σ.tls 0) T) m m' ∧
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

variable [Kraken.Labels]

theorem PoolInitPre.df {rt : Runtime} {S T off : Nat} {σ : RtState} {tb : BitVec 64} {m : MachineData}
    (h : PoolInitPre rt S σ T tb off m) : m.df = false := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := h
  exact h

section
variable {rt : Runtime} {S T off : Nat} {σ σ' : RtState} {tb p wp : BitVec 64} {m m' : MachineData}

/-- **The memory that a call into the runtime keeps mapped**: all that was mapped and is not the runtime's own, which
the
library may give back to the system. -/
theorem RtPost.keptOff {G : BitVec 64 → Prop} (h : RtPost rt S σ σ' G m m') : KeptOff σ.own m.dmem m'.dmem :=
  fun _ ho hq ↦ h.call.mapped hq ho id

/-- What the setup leaves of the runtime, seen from the runtime before it. -/
theorem PoolInitPost.call (h : PoolInitPost rt S off σ T m m' σ' p wp) :
    CallPost rt S σ σ' (PoolWrites (σ.tls 0) T) (fun _ ↦ False) m m' := h.1.call

/-- The dispatcher keeps its block, and there was no pool. -/
theorem PoolInitPost.threads (h : PoolInitPost rt S off σ T m m' σ' p wp) (hu : PoolUninit m.dmem) :
    ThreadsStep σ σ' m m' :=
  ⟨h.2.1, fun h' ↦ absurd hu h'⟩

/-- **A byte outside the runtime's memory before the setup is in none of the blocks live after it**, if it was in none
before. -/
theorem PoolInitPost.off_live (h : PoolInitPost rt S off σ T m m' σ' p wp) {q : BitVec 64} (hm : (m.dmem.get? q).isSome)
    (ho : ¬ σ.own q) (hl : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q) : ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hnew⟩ := h
  intro b hb hq
  by_cases hb0 : b ∈ σ.live
  · exact hl b hb0 hq
  · rcases hnew b hb hb0 q hq with h | h
    · exact ho h
    · rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm

end

end

#guard_axioms poolInitSpec_iff
#guard_axioms PoolInitPost.call
#guard_axioms PoolInitPost.off_live

end ProverAsm.Runtime
