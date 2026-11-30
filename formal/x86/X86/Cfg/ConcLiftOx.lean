module

public import X86.Cfg.ConcLiftKit
public import X86.Cfg.PoolOracleTotal

/-!
# The lifting theorem's oracle hypothesis, restated so that the pool's oracle meets it

`OracleExtend` (`ConcLift`) fails for `poolOracle` (informal counterexamples):

* a futex call whose return address lies in the added bytes `X` returns, on the smaller memory, to the address read
  from bytes that are not data memory, and on the larger one to the real return address: the callers differ;
* a call whose `scratch` bytes (`errno`) lie in `X` may write them on the larger memory;
* `pthread_create`'s new stack and TLS on the smaller memory may lie in `X`, so an outcome on the larger memory need
  not exist, and one with its stack in unmapped bytes of `X` writes `X`.

The restatement:

* `poolOracleR`: `poolOracle` with `scratch` the caller's `errno` bytes, located by its `%fs` (`errno fs`), and a call
  that needs its return address and `errno` mapped (the `call` instruction wrote the one, the thread's TLS holds the
  other). It changes no other running thread (`keepsRunning_poolOracleR`).
* `OracleExtendI O idle`: `OracleExtend` for bytes `X` that are data memory of the larger state, and for the
  functions `idle` holds (`pthread_create`, the allocator) only with `X` empty.
* The pool's obligation `PoolCode2I` (`PoolCode2` on `astepI`): besides `astep`, a call of an `idle` function is made
  only when no thread is inside a task (`IdleOk`). The pool calls `pthread_create` only while it spawns its workers,
  before it publishes a job, and never calls the allocator. `PoolCode2I` gives `PoolCode2` (`PoolCode2I.toPoolCode2`);
  with no `idle` function `PoolCode2` gives `PoolCode2I` (`PoolCode2.toI`), and `OracleExtend` gives `OracleExtendI`
  (`OracleExtend.toI`).

`DispatchLift2I` is the lifting theorem over them (proved: `ConcLiftMainI.dispatchLift2I`).

**Vacuous for the ingested program.** The pool's obligation `PoolCode2I` holds for no `DispatchPre` state of
`X86.Code.prog`, where `stable_parallel::dispatch` is a `ud2` trap that `binOracle` does not implement
(`poolCode2I_dead`, `X86.Pilot.MTPoolTrap`), so the lift theorems taking it are conditional on what the current program
cannot meet. They become meaningful once the pool's code (`dispatch`, its drain, the worker loop) is ingested, which
needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a decision not made).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-- **What a call does on the larger state** `σr` (`σ` with `X` added), from the caller `k`: each outcome is one on
`σ` with `X` unchanged, the caller, the allocator and the threads that were the same kept. -/
def ExtendConcl (O : Oracle) (a : Int64) (k : Nat) (σ σr : CState) (X : BitVec 64 → Prop) : Prop :=
  (∃ σr', O.call a k σr σr') ∧ ∀ σr', O.call a k σr σr' → ∃ σ', O.call a k σ σ' ∧
    σr'.live = σ'.live ∧ normT (σr'.threads k) = normT (σ'.threads k) ∧
    (∀ j, j ≠ k → normT (σr.threads j) = normT (σ.threads j) → normT (σr'.threads j) = normT (σ'.threads j)) ∧
    (∀ p, X p → σr'.mem.get? p = σr.mem.get? p ∧ σ'.mem.get? p = none) ∧
    ∀ p, ¬ X p → σr'.mem.get? p = σ'.mem.get? p

/-- **The oracle does not see bytes it is not given** (`OracleExtend` for added bytes that are data memory, and
none at all for a call of an `idle` function). -/
def OracleExtendI (O : Oracle) (idle : Int64 → Prop) : Prop :=
  ∀ a k (σ σr : CState) (X : BitVec 64 → Prop),
    σr.live = σ.live → normT (σr.threads k) = normT (σ.threads k) →
    (∀ j, j ≠ k → normT (σr.threads j) = normT (σ.threads j) ∨ (Running σ j ∧ Running σr j)) →
    (∀ p, X p → σ.mem.get? p = none) → (∀ p, ¬ X p → σr.mem.get? p = σ.mem.get? p) →
    (∀ p, X p → (σr.mem.get? p).isSome) → (idle a → ∀ p, ¬ X p) →
    (∃ σ', O.call a k σ σ') → ExtendConcl O a k σ σr X

theorem OracleExtend.toI {O : Oracle} (h : OracleExtend O) (idle : Int64 → Prop) : OracleExtendI O idle :=
  fun a k σ σr X hl hk hj hX hnX _ _ hex ↦ h a k σ σr X hl hk hj hX hnX hex

/-- **The pool's oracle as the binary calls it**: `poolOracle` with the caller's `errno` bytes as its scratch, a call
needing its return address and `errno` mapped. -/
def poolOracleR (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop)
    (ext : Int64 → Option PoolFn) : Oracle where
  isExt a := (ext a).isSome
  call a i σ σ' := (poolOracle stk img (fun t ↦ errno t.fs) ext).call a i σ σ' ∧
    ∃ t, σ.threads i = some t ∧ Mapped σ.mem (rspOf t.cpu) 8 ∧ ∀ p, errno t.fs p → (σ.mem.get? p).isSome

theorem keepsRunning_poolOracleR (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop)
    (ext : Int64 → Option PoolFn) : KeepsRunning (poolOracleR stk img errno ext) :=
  fun a i σ σ' h ↦ keepsRunning_poolOracle stk img _ ext a i σ σ' h.1

/-- No thread is inside a task where a thread calls an `idle` function. -/
def IdleOk (O : Oracle) (idle : Int64 → Prop) (F : TaskFamily) (x : AState) : Prop :=
  ∀ i t, x.1.threads i = some t → t.status = .run → x.2 i = false → t.pc ≠ F.fn → O.isExt t.pc → idle t.pc →
    ∀ j, x.2 j = false

variable [Host]

/-- The two-phase machine's step, `idle` functions called only with no thread inside a task. -/
def astepI (O : Oracle) (idle : Int64 → Prop) (F : TaskFamily) (m0 : MachineData) (U : BitVec 64 → Prop)
    (x : AState) (P : AState → Prop) : Prop :=
  astep O F m0 U x P ∧ IdleOk O idle F x

/-- **The pool's code on the two-phase machine**, `idle` functions called only outside tasks. -/
def PoolCode2I (P : PoolModel) (O : Oracle) (idle : Int64 → Prop) (D : Nat) (F : TaskFamily) : Prop :=
  ∀ σ i t, DispatchPre P F D σ i t →
    Eventually (astepI O idle F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPost P F D σ i t x.1 ∧ ∀ j, x.2 j = false) (σ, fun _ ↦ false)

theorem PoolCode2I.toPoolCode2 {P : PoolModel} {O : Oracle} {idle : Int64 → Prop} {D : Nat} {F : TaskFamily}
    (h : PoolCode2I P O idle D F) : PoolCode2 P O D F := by
  intro σ i t hp
  have key : ∀ x, Eventually (astepI O idle F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPost P F D σ i t x.1 ∧ ∀ j, x.2 j = false) x →
      Eventually (astep O F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPost P F D σ i t x.1 ∧ ∀ j, x.2 j = false) x := by
    intro x hx
    induction hx with
    | done x hq => exact .done x hq
    | step x mid hs _ ih => exact .step x mid hs.1 ih
  exact key _ (h σ i t hp)

theorem PoolCode2.toI {P : PoolModel} {O : Oracle} {D : Nat} {F : TaskFamily} (h : PoolCode2 P O D F) :
    PoolCode2I P O (fun _ ↦ False) D F := by
  intro σ i t hp
  have key : ∀ x, Eventually (astep O F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPost P F D σ i t x.1 ∧ ∀ j, x.2 j = false) x →
      Eventually (astepI O (fun _ ↦ False) F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPost P F D σ i t x.1 ∧ ∀ j, x.2 j = false) x := by
    intro x hx
    induction hx with
    | done x hq => exact .done x hq
    | step x mid hs _ ih => exact .step x mid ⟨hs, fun _ _ _ _ _ _ _ hf ↦ hf.elim⟩ ih
  exact key _ (h σ i t hp)

/-- **The lifting theorem over `OracleExtendI` and `PoolCode2I`** (proved: `dispatchLift2I`). -/
def DispatchLift2I (P : PoolModel) (O : Oracle) (idle : Int64 → Prop) (D : Nat) : Prop :=
  ∀ F : TaskFamily, ExtTraps O → OracleExtendI O idle → KeepsRunning O → InvNorm P → TaskSpecs Oracle1.none F →
    TileDisjoint F → PoolCode2I P O idle D F → ConcDispatch P O D F

end

end X86.Conc
