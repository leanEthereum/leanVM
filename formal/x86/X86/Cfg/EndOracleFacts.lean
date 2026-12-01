module

public import X86.Cfg.EndConcLibc
public import X86.Cfg.ConcLiftTraps
public import X86.Cfg.ConcLiftRMain

/-!
# The lift's oracle facts for `endOracle`

The facts the lift (`ConcLiftR.tsoDispatchR`) asks of its oracle, for the end statement's own oracle `endOracle`:

* `extTraps_endOracle`: its entries are traps of the binary's program (the pool's and the allocator's labels).
* `keepsRunning_endOracle`: a call leaves every other running thread as it was (`KeepsRunning` survives `guard` and
  `errnoW`).
* `allocInA_endOracle`: at the allocator's labels its calls are exactly the guarded allocator's, each followed by
  writes to the caller's `errno` (`AllocInA`), given that no allocator label is a pool label (`AllocPoolApart`, which
  `X86.Pilot.EndOracleGate` proves of the code host).
* `tsoDispatch_end`: so the allocating lift (`tsoDispatchR`) applies to `endOracle`, from the pool's obligation and
  the tasks' contracts.
* `allocOracle_libc_end`: an allocator outcome of `endOracle` in which the caller returns, its `errno` writes
  included, is an outcome of `Alloc.Libc`'s contract on views of the caller without its `errno` (libc's state outside
  the single-thread machine's data memory, `X86/Spec/Alloc.lean`).
-/

namespace X86.Conc

open Std X86.Alloc

@[expose] public section

/-! ## `KeepsRunning` -/

theorem KeepsRunning.guard {O : Oracle} (h : KeepsRunning O) (G : Nat → CState → CState → Prop) :
    KeepsRunning (O.guard G) :=
  fun a i σ σ' hc ↦ h a i σ σ' hc.1

theorem KeepsRunning.errnoW {O : Oracle} (h : KeepsRunning O) (errno : BitVec 64 → BitVec 64 → Prop) :
    KeepsRunning (O.errnoW errno) := by
  rintro a i σ σ' ⟨-, σ1, -, -, hc, hth, -⟩ k hk u hu hr
  rw [hth]; exact h a i σ σ1 hc k hk u hu hr

section
variable [Labels]

/-- **The end statement's oracle keeps other running threads.** -/
theorem keepsRunning_endOracle (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) :
    KeepsRunning (endOracle stk img errno stack) :=
  (keepsRunning_poolOracleR stk img errno stack binPoolExt).join
    (((keepsRunning_allocOracleA stack binAllocExt).guard AllocGuard).errnoW errno)

/-! ## The allocator's calls -/

/-- No allocator label is a pool label. -/
def AllocPoolApart : Prop := ∀ a, (binAllocExt a).isSome → binPoolExt a = none

/-- **`endOracle`'s allocator calls** are the guarded allocator's with `errno` writes. -/
theorem allocInA_endOracle (hd : AllocPoolApart) (stk : Nat) (img : List UInt8)
    (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) :
    AllocInA (endOracle stk img errno stack) stack binAllocExt errno := by
  intro a ha
  have hnp : ¬ (poolOracleR stk img errno stack binPoolExt).isExt a := by
    show ¬ (binPoolExt a).isSome = true
    rw [hd a ha]; simp
  exact ⟨.inr ha, fun i σ σ' ↦ ⟨fun h ↦ h.2 hnp, fun h ↦ ⟨fun hp ↦ absurd hp hnp, fun _ ↦ h⟩⟩⟩

end

/-! ## `ExtTraps` -/

section
variable [Host]

theorem binPoolExt_isSome {a : Int64} (h : (binPoolExt a).isSome) :
    a = Labels.label "syscall" ∨ a = Labels.label "pthread_attr_init" ∨
      a = Labels.label "pthread_attr_setstacksize" ∨ a = Labels.label "pthread_attr_destroy" ∨
      a = Labels.label "pthread_create" := by
  unfold binPoolExt at h
  by_cases h1 : a = Labels.label "syscall"
  · exact .inl h1
  by_cases h2 : a = Labels.label "pthread_attr_init"
  · exact .inr (.inl h2)
  by_cases h3 : a = Labels.label "pthread_attr_setstacksize"
  · exact .inr (.inr (.inl h3))
  by_cases h4 : a = Labels.label "pthread_attr_destroy"
  · exact .inr (.inr (.inr (.inl h4)))
  by_cases h5 : a = Labels.label "pthread_create"
  · exact .inr (.inr (.inr (.inr h5)))
  simp [h1, h2, h3, h4, h5] at h

/-- **The pool's entries are traps of the binary's program.** -/
theorem extTraps_binPool (hprog : Host.prog = X86.Code.prog) (stk : Nat) (img : List UInt8)
    (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) : ExtTraps (poolOracleR stk img errno stack binPoolExt) := by
  refine extTraps_of_traps fun a ha ↦ ?_
  have u : ByteArray.isEmpty (ByteArray.mk #[(15 : UInt8), (11 : UInt8)]) = false := rfl
  rcases binPoolExt_isSome ha with rfl | rfl | rfl | rfl | rfl
  · exact ⟨"syscall", _, _, X86.Code.Trap.syscall.placed hprog, u, rfl⟩
  · exact ⟨"pthread_attr_init", _, _, X86.Code.Trap.pthread_attr_init.placed hprog, u, rfl⟩
  · exact ⟨"pthread_attr_setstacksize", _, _, X86.Code.Trap.pthread_attr_setstacksize.placed hprog, u, rfl⟩
  · exact ⟨"pthread_attr_destroy", _, _, X86.Code.Trap.pthread_attr_destroy.placed hprog, u, rfl⟩
  · exact ⟨"pthread_create", _, _, X86.Code.Trap.pthread_create.placed hprog, u, rfl⟩

/-- **`endOracle`'s entries are traps of the binary's program.** -/
theorem extTraps_endOracle (hprog : Host.prog = X86.Code.prog) (stk : Nat) (img : List UInt8)
    (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) : ExtTraps (endOracle stk img errno stack) :=
  (extTraps_binPool hprog stk img errno stack).join fun s P h ↦ extTraps_binAlloc hprog stack s P h

/-- **`dispatch` on x86-TSO against `endOracle`**: `tsoDispatchR` with the oracle facts above. -/
theorem tsoDispatch_end (hprog : Host.prog = X86.Code.prog) (hd : AllocPoolApart) {stk : Nat} {img : List UInt8}
    {errno : BitVec 64 → BitVec 64 → Prop} {P : PoolModel} {D stack : Nat} {F : TaskFamily}
    {G : CState → Thread → Ghost → Prop} {R0 : MachineData → Reg} (hok : ProgStoresOk) (hN : InvNorm P)
    (hT : TaskSpecsSR stack binAllocExt R0 F) (hTD : TileDisjoint F) (hE : EntryR F R0 G)
    {Q : CState → Ghost → Prop} (hC : PoolCode2R P (endOracle stk img errno stack) errno D F G Q) {σ : CState}
    {i : Nat} {t : Thread}
    {g : Ghost} (hpre : DispatchPre P F D σ i t) (hg : G σ t g) :
    TEventually (endOracle stk img errno stack)
      (TsoGoal3 (endOracle stk img errno stack) (fun σ' ↦ DispatchPostA P F D σ i t σ' ∨ Aborted σ')) σ.toT :=
  tsoDispatchR hok (extTraps_endOracle hprog stk img errno stack) (keepsRunning_endOracle stk img errno stack) hN
    (allocInA_endOracle hd stk img errno stack) hT hTD hE hC hpre hg

end

/-! ## The allocator's outcomes against `Alloc.Libc` -/

/-- An outcome of `O` with `errno` writes is one of `O`'s, then the caller's `errno` bytes (data memory) written. -/
theorem errnoW_split {O : Oracle} {errno : BitVec 64 → BitVec 64 → Prop} {a : Int64} {i : Nat} {σ σ' : CState}
    {t : Thread} (h : (O.errnoW errno).call a i σ σ') (ht : σ.threads i = some t) :
    ∃ σ1, O.call a i σ σ1 ∧ σ1.threads = σ'.threads ∧ σ1.live = σ'.live ∧
      (∀ p, ¬ errno t.fs p → σ1.mem[p]? = σ'.mem[p]?) ∧
      ∀ p, errno t.fs p → (σ.mem[p]?).isSome ∧ ((σ'.mem[p]?).isSome ↔ (σ1.mem[p]?).isSome) := by
  obtain ⟨t0, σ1, ht0, hmap, hc, hth, hl, hk, hd⟩ := h
  rw [ht] at ht0; cases ht0
  exact ⟨σ1, hc, hth.symm, hl.symm, fun p hp ↦ (hk p hp).symm, fun p hp ↦ ⟨hmap p hp, hd p hp⟩⟩

variable [AllocModel]

/-- Views of a call are views of any outcome with the same registry and the same bytes outside the views' `X`. -/
theorem Views.congr {X : BitVec 64 → Prop} {σ σ' σ1 : CState} {d d' : DataMem} (hv : Views X σ σ' d d')
    (hl : σ1.live = σ'.live) (hm : ∀ p, ¬ X p → σ1.mem[p]? = σ'.mem[p]?) : Views X σ σ1 d d' := by
  have hN : ∀ p, NewIn σ σ1 p ↔ NewIn σ σ' p := fun p ↦ by unfold NewIn; rw [hl]
  exact ⟨hv.live, fun q ↦ by rw [hl]; exact hv.live' q, hv.mem,
    fun p hg hX h ↦ by rw [hm p hX]; exact hv.mem' p hg hX (h.imp_right (hN p).mp),
    fun p hg hn hnn ↦ hv.memN p hg hn fun h ↦ hnn ((hN p).mpr h), hv.memX,
    fun p hX h ↦ hv.xnew p hX ((hN p).mp h), hv.reg, fun q n h1 h2 ↦ hv.apart q n (by rw [← hl]; exact h1) h2⟩

/-- **`endOracle`'s allocator outcomes are `Alloc.Libc`'s**: an outcome in which the caller returns, its `errno`
writes included, is one of the host's contract at the label on views of the caller without its `errno`. -/
theorem allocOracle_libc_end [XHostV] (hlibc : Libc) {errno : BitVec 64 → BitVec 64 → Prop} {a : Int64} {i : Nat}
    {σ σ' : CState} {t t' : Thread}
    (hc : (((allocOracleA AllocModel.stack binAllocExt).guard AllocGuard).errnoW errno).call a i σ σ')
    (ht : σ.threads i = some t) (ht' : σ'.threads i = some t') (hrun : t'.status = .run) {d d' : DataMem}
    (hv : Views (errno t.fs) σ σ' d d') :
    ∃ c, XHost0.ext a = some c ∧
      (c.pre { t.cpu with dmem := d } → c.post { t.cpu with dmem := d } { t'.cpu with dmem := d' }) := by
  obtain ⟨σ1, hc1, hth, hl, hk, -⟩ := errnoW_split hc ht
  exact allocOracle_libc hlibc hc1 ht (by rw [hth]; exact ht') hrun (hv.congr hl hk)

end

end X86.Conc
