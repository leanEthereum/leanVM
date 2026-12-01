module

public import X86.Cfg.PoolOracle

/-!
# The pool's oracle has outcomes

The futex calls the pool makes and the attr calls have an outcome under their preconditions (`futexWait_total`,
`futexWake_total`, `attr_total`), so `poolOracle`'s contracts are not vacuous there: the caller returns (or blocks,
its return taken) with RAX set, every other register of the return as the ABI keeps it, memory unchanged.
`pthread_create` needs a fresh stack, a fresh TLS block and a free thread index; its outcome is the oracle's
assumption that they exist (`pool-proof-plan.md`, section 5).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- The registers of a return from `m` with RAX `v`. -/
def retRax (m : MachineData) (v : BitVec 64) : Reg64s := (retRegs m).set64 .rax v

theorem retRax_rsp (m : MachineData) (v : BitVec 64) : (retRax m v).get64 .rsp = rspOf m + 8#64 := by
  simp [retRax, retRegs, rspOf, Reg64s.get64, Reg64s.set64]

theorem retRax_rax (m : MachineData) (v : BitVec 64) : (retRax m v).get64 .rax = v := by
  simp [retRax, Reg64s.get64, Reg64s.set64]

theorem retRax_saved (m : MachineData) (v : BitVec 64) {r : Reg64} (h : calleeSaved r = true) :
    (retRax m v).get64 r = m.regs.get64 r := by
  cases r <;> simp_all [calleeSaved, retRax, retRegs, Reg64s.get64, Reg64s.set64]

/-- The caller returned, RAX `v`, in run state `st`. -/
def retThread (σ : CState) (t : Thread) (v : BitVec 64) (st : Status) : Thread :=
  ⟨{ t.cpu with regs := retRax t.cpu v }, retOf (tdata t σ.mem), st, t.spur⟩

theorem retThread_ret (σ : CState) (t : Thread) (v : BitVec 64) (st : Status) :
    RetThread σ t (retThread σ t v st) st :=
  ⟨rfl, rfl, rfl, retRax_rsp t.cpu v, fun _ h ↦ retRax_saved t.cpu v h, rfl, rfl⟩

theorem writesIn_threads (fp : BitVec 64 → Prop) (σ : CState) (ts : Nat → Option Thread) :
    WritesIn fp σ { σ with threads := ts } :=
  ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ Iff.rfl⟩

variable {stk : Nat} {img : List UInt8} {scratch : Thread → BitVec 64 → Prop} {ext : Int64 → Option PoolFn}

/-- **A futex wait has an outcome** when its word is data memory. -/
theorem futexWait_total {a : Int64} (ha : ext a = some .syscall) {σ : CState} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (h0 : reg t.cpu .rdi = sysFutex) (h1 : reg t.cpu .rdx = futexWaitOp)
    (h2 : reg t.cpu .r8 = 0) {v : Int} (hv : futexWord σ.mem (reg t.cpu .rsi) = some v) :
    ∃ σ', (poolOracle stk img scratch ext).call a i σ σ' := by
  by_cases he : v = futexVal t
  · let t' := retThread σ t 0 (.futexWait (reg t.cpu .rsi))
    refine ⟨{ σ with threads := setThread σ.threads i t' }, .syscall, t, ha, ht, h0,
      writesIn_threads _ _ _, .inl ⟨h1, h2, v, hv, t', rfl, fun _ ↦ .inl ⟨retThread_ret _ _ _ _, retRax_rax _ _⟩,
        fun hne ↦ (hne he).elim⟩⟩
  · let t' := retThread σ t (-1#64) .run
    refine ⟨{ σ with threads := setThread σ.threads i t' }, .syscall, t, ha, ht, h0,
      writesIn_threads _ _ _, .inl ⟨h1, h2, v, hv, t', rfl, fun he' ↦ (he he').elim,
        fun _ ↦ ⟨retThread_ret _ _ _ _, retRax_rax _ _⟩⟩⟩

/-- **A futex wake of every waiter has an outcome.** -/
theorem futexWake_total {a : Int64} (ha : ext a = some .syscall) {σ : CState} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (h0 : reg t.cpu .rdi = sysFutex) (h1 : reg t.cpu .rdx = futexWakeOp)
    (h2 : reg t.cpu .rcx = wakeAll) : ∃ σ', (poolOracle stk img scratch ext).call a i σ σ' := by
  let t' := retThread σ t 0 .run
  exact ⟨{ σ with threads := setThread (wakeThreads (reg t.cpu .rsi) σ.threads) i t' }, .syscall, t, ha, ht, h0,
    writesIn_threads _ _ _, .inr ⟨h1, h2, t', rfl, retThread_ret _ _ _ _⟩⟩

/-- **The attr calls have outcomes** when the attr is data memory (`setstacksize` for a size of at least
`PTHREAD_STACK_MIN`). -/
theorem attr_total {a : Int64} {f : PoolFn} (ha : ext a = some f)
    (hf : f = .attrInit ∨ f = .attrDestroy ∨ f = .attrSetStack) {σ : CState} {i : Nat} {t : Thread}
    (ht : σ.threads i = some t) (hm : Mapped σ.mem (reg t.cpu .rdi) attrSize)
    (hs : f = .attrSetStack → stackMin ≤ (reg t.cpu .rsi).toNat) :
    ∃ σ', (poolOracle stk img scratch ext).call a i σ σ' := by
  let t' := retThread σ t 0 .run
  refine ⟨{ σ with threads := setThread σ.threads i t' }, f, t, ha, ht, ?_⟩
  rcases hf with rfl | rfl | rfl
  · exact ⟨hm, writesIn_threads _ _ _, t', rfl, retThread_ret _ _ _ _, retRax_rax _ _⟩
  · exact ⟨hm, writesIn_threads _ _ _, t', rfl, retThread_ret _ _ _ _, retRax_rax _ _⟩
  · exact ⟨hs rfl, hm, writesIn_threads _ _ _, t', rfl, retThread_ret _ _ _ _, retRax_rax _ _⟩

end

end X86.Conc
