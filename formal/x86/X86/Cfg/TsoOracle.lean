module

public import X86.Cfg.TsoOwn
public import X86.Cfg.ConcPool

/-!
# The allocator as an oracle with a frame rule, and constraints on the pool's model

Corrects two problems of the prototype (`ConcPool`), superseding its `OracleLocal` and the free `PoolModel`:

* `OracleLocal` quantified over every view `R`, the empty one included, which froze every mapped byte across an
  allocator call, so `free`, `realloc` and `posix_memalign` had no outcome in any oracle meeting it. Here the
  allocator's locality is a **frame rule on the call's footprint** (`AllocFrame`): a call changes only its footprint
  (`allocFp`: its stack window and return address, the block it frees or moves, the word `posix_memalign` writes) and
  bytes that were not data memory. In the multithreaded machine the registry of live blocks is `CState.live`, not
  ghost bytes in data memory, so another thread's allocation leaves a thread's bytes alone. `allocOracle` is a
  concrete oracle meeting the frame rule by construction (`allocOracle_frame`), and `free` of a live block, the case
  the old rule made impossible, has an outcome (`allocOracle_free_total`).
* `PoolModel` was a free parameter (`Inv := False` made `dispatch`'s contract hold for every oracle). `PoolModelOk`
  pins it: its invariant holds at the start (one thread, the pool uninitialized) and its bytes lie within a given
  bound (the pool's block, the workers' stacks and thread-local storage, the threads' `IN_TASK` bytes).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- The C library's allocator functions. -/
inductive AllocFn where
  | malloc
  | calloc
  | posixMemalign
  | realloc
  | free

/-- Thread `t`'s registers over memory `m`. -/
def tdata (t : Thread) (m : DataMem) : MachineData := { t.cpu with dmem := m }

/-- **A call's footprint** in state `m` with live blocks `live`, `stack` bytes of stack allowed: its stack window and
return address; for `free` and `realloc` the block at RDI; for `posix_memalign` the 8-byte word at RDI. -/
def allocFp (stack : Nat) (live : BitVec 64 → Option Nat) (f : AllocFn) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 stack) (stack + 8) p ∨
    match f with
    | .free | .realloc => ∃ n, live (reg m .rdi) = some n ∧ InRange (reg m .rdi) n p
    | .posixMemalign => InRange (reg m .rdi) 8 p
    | .malloc | .calloc => False

/-- A call returned: the program counter at the return address, RSP 8 above, callee-saved registers and DF kept. -/
def Returned (m m' : MachineData) (t' : Thread) : Prop :=
  t'.status = .run ∧ t'.pc = retOf m ∧ rspOf m' = rspOf m + 8#64 ∧
    (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = m.df

/-- A fresh block of `n` bytes at `a`: not data memory nor live before, data memory and live after. -/
def FreshBlock (σ σ' : CState) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ (∀ p, InRange a n p → σ.mem[p]? = none ∧ (σ'.mem[p]?).isSome) ∧
    (∀ q, σ.live q = some 0 ∨ σ.live q = none ∨ ¬ InRange q (σ.live q).get! a) ∧ σ'.live a = some n

/-- **What each function does** to the machine (registers `m` before, `m'` after), registry `σ.live`. A failed
allocation returns null and changes no block. -/
def AllocEffect (f : AllocFn) (σ σ' : CState) (m m' : MachineData) : Prop :=
  match f with
  | .malloc | .calloc =>
    (reg m' .rax = 0 ∧ σ'.live = σ.live) ∨
    (FreshBlock σ σ' (reg m' .rax) (reg m .rdi).toNat ∧ ∀ q, q ≠ reg m' .rax → σ'.live q = σ.live q)
  | .posixMemalign => (reg m' .rax).toNat % 2 ^ 32 ≠ 0 ∧ σ'.live = σ.live ∨
    ∃ a, (reg m' .rax).toNat % 2 ^ 32 = 0 ∧ FreshBlock σ σ' a (reg m .rdx).toNat ∧
      (∀ q, q ≠ a → σ'.live q = σ.live q) ∧ BytesAt σ'.mem (reg m .rdi) (Int.toBytes 8 (a.toNat : Int))
  | .realloc => (reg m' .rax = 0 ∧ σ'.live = σ.live) ∨
    (FreshBlock σ σ' (reg m' .rax) (reg m .rsi).toNat ∧ σ'.live (reg m .rdi) = none ∧
      ∀ q, q ≠ reg m' .rax → q ≠ reg m .rdi → σ'.live q = σ.live q)
  | .free =>
    (reg m .rdi = 0 ∧ σ'.live = σ.live) ∨
    ∃ n, σ.live (reg m .rdi) = some n ∧ (∀ p, InRange (reg m .rdi) n p → σ'.mem[p]? = none) ∧
      σ'.live = fun q ↦ if q = reg m .rdi then none else σ.live q

/-- **The allocator oracle**: `ext a` names the allocator function at `a`. A call by thread `i` returns at once with
the function's effect, writing nothing outside its footprint but fresh bytes, every other thread as it was. Its
preconditions (null or a live block for `free`, ...) are those of `AllocEffect`: a call outside them has no outcome
and faults. -/
def allocOracle (stack : Nat) (ext : Int64 → Option AllocFn) : Oracle where
  isExt a := (ext a).isSome
  call a i σ σ' := ∃ f t t', ext a = some f ∧ σ.threads i = some t ∧
    σ'.threads = setThread σ.threads i t' ∧
    Returned (tdata t σ.mem) (tdata t' σ'.mem) t' ∧ AllocEffect f σ σ' (tdata t σ.mem) (tdata t' σ'.mem) ∧
    ∀ p, ¬ allocFp stack σ.live f (tdata t σ.mem) p → (σ.mem[p]?).isSome → σ'.mem[p]? = σ.mem[p]?

/-- **The allocator's frame rule**: a call by thread `i` writes only its footprint and bytes that were not data
memory, and changes no other thread. -/
def AllocFrame (stack : Nat) (O : Oracle) (ext : Int64 → Option AllocFn) : Prop :=
  ∀ a f i σ σ' t, ext a = some f → σ.threads i = some t → O.call a i σ σ' →
    (∀ p, ¬ allocFp stack σ.live f (tdata t σ.mem) p → (σ.mem[p]?).isSome → σ'.mem[p]? = σ.mem[p]?) ∧
    ∀ j, j ≠ i → σ'.threads j = σ.threads j

theorem allocOracle_frame (stack : Nat) (ext : Int64 → Option AllocFn) :
    AllocFrame stack (allocOracle stack ext) ext := by
  intro a f i σ σ' t ha ht ⟨f', t0, t', ha', ht0, hth, _, _, hfr⟩
  rw [ha] at ha'
  cases ha'
  rw [ht] at ht0
  cases ht0
  refine ⟨hfr, fun j hj ↦ ?_⟩
  rw [hth]
  simp [setThread, hj]

/-- The registers after a return from `m`: RSP 8 above. -/
def retRegs (m : MachineData) : Reg64s := m.regs.set64 .rsp (rspOf m + 8#64)

theorem get64_retRegs_ne (m : MachineData) {r : Reg64} (h : r ≠ .rsp) : (retRegs m).get64 r = m.regs.get64 r := by
  cases r <;> first | exact absurd rfl h | rfl

/-- **`free` of a live block has an outcome** (non-vacuity of the frame rule, which the old `OracleLocal` lacked): the
block's bytes stop being data memory, its entry goes, the thread returns. -/
theorem allocOracle_free_total (stack : Nat) (ext : Int64 → Option AllocFn) {a : Int64} (ha : ext a = some .free)
    {σ : CState} {i : Nat} {t : Thread} (ht : σ.threads i = some t) {n : Nat}
    (hl : σ.live (reg t.cpu .rdi) = some n) :
    ∃ σ', (allocOracle stack ext).call a i σ σ' := by
  let b := reg t.cpu .rdi
  let t' : Thread := ⟨{ t.cpu with regs := retRegs t.cpu }, retOf (tdata t σ.mem), t.fs, .run⟩
  let σ' : CState := ⟨restrictTo σ.mem (fun p ↦ ¬ InRange b n p), setThread σ.threads i t',
    fun q ↦ if q = b then none else σ.live q⟩
  have hfp : ∀ p, InRange b n p → allocFp stack σ.live .free (tdata t σ.mem) p :=
    fun p hp ↦ .inr ⟨n, hl, hp⟩
  refine ⟨σ', .free, t, t', ha, ht, rfl, ⟨rfl, rfl, ?_, fun r hr ↦ ?_, rfl⟩,
    .inr ⟨n, hl, fun p hp ↦ ?_, rfl⟩, fun p hp _ ↦ ?_⟩
  · show (retRegs t.cpu).get64 .rsp = _
    simp [retRegs, rspOf, tdata, Reg64s.get64, Reg64s.set64]
  · exact get64_retRegs_ne t.cpu (by cases r <;> simp_all [calleeSaved])
  · exact getElem?_restrictTo_of_not fun h ↦ h hp
  · exact getElem?_restrictTo_of fun hp' ↦ hp (hfp p hp')

/-! ## The pool's model, pinned -/

variable [Host]

/-- **A pool model that means something**: its invariant holds at the start (`init`: one thread, the pool not yet
created), and its bytes lie within `bound` (the pool's block, the workers' stacks and thread-local storage, the
threads' `IN_TASK` bytes, which the pool's proof names). `ConcDispatch`, `PoolCode` and `LiftSeq` are to be used only
with a model meeting it. -/
def PoolModelOk (P : PoolModel) (init : CState → Prop) (bound : CState → BitVec 64 → Prop) : Prop :=
  (∀ σ, init σ → P.Inv σ) ∧ ∀ σ p, P.uses σ p → bound σ p

/-- The start of the machine: only the main thread, at `entry`, and the 8-byte static holding the pool's pointer
zero (the `OnceLock` not yet initialized). -/
def PoolInit (entry : Int64) (poolStatic : BitVec 64) (σ : CState) : Prop :=
  (∃ t, σ.threads 0 = some t ∧ t.status = .run ∧ t.pc = entry) ∧ (∀ j, j ≠ 0 → σ.threads j = none) ∧
    BytesAt σ.mem poolStatic [0, 0, 0, 0, 0, 0, 0, 0]

end

end X86.Conc
