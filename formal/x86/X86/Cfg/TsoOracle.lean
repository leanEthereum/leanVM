module

public import X86.Cfg.TsoOwn
public import X86.Cfg.ConcPool
public import X86.Cfg.EndConc

/-!
# The allocator as an oracle with a frame rule, and constraints on the pool's model

Corrects two problems of the prototype (`ConcPool`), superseding its `OracleLocal` and the free `PoolModel`:

* `OracleLocal` quantified over every view `R`, the empty one included, which froze every mapped byte across an
  allocator call, so `free`, `realloc` and `posix_memalign` had no outcome in any oracle meeting it. Here the
  allocator's locality is a **frame rule on the call's footprint** (`AllocFrame`): a call changes only its footprint
  (`allocFp`: its stack window and return address, the block it frees or moves, the word `posix_memalign` writes) and
  bytes that were not data memory. In the multithreaded machine the registry of live blocks is `CState.live`, not
  ghost bytes in data memory, so another thread's allocation leaves a thread's bytes alone. `allocOracle` (`EndConc`)
  is a concrete oracle meeting the frame rule by construction (`allocOracle_frame`), and `free` of a live block, the
  case the old rule made impossible, has an outcome (`allocOracle_free_total`).
* `PoolModel` was a free parameter (`Inv := False` made `dispatch`'s contract hold for every oracle). `PoolModelOk`
  pins it: its invariant holds at the start (`TsoPool.PoolInit`) and its bytes lie within a given bound (the pool's
  static, the workers' stacks and thread-local storage, the threads' `IN_TASK` bytes).
-/

namespace X86.Conc

open Std

@[expose] public section

/-- **The allocator's frame rule**: a call by thread `i` writes only its footprint and bytes that were not data
memory, and changes no other thread. -/
def AllocFrame (stack : Nat) (O : Oracle) (ext : Int64 → Option AllocFn) : Prop :=
  ∀ a f i σ σ' t, ext a = some f → σ.threads i = some t → O.call a i σ σ' →
    (∀ p, ¬ allocFp stack σ.live f (tdata t σ.mem) p → (σ.mem[p]?).isSome → σ'.mem[p]? = σ.mem[p]?) ∧
    ∀ j, j ≠ i → σ'.threads j = σ.threads j

theorem allocOracle_frame (stack : Nat) (ext : Int64 → Option AllocFn) :
    AllocFrame stack (allocOracle stack ext) ext := by
  intro a f i σ σ' t ha ht ⟨f', t0, t', ha', ht0, hth, _, _, hfr, _⟩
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
  let t' : Thread := ⟨{ t.cpu with regs := retRegs t.cpu }, retOf (tdata t σ.mem), .run, t.spur⟩
  let σ' : CState := ⟨restrictTo σ.mem (fun p ↦ ¬ InRange b n p), setThread σ.threads i t',
    fun q ↦ if q = b then none else σ.live q⟩
  have hfp : ∀ p, InRange b n p → allocFp stack σ.live .free (tdata t σ.mem) p :=
    fun p hp ↦ .inr ⟨n, hl, hp⟩
  refine ⟨σ', .free, t, t', ha, ht, rfl, ⟨rfl, rfl, ?_, fun r hr ↦ ?_, rfl⟩,
    .inr ⟨n, hl, fun p hp ↦ ?_, rfl⟩, fun p hp _ ↦ ?_, fun p _ hp ↦ ?_⟩
  · show (retRegs t.cpu).get64 .rsp = _
    simp [retRegs, rspOf, tdata, Reg64s.get64, Reg64s.set64]
  · exact get64_retRegs_ne t.cpu (by cases r <;> simp_all [calleeSaved])
  · exact getElem?_restrictTo_of_not fun h ↦ h hp
  · exact getElem?_restrictTo_of fun hp' ↦ hp (hfp p hp')
  · exact getElem?_restrictTo_of fun hp' ↦ hp ⟨n, hl, hp'⟩

/-! ## The pool's model, pinned -/

variable [Host]

/-- **A pool model that means something**: its invariant holds at the start (`init`, such as `PoolInit` in
`TsoPool`), and its bytes lie within `bound` (the pool's static, the workers' stacks and thread-local storage, the
threads' `IN_TASK` bytes, which the pool's proof names). `ConcDispatch`, `PoolCode` and `LiftSeq` are to be used only
with a model meeting it. -/
def PoolModelOk (P : PoolModel) (init : CState → Prop) (bound : CState → BitVec 64 → Prop) : Prop :=
  (∀ σ, init σ → P.Inv σ) ∧ ∀ σ p, P.uses σ p → bound σ p

end

end X86.Conc
