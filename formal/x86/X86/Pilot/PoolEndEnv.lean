module

public import X86.Cfg.PoolEndA
public import X86.Cfg.PoolSegImage
public import X86.Cfg.PoolEndDepth
public import X86.Cfg.EndOracleFacts
public import X86.Cfg.EndStatementMT
public import X86.Pilot.PoolEntryCtx
public import X86.Pilot.PoolFamOk
public import X86.Pilot.PoolEndStores

/-!
# The pool's obligation at the end statement's oracle

**The environment** (`endEnv`): thread 0 the dispatcher, the oracle's parameters, `dispatch`, `worker_main` and
`start` at their offsets in the ingested program. `endOracle` is `poolO (endEnv ..) (allocO ..)` (`endOracle_eq`,
by `rfl`); `envOk_end` (its `EnvOk` from `ConcEnv`), `extTraps_end`, `allocPoolApart_bin` (no allocator label is a
pool label, in any host of the program) and `PoolEnd.progStoresOk_bin` are the pool's and the lift's facts about the
binary.

**A task's entry** (`TaskEntry`): the first directive of a placed piece followed by an instruction, outside the pool's
code and before the C library's traps; it is no pool pc (`taskEntry_pool`) and no pool trap (`taskEntry_ext`).

**`poolCode2R_end`**: the pool's obligation `PoolCode2R` at `endOracle` for `DispatchKit`'s family `toConc F m`, the
pool model keeping the bytes `A` data memory and the dispatcher's `%fs` base, its bytes among `U0` or outside `A`
(`poolMA`), from `DispatchKit.Pre` at `m`,
the family's bounds, the footprint data memory, the statics at the dispatch's entry (`StaticsCtx`) and stage 3's
`PoolSegs`.
-/

namespace X86.Pilot.PoolEnd

open X86 X86.Conc X86.Conc.Rel X86.End X86.EndMT X86.Pilot.DispatchKit

@[expose] public section

section
variable [Labels]

/-- **The allocator's half of `endOracle`.** -/
def allocO (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) : Oracle :=
  ((allocOracleA stack binAllocExt).guard AllocGuard).errnoW errno

end

/-- **The pool's environment in the binary.** -/
def endEnv (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) : Env where
  i0 := 0
  stk := stk
  img := img
  errno := errno
  ostack := stack
  kd := X86.Code.F.Stable_parallel_dispatch_b14088d6.offset
  kw := X86.Code.F.Stable_parallel_worker_main_b52f9916.offset
  ks := X86.Code.F.Spawn_start_32824ac5.offset

section
variable [Host]

/-- **`endOracle` is the pool model's oracle** for `endEnv`. -/
theorem endOracle_eq (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) :
    endOracle stk img errno stack = poolO (endEnv stk img errno stack) (allocO errno stack) := rfl

/-- `IN_TASK` lies in a thread's TLS block of `L` bytes below its `%fs` base. -/
theorem inTask_tls {L : Nat} (h1 : -(L : Int) ≤ (Labels.tpoff inTaskLabel).toInt)
    (h2 : (Labels.tpoff inTaskLabel).toInt < 0) (fs : BitVec 64) :
    InRange (fs - BitVec.ofNat 64 L) L (inTaskOf fs) := by
  unfold InRange inTaskOf
  generalize Labels.tpoff inTaskLabel = x at h1 h2
  have e : fs + x.toBitVec - (fs - BitVec.ofNat 64 L) = x.toBitVec + BitVec.ofNat 64 L := by bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  have hx : x.toInt = x.toBitVec.toInt := rfl
  rw [hx, BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := x.toBitVec.isLt
  split at h1 <;> omega

/-- **`EnvOk` at the end statement's oracle**, from the oracle's parameters' facts. -/
theorem envOk_end (h : Host.prog = X86.Code.prog) (hst : X86.Code.statics.AtBinary) {stk : Nat}
    {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} (hce : ConcEnv stk img errno) (stack : Nat) :
    EnvOk (endEnv stk img errno stack) (poolO (endEnv stk img errno stack) (allocO errno stack)) :=
  envOk_bin (e := endEnv stk img errno stack) h rfl rfl rfl hst (fun fs ↦ inTask_tls hce.inTask.1 hce.inTask.2 fs)
    (fun fs p hp ↦ (hce.errnoTls fs p hp).1) fun fs p hp ↦ hce.errnoInTask fs p hp

theorem extTraps_end (h : Host.prog = X86.Code.prog) (stk : Nat) (img : List UInt8)
    (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) :
    ExtTraps (poolO (endEnv stk img errno stack) (allocO errno stack)) :=
  extTraps_endOracle h stk img errno stack

/-- **No allocator label is a pool label**, in every host of the program. -/
theorem allocPoolApart_bin (h : Host.prog = X86.Code.prog) : AllocPoolApart := by
  have b : 0 < (ByteArray.mk #[(15 : UInt8), 11]).size := by decide
  have tM := X86.Code.Trap.malloc.placed h
  have tR := X86.Code.Trap.realloc.placed h
  have tF := X86.Code.Trap.free.placed h
  have tP := X86.Code.Trap.posix_memalign.placed h
  have tD := X86.Code.Trap.pthread_attr_destroy.placed h
  have tS := X86.Code.Trap.syscall.placed h
  have tC := X86.Code.Trap.pthread_create.placed h
  have tZ := X86.Code.Trap.pthread_attr_setstacksize.placed h
  have tI := X86.Code.Trap.pthread_attr_init.placed h
  have tA := X86.Code.Trap.calloc.placed h
  intro a ha
  rcases binAllocExt_isSome ha with rfl | rfl | rfl | rfl | rfl
  · simp only [binPoolExt, trap_ne tM tS b (by decide), trap_ne tM tI b (by decide), trap_ne tM tZ b (by decide),
      trap_ne tM tD b (by decide), trap_ne tM tC b (by decide), ite_false]
  · simp only [binPoolExt, (trap_ne tS tA b (by decide)).symm, (trap_ne tI tA b (by decide)).symm,
      (trap_ne tZ tA b (by decide)).symm, (trap_ne tD tA b (by decide)).symm, (trap_ne tC tA b (by decide)).symm,
      ite_false]
  · simp only [binPoolExt, trap_ne tP tS b (by decide), trap_ne tP tI b (by decide), trap_ne tP tZ b (by decide),
      trap_ne tP tD b (by decide), trap_ne tP tC b (by decide), ite_false]
  · simp only [binPoolExt, trap_ne tR tS b (by decide), trap_ne tR tI b (by decide), trap_ne tR tZ b (by decide),
      trap_ne tR tD b (by decide), trap_ne tR tC b (by decide), ite_false]
  · simp only [binPoolExt, trap_ne tF tS b (by decide), trap_ne tF tI b (by decide), trap_ne tF tZ b (by decide),
      trap_ne tF tD b (by decide), trap_ne tF tC b (by decide), ite_false]

/-! ## A task's entry -/

/-- **A task's entry**: the first directive of a placed piece whose next directive is an instruction, before
`dispatch` or after `worker_main`'s last instruction, and before the C library's traps. -/
def TaskEntry (a : Int64) : Prop :=
  ∃ (code : List Directive) (k : Nat) (ins : Instr), Placed code k ∧ code[1]? = some (.instr ins) ∧
    a = Host.addrOf k ∧ (k + 1 < X86.Code.F.Stable_parallel_dispatch_b14088d6.offset ∨
      X86.Code.F.Stable_parallel_worker_main_b52f9916.offset + 104 < k) ∧ k + 1 < X86.Code.Trap.malloc.offset

/-- **A task's entry is no pool pc.** -/
theorem taskEntry_pool (h : Host.prog = X86.Code.prog) {a : Int64} (ha : TaskEntry a) (stk : Nat) (img : List UInt8)
    (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) : ∀ pc, poolPc (endEnv stk img errno stack) pc → pc ≠ a := by
  obtain ⟨code, k, ins, hp, hi, rfl, hlo, -⟩ := ha
  have o1 : X86.Code.F.Stable_parallel_dispatch_b14088d6.offset = 36406 := rfl
  have o2 : X86.Code.F.Spawn_start_32824ac5.offset = 36617 := rfl
  have o3 : X86.Code.F.Stable_parallel_worker_main_b52f9916.offset = 36620 := rfl
  intro pc hpc
  obtain ⟨j, hj1, hj2, rfl⟩ : ∃ j, X86.Code.F.Stable_parallel_dispatch_b14088d6.offset ≤ j ∧
      j ≤ X86.Code.F.Stable_parallel_worker_main_b52f9916.offset + 104 ∧ pc = Host.addrOf j := by
    rcases hpc with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ <;> exact ⟨_, by simp only [endEnv]; omega,
      by simp only [endEnv]; omega, rfl⟩
  rcases hlo with hlo | hlo
  · exact (addr_ne_instr hp hi (j := k) (k := j) (by omega) (by omega)).symm
  · exact addr_ne_instr (X86.Code.F.Stable_parallel_worker_main_b52f9916.placed h) (q := 104) (ins := _) rfl hj2 hlo

/-- **A task's entry is no pool trap.** -/
theorem taskEntry_ext (h : Host.prog = X86.Code.prog) {a : Int64} (ha : TaskEntry a) :
    ∀ pc, binPoolExt pc ≠ none → pc ≠ a := by
  obtain ⟨code, k, ins, hp, hi, rfl, -, htr⟩ := ha
  intro pc hpc
  have ne : ∀ {l : Label} {o : Nat}, Placed [.label l, .byteArray (ByteArray.mk #[15, 11])] o →
      X86.Code.Trap.malloc.offset ≤ o → Labels.label l ≠ Host.addrOf k := fun {_ o} ht ho ↦ by
    rw [trap_label ht]
    exact (addr_ne_instr hp hi (j := k) (k := o) (by omega) (by omega)).symm
  rcases binPoolExt_isSome (Option.isSome_iff_ne_none.mpr hpc) with rfl | rfl | rfl | rfl | rfl
  · exact ne (X86.Code.Trap.syscall.placed h) (by decide)
  · exact ne (X86.Code.Trap.pthread_attr_init.placed h) (by decide)
  · exact ne (X86.Code.Trap.pthread_attr_setstacksize.placed h) (by decide)
  · exact ne (X86.Code.Trap.pthread_attr_destroy.placed h) (by decide)
  · exact ne (X86.Code.Trap.pthread_create.placed h) (by decide)

end

/-! ## The pool's obligation for a `DispatchKit` family -/

variable [XHostV] [AllocModel]

/-- **The pool's obligation at `endOracle` for `toConc F m`**, keeping `A` data memory: from `Pre D F m`, `D` the
stack the allocator's calls need above `dispatch`'s frames, the task's stack within a worker's, the task count with
room for every thread's claim, the task's entry, the footprint data memory (and no output an input when there is no
range), the statics at the entry, and stage 3's segments. -/
theorem poolCode2R_end (h : Host.prog = X86.Code.prog) (hst : X86.Code.statics.AtBinary) (hA : AssumptionsMT)
    {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop} (hce : ConcEnv stk img errno)
    {D : Nat} {F : Family} {m : MachineData} (hP : Pre D F m) (hD : AllocModel.stack + 152 ≤ D)
    (hS : F.S + 88 ≤ poolStackBytes) (hn : nOf m + 4096 * 2 ^ 32 < 2 ^ 64) (hfn : TaskEntry (callOf m))
    (hmap : ∀ p, F.ro m p ∨ F.out m 0 (nOf m) p → (m.dmem.get? p).isSome)
    (hro0 : nOf m = 0 → ∀ p, F.out m 0 0 p → ¬ F.ro m p) {σ0 : CState} {t0 : Thread} (hm0 : dstate σ0 t0 = m)
    (hstat : StaticsCtx (endEnv stk img errno AllocModel.stack) (toConc F m) (D + F.S) σ0 t0)
    (hseg : ∀ c : Ctx, c.toEnv = endEnv stk img errno AllocModel.stack → CtxOk c → PoolSegs c)
    (A : BitVec 64 → Prop) (fs : BitVec 64) (U0 : BitVec 64 → Prop) (R0 : MachineData → BitVec 64 → Option Nat) :
    PoolCode2R (poolMA (endEnv stk img errno AllocModel.stack) A fs U0) (endOracle stk img errno AllocModel.stack) errno
      (D + F.S) (toConc F m) (entryGX (endEnv stk img errno AllocModel.stack) (toConc F m) R0)
      (IdleOwn (endEnv stk img errno AllocModel.stack)) := by
  have hal : allocStackBytes + 88 ≤ poolStackBytes := by decide
  have hstk := hce.stk
  have hast := hA.allocStack
  have hf : FamCtx (endEnv stk img errno AllocModel.stack) (toConc F m) (D + F.S) :=
    { fn := taskEntry_pool h hfn stk img errno AllocModel.stack
      extFn := taskEntry_ext h hfn
      nT := hn
      dStk := by show 152 + F.S ≤ D + F.S; omega
      stk := by show 88 + F.S ≤ stk; omega
      ostkW := by show AllocModel.stack + 88 ≤ stk; omega
      ostkD := by show AllocModel.stack + 152 ≤ D + F.S; omega
      fam := PoolFamOk.famOk_toConc F m
      tiles := tileDisjoint_of_pre hP }
  exact poolCode2R_ofA (O2 := allocO errno AllocModel.stack) A fs U0 (envOk_end h hst hce _) (extTraps_end h _ _ _ _)
    (progStoresOk_bin h) (wDepthFun_bin h rfl rfl) hf
    (fun σ t hpre ↦
      have hd : dstate σ t = m := hpre.dpre
      ⟨by rw [hd]; exact PoolEntryCtx.entryCtx_of_pre hP hmap hro0, hstat.congr (hd.trans hm0.symm)⟩) hseg

end

end X86.Pilot.PoolEnd
