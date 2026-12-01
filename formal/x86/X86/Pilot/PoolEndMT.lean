module

public import X86.Pilot.PoolEndEnv
public import X86.Pilot.PoolSegEnd
public import X86.Pilot.PoolGate
public import X86.Pilot.MTLiftS
public import X86.Cfg.ConcLiftRNoAlloc

/-!
# `dispatch` at thread 0's call on the multithreaded machine

**The pool at thread 0's level** (`MTInv e fs σ`, thread 0's `%fs` base `fs`): the idle pool (`poolM`'s invariant),
`POOL` data memory and apart from `NUM_THREADS`, thread 0's `%fs` base `fs`, its `IN_TASK` and `errno` apart from
`POOL` and `NUM_THREADS`, its `errno` data memory. It holds at the end statement's entry (`mtInv_entry`), gives
`StaticsCtx` at a dispatch entry (`MTInv.staticsCtx`), and is restored by `dispatch`'s return (`MTInv.post`).

**What a call needs** (`MTEntry`), beyond `DispatchKit.Pre`: the tasks' contracts with their stores named
(`MTLiftS.TasksWS`), the task's entry (`TaskEntry`), the task count with room for every thread's claim, the task's
stack within a worker's, the footprint data memory, `NUM_THREADS` apart from the window and the outputs, the footprint
and the window apart from the pool's bytes (`usesFn`).

**The contract** (`DispatchSpecMT O e D`): from thread 0 at `dispatch`'s entry with `Pre`, `MTEntry` and `MTInv`, the
disciplined SC machine from any ghost with the owners between dispatches (`IdleOwn`: `POOL` `shared`, `NUM_THREADS`
`ro`, each worker's bytes its own, every other byte of data memory thread 0's) inevitably reaches `dispatch`'s return
(`MTPost`: `DispatchPostA` for the pool model keeping the entry's data memory and `fs`, its bytes the entry's or new)
with such a ghost again, or Abort. The pool moves the inputs to `ro` at its lock's acquisition and every movable byte
back at its release. `mtInv_idleOwn`: such a ghost exists wherever `MTInv` holds. The families here do not allocate,
so the lift runs with no allocator entry and asks no zero-sized-block fact (`EntryRX`). `dispatchSpecMT_end`: the
binary meets it at `endOracle`, given the statics at their addresses and the program's labels below `2^32`
(`X86.End.Args`); `dispatchMT_tso`: the same on x86-TSO from the machine with empty buffers (`tsoReduction3`).

**Thread 0's view** (`MTPost.view`): on bytes `V` of the entry's data memory outside the pool's, holding the footprint,
`DispatchKit.Post` relates thread 0's views of `V` at the entry and the return, for a family reading the same at the
view as at the machine (`SameFam`).
-/

namespace X86.Pilot.PoolEnd

open Std X86 X86.Conc X86.Conc.Rel X86.End X86.EndMT X86.Pilot.DispatchKit

@[expose] public section

section
variable [Host]

/-- **The pool at thread 0's level**, thread 0's `%fs` base `fs`. -/
structure MTInv (e : Env) (fs : BitVec 64) (σ : CState) : Prop where
  idle : (poolM e).Inv σ
  poolMapped : ∀ p, poolB p → (σ.mem.get? p).isSome
  poolNum : ∀ p, poolB p → ¬ InRange numThreadsAddr 8 p
  fsEq : ∀ t, σ.threads e.i0 = some t → t.fs = fs
  statics : ∀ p, (p = inTaskOf fs ∨ e.errno fs p) → ¬ poolB p ∧ ¬ InRange numThreadsAddr 8 p
  errMapped : ∀ p, e.errno fs p → (σ.mem.get? p).isSome

/-- **`StaticsCtx` at a dispatch entry** from `MTInv` and `NUM_THREADS` apart from the window and the outputs. -/
theorem MTInv.staticsCtx {e : Env} {fs : BitVec 64} {σ : CState} (h : MTInv e fs σ) {t : Thread}
    (ht : σ.threads e.i0 = some t) {F : TaskFamily} {D : Nat}
    (hnum : ∀ p, InRange numThreadsAddr 8 p →
      ¬ InRange (stackWin D (dstate σ t)) (D + 8) p ∧ ¬ F.out 0 F.n (dstate σ t) p) : StaticsCtx e F D σ t :=
  have hf := h.fsEq t ht
  ⟨h.poolMapped, hnum, fun p hp ↦ h.statics p (hf ▸ hp), fun p hp ↦ h.errMapped p (hf ▸ hp)⟩

/-- The bytes of data memory of `σ`. -/
def mappedAt (σ : CState) (p : BitVec 64) : Prop := (σ.mem.get? p).isSome

/-- **At `dispatch`'s return** from the entry `σ`, `t` with thread 0's `%fs` base `fs`: `DispatchPostA` for the pool
model keeping the entry's data memory and `fs`, its bytes the entry's or new. -/
def MTPost (e : Env) (D : Nat) (F : Family) (σ : CState) (t : Thread) (fs : BitVec 64) (σ' : CState) : Prop :=
  DispatchPostA (poolMA e (mappedAt σ) fs (usesFn e σ)) (toConc F (dstate σ t)) (D + F.S) σ e.i0 t σ'

/-- **The owners between dispatches exist** where `MTInv` holds. -/
theorem mtInv_idleOwn {e : Env} {fs : BitVec 64} {σ : CState} (h : MTInv e fs σ) : ∃ g, IdleOwn e σ g := by
  obtain ⟨ws, wk, pub, qw, hI⟩ := h.idle
  exact ⟨_, idleOwn_ghost hI h.poolNum⟩

omit [Host] in
/-- **The pool's join is `DispatchKit`'s** (`toConc` families do not allocate: the fresh-block clause dropped). -/
theorem joined_of_concA {F : Family} {m m' : MachineData} (h : JoinedA (toConc F m) m m') : Joined F m m' := by
  obtain ⟨⟨ts, hts, r, hr, -⟩, -⟩ := h
  exact ⟨ts, hts, fun t ht ↦ ⟨(r t).1, (r t).2, taskIn_of_view (hr t ht).1, (hr t ht).2.1,
    fun p hp ↦ (hr t ht).2.2 p (.inl hp)⟩⟩

/-- **`MTInv` after a dispatch.** -/
theorem MTInv.post {e : Env} {fs : BitVec 64} {σ σ' : CState} (h : MTInv e fs σ) {D : Nat} {F : Family}
    {t : Thread} (hp : MTPost e D F σ t fs σ') : MTInv e fs σ' := by
  obtain ⟨_, _, _, _, _, _, _, hI, -⟩ := hp
  exact ⟨hI.1, fun p hb ↦ hI.2.1 p (h.poolMapped p hb), h.poolNum, hI.2.2.1, h.statics,
    fun p hp ↦ hI.2.1 p (h.errMapped p hp)⟩

end

/-! ## At the end statement's entry -/

theorem not_inRange_of_apart {a b p : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n)
    (hb : NoWrap b k) (hp : InRange a n p) : ¬ InRange b k p := by
  unfold Apart NoWrap InRange at *
  rw [BitVec.toNat_sub] at hp ⊢
  have := p.isLt
  have := a.isLt
  have := b.isLt
  omega

section
variable [Host] [AllocModel]

/-- **`MTInv` at the multithreaded statement's entry**, thread 0 alone. -/
theorem mtInv_entry {T : Target} {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop}
    {stack : Nat} {σ : CState} {t : Thread} (hpre : PreMT T errno σ t) (hs : Single σ t) :
    MTInv (endEnv stk img errno stack) t.fs σ := by
  have ha := hpre.pre.1
  obtain ⟨hpm, hpn, -⟩ := ha.statics poolAddr 72 (by simp [staticsOf])
  obtain ⟨hnm, hnn, -⟩ := ha.statics numThreadsAddr 8 (by simp [staticsOf])
  obtain ⟨-, hin, -⟩ := ha.statics (inTaskAddr (tdata t σ.mem)) 1 (by simp [staticsOf])
  obtain ⟨hPN, hPI, hNI⟩ := ha.staticsApart
  have hb72 : ∀ p, poolB p → InRange poolAddr 72 p := fun p hb ↦ Nat.lt_of_lt_of_le hb (by decide)
  have hit : ∀ p, p = inTaskOf t.fs → InRange (inTaskAddr (tdata t σ.mem)) 1 p := fun p hp ↦ by
    subst hp
    show (inTaskOf t.fs - inTaskOf t.fs).toNat < 1
    rw [BitVec.sub_self]
    decide
  refine
    { idle := ⟨[], [], 0, fun _ ↦ 0, PoolGate.idleP_preMT (e := endEnv stk img errno stack) hpre hs.1 hs.2.1 hs.2.2
        fun _ ↦ 0⟩
      poolMapped := fun p hb ↦ mapped_inR hpm (hb72 p hb)
      poolNum := fun p hb ↦ not_inRange_of_apart hPN hpn hnn (hb72 p hb)
      fsEq := fun u hu ↦ by obtain rfl := Option.some.inj (hs.1.symm.trans hu); rfl
      statics := fun p hp ↦ ?_
      errMapped := fun p hp ↦ ?_ }
  · rcases hp with hp | hp
    · have h1 := hit p hp
      exact ⟨fun hb ↦ not_inRange_of_apart hPI.symm hin hpn h1 (hb72 p hb),
        not_inRange_of_apart hNI.symm hin hnn h1⟩
    · obtain ⟨-, -, -, -, -, -, -, hst, -⟩ := hpre.errno p hp
      exact ⟨fun hb ↦ hst _ _ (by simp [staticsOf]) (hb72 p hb), hst _ _ (by simp [staticsOf])⟩
  · have := (hpre.errno p hp).1
    rwa [ExtHashMap.get?_eq_getElem?]

end

/-! ## Thread 0's view -/

/-- **A family reads the same at `m'` as at `m`**: its inputs, outputs and results. -/
structure SameFam (F : Family) (m m' : MachineData) : Prop where
  ro : F.ro m' = F.ro m
  out : F.out m' = F.out m
  post : F.post m' = F.post m

theorem get_restrict_of {m : DataMem} {V : BitVec 64 → Prop} {p : BitVec 64} (h : V p) :
    (restrictTo m V).get? p = m.get? p := by
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?]
  exact getElem?_restrictTo_of h

theorem get_restrict_not {m : DataMem} {V : BitVec 64 → Prop} {p : BitVec 64} (h : ¬ V p) :
    (restrictTo m V).get? p = none := by
  rw [ExtHashMap.get?_eq_getElem?]
  exact getElem?_restrictTo_of_not h

section
variable [XHostV]

/-- **`DispatchKit.Post` on thread 0's view** of the bytes `V` (data memory outside the pool's bytes at the entry,
holding the footprint), the family reading the same at the view as at the machine. -/
theorem MTPost.view {e : Env} {D : Nat} {F : Family} {σ σ' : CState} {t : Thread} {fs : BitVec 64}
    (hp : MTPost e D F σ t fs σ') (hP : Pre D F (dstate σ t)) {V : BitVec 64 → Prop}
    (hV : ∀ p, V p → (σ.mem.get? p).isSome ∧ ¬ usesFn e σ p)
    (hfp : ∀ p, F.ro (dstate σ t) p ∨ F.out (dstate σ t) 0 (nOf (dstate σ t)) p → V p)
    (hF : SameFam F (dstate σ t) (tdata t (restrictTo σ.mem V))) :
    ∃ t', σ'.threads e.i0 = some t' ∧
      Post D F (tdata t (restrictTo σ.mem V)) (tdata t' (restrictTo σ'.mem V)) := by
  obtain ⟨t', ht', -, -, -, hcs, hdf, hI, hJ, -, hfr⟩ := hp
  refine ⟨t', ht', ?_, fun p hp' ↦ ?_, hcs, fun p hp' ↦ ?_, hdf⟩
  · obtain ⟨ts, hts, hr⟩ := joined_of_concA hJ
    refine ⟨ts, hts, fun r hrm ↦ ?_⟩
    obtain ⟨m1, m1', hin, hout, hm⟩ := hr r hrm
    have hse := hts.1 r hrm
    have hfpr : ∀ p, F.ro (dstate σ t) p ∨ F.out (dstate σ t) r.1 r.2 p → V p := fun p hp' ↦
      hfp p (hp'.imp_right fun ho ↦ (hP.sub r.1 r.2 p hse.1 hse.2 ho).1)
    refine ⟨m1, m1', ⟨hin.data, hin.start, hin.stop, hin.stack, hin.align, hin.df, fun p hp' ↦ ?_,
      fun p hw hp' ↦ ?_⟩, ⟨by rw [hF.post]; exact hout.1, fun p hp' ↦ hout.2.1 p ?_, hout.2.2⟩, fun p hp' ↦ ?_⟩
    · rw [hF.ro, hF.out] at hp'
      rw [hin.shared p hp']
      exact (get_restrict_of (hfpr p hp')).symm
    · rw [hF.ro, hF.out] at hp'
      exact hin.apart p hw hp'
    · unfold TaskW at hp' ⊢
      rw [hF.out] at hp'
      exact hp'
    · rw [hF.out] at hp'
      rw [← hm p hp']
      exact get_restrict_of (hfpr p (.inr hp'))
  · rw [hF.out] at hp'
    show (restrictTo σ'.mem V).get? p = (restrictTo σ.mem V).get? p
    by_cases hv : V p
    · rw [get_restrict_of hv, get_restrict_of hv]
      obtain ⟨hm, hu⟩ := hV p hv
      refine hfr p hm fun hc ↦ ?_
      rcases hc with ho | hw | hu0 | hu1
      · exact hp' (.inl ho)
      · exact hp' (.inr hw)
      · exact hu hu0
      · rcases hI.2.2.2 p hu1 with h0 | h0
        · exact hu h0
        · exact h0 hm
    · rw [get_restrict_not hv, get_restrict_not hv]
  · show ((restrictTo σ'.mem V).get? p).isSome
    have hp'' : ((restrictTo σ.mem V).get? p).isSome := hp'
    by_cases hv : V p
    · rw [get_restrict_of hv] at hp'' ⊢
      exact hI.2.1 p hp''
    · rw [get_restrict_not hv] at hp''
      cases hp''

end

/-! ## The contract at a call -/

section
variable [XHostV]

/-- **What a `dispatch` call needs on the multithreaded machine** beyond `DispatchKit.Pre`, at thread 0's `σ`, `t`. -/
structure MTEntry (e : Env) (D : Nat) (F : Family) (σ : CState) (t : Thread) : Prop where
  tasks : MTLiftS.TasksWS F (dstate σ t)
  fn : TaskEntry (callOf (dstate σ t))
  n : nOf (dstate σ t) + 4096 * 2 ^ 32 < 2 ^ 64
  S : F.S + 88 ≤ poolStackBytes
  mapped : ∀ p, F.ro (dstate σ t) p ∨ F.out (dstate σ t) 0 (nOf (dstate σ t)) p → (σ.mem.get? p).isSome
  ro0 : nOf (dstate σ t) = 0 → ∀ p, F.out (dstate σ t) 0 0 p → ¬ F.ro (dstate σ t) p
  numWin : ∀ p, InRange numThreadsAddr 8 p → ¬ InRange (stackWin (D + F.S) (dstate σ t)) (D + F.S + 8) p
  numOut : ∀ p, InRange numThreadsAddr 8 p → ¬ F.out (dstate σ t) 0 (nOf (dstate σ t)) p
  apart : ∀ p, F.ro (dstate σ t) p ∨ F.out (dstate σ t) 0 (nOf (dstate σ t)) p ∨
    InRange (stackWin (D + F.S) (dstate σ t)) (D + F.S + 8) p → ¬ usesFn e σ p

/-- **`dispatch`'s contract on the multithreaded machine** with oracle `O`, environment `e`, `D` bytes of `dispatch`'s
own stack: from thread 0 at `dispatch`'s entry with `Pre`, `MTEntry` and `MTInv`, the disciplined SC machine from a
ghost with the owners between dispatches inevitably reaches `dispatch`'s return (`MTPost`) with such a ghost, or
Abort. -/
def DispatchSpecMT (O : Oracle) (e : Env) (D : Nat) : Prop :=
  ∀ (F : Family) (σ : CState) (t : Thread) (fs : BitVec 64) (g : Ghost), σ.threads e.i0 = some t →
    t.status = .run → t.pc = Labels.label dispatchLabel → Pre D F (dstate σ t) → MTEntry e D F σ t →
    MTInv e fs σ → IdleOwn e σ g →
    DEventually3 O (fun y ↦ (MTPost e D F σ t fs y.1 ∧ IdleOwn e y.1 y.2) ∨ Aborted y.1) (σ, g)

/-- `DispatchPre` at thread 0's call. -/
theorem dispatchPre_mt {e : Env} {D : Nat} {F : Family} {σ : CState} {t : Thread} {fs : BitVec 64}
    (ht : σ.threads e.i0 = some t) (hrun : t.status = .run) (hpc : t.pc = Labels.label dispatchLabel)
    (hP : Pre D F (dstate σ t)) (hE : MTEntry e D F σ t) (hI : MTInv e fs σ) :
    DispatchPre (poolMA e (mappedAt σ) fs (usesFn e σ)) (toConc F (dstate σ t)) (D + F.S) σ e.i0 t where
  thread := ht
  run := hrun
  pc := hpc
  n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    show _ = (reg t.cpu .rdi).toNat % 2 ^ 64
    rw [Nat.mod_eq_of_lt (BitVec.isLt _)]
  fn := rfl
  data := rfl
  dpre := rfl
  inv := ⟨hI.idle, fun _ h ↦ h, hI.fsEq, fun _ h ↦ .inl h⟩
  stack := hP.stack
  align := hP.align
  df := hP.df
  apart := hE.apart

variable [AllocModel]

/-- **The binary meets `DispatchSpecMT` at `endOracle`**, `D` the stack the allocator's calls need above
`dispatch`'s frames, given the statics at their addresses in the binary and the program's labels below `2^32`. Its
families do not allocate (`MTEntry`'s tasks, `MTLiftS.TasksWS`, have no allocator entry); allocating families need the
lift with the allocator's oracle (`TasksWA`). -/
theorem dispatchSpecMT_end (h : Host.prog = X86.Code.prog) (hst : X86.Code.statics.AtBinary)
    (hlow : ∀ (l : Label) (k : Nat), Host.prog[k]? = some (.label l) → (Labels.label l).toBitVec.toNat < 2 ^ 32)
    (hA : AssumptionsMT) {stk : Nat} {img : List UInt8} {errno : BitVec 64 → BitVec 64 → Prop}
    (hce : ConcEnv stk img errno) {D : Nat} (hD : AllocModel.stack + 152 ≤ D) :
    DispatchSpecMT (endOracle stk img errno AllocModel.stack) (endEnv stk img errno AllocModel.stack) D := by
  intro F σ t fs g ht hrun hpc hP hE hI hG
  have hpre := dispatchPre_mt ht hrun hpc hP hE hI
  have hX := extTraps_endOracle h stk img errno AllocModel.stack
  have hAI : AllocInA (endOracle stk img errno AllocModel.stack) AllocModel.stack (fun _ ↦ none) errno :=
    fun _ h ↦ absurd h Bool.false_ne_true
  have hC := poolCode2R_end h hst hA hce hP hD hE.S hE.n hE.fn hE.mapped hE.ro0 rfl
    (hI.staticsCtx ht fun p hp ↦ ⟨hE.numWin p hp, hE.numOut p hp⟩) (poolSegs_end h hst hce hlow _) (mappedAt σ) fs
    (usesFn (endEnv stk img errno AllocModel.stack) σ) (fun _ ↦ σ.live)
  exact eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_left fun h ↦ ⟨h.1, h.2.1⟩) (dispatchLiftRZ (progStoresOk_bin h)
    hX (keepsRunning_endOracle stk img errno AllocModel.stack) (invNorm_poolMA _ _ _ _) hAI
    ((MTLiftS.taskSpecsS_of_tasksWS hE.tasks).toSR hX hAI) (tileDisjoint_of_pre hP) (entryRX_entryGX _ _ _)
    (qNorm_idleOwn _) hC hpre (entryGX_of hG))

omit [AllocModel] in
/-- **The contract on x86-TSO**: from the machine with empty buffers, every schedule reaches a state coupled to an SC
replay passing through `dispatch`'s return or Abort. -/
theorem dispatchMT_tso {O : Oracle} {e : Env} {D : Nat} (hS : DispatchSpecMT O e D) (hKR : KeepsRunning O)
    (hok : ProgStoresOk) {F : Family} {σ : CState} {t : Thread} {fs : BitVec 64} (ht : σ.threads e.i0 = some t)
    (hrun : t.status = .run) (hpc : t.pc = Labels.label dispatchLabel) (hP : Pre D F (dstate σ t))
    (hE : MTEntry e D F σ t) (hI : MTInv e fs σ) :
    TEventually O (TsoGoal3 O fun σ' ↦ MTPost e D F σ t fs σ' ∨ Aborted σ') σ.toT := by
  obtain ⟨g, hG⟩ := mtInv_idleOwn hI
  exact tsoReduction3 hKR krakenFrame krakenFrameConv krakenKeeps (krakenStores hok) _ σ g
    (eventually_weaken _ _ _ _ (fun _ h ↦ h.imp_left And.left) (hS F σ t fs g ht hrun hpc hP hE hI hG))

end

end

end X86.Pilot.PoolEnd
