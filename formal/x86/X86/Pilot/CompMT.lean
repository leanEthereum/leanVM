module

public import X86.Pilot.T0End
public import X86.Pilot.T0FamAuto
public import X86.Pilot.MTLiftS

/-!
# Composition for the multithreaded statement: `dispatch`'s entry condition, a wrapper's call site, its tasks

`T0End.endMT_of` asks, besides the program side `hx`, an entry condition `X` for the view host's `dispatch` contract
(`dispC D X`) and each call site's facts `hXc : X F m → CallOkR (endEnv ..) D F m`. Here `X` is `XAll D`, `CallOkR`
itself at every `endEnv`, so `hXc` is the identity (`endMT_ofAll` has no `hXc`), and every `dispatch` call site
proves `XAll` where it calls: a `map_collect` wrapper by `callOkR_ofTask`, from what its call knows (`SD`), its return
address (`MCW.specR`) and its tasks' confined contract (`tasksWS_ofTask`). `MCW.specTW` is then a wrapper's contract in
the view host with no hypothesis but its task's two program theorems (`Spec` and `SpecWS`) and decided code facts.

`tasksWS_ofTask` is the generic lift from a task's own confined contract to the family's `TasksWS`: the task's
precondition at every task entry, its write set inside its range's slots and its stack, its return `Saved`
(`TaskOkW`), as `PoolTask.TaskOk` does for `Spec`.
-/

namespace X86.Pilot.CompMT

open Std X86 X86.Sym X86.Cfg X86.End X86.EndMT X86.Conc.Rel X86.Alloc X86.AllocModel X86.Pilot.DispatchKit
  X86.Pilot.PoolEnd X86.Pilot.MallocKit X86.Pilot.T0Bridge X86.Pilot.T0DispRel X86.Pilot.MTLiftS X86.Auto

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **`dispatch`'s entry condition in the view host**: the call site's facts at every oracle parameter. -/
def XAll (D : Nat) (F : Family) (m : MachineData) : Prop :=
  ∀ (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop),
    CallOkR (endEnv stk img errno AllocModel.stack) D F m

theorem xAll_callOkR {D : Nat} : ∀ (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) F m,
    XAll D F m → CallOkR (endEnv stk img errno AllocModel.stack) D F m :=
  fun stk img errno _ _ h ↦ h stk img errno

/-- **`dispatch`'s contract** in a view host holding `dispC D (XAll D)` there. -/
theorem dispSpecX_all {D : Nat}
    (hc : XHost0.ext (Labels.label dispatchLabel) = some (T0Disp.dispC D (XAll D))) : DispSpecX D (XAll D) :=
  T0Disp.dispC_spec hc

/-- **The multithreaded end statement with `X := XAll D`**: `T0End.endMT_of` without `hXc`. -/
theorem endMT_ofAll {T : Target} {entry : Int64} (h : Host.prog = X86.Code.prog)
    (hstT : T.statics = X86.Code.statics) (hlibc : Alloc.Libc) (hRE : T0AllocViews.RegEnc)
    (hreg : 2 ^ 47 ≤ AllocModel.base.toNat) (hfit : T0Goal.Fits T) {D : Nat} (hD : AllocModel.stack + 152 ≤ D)
    (hc : XHost0.ext (Labels.label dispatchLabel) = some (T0Disp.dispC D (XAll D)))
    (hdom : ∀ a c, XHost0.ext a = some c → a = Labels.label dispatchLabel ∨ (X86.Conc.binAllocExt a).isSome)
    (hx : ∀ (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop), ConcEnv stk img errno →
      ∀ σ t, X86.Conc.Single σ t → t.pc = entry → PreMT T errno σ t →
        Eventually (T0Rel.stepG T0Rel.RegFree)
          (T0Goal.GoalV T (X86.Conc.tdata t (T0Entry.d0 (endEnv stk img errno AllocModel.stack) σ)))
          (t.view (T0Entry.d0 (endEnv stk img errno AllocModel.stack) σ))) :
    EndStatementMT T entry :=
  T0End.endMT_of h hstT hlibc hRE hreg hfit hD xAll_callOkR hc hdom hx

end

/-! ## A return address in a function's code is no pool pc -/

section
variable [Host]

/-- **The address of an instruction outside the pool's code is no pool pc** (`CallOk.ret` at a call returning to it). -/
theorem ret_notPool (h : Host.prog = X86.Code.prog) {code : List Directive} {k i : Nat} {ins : Instr}
    (hp : Placed code k) (hi : code[i]? = some (.instr ins))
    (hk : k + i < X86.Code.F.Stable_parallel_dispatch_b14088d6.offset ∨
      X86.Code.F.Stable_parallel_worker_main_b52f9916.offset + 104 < k + i)
    (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) :
    ¬ poolPc (endEnv stk img errno stack) (Host.addrOf (k + i)) := by
  have o1 : X86.Code.F.Stable_parallel_dispatch_b14088d6.offset = 36406 := rfl
  have o2 : X86.Code.F.Spawn_start_32824ac5.offset = 36617 := rfl
  have o3 : X86.Code.F.Stable_parallel_worker_main_b52f9916.offset = 36620 := rfl
  intro hpc
  obtain ⟨j, hj1, hj2, he⟩ : ∃ j, X86.Code.F.Stable_parallel_dispatch_b14088d6.offset ≤ j ∧
      j ≤ X86.Code.F.Stable_parallel_worker_main_b52f9916.offset + 104 ∧ Host.addrOf (k + i) = Host.addrOf j := by
    rcases hpc with ⟨q, hq, e⟩ | ⟨q, hq, e⟩ | ⟨q, hq, e⟩ <;> exact ⟨_, by simp only [endEnv]; omega,
      by simp only [endEnv]; omega, e⟩
  rcases hk with hk | hk
  · exact addr_ne_instr hp hi (j := k + i) (k := j) (Nat.le_refl _) (by omega) he
  · exact addr_ne_instr (X86.Code.F.Stable_parallel_worker_main_b52f9916.placed h) (q := 104) (ins := _) rfl hj2 hk
      he.symm

end

/-! ## A task family's confined tasks -/

section
variable [XHostV] [AllocModel]

/-- **The wrapper caller's facts about a task with confined steps** (`PoolTask.TaskOk` for `SpecWS`): the task's
precondition `TP` at every task entry, its write set `TW` inside the range's slots and its stack, its return
`Saved`. -/
structure TaskOkW (cp : Bool) (S es cb : Nat) (ro : List (BitVec 64 × Nat)) (TP : MachineData → Prop)
    (TW : MachineData → BitVec 64 → Prop) (TQ : MachineData → MachineData → Prop) (m : MachineData) : Prop where
  pre : ∀ s e G m1, Auto.TaskEntry cp S es cb ro m s e G m1 → TP m1
  wr : ∀ s e G m1 p, Auto.TaskEntry cp S es cb ro m s e G m1 → TW m1 p →
    slotsAt es G s e p ∨ InRange (stackWin S m1) S p
  saved : ∀ s e G m1 m1', Auto.TaskEntry cp S es cb ro m s e G m1 → TQ m1 m1' → Saved m1 m1'

variable {cp : Bool} {S es cb fsz c D : Nat} {task : Label} {ro : MachineData → List (BitVec 64 × Nat)}
  {TP : MachineData → Prop} {TW : MachineData → BitVec 64 → Prop} {TQ : MachineData → MachineData → Prop}
  {R : MachineData → Nat → DataMem → BitVec 64 → Prop} {m d : MachineData} {G : BitVec 64}

theorem callOf_ofTask (hD : SD (SlotsFam.ofTask S es cb task ro TQ R cp) fsz c m d G) :
    callOf d = Labels.label task := by
  unfold callOf
  rw [hD.call]
  exact Int64.ofBitVec_toBitVec _

/-- **A task family's `TasksWS`** at a wrapper's `dispatch` entry, from the task's confined contract at its label and
the caller's `TaskOkW`. -/
theorem tasksWS_ofTask (hW : MCWin fsz c m) (hro : ROk fsz c m (ro m)) (hf : cb + 16 ≤ fsz + 8)
    (hD : SD (SlotsFam.ofTask S es cb task ro TQ R cp) fsz c m d G) (ht : SpecWS (Labels.label task) TP TW TQ)
    (hT : TaskOkW cp S es cb (ro m) TP TW TQ m) : TasksWS (slotsT S es cb (ro m) TQ) d := by
  have hb : word d.dmem (dataOf d + BitVec.ofNat 64 cb) = G := hD.buf
  refine tasksWS_of (callOf_ofTask hD ▸ ht)
    (fun s e m1 hs he hi ↦ hT.pre s e G m1 (taskEntry_of hW hro hf hD hs he hi))
    (fun s e m1 p hs he hi hp ↦ ?_)
    fun s e m1 m1' hs he hi hq ↦ ⟨hq, hT.saved s e G m1 m1' (taskEntry_of hW hro hf hD hs he hi) hq⟩
  rcases hT.wr s e G m1 p (taskEntry_of hW hro hf hD hs he hi) hp with h | h
  · exact .inl (show e ≤ nOf d ∧ InRange (word d.dmem (dataOf d + BitVec.ofNat 64 cb) +
      BitVec.ofNat 64 (es * s)) (es * (e - s)) p by rw [hb]; exact ⟨he, h⟩)
  · exact .inr h

/-! ## A wrapper's `dispatch` call site -/

omit [XHostV] in
theorem not_reg {x p : BitVec 64} {n : Nat} (hnw : NoWrap x n) (hap : Apart x n base size) (hp : InRange x n p) :
    ¬ Alloc.Reg p :=
  fun hr ↦ not_in_apart hnw AllocModel.base_nw hap hp hr

omit [XHostV] in
/-- `dispatch`'s window (`D + S` bytes and the return address) inside the wrapper's. -/
theorem win_in (hW : MCWin fsz (D + S) m) (hE : DispEntry fsz (D + S) m d) {p : BitVec 64}
    (hp : InRange (stackWin (D + S) d) (D + S + 8) p) :
    InRange (winBase m fsz (D + S)) (stack + (D + S) + fsz + 8) p := by
  have hsp := hW.win.sp
  have hnw := hW.win.nw
  unfold NoWrap at hnw
  have hr : (rspOf d).toNat = (rspOf m).toNat - fsz := by rw [hE.rsp, toNat_below (by omega)]
  have hb : (winBase m fsz (D + S)).toNat = (rspOf m).toNat - (stack + (D + S) + fsz) := toNat_below (by omega)
  have hw : (stackWin (D + S) d).toNat = (rspOf d).toNat - (D + S) := by
    unfold stackWin
    exact toNat_below (by omega)
  have hnw' : NoWrap (stackWin (D + S) d) (D + S + 8) := by unfold NoWrap; omega
  rw [inRange_iff hnw'] at hp
  rw [inRange_iff hnw]
  omega

/-- **The call site's facts** (`XAll`) at a task wrapper's `dispatch` entry: the family reads its closure; its tasks
confined (`TasksWS`), the task's code a task entry, the count and the task's stack bounded, the return address in the
wrapper's code outside the pool's, the closure, the inputs, the slots and `dispatch`'s window data memory and apart
from the registry. -/
theorem callOkR_ofTask (h : Host.prog = X86.Code.prog) (hW : MCWin fsz (D + S) m) (hro : ROk fsz (D + S) m (ro m))
    (hf : cb + 16 ≤ fsz + 8) (hD : SD (SlotsFam.ofTask S es cb task ro TQ R cp) fsz (D + S) m d G)
    (hTW : TasksWS (slotsT S es cb (ro m) TQ) d) (hE : PoolEnd.TaskEntry (Labels.label task))
    (hn : nIn m + 4096 * 2 ^ 32 < 2 ^ 64) (hS : S + 88 ≤ poolStackBytes) {code : List Directive} {k i : Nat}
    {ins : Instr} (hp : Placed code k) (hi : code[i]? = some (.instr ins))
    (hk : k + i < X86.Code.F.Stable_parallel_dispatch_b14088d6.offset ∨
      X86.Code.F.Stable_parallel_worker_main_b52f9916.offset + 104 < k + i)
    (hret : X86.retOf d = Host.addrOf (k + i)) : XAll D (slotsT S es cb (ro m) TQ) d := by
  intro stk img errno
  obtain ⟨fm, fnw, fw⟩ := frame_at hW hD.ent (o := 8) (n := cb + 8) (by omega) (by omega)
  have hda : dataOf d = rspOf d + BitVec.ofNat 64 8 := hD.data
  have hcb : cb + 8 ≤ 2 ^ 64 := by have := fnw; unfold NoWrap at this; omega
  have hclo : ∀ p, InRange (dataOf d) (cb + 8) p → (d.dmem.get? p).isSome ∧ ¬ Alloc.Reg p := fun p hp ↦ by
    rw [hda] at hp
    exact ⟨mapped_at fm fnw hp, not_reg hW.win.nw hW.win.g (fw p hp)⟩
  refine ⟨_, T0FamAuto.reads_slotsT S es cb (ro m) TQ hcb, ⟨hTW, callOf_ofTask hD ▸ hE, ?_, hS, ?_, ?_, hclo,
    ?_, ?_⟩⟩
  · rw [show nOf d = nIn m from hD.n]
    exact hn
  · intro _ p hp
    exact absurd hp.2 T0FamKit.no0
  · rw [hret]
    exact ret_notPool h hp hi hk stk img errno _
  · rintro p ((hp | ⟨x, hx, hp⟩) | hp)
    · exact hclo p hp
    · refine ⟨?_, not_reg (hro.nw x hx) (hro.reg x hx) hp⟩
      rw [DispEntry.agree hW hD.ent (hro.nw x hx) (hro.map x hx) (hro.out x hx) (hro.win x hx) (hro.reg x hx) hp]
      exact mapped_at (hro.map x hx) (hro.nw x hx) hp
    · have hb : word d.dmem (dataOf d + BitVec.ofNat 64 cb) = G := hD.buf
      have hg := hp.2
      rw [hb, Nat.mul_zero, Nat.sub_zero, show nOf d = nIn m from hD.n, show BitVec.ofNat 64 0 = 0#64 from rfl,
        BitVec.add_zero] at hg
      exact ⟨mapped_at hD.bf.map hD.bf.nw hg, (hD.bf.none hg).2⟩
  · intro p hp
    exact not_reg hW.win.nw hW.win.g (win_in hW hD.ent hp)

end

/-! ## A task wrapper in the view host -/

section
variable [XHostV] [AllocModel] {W : MCW} {k D S es cb : Nat} {task : Label}
  {ro : MachineData → List (BitVec 64 × Nat)} {TP : MachineData → Prop} {TW : MachineData → BitVec 64 → Prop}
  {TQ : MachineData → MachineData → Prop} {R : MachineData → Nat → DataMem → BitVec 64 → Prop}

/-- **A task wrapper's precondition in the view host**: `MCPre` over the task's family, the caller's `TaskOk` and
`TaskOkW`, the count bounded for the pool. -/
structure MCPreTW (W : MCW) (S es cb : Nat) (task : Label) (ro : MachineData → List (BitVec 64 × Nat))
    (TP : MachineData → Prop) (TW : MachineData → BitVec 64 → Prop) (TQ : MachineData → MachineData → Prop)
    (R : MachineData → Nat → DataMem → BitVec 64 → Prop) (D : Nat) (m : MachineData) : Prop where
  toPre : MCPre W (SlotsFam.ofTask S es cb task ro TQ R W.cp) D m
  tasks : TaskOk W.cp S es cb (ro m) TP TQ R m
  tasksW : TaskOkW W.cp S es cb (ro m) TP TW TQ m
  n : nIn m + 4096 * 2 ^ 32 < 2 ^ 64

/-- **A task wrapper's contract in the view host** (`dispC D (XAll D)` at `dispatch`): from the task's program
theorems (`Spec` and `SpecWS` at its label), the task's code a task entry, the task's stack, the instruction after
the wrapper's `dispatch` call outside the pool's code, items `R` local to their slot. -/
theorem MCW.specTW (h : Host.prog = X86.Code.prog) (hp : Placed W.code k) (hx : ExtFs)
    (hok : W.ok es cb task = true)
    (hc : XHost0.ext (Labels.label dispatchLabel) = some (T0Disp.dispC D (XAll D)))
    (ht : Spec (Labels.label task) TP TQ) (htw : SpecWS (Labels.label task) TP TW TQ)
    (hE : PoolEnd.TaskEntry (Labels.label task)) (hS : S + 88 ≤ poolStackBytes) {ins : Instr}
    (hi : W.code[W.cD.i]? = some (.instr ins))
    (hk : k + W.cD.i < X86.Code.F.Stable_parallel_dispatch_b14088d6.offset ∨
      X86.Code.F.Stable_parallel_worker_main_b52f9916.offset + 104 < k + W.cD.i)
    (hR : ∀ m i (d d' : DataMem) a, (∀ j < es, d'.get? (a + BitVec.ofNat 64 j) = d.get? (a + BitVec.ofNat 64 j)) →
      R m i d a → R m i d' a)
    (hmal : W.mallocUsed = true → Spec (Labels.label "malloc") MallocPre (Success MallocPost))
    (hra : W.rust = true → Spec (Labels.label W.alloc) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hpm : W.pm = true → Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess := by
      intro h; exact absurd h (by decide)) :
    Spec (Host.addrOf k) (MCPreTW W S es cb task ro TP TW TQ R D) (MCPostL es W.al W.fsz (D + S) R) :=
  MCW.specR (Q := SlotsFam.ofTask S es cb task ro TQ R W.cp) hp hx hok ⟨fun _ ↦ rfl, fun _ _ _ _ _ ↦ Iff.rfl, hR⟩
    (dispSpecX_all hc) (fun _ h ↦ h.toPre)
    (fun _ h ↦ SlotsFam.ofTask_ok h.toPre.w h.toPre.ro
      (MCW.facts (Q := SlotsFam.ofTask S es cb task ro TQ R W.cp) hok).cbf ht h.tasks hR)
    (fun _ hm _ _ hD hret ↦ callOkR_ofTask h hm.toPre.w hm.toPre.ro
      (MCW.facts (Q := SlotsFam.ofTask S es cb task ro TQ R W.cp) hok).cbf hD
      (tasksWS_ofTask hm.toPre.w hm.toPre.ro (MCW.facts (Q := SlotsFam.ofTask S es cb task ro TQ R W.cp) hok).cbf
        hD htw hm.tasksW) hE hm.n hS hp hi hk hret)
    hmal hra hpm

end

end

end X86.Pilot.CompMT
