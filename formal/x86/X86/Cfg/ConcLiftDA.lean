module

public import X86.Cfg.ConcLiftDMain
public import X86.Cfg.ConcLiftDAAlloc

/-!
# The lifting theorem for families that allocate: the statement

`ConcLiftDMain.dispatchLiftD` lifts a family whose tasks do not allocate. A task that allocates changes the registry
(`CState.live`) and makes fresh bytes data memory, which the two-phase machine does not see while the task runs. This
module states what changes (`DispatchLiftDA`); `ConcLiftDAAlloc.localCall3_allocOracle` is the allocator's part of a
busy thread's step.

* **Locality of the pool's calls** (`UnseenA`): the real state differs from the two-phase one in bytes in-flight tasks
  own, now also in whether they are data memory (fresh bytes), and in the registry at blocks they own. The pool's
  obligation asks its calls to be local on every such state (`athreadStepDA`); `Unseen3` states are among them
  (`unseenA_of_unseen3`), so the real call's locality still follows.
* **A task's allocator calls** are steps of its view (`allocView`: `allocOracle` on the view's memory, the registry
  any); the task's obligation is `TaskSpecsS` over that oracle (`TaskSpecsSA`, which a family that does not allocate
  meets: `TaskSpecsS.toSA`).
* **A task's end** (`TileEndDA`): as `TileEnd`, and the result's fresh bytes (owned by the thread) become data memory,
  the registry changing only at blocks the thread owns.
* **The postcondition** (`DispatchPostA`): `DispatchPost` with the ranges' fresh bytes pairwise apart (`JoinedA`) and
  the registry changed only at bytes that were not data memory.

**Open.** The pool's obligation for the ingested pool code (`dispatch`, its drain, the worker loop) is not proved
yet (`pool-ingest-notes.md`'s plan).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-- **`σ2` differs from `σ` only in what thread `i` cannot see, other threads' allocations included**: bytes other
threads own (their values and whether they are data memory), the registry at bytes other threads own, other running
threads. -/
def UnseenA (g : Ghost) (i : Nat) (σ σ2 : CState) : Prop :=
  (∀ q, σ2.live q = σ.live q ∨ ∃ j, j ≠ i ∧ g.own q = .thread j) ∧
  normThreads σ2.threads i = normThreads σ.threads i ∧
  (∀ j, j ≠ i → normThreads σ2.threads j = normThreads σ.threads j ∨
    ((∃ t, σ.threads j = some t ∧ t.status = .run) ∧ ∃ t, σ2.threads j = some t ∧ t.status = .run)) ∧
  ∀ p : BitVec 64, σ2.mem[p]? = σ.mem[p]? ∨ ∃ j, j ≠ i ∧ g.own p = .thread j

theorem unseenA_of_unseen3 {g : Ghost} {i : Nat} {σ σ2 : CState} (h : Unseen3 g i σ σ2) : UnseenA g i σ σ2 :=
  ⟨fun q ↦ .inl (congrFun h.1 q), h.2.1, h.2.2.1, fun p ↦ (h.2.2.2 p).imp id fun h ↦ h.1⟩

/-- **The allocator on a thread's view** (`Oracle1`): `allocOracle`'s call of a machine whose memory is the view's,
the thread alone, the registry any. -/
def allocView (stack : Nat) (ext : Int64 → Option AllocFn) : Oracle1 where
  isExt a := (ext a).isSome
  call a m m' := ∃ (live live' : BitVec 64 → Option Nat) (t t' : Thread), t.cpu = m ∧ t'.cpu = m' ∧
    (allocOracle stack ext).call a 0 ⟨m.dmem, fun j ↦ if j = 0 then some t else none, live⟩
      ⟨m'.dmem, fun j ↦ if j = 0 then some t' else none, live'⟩

variable [Host]

/-- A task's step with external functions `O1`: at an entry of `O1` its outcomes, else Kraken's step naming stores in
`W`; every outcome writing only in `W`. -/
def stepSA (O1 : Oracle1) (W : BitVec 64 → Prop) (s : MachineState) (P : MachineState → Prop) : Prop :=
  (¬ O1.isExt s.pc → ∀ p, storesOf s p → W p) ∧ stepW O1 W s P

/-- **Each range's task with external functions `O1`, its stores named**: `TaskSpecsS` over `stepSA O1`; for an
allocating family `O1` is `allocView`, and `W` holds the task's fresh bytes (not data memory at its entry). -/
def TaskSpecsSA (O1 : Oracle1) (F : TaskFamily) : Prop :=
  ∀ m0, F.dpre m0 → ∀ s e, s < e → e ≤ F.n → ∀ m, TaskView F s e m0 m →
    Eventually (stepSA O1 fun p ↦ (F.out s e m0 p ∨ InRange (stackWin F.stack m) F.stack p) ∨ m.dmem.get? p = none)
      (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ F.post s e m st.data) ⟨m, F.fn⟩

/-- A family whose tasks call nothing meets the allocating obligation with no external function. -/
theorem TaskSpecsS.toSA {F : TaskFamily} (h : TaskSpecsS F) : TaskSpecsSA Oracle1.none F := by
  intro m0 hd s e hs he m hv
  refine eventually_imp (fun _ _ hs ↦ ⟨fun _ ↦ hs.1, hs.2⟩) (h m0 hd s e hs he m hv)

/-- **A task's end with its allocations** by the busy thread `i` at `t`: as `TileEnd`, but the result may hold fresh
bytes, which the thread owns and which are not data memory of the machine; they become data memory with the result's
values, and the registry changes only at bytes the thread owns. So the pool's code can prove distinct ranges' fresh
bytes apart (`JoinedA`): a range's fresh bytes are data memory from its end on, and fresh for every later end. -/
def TileEndDA (F : TaskFamily) (m0 : MachineData) (x : DState) (i : Nat) (t : Thread) (P : DState → Prop) : Prop :=
  ∀ m1 m1' c', { t.cpu with dmem := m1.dmem } = m1 → TaskView F (sOf t.cpu) (eOf t.cpu) m0 m1 →
    F.post (sOf t.cpu) (eOf t.cpu) m1 m1' → rspOf m1' = rspOf m1 + 8#64 →
    (∀ p, (m1.dmem.get? p).isSome → (m1'.dmem.get? p).isSome) →
    (∀ p, (m1'.dmem.get? p).isSome → (m1.dmem.get? p).isSome ∨ (x.1.2.own p = .thread i ∧ x.1.1.mem.get? p = none)) →
    (∀ p, ¬ privOf F m0 t.cpu p → (m1.dmem.get? p).isSome → m1'.dmem.get? p = m1.dmem.get? p) →
    { c' with dmem := m1'.dmem } = m1' →
    ∀ σ' : CState, σ'.threads = setThread x.1.1.threads i { t with cpu := c', pc := retOf m1 } →
      (∀ q, σ'.live q ≠ x.1.1.live q → x.1.2.own q = .thread i) →
      (∀ p, (privOf F m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨ (m1.dmem.get? p = none ∧ (m1'.dmem.get? p).isSome) →
        σ'.mem.get? p = m1'.dmem.get? p) →
      (∀ p, ¬ ((privOf F m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨
        (m1.dmem.get? p = none ∧ (m1'.dmem.get? p).isSome)) → σ'.mem.get? p = x.1.1.mem.get? p) →
      P ((σ', x.1.2), setB x.2 i false)

/-- **A step of thread `i` on the two-phase machine with the ghost, tasks allocating**: `athreadStepD` with
`TileEndDA`, and the pool's external calls local on every `UnseenA` state. -/
def athreadStepDA (O : Oracle) (F : TaskFamily) (m0 : MachineData) (U : BitVec 64 → Prop) (x : DState) (i : Nat)
    (P : DState → Prop) : Prop :=
  ∀ t, x.1.1.threads i = some t → t.status = .run →
    (x.2 i = true → TileEndDA F m0 x i t P) ∧
    (x.2 i = false → t.pc = F.fn → TileStartD F m0 x i t P) ∧
    (x.2 i = false → t.pc ≠ F.fn →
      (O.isExt t.pc → ∀ σ2, UnseenA x.1.2 i x.1.1 σ2 → LocalCall3 O t.pc σ2 x.1.2 i) ∧
      dexec O x.1.1 x.1.2 i fun y ↦ SameOutside x.1.1.mem y.1.mem U ∧ RoOwn F m0 y.2 ∧ P (y, x.2))

/-- The two-phase machine's step with the ghost, tasks allocating, the scheduler adversarial. -/
def astepDA (O : Oracle) (F : TaskFamily) (m0 : MachineData) (U : BitVec 64 → Prop) (x : DState)
    (P : DState → Prop) : Prop :=
  (∃ i, Enabled x.1.1 i) ∧ ∀ i, Enabled x.1.1 i → athreadStepDA O F m0 U x i P

/-- **The join with allocations**: `Joined`, a run per range, distinct ranges' fresh bytes apart. -/
def JoinedA (F : TaskFamily) (m0 m' : MachineData) : Prop :=
  (∃ ts, Tiling F.n ts ∧ ∃ r : Nat × Nat → MachineData × MachineData,
    (∀ t ∈ ts, TaskView F t.1 t.2 m0 (r t).1 ∧ F.post t.1 t.2 (r t).1 (r t).2 ∧
      ∀ p, F.out t.1 t.2 m0 p ∨ ((r t).1.dmem.get? p = none ∧ ((r t).2.dmem.get? p).isSome) →
        m'.dmem.get? p = (r t).2.dmem.get? p) ∧
    ∀ t ∈ ts, ∀ t' ∈ ts, t ≠ t' → ∀ p, (r t).1.dmem.get? p = none → ((r t).2.dmem.get? p).isSome →
      ¬ ((r t').1.dmem.get? p = none ∧ ((r t').2.dmem.get? p).isSome)) ∧
  ∀ p, F.ro m0 p → m'.dmem.get? p = m0.dmem.get? p

/-- **At `dispatch`'s return, tasks allocating**: `DispatchPost` with `JoinedA`, the registry changed only at bytes
that were not data memory. -/
def DispatchPostA (P : PoolModel) (F : TaskFamily) (D : Nat) (σ : CState) (i : Nat) (t : Thread) (σ' : CState) :
    Prop :=
  ∃ t', σ'.threads i = some t' ∧ t'.status = .run ∧ t'.pc = retOf (dstate σ t) ∧
    rspOf t'.cpu = rspOf t.cpu + 8#64 ∧ (∀ r, calleeSaved r = true → t'.cpu.regs.get64 r = t.cpu.regs.get64 r) ∧
    t'.cpu.df = t.cpu.df ∧ P.Inv σ' ∧ JoinedA F (dstate σ t) (dstate σ' t') ∧
    (∀ q, σ'.live q ≠ σ.live q → σ.mem.get? q = none) ∧
    ∀ p, (σ.mem.get? p).isSome → ¬ (F.out 0 F.n (dstate σ t) p ∨ InRange (stackWin D (dstate σ t)) D p ∨
      P.uses σ p ∨ P.uses σ' p) → σ'.mem.get? p = σ.mem.get? p

/-- `dispatch`'s contract on the disciplined SC machine, tasks allocating. -/
def ConcDispatchDA (P : PoolModel) (O : Oracle) (D : Nat) (F : TaskFamily) (G : CState → Thread → Ghost → Prop) :
    Prop :=
  ∀ σ i t g, DispatchPre P F D σ i t → G σ t g → DEventually3 O (fun x ↦ DispatchPostA P F D σ i t x.1) (σ, g)

/-- **The pool's code, tasks allocating** (`PoolCode2D` over `astepDA`, the goal `DispatchPostA`). -/
def PoolCode2DA (P : PoolModel) (O : Oracle) (D : Nat) (F : TaskFamily) (G : CState → Thread → Ghost → Prop) :
    Prop :=
  ∀ σ i t g, DispatchPre P F D σ i t → G σ t g → RoOwn F (dstate σ t) g ∧
    Eventually (astepDA O F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ DispatchPostA P F D σ i t x.1.1 ∧ ∀ j, x.2 j = false) ((σ, g), fun _ ↦ false)

/-- The machine's oracle is `allocOracle` at the allocator's entries. -/
def AllocIn (O : Oracle) (stack : Nat) (ext : Int64 → Option AllocFn) : Prop :=
  ∀ a, (ext a).isSome → O.isExt a ∧ ∀ i σ σ', O.call a i σ σ' ↔ (allocOracle stack ext).call a i σ σ'

/-- **The lifting theorem for allocating families** (stated; the plan is in `mt-lift-notes.md`, the allocator's
locality is `localCall3_allocOracle`). -/
def DispatchLiftDA (P : PoolModel) (O : Oracle) (D stack : Nat) (ext : Int64 → Option AllocFn) : Prop :=
  ∀ (F : TaskFamily) (G : CState → Thread → Ghost → Prop), ProgStoresOk → ExtTraps O → KeepsRunning O →
    InvNorm P → AllocIn O stack ext → TaskSpecsSA (allocView stack ext) F → TileDisjoint F →
    PoolCode2DA P O D F G → ConcDispatchDA P O D F G

/-! ## A machine call of the allocator is a call of the caller's view -/

omit [Host] in
theorem restrict_eq {m : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : A p) : (restrictTo m A)[p]? = m[p]? :=
  getElem?_restrictTo_of h

omit [Host] in
theorem restrict_ne {m : DataMem} {A : BitVec 64 → Prop} {p : BitVec 64} (h : ¬ A p) : (restrictTo m A)[p]? = none :=
  getElem?_restrictTo_of_not h

omit [Host] in
/-- **A machine call of the allocator by thread `i` is a call of its view** restricted to any `V` holding the call's
footprint: the view's outcome is the machine's on `V` and on the bytes that were not data memory (`AllocFrame`'s
bridge, the direction a busy thread's step needs: every machine outcome is one the task's contract covers). -/
theorem allocView_of_call {stack : Nat} {ext : Int64 → Option AllocFn} {a : Int64} {f : AllocFn} {i : Nat}
    {σ σ' : CState} {t : Thread} (ha : ext a = some f) (ht : σ.threads i = some t)
    (hc : (allocOracle stack ext).call a i σ σ') {V : BitVec 64 → Prop}
    (hV : ∀ p, allocFp stack σ.live f (tdata t σ.mem) p → V p) :
    ∃ t' : Thread, σ'.threads i = some t' ∧ (allocView stack ext).call a (tdata t (restrictTo σ.mem V))
      (tdata t' (restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none)) := by
  obtain ⟨f', t0, t', hf, ht0, hth, hret, heff, hfr, hra⟩ := hc
  rw [ha] at hf
  cases hf
  rw [ht] at ht0
  cases ht0
  let tv : Thread := { t with cpu := tdata t (restrictTo σ.mem V) }
  let tv' : Thread := { t' with cpu := tdata t' (restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none) }
  refine ⟨t', by rw [hth]; simp [setThread], σ.live, σ'.live, tv, tv', rfl, rfl, f, tv, tv', ha, by simp,
    by funext j; by_cases hj : j = 0 <;> simp [setThread, hj], ?_, ?_, ?_, ?_⟩
  · have hrt : retOf (tdata t (restrictTo σ.mem V)) = retOf (tdata t σ.mem) := by
      show Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt (restrictTo σ.mem V) (rspOf t.cpu) 8).getD 0)) =
        Int64.ofBitVec (BitVec.ofInt 64 ((Mem.loadInt σ.mem (rspOf t.cpu) 8).getD 0))
      rw [loadInt_congr' (d := σ.mem) (d' := restrictTo σ.mem V) fun k hk ↦ by
        (try rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?])
        exact restrict_eq (hV _ (.inl (inRange_ret _ stack hk)))]
    exact ⟨hret.1, hret.2.1.trans hrt.symm, hret.2.2.1, hret.2.2.2.1, hret.2.2.2.2⟩
  · have hnone : ∀ x : BitVec 64, σ.mem[x]? = none → (restrictTo σ.mem V)[x]? = none := fun x hx ↦ by
      by_cases hv : V x
      · rw [restrict_eq hv]; exact hx
      · exact restrict_ne hv
    have hdst : ∀ x : BitVec 64, σ.mem[x]? = none →
        (restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none)[x]? = σ'.mem[x]? := fun x hx ↦ restrict_eq (.inr hx)
    have fr : ∀ {b : BitVec 64} {n : Nat}, FreshBlock σ σ' b n →
        FreshBlock ⟨restrictTo σ.mem V, fun j ↦ if j = 0 then some { t with cpu := tdata t (restrictTo σ.mem V) }
          else none, σ.live⟩ ⟨restrictTo σ'.mem (fun p ↦ V p ∨ σ.mem[p]? = none),
          fun j ↦ if j = 0 then some { t' with cpu := tdata t' (restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none) }
          else none, σ'.live⟩ b n := fun h ↦ FreshBlock.tr h (fun _ _ h ↦ h) rfl hnone hdst
    cases f with
    | malloc =>
      rcases heff with h | ⟨h1, h2, h3⟩
      · exact .inl h
      · exact .inr ⟨fr h1, h2, h3⟩
    | calloc =>
      rcases heff with h | ⟨h0, h1, hz, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨h0, fr h1, fun p hp ↦ ?_, h2, h3⟩
        show (restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none)[p]? = some 0
        rw [hdst p (h1.2.1 p hp).1]; exact hz p hp
    | posixMemalign =>
      rcases heff with h | ⟨b, h1, h2, hal, h3, h4⟩
      · exact .inl h
      · refine .inr ⟨b, h1, fr h2, hal, h3, fun k hk ↦ ?_⟩
        rw [← h4 k hk]
        (try rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?])
        have hl : k < 8 := by rw [Int.toBytes_length] at hk; exact hk
        exact restrict_eq (.inl (hV _ (.inr (inRange_add _ hl))))
    | realloc =>
      rcases heff with h | ⟨h1, h3⟩
      · exact .inl h
      · have hold : ∀ x, InRange (reg t.cpu .rdi) (sizeAt σ.live (reg t.cpu .rdi)) x → V x := by
          intro x hx
          refine hV x (.inr ?_)
          change InRange (reg t.cpu .rdi) ((σ.live (reg t.cpu .rdi)).getD 0) x at hx
          show ∃ n, σ.live (reg t.cpu .rdi) = some n ∧ InRange (reg t.cpu .rdi) n x
          cases hl : σ.live (reg t.cpu .rdi) with
          | none => rw [hl] at hx; exact absurd hx (by unfold InRange; simp)
          | some n => rw [hl] at hx; exact ⟨n, rfl, hx⟩
        exact .inr ⟨Moved.tr h1 (fun _ _ h ↦ h) rfl rfl (fun x hx ↦ restrict_eq (hold x hx)) hnone
          fun x hx ↦ hx.elim (fun h ↦ restrict_eq (.inl (hold x h))) (fun h ↦ restrict_eq (.inr h)), h3⟩
    | free =>
      rcases heff with h | ⟨n, h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨n, h1, fun p hp ↦ ?_, h3⟩
        show (restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none)[p]? = none
        rw [restrict_eq (.inl (hV p (.inr ⟨n, h1, hp⟩)))]
        exact h2 p hp
  · intro p hn hs
    change ((restrictTo σ.mem V)[p]?).isSome = true at hs
    show (restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none)[p]? = (restrictTo σ.mem V)[p]?
    have hv : V p := by
      by_cases hv : V p
      · exact hv
      · have : (restrictTo σ.mem V)[p]? = none := restrict_ne hv
        rw [this] at hs
        cases hs
    have hs' : (σ.mem[p]?).isSome := by rw [← restrict_eq hv]; exact hs
    rw [restrict_eq (.inl hv), restrict_eq hv]
    exact hfr p hn hs'
  · intro p hp hnf
    have hv : V p := hV p (.inl (inRange_ret' _ stack hp))
    show (restrictTo σ'.mem fun p ↦ V p ∨ σ.mem[p]? = none)[p]? = (restrictTo σ.mem V)[p]?
    rw [restrict_eq (.inl hv), restrict_eq hv]
    exact hra p hp hnf

end

end X86.Conc
