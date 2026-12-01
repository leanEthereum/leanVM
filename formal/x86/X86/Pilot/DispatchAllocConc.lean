module

public import X86.Pilot.DispatchAlloc

/-!
# Allocating tasks on the concurrency layer: what its join must state

`DispatchKit.joined_of_conc` reads `X86.Conc.Joined` as `DispatchKit.Joined`, dropping its fresh-block clause. For an
allocating family the concurrency layer's family is `toConcA F m`: the registry (`AllocModel.base`, `size`) joins the
inputs, so a task's view holds the dispatch entry's registry (`TaskInA.reg`) and its stack lies apart from it
(`TaskInA.regApart`, `taskInA_of_view`). The registry is not an input at the join, since tasks allocate: the layer's
join for such a family is `ConcJoinedA`, `X86.Conc.Joined`'s tile clause (its fresh-block clause included) with runs
chosen per range, plus three clauses, and its input clause for `F.ro` only. With the registry as it was it is
`X86.Conc.Joined` (`ConcJoinedA.conc`); it gives `AJoined` (`ajoined_of_conc`), and with `DispatchPost`'s rest
(`ConcPostA`) `APost` (`apost_of_conc`).

**What the concurrency layer must supply** for a family that allocates (beyond `DispatchLift` for one that does not):

1. The allocator as oracle steps, as `XHost`/`Alloc.Libc` has it on one thread: `malloc`, `calloc`, `posix_memalign`,
   `realloc`, `free` each one atomic step of the machine (glibc's allocator is thread safe, so linearizable), with the
   `Alloc.Libc` contract on the calling thread's view; a failed allocation ends the process (Abort), which satisfies
   every goal, so only returns oblige.
2. Freshness in the machine: a block returned to any thread is apart from every byte that is data memory in the
   machine (every thread's view, every other live block, the pool's bytes) and holds no live block's address. Hence
   blocks returned to different threads are apart, and a task's new bytes were not data memory at the dispatch entry
   (`ConcJoinedA`'s fourth clause) and are apart from other ranges' (its pairwise clause).
3. The registry's per-thread view: the machine's registry `CState.live`, encoded in the shared memory's registry
   region (so the dispatcher's `live m.dmem` is it); each task's view holds its own copy of the region, starting as the
   machine's at the dispatch entry (`toConcA`'s inputs), and an allocator call by a thread changes its copy and the
   machine's registry by the same entry. The copies are ghost, not shared memory: the reduction does not treat them as
   inputs (they are not in `TileDisjoint`'s sense read by other tasks), and `TaskSpecs`' per-step write set for such a
   family is `TaskWA` (outputs, stack with return address, the view's registry, bytes not data memory at the entry).
   With `RegKept` (a task changes only entries of blocks it allocated), the machine's entry of a task's new block is the
   task's final one (`ConcJoinedA`'s last per-range clause) and the dispatcher's entries at its data memory are kept
   (`ConcPostA`'s `RegKept`). A task frees only blocks it allocated: a block at its view's data memory is kept by
   `RegKept`, and one outside its view's data memory is a zero-size block, which Rust never frees.
4. `DispatchPost`'s frame widened by the registry and the bytes that were not data memory at the entry (`AX`), and
   `PoolCode`'s write set by the registry, written by the tasks' allocator steps.
-/

namespace X86.Pilot.DispatchAlloc

open X86 X86.AllocModel X86.Pilot.DispatchKit

@[expose] public section

variable [AllocModel]

/-- **The concurrency layer's family** for the dispatch entry `m`: the registry among the inputs, so a view holds it. -/
def toConcA (F : Family) (m : MachineData) : X86.Conc.TaskFamily where
  n := nOf m
  fn := callOf m
  data := dataOf m
  dpre := (· = m)
  ro := fun m0 p ↦ F.ro m0 p ∨ InRange base size p
  out := fun s e m0 ↦ F.out m0 s e
  stack := F.S
  post := TaskOutA F m

/-- **A task's view is an entry** (a nonempty registry). -/
theorem taskInA_of_view (hsz : 0 < size) {F : Family} {m m1 : MachineData} {s e : Nat}
    (h : X86.Conc.TaskView (toConcA F m) s e m m1) : TaskInA F m s e m1 where
  toIn := ⟨h.data, h.start, h.stop, h.stack, h.align, h.df,
    fun p hp ↦ h.shared p (hp.elim (fun hr ↦ Or.inl (Or.inl hr)) Or.inr),
    fun p hp hf ↦ h.apart p hp (hf.elim (fun hr ↦ Or.inl (Or.inl hr)) Or.inr)⟩
  regApart := apart_of_notIn (by omega) hsz fun p hp hg ↦ h.apart p hp (Or.inl (Or.inr hg))
  reg := fun q _ ↦ congrFun (live_congr fun _ hi ↦ h.shared _ (Or.inl (Or.inr (inRange_self base_nw hi)))) q

/-- `APre` gives the ranges' disjointness, the registry among the inputs. -/
theorem tileDisjoint_of_apre [XHostV] {D : Nat} {F : Family} {m : MachineData} (h : APre D F m) :
    X86.Conc.TileDisjoint (toConcA F m) := by
  rintro m0 rfl
  refine ⟨fun s e p hs he ho ↦ ⟨(h.sub s e p hs he ho).1, fun hr ↦ ?_⟩, fun s1 e1 s2 e2 p h1 hle h2 he h3 ↦
    h.disj s1 e1 s2 e2 p h1 hle h2 he h3⟩
  rcases hr with hr | hr
  · exact (h.sub s e p hs he ho).2 hr
  · exact h.footReg p hr (Or.inr (h.sub s e p hs he ho).1)

/-- The tasks' contracts on their views. -/
theorem tasksA_view [XHostV] (hsz : 0 < size) {F : Family} {m : MachineData} (h : TasksA F m) {s e : Nat}
    (hs : s < e) (he : e ≤ nOf m) :
    Spec (callOf m) (X86.Conc.TaskView (toConcA F m) s e m) (TaskOutA F m s e) :=
  Spec.pre (h s e hs he) fun _ hv ↦ taskInA_of_view hsz hv

/-- **The concurrency layer's join for an allocating family**: for some tiling and a run per range, the run from a view
to a return, `m'` holding its outputs and the bytes it made data memory (`X86.Conc.Joined`'s clauses), its new bytes
not data memory at the entry and their registry entries in `m'`; distinct ranges' new bytes apart; the inputs, not the
registry, as at the entry. -/
def ConcJoinedA (F : Family) (m m' : MachineData) : Prop :=
  ∃ ts, ∃ r : Nat × Nat → MachineData × MachineData, X86.Conc.Tiling (nOf m) ts ∧
    (∀ t ∈ ts, X86.Conc.TaskView (toConcA F m) t.1 t.2 m (r t).1 ∧ TaskOutA F m t.1 t.2 (r t).1 (r t).2 ∧
      (∀ p, F.out m t.1 t.2 p ∨ ((r t).1.dmem.get? p = none ∧ ((r t).2.dmem.get? p).isSome) →
        m'.dmem.get? p = (r t).2.dmem.get? p) ∧
      (∀ p, NewIn (r t).1 (r t).2 p → m.dmem.get? p = none) ∧
      ∀ q, NewIn (r t).1 (r t).2 q → live m'.dmem q = live (r t).2.dmem q) ∧
    (∀ t ∈ ts, ∀ t' ∈ ts, t ≠ t' → ∀ p, NewIn (r t).1 (r t).2 p → ¬ NewIn (r t').1 (r t').2 p) ∧
    ∀ p, F.ro m p → m'.dmem.get? p = m.dmem.get? p

/-- **It is the concurrency layer's `Joined`** when the registry ends as it began. -/
theorem ConcJoinedA.conc {F : Family} {m m' : MachineData} (h : ConcJoinedA F m m')
    (hreg : ∀ p, InRange base size p → m'.dmem.get? p = m.dmem.get? p) : X86.Conc.Joined (toConcA F m) m m' := by
  obtain ⟨ts, r, hts, hall, -, hro⟩ := h
  refine ⟨⟨ts, hts, fun t ht ↦ ⟨(r t).1, (r t).2, (hall t ht).1, (hall t ht).2.1, (hall t ht).2.2.1⟩⟩,
    fun p hp ↦ ?_⟩
  rcases hp with hp | hp
  · exact hro p hp
  · exact hreg p hp

/-- **The concurrency layer's join is `AJoined`** (a nonempty registry). -/
theorem ajoined_of_conc (hsz : 0 < size) {F : Family} {m m' : MachineData} (h : ConcJoinedA F m m') :
    AJoined F m m' := by
  obtain ⟨ts, r, hts, hall, hd, -⟩ := h
  refine ⟨ts, r, hts, fun t ht ↦ ?_, hd⟩
  obtain ⟨hv, ho, hag, hfr, hl⟩ := hall t ht
  exact ⟨taskInA_of_view hsz hv, ho, fun p hp ↦ hag p (Or.inl hp), fun p hp ↦ hag p (Or.inr ⟨hp.1, hp.2.1⟩), hfr, hl⟩

/-- **What `DispatchPost` must give for an allocating family**, on the dispatcher's view: the join, the frame `AX`,
the dispatcher's registry entries kept, `Saved`. -/
def ConcPostA (D : Nat) (F : Family) (m m' : MachineData) : Prop :=
  ConcJoinedA F m m' ∧ SameOutside m.dmem m'.dmem (AX D F m) ∧ RegKept m m' ∧ Saved m m'

theorem apost_of_conc (hsz : 0 < size) {D : Nat} {F : Family} {m m' : MachineData} (h : ConcPostA D F m m') :
    APost D F m m' :=
  ⟨ajoined_of_conc hsz h.1, h.2⟩

end

end X86.Pilot.DispatchAlloc
