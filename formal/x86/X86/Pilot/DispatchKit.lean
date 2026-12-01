module

public import X86.Spec.CallStep
public import X86.Cfg.ConcPool
public import X86.Cfg.Rec
public import X86.Cfg.PoolDefs

/-!
# `stable_parallel::dispatch` at a call: its contract over the task's

`dispatch(n_tasks, call, data)` (`crates/stable_prover/parallel/src/lib.rs`, the erased `Task` passed as RSI `call`,
RDX `data`) runs `call(data, s, e)` (RDI, RSI, RDX) over ranges `s..e` tiling `0..n_tasks` and returns when every
range is done. `DispatchSpec D` (`D` the bytes of stack `dispatch`'s own frames take) is its contract from any entry:
for every task `Family` the caller describes at the entry `m` (the task's stack `S`, the inputs `ro`, range `s..e`'s
outputs `out`, its result `post`), `Spec (label dispatch) (Pre D F) (Post D F)`. `dispatch` is the program's code, and
on the single-thread machine `DispatchSpec` is false of it (from an entry with `IN_TASK` set it runs `ud2`; with two
threads and two tasks or more it calls `pthread_create`, which has no contract there): it is the interface the
concurrency layer targets (below). On one thread a caller uses `DispatchSpecI` (`DispatchInline`), the same contract
from entries with `PoolInline.InlineEntry`, which the code meets (`dispatchSpecI_of`), at a call by `dispatch_stepI`.

* `Pre D F m`: `D + S` bytes of stack, ABI-aligned, DF clear, the window apart from the footprint; outputs within the
  whole range's, apart from the inputs and pairwise (`TileDisjoint`); and `Tasks F m`: for every range, the task's
  contract at `call` from every entry `TaskIn F m s e` to `TaskOut F m s e` (`post`, writing only the range's outputs
  and its stack, `Saved`). `TaskIn` fixes only RDI, RSI, RDX, a stack, DF, and the footprint's bytes as at the entry:
  the rest of memory is anything, as on a worker's view.
* `Post D F m m'`: the join (`Joined`: for some tiling, each range has a run from an entry `TaskIn` to a `TaskOut`
  whose outputs `m'` holds), every byte outside the outputs and the window as it was, `Saved`.

`dispatch_step` applies it at a call (its `CallFrame` carried); a caller builds `Tasks` from the task's Program
theorem by `tasks_of`, and turns the join into its whole-range result by `Joined.each` (additivity: from each range's
post over a tiling, a fact per index local to the outputs).

**How the concurrency layer discharges it.** For a dispatch entry `m`, `toConc F m` is the `X86.Conc.TaskFamily` with
`dpre := (· = m)`, the same footprints, stack `S` and `post := TaskOut F m`. Then:
* `Pre` gives `TileDisjoint (toConc F m)` (`tileDisjoint_of_pre`), and `Tasks F m` the tasks' contracts on their
  views (`tasks_view`: a `TaskView` is a `TaskIn`), which `TaskSpecs` asks of as `SpecG` (write confinement per step,
  the executor upgrade of `conc-design.md` decision 7).
* `DispatchLift` then gives `ConcDispatch` for `toConc F m`, whose `DispatchPost` holds `X86.Conc.Joined`, which is
  this `Joined` (`joined_of_conc`; its fresh-block clause is dropped, no family here allocates and the pool of
  3d9e9a750d allocates nothing).
* The rest of `Post` is `DispatchPost`'s on the dispatcher's view (the memory without the pool's bytes, `LiftSeq`'s
  `Restrict`): RSP, the return address, callee-saved registers and DF; the frame outside the outputs and the window.
  Two facts `DispatchPost` does not state yet, and the pool's proof must add: no byte becomes data memory (no
  allocation anywhere in a dispatch), and none stops being one (`Kept`, part of `Saved`).
* On one thread (`threads <= 1 || n_tasks <= 1`) `dispatch` runs `call(data, 0, n_tasks)` inline on its own stack, a
  tiling of one range (`Joined.one`).
-/

namespace X86.Pilot.DispatchKit

open X86 X86.Sym
open X86.End (dispatchLabel stackWin)

@[expose] public section

/-- The concurrency layer's task family for the dispatch entry `m`. -/
def toConc (F : Family) (m : MachineData) : X86.Conc.TaskFamily where
  n := nOf m
  fn := callOf m
  data := dataOf m
  dpre := (· = m)
  ro := F.ro
  out := fun s e m0 ↦ F.out m0 s e
  stack := F.S
  post := TaskOut F m

variable [XHostV]

/-- **`dispatch`'s contract**, for every task family. -/
def DispatchSpec (D : Nat) : Prop :=
  ∀ F : Family, Spec (Labels.label dispatchLabel) (Pre D F) (Post D F)

/-! ## At the call -/

/-- **A call of `dispatch`**: its contract at the call leaf, the caller's frame carried through its window and the
outputs, the callee-saved registers kept. -/
theorem dispatch_step {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} (hd : DispatchSpec D) (F : Family)
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : Pre D F st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      Post D F st.data st'.data → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually (stepX) R st') : Eventually (stepX) R st :=
  CallFrame.step (X := fun p ↦ F.out st.data 0 (nOf st.data) p ∨ Win D F st.data p) hcf hpc (hd F) hP
    (fun _ hq ↦ ⟨hq.2.1, hq.2.2⟩) hX cont

/-- **The tasks' contracts from a task's Program theorem** at `call`: its precondition on every range's entry, its
postcondition giving the range's result, frame and `Saved`. -/
theorem tasks_of {F : Family} {m : MachineData} {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
    (h : Spec (callOf m) TP TQ) (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskIn F m s e m1 → TP m1)
    (hQ : ∀ s e m1 m1', s < e → e ≤ nOf m → TaskIn F m s e m1 → TQ m1 m1' → TaskOut F m s e m1 m1') :
    Tasks F m :=
  fun s e hs he m1 hm1 ↦ Eventually.mono (h m1 (hP s e m1 hs he hm1)) fun _ ⟨h1, h2, h3⟩ ↦
    ⟨h1, h2, hQ s e m1 _ hs he hm1 h3⟩

/-! ## Additivity -/

omit [XHostV] in
/-- An index below `n` lies in a range of the tiling. -/
theorem Tiling.cover {n : Nat} {ts : List (Nat × Nat)} (h : X86.Conc.Tiling n ts) {i : Nat} (hi : i < n) :
    ∃ t ∈ ts, t.1 ≤ i ∧ i < t.2 := by
  have h1 := h.2 i hi
  obtain ⟨t, ht, hp⟩ := List.countP_pos_iff.mp (by omega : 0 < ts.countP fun t ↦ decide (t.1 ≤ i ∧ i < t.2))
  exact ⟨t, ht, of_decide_eq_true hp⟩

omit [XHostV] in
/-- **Range additivity**: a fact per index that each range's return gives on its indices, and that depends only on
the range's outputs, holds on the join for every index below `n_tasks` (a `map_collect` task writing slot `i`). -/
theorem Joined.each {F : Family} {m m' : MachineData} (hj : Joined F m m') {Res : Nat → DataMem → Prop}
    (hres : ∀ s e m1 m1', s < e → e ≤ nOf m → TaskIn F m s e m1 → TaskOut F m s e m1 m1' →
      ∀ i, s ≤ i → i < e → Res i m1'.dmem)
    (hloc : ∀ s e i (d d' : DataMem), s ≤ i → i < e → e ≤ nOf m →
      (∀ p, F.out m s e p → d'.get? p = d.get? p) → Res i d → Res i d') :
    ∀ i, i < nOf m → Res i m'.dmem := by
  intro i hi
  obtain ⟨ts, hts, hall⟩ := hj
  obtain ⟨t, ht, h1, h2⟩ := Tiling.cover hts hi
  obtain ⟨m1, m1', hin, hout, hag⟩ := hall t ht
  have hse := hts.1 t ht
  exact hloc t.1 t.2 i m1'.dmem m'.dmem h1 h2 hse.2 hag (hres t.1 t.2 m1 m1' hse.1 hse.2 hin hout i h1 h2)

omit [XHostV] in
/-- **One range**: `dispatch`'s inline path, `call(data, 0, n)` on the dispatcher's thread. -/
theorem Joined.one {F : Family} {m m' m1 m1' : MachineData} (hn : 0 < nOf m) (hin : TaskIn F m 0 (nOf m) m1)
    (hout : TaskOut F m 0 (nOf m) m1 m1') (hag : ∀ p, F.out m 0 (nOf m) p → m'.dmem.get? p = m1'.dmem.get? p) :
    Joined F m m' := by
  refine ⟨[(0, nOf m)], ⟨fun t ht ↦ ?_, fun i hi ↦ ?_⟩, fun t ht ↦ ?_⟩
  · rw [List.mem_singleton] at ht
    subst ht
    exact ⟨hn, Nat.le_refl _⟩
  · simp [hi]
  · rw [List.mem_singleton] at ht
    subst ht
    exact ⟨m1, m1', hin, hout, hag⟩

omit [XHostV] in
/-- No tasks: nothing to join. -/
theorem Joined.zero {F : Family} {m m' : MachineData} (hn : nOf m = 0) : Joined F m m' :=
  ⟨[], ⟨fun _ h ↦ by simp at h, fun i hi ↦ absurd hi (by omega)⟩, fun _ h ↦ by simp at h⟩

/-! ## The concurrency layer's family -/

omit [XHostV] in
/-- A task's view is an entry. -/
theorem taskIn_of_view {F : Family} {m m1 : MachineData} {s e : Nat}
    (h : X86.Conc.TaskView (toConc F m) s e m m1) : TaskIn F m s e m1 :=
  ⟨h.data, h.start, h.stop, h.stack, h.align, h.df, h.shared, h.apart⟩

/-- The tasks' contracts on their views (`TaskSpecs` without the per-step write confinement). -/
theorem tasks_view {F : Family} {m : MachineData} (h : Tasks F m) {s e : Nat} (hs : s < e) (he : e ≤ nOf m) :
    Spec (callOf m) (X86.Conc.TaskView (toConc F m) s e m) (TaskOut F m s e) :=
  Spec.pre (h s e hs he) fun _ hv ↦ taskIn_of_view hv

/-- `Pre` gives the ranges' disjointness. -/
theorem tileDisjoint_of_pre {D : Nat} {F : Family} {m : MachineData} (h : Pre D F m) :
    X86.Conc.TileDisjoint (toConc F m) := by
  rintro m0 rfl
  exact ⟨fun s e p hs he ho ↦ h.sub s e p hs he ho, fun s1 e1 s2 e2 p h1 hle h2 he ho ↦
    h.disj s1 e1 s2 e2 p h1 hle h2 he ho⟩

omit [XHostV] in
/-- **The concurrency layer's join is this one.** -/
theorem joined_of_conc {F : Family} {m m' : MachineData} (h : X86.Conc.Joined (toConc F m) m m') : Joined F m m' := by
  obtain ⟨⟨ts, hts, hall⟩, -⟩ := h
  refine ⟨ts, hts, fun t ht ↦ ?_⟩
  obtain ⟨m1, m1', hv, hp, hag⟩ := hall t ht
  exact ⟨m1, m1', taskIn_of_view hv, hp, fun p hp' ↦ hag p (.inl hp')⟩

end

end X86.Pilot.DispatchKit
