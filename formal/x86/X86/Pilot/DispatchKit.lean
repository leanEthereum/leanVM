module

public import X86.Spec.CallStep
public import X86.Cfg.ConcPool
public import X86.Cfg.Rec

/-!
# `stable_parallel::dispatch` at a call: its contract over the task's

`dispatch(n_tasks, call, data)` (`crates/stable_prover/parallel/src/lib.rs`, the erased `Task` passed as RSI `call`,
RDX `data`) runs `call(data, s, e)` (RDI, RSI, RDX) over ranges `s..e` tiling `0..n_tasks` and returns when every
range is done. It is an external label of the ingested program, so a caller takes its contract as a hypothesis,
`DispatchSpec D` (`D` the bytes of stack `dispatch`'s own frames take): for every task `Family` the caller describes
at the entry `m` (the task's stack `S`, the inputs `ro`, range `s..e`'s outputs `out`, its result `post`),
`Spec (label dispatch) (Pre D F) (Post D F)`.

* `Pre D F m`: `D + S` bytes of stack, ABI-aligned, DF clear, the window apart from the footprint; outputs within the
  whole range's, apart from the inputs and pairwise (`TileDisjoint`); and `Tasks F m`: for every range, the task's
  contract at `call` from every entry `TaskIn F m s e` to `TaskOut F m s e` (`post`, writing only the range's outputs
  and its stack, `Saved`). `TaskIn` fixes only RDI, RSI, RDX, a stack, DF, and the footprint's bytes as at the entry:
  the rest of memory is anything, as on a worker's view.
* `Post D F m m'`: the join (`Joined`: for some tiling, each range has a run from an entry `TaskIn` to a `TaskOut`
  whose outputs `m'` holds), every byte outside the outputs and the window as it was, `Saved`.

A caller applies it at the call by `dispatch_step` (its `CallFrame` carried), builds `Tasks` from the task's Program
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

/-! ## The task family a caller describes -/

/-- **A dispatch's tasks**, described at `dispatch`'s entry `m` (footprints read there, where the closure at RDX
locates them). -/
structure Family where
  /-- The bytes of stack a task uses below its entry RSP. -/
  S : Nat
  /-- The inputs every range reads and none writes. -/
  ro : MachineData → BitVec 64 → Prop
  /-- Range `s..e`'s outputs. -/
  out : MachineData → Nat → Nat → BitVec 64 → Prop
  /-- Range `s..e`'s result, from the task's entry to its return. -/
  post : MachineData → Nat → Nat → MachineData → MachineData → Prop

/-- `n_tasks`, `call`, `data` at `dispatch`'s entry. -/
def nOf (m : MachineData) : Nat := (reg m .rdi).toNat
def callOf (m : MachineData) : Int64 := Int64.ofBitVec (reg m .rsi)
def dataOf (m : MachineData) : BitVec 64 := reg m .rdx

/-- **The task over `s..e`, entered from the dispatch entry `m`** on some thread's stack: the data and the range,
`S` bytes of stack apart from the footprint, ABI-aligned, DF clear, the footprint's bytes as at the entry. -/
structure TaskIn (F : Family) (m : MachineData) (s e : Nat) (m1 : MachineData) : Prop where
  data : reg m1 .rdi = dataOf m
  start : reg m1 .rsi = BitVec.ofNat 64 s
  stop : reg m1 .rdx = BitVec.ofNat 64 e
  stack : StackOk m1 F.S
  align : (rspOf m1).toNat % 16 = 8
  df : m1.df = false
  shared : ∀ p, F.ro m p ∨ F.out m s e p → m1.dmem.get? p = m.dmem.get? p
  apart : ∀ p, InRange (stackWin F.S m1) (F.S + 8) p → ¬ (F.ro m p ∨ F.out m s e p)

/-- What the task writes over `s..e` entered at `m1`: its outputs and its stack below the return address. -/
def TaskW (F : Family) (m : MachineData) (s e : Nat) (m1 : MachineData) (p : BitVec 64) : Prop :=
  F.out m s e p ∨ InRange (stackWin F.S m1) F.S p

/-- **The task's return over `s..e`**: its result, only `TaskW` written, `Saved`. -/
def TaskOut (F : Family) (m : MachineData) (s e : Nat) (m1 m1' : MachineData) : Prop :=
  F.post m s e m1 m1' ∧ SameOutside m1.dmem m1'.dmem (TaskW F m s e m1) ∧ Saved m1 m1'

/-- `dispatch`'s stack window: `D` bytes of its own frames and the task's `S` below them. -/
def Win (D : Nat) (F : Family) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (stackWin (D + F.S) m) (D + F.S) p

/-- **The join of the ranges' runs**: for some tiling of `0..n_tasks`, each range has a run from an entry to a return
whose outputs `m'` holds. -/
def Joined (F : Family) (m m' : MachineData) : Prop :=
  ∃ ts, X86.Conc.Tiling (nOf m) ts ∧ ∀ t ∈ ts, ∃ m1 m1', TaskIn F m t.1 t.2 m1 ∧
    TaskOut F m t.1 t.2 m1 m1' ∧ ∀ p, F.out m t.1 t.2 p → m'.dmem.get? p = m1'.dmem.get? p

/-- **At `dispatch`'s return**: the join, nothing written but the outputs and the window, `Saved`. -/
def Post (D : Nat) (F : Family) (m m' : MachineData) : Prop :=
  Joined F m m' ∧ SameOutside m.dmem m'.dmem (fun p ↦ F.out m 0 (nOf m) p ∨ Win D F m p) ∧ Saved m m'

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

variable [XHost]

/-- **The task's contract on every range.** -/
def Tasks (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m → Spec (callOf m) (TaskIn F m s e) (TaskOut F m s e)

/-- **At `dispatch`'s entry.** -/
structure Pre (D : Nat) (F : Family) (m : MachineData) : Prop where
  stack : StackOk m (D + F.S)
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  apart : ∀ p, InRange (stackWin (D + F.S) m) (D + F.S + 8) p → ¬ (F.ro m p ∨ F.out m 0 (nOf m) p)
  sub : ∀ s e p, s < e → e ≤ nOf m → F.out m s e p → F.out m 0 (nOf m) p ∧ ¬ F.ro m p
  disj : ∀ s1 e1 s2 e2 p, s1 < e1 → e1 ≤ s2 → s2 < e2 → e2 ≤ nOf m → F.out m s1 e1 p → ¬ F.out m s2 e2 p
  tasks : Tasks F m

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

omit [XHost] in
/-- An index below `n` lies in a range of the tiling. -/
theorem Tiling.cover {n : Nat} {ts : List (Nat × Nat)} (h : X86.Conc.Tiling n ts) {i : Nat} (hi : i < n) :
    ∃ t ∈ ts, t.1 ≤ i ∧ i < t.2 := by
  have h1 := h.2 i hi
  obtain ⟨t, ht, hp⟩ := List.countP_pos_iff.mp (by omega : 0 < ts.countP fun t ↦ decide (t.1 ≤ i ∧ i < t.2))
  exact ⟨t, ht, of_decide_eq_true hp⟩

omit [XHost] in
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

omit [XHost] in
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

omit [XHost] in
/-- No tasks: nothing to join. -/
theorem Joined.zero {F : Family} {m m' : MachineData} (hn : nOf m = 0) : Joined F m m' :=
  ⟨[], ⟨fun _ h ↦ by simp at h, fun i hi ↦ absurd hi (by omega)⟩, fun _ h ↦ by simp at h⟩

/-! ## The concurrency layer's family -/

omit [XHost] in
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

omit [XHost] in
/-- **The concurrency layer's join is this one.** -/
theorem joined_of_conc {F : Family} {m m' : MachineData} (h : X86.Conc.Joined (toConc F m) m m') : Joined F m m' := by
  obtain ⟨⟨ts, hts, hall⟩, -⟩ := h
  refine ⟨ts, hts, fun t ht ↦ ?_⟩
  obtain ⟨m1, m1', hv, hp, hag⟩ := hall t ht
  exact ⟨m1, m1', taskIn_of_view hv, hp, fun p hp' ↦ hag p (.inl hp')⟩

end

end X86.Pilot.DispatchKit
