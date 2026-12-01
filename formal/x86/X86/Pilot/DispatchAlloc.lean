module

public import X86.Pilot.DispatchView
public import X86.Spec.Alloc
public import X86.Cfg.PoolDefs

/-!
# `stable_parallel::dispatch` over tasks that allocate

`DispatchKit`'s contract fits tasks that write only their outputs and their stack. A task that returns a heap block
(`Terms::project`'s `New_call_35` returns a `Vec<F128>` per index) also makes bytes data memory that were not, and
writes the allocator's registry (`AllocModel.base`, `size`), which every task writes, so it is neither an input nor an
output. This module is the contract for such families, over the same `Family`:

* `TaskInA`: `TaskIn`, the task's stack apart from the registry, and the registry's entries at the footprint's
  addresses as at the dispatch entry (the task's view of the registry; the rest of it is anything).
* `TaskOutA`: the family's result; only the outputs, the stack with its return address, the registry and bytes that
  were not data memory at the task's entry written (`TaskWA`); `RegKept`, the registry's per-task effect: every entry
  at an address that was data memory at the entry kept, so the task changes only entries of blocks it allocated;
  `Saved`.
* `AJoined`: for some tiling and a run `r t` per range (`TileRun`): its entry and return, `m'` holding its outputs and
  its new bytes (`NewIn`: not data memory at its entry, data memory at its return, outside the registry), which were
  not data memory at the dispatch entry, and its new entries of the registry; distinct ranges' new bytes apart.
* `APre`, `APost`, `ADispatchSpec`: `Pre`, `Post`, `DispatchSpec` with the registry apart from the window and the
  footprint, the ranges' disjointness for ranges within `0..n` (beyond it a range of offsets from a base wraps),
  the frame widened by the registry and the bytes that were not data memory (`AX`), and the dispatcher's entries
  kept (`RegKept`).

As `DispatchSpec`, `ADispatchSpec` is false of the code on the single-thread machine; `ADispatchSpecI`
(`DispatchInline`) is the form it meets, applied by `adispatch_stepI`. A caller builds `TasksA` from its task's
Program theorem by `tasksA_of` (or from a non-allocating family's `Tasks` by `tasksA_of_tasks`), and reads the join
per index by `AJoined.each` and per pair of indices by `AJoined.pair`, a block a task made by `newIn_of_block` and
`apart_of_newIn`. `DispatchAllocConc` links it to the concurrency layer.
-/

namespace X86.Pilot.DispatchAlloc

open X86 X86.Sym X86.AllocModel X86.Pilot.DispatchKit
open X86.End (dispatchLabel stackWin)

@[expose] public section

variable [AllocModel]

variable [XHostV]

/-- **`dispatch`'s contract for allocating families.** -/
def ADispatchSpec (D : Nat) : Prop :=
  ∀ F : Family, Spec (Labels.label dispatchLabel) (APre D F) (APost D F)

/-! ## At the call -/

/-- **A call of `dispatch`** with an allocating family: its contract at the call leaf, the caller's frame words (data
memory, outside the outputs, the window and the registry) carried, the callee-saved registers kept. -/
theorem adispatch_step {D k i : Nat} {env : Env} {st : MachineState} {R : MachineState → Prop} {m0 : MachineData}
    {B : BitVec 64} {ws : List (Nat × BitVec 64)} (hd : ADispatchSpec D) (F : Family)
    (hcf : CallFrame m0 B ws st.data) (hpc : Stop.Ok env k st (.call dispatchLabel i)) (hP : APre D F st.data)
    (hX : ∀ p ∈ ws, ∀ j < 8, ¬ (F.out st.data 0 (nOf st.data) (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      Win D F st.data (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) ∨
      InRange base size (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)))
    (hM : ∀ p ∈ ws, ∀ j < 8, (st.data.dmem.get? (B + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)).isSome)
    (cont : ∀ st', st'.pc = Host.addrOf (k + i) → rspOf st'.data = rspOf st.data + 8#64 →
      APost D F st.data st'.data → CallFrame m0 B ws st'.data →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) →
      Eventually stepX R st') : Eventually stepX R st :=
  CallFrame.step (X := AX D F st.data) hcf hpc (hd F) hP (fun _ hq ↦ ⟨hq.2.1, hq.2.2.2⟩)
    (fun p hp j hj hx ↦ by
      rcases hx with h | h | h | h
      · exact hX p hp j hj (.inl h)
      · exact hX p hp j hj (.inr (.inl h))
      · exact hX p hp j hj (.inr (.inr h))
      · have hm := hM p hp j hj
        rw [h] at hm
        exact absurd hm (by decide)) cont

/-- **The tasks' contracts from a task's Program theorem** at `call`. -/
theorem tasksA_of {F : Family} {m : MachineData} {TP : MachineData → Prop} {TQ : MachineData → MachineData → Prop}
    (h : Spec (callOf m) TP TQ) (hP : ∀ s e m1, s < e → e ≤ nOf m → TaskInA F m s e m1 → TP m1)
    (hQ : ∀ s e m1 m1', s < e → e ≤ nOf m → TaskInA F m s e m1 → TQ m1 m1' → TaskOutA F m s e m1 m1') :
    TasksA F m :=
  fun s e hs he m1 hm1 ↦ Eventually.mono (h m1 (hP s e m1 hs he hm1)) fun _ ⟨h1, h2, h3⟩ ↦
    ⟨h1, h2, hQ s e m1 _ hs he hm1 h3⟩

/-- **A family that does not allocate** is one that may: its outputs apart from the registry, a task that writes
only its outputs and its stack leaves the registry as it was. -/
theorem tasksA_of_tasks {F : Family} {m : MachineData} (h : Tasks F m)
    (hreg : ∀ s e p, s < e → e ≤ nOf m → InRange base size p → ¬ F.out m s e p) : TasksA F m :=
  fun s e hs he m1 hm1 ↦ Eventually.mono (h s e hs he m1 hm1.toIn) fun st ⟨h1, h2, h3⟩ ↦ by
    obtain ⟨hq, hf, hsv⟩ := h3
    have hl : live st.data.dmem = live m1.dmem := live_congr fun i hi ↦ hf _ fun hw ↦ by
      rcases hw with hw | hw
      · exact hreg s e _ hs he (inRange_self base_nw hi) hw
      · exact not_inRange_of_apart hm1.regApart.symm base_nw (stack_nw hm1.toIn.stack) hi
          (InRange.mono hw (by omega))
    refine ⟨h1, h2, hq, hf.mono fun p hp ↦ ?_, fun q _ ↦ congrFun hl q, hsv⟩
    rcases hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl (InRange.mono hp (by omega)))

/-! ## Reading the join -/

omit [XHostV] in
/-- **Range additivity**: a fact per index that the run of the range holding it gives holds for every index. -/
theorem AJoined.each {F : Family} {m m' : MachineData} (hj : AJoined F m m') {Res : Nat → Prop}
    (h : ∀ t r, t.1 < t.2 → t.2 ≤ nOf m → TileRun F m m' t r → ∀ i, t.1 ≤ i → i < t.2 → Res i) :
    ∀ i, i < nOf m → Res i := by
  intro i hi
  obtain ⟨ts, r, hts, hall, -⟩ := hj
  obtain ⟨t, ht, h1, h2⟩ := Tiling.cover hts hi
  exact h t (r t) (hts.1 t ht).1 (hts.1 t ht).2 (hall t ht) i h1 h2

omit [XHostV] in
/-- **Two indices**: the runs of the ranges holding them, the same run or runs whose new bytes are apart. -/
theorem AJoined.pair {F : Family} {m m' : MachineData} (hj : AJoined F m m') {i j : Nat} (hi : i < nOf m)
    (hj' : j < nOf m) :
    ∃ t r t' r', t.1 ≤ i ∧ i < t.2 ∧ t.2 ≤ nOf m ∧ TileRun F m m' t r ∧ t'.1 ≤ j ∧ j < t'.2 ∧ t'.2 ≤ nOf m ∧
      TileRun F m m' t' r' ∧ ((t = t' ∧ r = r') ∨ ∀ p, NewIn r.1 r.2 p → ¬ NewIn r'.1 r'.2 p) := by
  obtain ⟨ts, r, hts, hall, hd⟩ := hj
  obtain ⟨t, ht, h1, h2⟩ := Tiling.cover hts hi
  obtain ⟨t', ht', h1', h2'⟩ := Tiling.cover hts hj'
  refine ⟨t, r t, t', r t', h1, h2, (hts.1 t ht).2, hall t ht, h1', h2', (hts.1 t' ht').2, hall t' ht', ?_⟩
  by_cases e : t = t'
  · subst e
    exact .inl ⟨rfl, rfl⟩
  · exact .inr (hd t ht t' ht' e)

omit [XHostV] in
/-- **One range**: `dispatch`'s inline path, `call(data, 0, n)` on the dispatcher's thread. -/
theorem AJoined.one {F : Family} {m m' m1 m1' : MachineData} (hn : 0 < nOf m) (hin : TaskInA F m 0 (nOf m) m1)
    (hout : TaskOutA F m 0 (nOf m) m1 m1') (hag : ∀ p, F.out m 0 (nOf m) p → m'.dmem.get? p = m1'.dmem.get? p)
    (hnew : ∀ p, NewIn m1 m1' p → m'.dmem.get? p = m1'.dmem.get? p ∧ m.dmem.get? p = none ∧
      live m'.dmem p = live m1'.dmem p) : AJoined F m m' := by
  refine ⟨[(0, nOf m)], fun _ ↦ (m1, m1'), ⟨fun t ht ↦ ?_, fun i hi ↦ ?_⟩, fun t ht ↦ ?_, fun t ht t' ht' hne ↦ ?_⟩
  · rw [List.mem_singleton] at ht
    subst ht
    exact ⟨hn, Nat.le_refl _⟩
  · simp [hi]
  · rw [List.mem_singleton] at ht
    subst ht
    exact ⟨hin, hout, hag, fun p hp ↦ (hnew p hp).1, fun p hp ↦ (hnew p hp).2.1, fun p hp ↦ (hnew p hp).2.2⟩
  · rw [List.mem_singleton] at ht ht'
    exact absurd (ht.trans ht'.symm) hne

omit [XHostV] in
/-- No tasks: nothing to join. -/
theorem AJoined.zero {F : Family} {m m' : MachineData} (hn : nOf m = 0) : AJoined F m m' :=
  ⟨[], fun _ ↦ (m, m), ⟨fun _ h ↦ by simp at h, fun i hi ↦ absurd hi (by omega)⟩, fun _ h ↦ by simp at h,
    fun _ h ↦ by simp at h⟩

/-! ## Blocks a task made -/

omit [XHostV] [AllocModel] in
/-- A byte of a range is the range's base plus an offset below its length. -/
theorem inRange_rep {a p : BitVec 64} {n : Nat} (h : InRange a n p) : ∃ i < n, p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

omit [XHostV] in
/-- A block not data memory at a run's entry, data memory at its return, apart from the registry: new bytes. -/
theorem newIn_of_block {m1 m1' : MachineData} {p : BitVec 64} {n : Nat} (hnw : NoWrap p n) (hg : Apart p n base size)
    (hf : ∀ i < n, m1.dmem.get? (p + BitVec.ofNat 64 i) = none) (hm : Mapped m1'.dmem p n) :
    ∀ i < n, NewIn m1 m1' (p + BitVec.ofNat 64 i) :=
  fun i hi ↦ ⟨hf i hi, hm i hi, not_inRange_of_apart hg hnw base_nw hi⟩

omit [XHostV] in
/-- Blocks of new bytes of runs whose new bytes are apart are apart. -/
theorem apart_of_newIn {r r' : MachineData × MachineData} (hd : ∀ p, NewIn r.1 r.2 p → ¬ NewIn r'.1 r'.2 p)
    {a b : BitVec 64} {n k : Nat} (hn : 0 < n) (hk : 0 < k) (ha : ∀ i < n, NewIn r.1 r.2 (a + BitVec.ofNat 64 i))
    (hb : ∀ i < k, NewIn r'.1 r'.2 (b + BitVec.ofNat 64 i)) : Apart a n b k :=
  apart_of_notIn hn hk fun p hp hq ↦ by
    obtain ⟨i, hi, rfl⟩ := inRange_rep hp
    obtain ⟨j, hj, e⟩ := inRange_rep hq
    exact hd _ (ha i hi) (by rw [e]; exact hb j hj)

end

end X86.Pilot.DispatchAlloc
