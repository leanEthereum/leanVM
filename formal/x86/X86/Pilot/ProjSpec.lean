module

public import X86.Pilot.ProjS160

/-!
# `Terms::project`: the contract

The entry to the third division (`entry`, `step26`, `step35`, the divisions), the parts' buffer (`step44`, `step63`),
`dispatch` (`step72`), the rows (`step88`), then the summing loops as one (`sums`, `Sym.loop` on
`(row + 1) (tasks - t)`, less `1 + i` inside a task: `step99`, `step106`, `step122`), the frees (`frees`, on
`2 (tasks - b)`: `step144`, `step149`) and the return (`step160`).
-/

namespace X86.Pilot.Proj

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Project
open X86.Pilot.DispatchAlloc (ADispatchSpec)

@[expose] public section

/-- The summing loops' measure before task `t`. -/
def M (m : MachineData) (t : Nat) : Nat := (row m + 1) * (tot m - t)

theorem M_succ {m : MachineData} {t : Nat} (ht : t < tot m) : M m t = M m (t + 1) + (row m + 1) := by
  unfold M
  rw [show tot m - t = (tot m - (t + 1)) + 1 by omega, Nat.mul_succ]

section
variable [AllocModel] [XHost]

/-- The summing loops' invariant: the head before task `t`, the inner head before element `i`. -/
def LInv (k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (n : Nat) (st : MachineState) :
    Prop :=
  (∃ t, n = M m t ∧ H99 k X m p c q d0 t st) ∨ (∃ t i, n = M m t - 1 - i ∧ I122 k X m p c q d0 t i st)

/-- **The summing loops**: from task 0 to the frees' head. -/
theorem sums {D k : Nat} {X : PIx} (hp : Placed code k) {m : MachineData} (h : Pre D X m) {p c q : BitVec 64}
    {d0 : DataMem} (hP : Parts X m d0 p) (hR : RowsB m p c q d0) {st : MachineState}
    (h0 : H99 k X m p c q d0 0 st) : Eventually stepX (F144 D k X m p c q d0 0) st := by
  refine Sym.loop (LInv k X m p c q d0) (fun n st hI => ?_) (n := M m 0) (.inl ⟨0, rfl, h0⟩)
  rcases hI with ⟨t, rfl, hH⟩ | ⟨t, i, rfl, hI⟩
  · have hm := M_succ hH.lt
    refine Eventually.bind (step99 hp h hH) fun st1 hA => Eventually.mono (step106 hp h hP hR hA) fun st2 h2 => ?_
    rcases h2 with h2 | h2 | h2
    · exact .inr ⟨M m (t + 1), by omega, .inl ⟨t + 1, rfl, h2⟩⟩
    · exact .inr ⟨M m t - 1 - 0, by omega, .inr ⟨t, 0, rfl, h2⟩⟩
    · exact .inl h2
  · have hm := M_succ hI.lt
    have hi := hI.il
    refine Eventually.mono (step122 hp h hP hR hI) fun st2 h2 => ?_
    rcases h2 with h2 | h2 | h2
    · exact .inr ⟨M m t - 1 - (i + 1), by omega, .inr ⟨t, i + 1, rfl, h2⟩⟩
    · exact .inr ⟨M m (t + 1), by omega, .inl ⟨t + 1, rfl, h2⟩⟩
    · exact .inl h2

/-- The frees' invariant: the head before part `b`, after its `free`. -/
def FInv (D k : Nat) (X : PIx) (m : MachineData) (p c q : BitVec 64) (d0 : DataMem) (n : Nat) (st : MachineState) :
    Prop :=
  (∃ b, n = 2 * (tot m - b) ∧ F144 D k X m p c q d0 b st) ∨
    (∃ b, n = 2 * (tot m - b) - 1 ∧ A149 D k X m p c q d0 b st)

/-- **The frees**: from part 0 to the last free. -/
theorem frees {D k : Nat} {X : PIx} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (h : Pre D X m) {p c q : BitVec 64} {d0 : DataMem} (hP : Parts X m d0 p)
    (hR : RowsB m p c q d0) {st : MachineState} (h0 : F144 D k X m p c q d0 0 st) :
    Eventually stepX (C160 D k X m p c q d0) st := by
  refine Sym.loop (FInv D k X m p c q d0) (fun n st hI => ?_) (n := 2 * (tot m - 0)) (.inl ⟨0, rfl, h0⟩)
  rcases hI with ⟨b, rfl, hF⟩ | ⟨b, rfl, hA⟩
  · have hb := hF.lt
    refine Eventually.mono (step144 hp hfree h hP hR hF) fun st2 h2 => ?_
    rcases h2 with h2 | h2 | h2
    · exact .inr ⟨2 * (tot m - (b + 1)), by omega, .inl ⟨b + 1, rfl, h2⟩⟩
    · exact .inl h2
    · exact .inr ⟨2 * (tot m - b) - 1, by omega, .inr ⟨b, rfl, h2⟩⟩
  · have hb := hA.lt
    refine Eventually.mono (step149 hp h hA) fun st2 h2 => ?_
    rcases h2 with h2 | h2
    · exact .inr ⟨2 * (tot m - (b + 1)), by omega, .inl ⟨b + 1, rfl, h2⟩⟩
    · exact .inl h2

/-- **From `from_elem`'s return to `project`'s.** -/
theorem tail {D k : Nat} {X : PIx} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    {m : MachineData} (h : Pre D X m) {p c q : BitVec 64} {st : MachineState} (hA : A92 D k X m p c q st) :
    Eventually stepX (Ret D X m) st :=
  Eventually.bind (step92 hp h hA) fun st1 h1 => by
    rcases h1 with h1 | h1
    · exact Eventually.bind (sums hp h hA.parts hA.rows h1) fun st2 h2 =>
        Eventually.bind (frees hp hfree h hA.parts hA.rows h2) fun st3 h3 => step160 hp hfree h hA h3
    · exact step160 hp hfree h hA h1

/-- **`Terms::project`'s contract**, given `dispatch`'s, the task's, `__rust_alloc`'s, `from_elem`'s and `free`'s. -/
theorem spec {D k : Nat} {X : PIx} (hp : Placed code k) (hd : ADispatchSpec D) (hT : TaskSpec D X)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post))
    (hfe : Spec (Labels.label feL) FromElemF128.Pre NC35Body.FeLv)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : Spec (Host.addrOf k) (Pre D X) (Post D X) :=
  fun m h =>
    Eventually.bind (entry hp h) fun _ h25 =>
    Eventually.bind (div25 hp h h25) fun _ q25 =>
    Eventually.bind (step26 hp h q25) fun _ h34 =>
    Eventually.bind (div34 hp h h34) fun _ q34 =>
    Eventually.bind (step35 hp h q34) fun _ h43 =>
    Eventually.bind (div43 hp h h43) fun _ q43 =>
    Eventually.bind (step44 hp hra h q43) fun _ h44 => by
      have j72 : ∀ st, A72 D k X m st → Eventually stepX (Ret D X m) st := fun st hA =>
        Eventually.bind (step72 hp hd hT h hA) fun _ h88 =>
        Eventually.bind (step88 hp hfe h h88) fun _ ⟨_, _, h92⟩ => tail hp hfree h h92
      rcases h44 with h63 | h72
      · exact Eventually.bind (step63 hp h h63) j72
      · exact j72 _ h72

end

end

end X86.Pilot.Proj
