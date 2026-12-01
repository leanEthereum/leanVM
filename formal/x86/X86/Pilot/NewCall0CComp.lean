module

public import X86.Pilot.NewCall0CGen

/-!
# `New_call`: a child slot's composition

`cbranch` composes the steps (`NewCall0CSteps`) by one loop over the rank every step raises (`gen`), from the head
through `S42` to the store; `childOk_of` gives `NewCall0Model.ChildOk` for the slots' meaning `RVg` with a child's
`RVc` and the precondition `Pg` with a child's `PC`.
-/

namespace X86.Pilot.NewCall0CComp

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.NewCall0Model X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0CModel X86.Pilot.NewCall0CCuts

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- **The branch**: from the head, a child slot's result at the store. -/
theorem cbranch {k : Nat} (hs : Steps k) {m : MachineData} (hpre : Pre m) (hc : PC m) {i : Nat} (hi : i < nC m)
    {st : MachineState} (hH : AtH k m i st) : Eventually (stepX) (JC k m i st.data.dmem) st := by
  refine Eventually.bind (hs.s42 m hpre hc i st hi hH) fun st1 h1 => ?_
  have hl : ∀ {n : Nat} {s : MachineState},
      (∃ p, n = bnd - rk p ∧ rk p < bnd ∧ XAt k m i st.data.dmem p s) →
      Eventually (stepX) (JC k m i st.data.dmem) s :=
    Sym.loop (fun n s => ∃ p, n = bnd - rk p ∧ rk p < bnd ∧ XAt k m i st.data.dmem p s)
      (fun _ s ⟨p, hn, hb, hp⟩ => Eventually.mono (gen hs hpre hc ⟨hH.hi, hH.frame⟩ p s hp) fun _ h' =>
        h'.elim (fun ⟨p', hr, hb', hp'⟩ => .inr ⟨_, by omega, p', rfl, hb', hp'⟩) .inl)
  exact hl ⟨.p87, rfl, by simp only [rk, bnd]; omega, h1⟩

theorem rvg_c {RVs : SlotV} {m : MachineData} {i : Nat} (h : i < nC m) : RVg RVc RVs m i = RVc m i := by
  funext d ws
  simp only [RVg, h, ite_true]

omit [AllocModel] in
theorem blg_c {BLs : SlotB} {m : MachineData} {i : Nat} (h : i < nC m) : BLg BLc BLs m i = BLc m i := by
  funext d ws
  simp only [BLg, h, ite_true]

/-- The store with `RVc` is the store with `RVg`, in a child slot. -/
theorem atJ_g {k : Nat} {RVs : SlotV} {BLs : SlotB} {m : MachineData} {i : Nat} {d0 : DataMem}
    {st : MachineState} (hi : i < nC m) (h : JC k m i d0 st) : AtJ k m (RVg RVc RVs) (BLg BLc BLs) i d0 st := by
  obtain ⟨pc, r12, r13, rbp, rsp, cf, cst, c1176, fr, kp, lv, val, blk⟩ := h
  exact ⟨pc, r12, r13, rbp, rsp, cf, cst, c1176, fr, kp, lv, by rw [rvg_c hi]; exact val,
    by rw [blg_c hi]; exact blk⟩

/-- **`ChildOk` from the steps**, for the slots' meaning `RVg` and the precondition `Pg`. -/
theorem childOk_of {k : Nat} (hs : Steps k) {Ps : MachineData → Prop} {RVs : SlotV} {BLs : SlotB} :
    ChildOk k (Pg PC Ps) (RVg RVc RVs) (BLg BLc BLs) := fun _ hpre hP _ _ hi hH =>
  Eventually.mono (cbranch hs hpre hP.1 hi hH) fun _ h => atJ_g hi h

end

end

end X86.Pilot.NewCall0CComp
