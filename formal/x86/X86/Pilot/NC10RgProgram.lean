module

public import X86.Pilot.NC10RgStage
public import X86.Pilot.NC10RgEnd
public import X86.Pilot.NC10RgCall
public import X86.Pilot.DispatchAlloc

/-!
# `FillCtx::fill`'s pool task keeping the registry, in the program

`newCall10`'s contract with the registry's effect: every entry at a byte of the entry's data memory kept
(`DispatchAlloc.RegKept`, what `TaskOutA` asks), and `Alloc.RegInv` kept. A task head carries `Rg0` (the entry's
entries kept, and every entry one of the entry's); inside a task every entry is the entry's or `staged`'s.
-/

namespace X86.Pilot.NC10Rg

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.RegSnap X86.Pilot.NC10Model X86.Pilot.NC10TaskKit
  X86.Pilot.NC10RowModel X86.Pilot.NC10RowSteps X86.Pilot.NC10TaskCall

@[expose] public section

section
variable [AllocModel]

/-- At a task head: the entry's entries kept, every entry one of the entry's. -/
def Rg0 (m d : MachineData) : Prop := RK m.dmem d.dmem ∧ Sub0 m.dmem d.dmem

variable [XHost]

/-- `Post`, the entry's entries kept, `RegInv` kept. -/
def PostRg (m m' : MachineData) : Prop :=
  Post rcv m m' ∧ DispatchAlloc.RegKept m m' ∧ (RegInv m.dmem → RegInv m'.dmem)

/-- **One task**, the registry's invariant carried. -/
theorem taskRg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {t : Nat} (st : MachineState) (hT : At39 X86.Code.F.New_call_10.offset rcv m t st)
    (hr : Rg0 m st.data) :
    Eventually (stepX) (fun st' => (At39 X86.Code.F.New_call_10.offset rcv m (t + 1) st' ∨ AtRet rcv m st') ∧
      Rg0 m st'.data) st := by
  have hp := X86.Code.F.New_call_10.placed h
  have hfe : Spec (Labels.label feL) FromElemF64.Pre FromElemF64.PostRg :=
    Spec.at_entry (X86.Code.F.From_elem_3.placed h) X86.Code.F.From_elem_3.entry_at (fromElemF64Rg h hlibc)
  refine Eventually.bind (s39Rg hp hfe hpre hbp.2.2.2 st hT hbp.1.wPos hr.1 hr.2)
    fun st1 ⟨c, p, h1, rk1, sb1⟩ => ?_
  have hc := c_ne h1.stg hbp.1
  refine Eventually.bind (s56Rg hp hpre hc st1 h1) fun st2 ⟨h2, e2⟩ => ?_
  refine Eventually.bind (s61Rg hp hpre hc st2 h2) fun st3 ⟨h3, e3⟩ => ?_
  have hs4 : Eventually (stepX) (fun s => AtTail X86.Code.F.New_call_10.offset rcv m t c p s ∧
      ∀ q, live s.data.dmem q = live st3.data.dmem q) st3 :=
    h3.elim (fun h86 => Eventually.mono (stagesRg h hpre hbp st3 h86)
      fun _ ⟨h, e⟩ => ⟨AtTail.of_464 h, fun q => congrFun e.live q⟩) fun h => .done _ ⟨h, fun _ => rfl⟩
  refine Eventually.bind hs4 fun st4 ⟨h4, l4⟩ => ?_
  have l2 : ∀ q, live st2.data.dmem q = live st1.data.dmem q := fun q => congrFun e2.live q
  have l3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q := fun q => congrFun e3.live q
  exact Eventually.mono (tailRg hp hlibc.free hpre st4 h4 hc (((rk1.keep l2).keep l3).keep l4)
    (((sb1.keep l2).keep l3).keep l4)) fun _ ⟨h, a, b⟩ => ⟨h, a, b⟩

/-- **The task loop**, the registry's invariant carried. -/
theorem tasksRg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) {m : MachineData} (hpre : Pre m)
    (hbp : BP m) {t : Nat} (st : MachineState) (hT : At39 X86.Code.F.New_call_10.offset rcv m t st)
    (hr : Rg0 m st.data) : Eventually (stepX) (fun st' => AtRet rcv m st' ∧ Rg0 m st'.data) st :=
  Sym.loop (Q := fun st' => AtRet rcv m st' ∧ Rg0 m st'.data)
    (fun n s => ∃ t, (At39 X86.Code.F.New_call_10.offset rcv m t s ∧ Rg0 m s.data) ∧ n = eOf m - t)
    (fun _ s ⟨t, ⟨hT, hr⟩, hn⟩ => Eventually.mono (taskRg h hlibc hpre hbp s hT hr) fun _ ⟨h', r'⟩ => h'.elim
      (fun hT' => .inr ⟨eOf m - (t + 1), by have := hT.hi; have := hT'.hi; omega, t + 1, ⟨hT', r'⟩, rfl⟩)
      fun h' => .inl ⟨h', r'⟩)
    ⟨t, ⟨hT, hr⟩, rfl⟩

/-- **The contract with the registry's effect**, placed at `New_call_10`. -/
theorem specRg (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_10.offset) (fun m => Pre m ∧ BP m) PostRg := fun m ⟨hpre, hbp⟩ =>
  Eventually.bind (NC10Rg.entryRg (X86.Code.F.New_call_10.placed h) rcv hpre) fun st ⟨h0, l0⟩ =>
    have r0 : Rg0 m st.data := ⟨(RK.refl _).keep l0, (Sub0.refl _).keep l0⟩
    Eventually.mono (h0.elim (fun hR => .done _ ⟨hR, r0⟩) fun hT => tasksRg h hlibc hpre hbp st hT r0)
      fun _ ⟨⟨hpc, hsp, hpost⟩, rk, sb⟩ => ⟨hpc, hsp, hpost, rk, fun hi => regInv_sub hi sb hpost.2.2.2.1⟩

end

end

end X86.Pilot.NC10Rg

namespace X86.Pilot

@[expose] public section

/-- **`FillCtx::fill`'s pool task keeping the registry**: `newCall10`, and every entry of the registry at a byte of
the entry's data memory kept (`DispatchAlloc.RegKept`), `RegInv` kept. -/
theorem newCall10Rg [XHost] [AllocModel] (h : Host.prog = X86.Code.prog) (hlibc : Alloc.Libc) :
    Spec (Host.addrOf X86.Code.F.New_call_10.offset)
      (fun m => NC10Model.Pre m ∧ NC10StageModel.BPc m ∧ NC10RowPre.BPr m ∧ X86.Code.ImageLoaded m ∧
        (rspOf m).toNat % 16 = 8)
      (fun m m' => NC10Model.Post NC10RowModel.rcv m m' ∧ DispatchAlloc.RegKept m m' ∧
        (Alloc.RegInv m.dmem → Alloc.RegInv m'.dmem)) := fun m ⟨hpre, hc, hr, him, hal⟩ =>
  NC10Rg.specRg h hlibc m ⟨hpre, hc, hr, nc10Tables him, hal⟩

end

end X86.Pilot
