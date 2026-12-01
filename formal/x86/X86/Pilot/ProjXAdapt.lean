module

public import X86.Pilot.ProjXBP

/-!
# `Terms::project`'s task semantics from `New_call_35`: the task's contract (`taskSpec`)

At a task's entry over `fam X m p`: `NC35Model.Pre` (`DispatchAllocProject.pre_of`) and `BP` (`bp`); at its return,
`NC35Model.Post`'s slots are the family's parts (`PSlot`, `PAp`), their values `V35` at the canonical entry (`e_V35`),
and its frame the family's (`out35`). So `New_call_35`'s contract gives `Proj.TaskSpec D X` (`taskSpec`).
-/

namespace X86.Pilot.ProjX

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.NC35Model X86.Pilot.NC35Body
open X86.End (stackWin)

@[expose] public section

variable [AllocModel] [XHostV] {D : Nat} {m md m1 m1' : MachineData} {p : BitVec 64} {s e : Nat}

/-- `Terms`' words the canonical entry reads are the entry's. -/
theorem tm_word (h : Proj.Pre D X m) {o : Nat} (ho : o + 8 ≤ 73) :
    word (mC m).dmem (Proj.tmP m + BitVec.ofNat 64 o) = word m.dmem (Proj.tmP m + BitVec.ofNat 64 o) := by
  obtain ⟨-, b0n, -, -, b0t⟩ := Proj.reg0 h
  exact word_congr fun i hi => by
    rw [← add_ofNat_add]
    exact mC_out m fun hx =>
      not_inRange_of_apart b0t.symm h.tNw b0n (i := o + i) (by omega) (inB h (hx.mono (by omega)))

section
variable (h : Proj.Pre D X m) (hD : Proj.DAt D X m p md) (hi : TaskInA (Proj.fam X m p) md s e m1)
  (hs : s < e) (he : e ≤ nOf md)
include h hD hi hs he

/-- **The task's return in the family.** -/
theorem out35 (hq : X.req m) (hP : DispatchAllocProject.PostR V35 m1 m1') :
    TaskOutA (Proj.fam X m p) md s e m1 m1' := by
  have ht : 0 < Proj.tot m := by have := hD.n; omega
  obtain ⟨-, hfr, hrk, hsv⟩ := DispatchAllocProject.out_of (atD h hD ht) (toV h hD hi V35) hs he hP
  obtain ⟨⟨hdone, -, -⟩, -⟩ := hP
  have hc := cg h hD hi hq.1
  have hs1 := m1_sOf h hD hi hs he
  have he1 := m1_eOf h hD hi he
  have hoE := m1_outE h hD hi
  have et : cw (mC m) 24 = Proj.tmP m := c_tmP (mC_rdi m) (mC_cw m)
  have hrow : nTW m1 = Proj.rowW m := by
    rw [e_nTW hc]
    unfold nTW
    rw [et, tm_word h (o := 16) (by omega), tm_word h (o := 64) (by omega)]
    rfl
  have hnT : nT m1 = Proj.row m := congrArg BitVec.toNat hrow
  have ecap : ∀ b, capS m1 m1'.dmem b = Proj.pcap m1'.dmem p b := fun b => by
    unfold capS Proj.pcap
    rw [hoE]
  have eptr : ∀ b, slotP m1 m1'.dmem b = Proj.pptr m1'.dmem p b := fun b => by
    unfold slotP Proj.pptr
    rw [hoE, ← add_ofNat_add]
  refine ⟨⟨fun b hb1 hb2 => ?_, fun b1 b2 h1 h2 h3 hc1 hc2 => ?_⟩, hfr.mono fun q hq => ?_, hrk, hsv⟩
  · have hsl := hdone.slot b (by rw [hs1]; exact hb1) (by rw [he1]; exact hb2)
    refine ⟨?_, ?_, ?_, fun hc0 => ?_, fun i hi' => ?_⟩
    · have := hsl.len
      rw [hoE, ← add_ofNat_add, hrow] at this
      exact this
    · rw [← hnT, ← ecap]
      exact hsl.cap
    · rw [← ecap]
      exact hsl.c63
    · rw [← ecap] at hc0
      have hb := hsl.blk hc0
      rw [ecap, eptr] at hb
      exact ⟨hb.ne, ⟨hb.nw, hb.fresh, hb.map, hb.rg⟩, hb.lv⟩
    · have := hsl.val i (by rw [hnT]; exact hi')
      rw [eptr, e_V35 hc] at this
      exact this
  · have := hdone.ap b1 b2 (by rw [hs1]; exact h1) h2 (by rw [he1]; exact h3) (by rw [ecap]; exact hc1)
      (by rw [ecap]; exact hc2)
    rw [ecap, ecap, eptr, eptr] at this
    exact this
  · rcases hq with hq | hq
    · left
      show InRange (p + BitVec.ofNat 64 (24 * s)) _ q
      have : InRange (DispatchAllocProject.outD md s) (24 * (e - s)) q := hq
      unfold DispatchAllocProject.outD at this
      rwa [outB_eq hD] at this
    · exact Or.inr hq

end

/-- **`Terms::project`'s task contract** from `New_call_35`'s, at every dispatch entry `project` makes. -/
theorem taskSpec (h35 : Spec (Labels.label X86.Code.F.New_call_77bcc9ac.sym) (fun m => NC35Model.Pre m ∧ BP m)
    (DispatchAllocProject.PostR V35)) (D : Nat) : Proj.TaskSpec D X := by
  intro m p md h hD
  have h35' : Spec (callOf md) (fun m => NC35Model.Pre m ∧ BP m) (DispatchAllocProject.PostR V35) := by
    rw [hD.call]
    exact h35
  exact tasksA_of h35'
    (fun s e m1 hs he hi => ⟨DispatchAllocProject.pre_of (atD h hD (by have := hD.n; omega)) (toV h hD hi V35) hs he,
      bp h hD hi hs he h.req⟩)
    fun s e m1 m1' hs he hi hq => out35 h hD hi hs he h.req hq

end

end X86.Pilot.ProjX
