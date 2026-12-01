module

public import X86.Pilot.MTLiftS
public import X86.Cfg.SpecWProgram5
public import X86.Pilot.WhirCommitPDFam
public import X86.Pilot.ADFam2

/-!
# Families' tasks with their stores named (`TasksWS`), 4

As `T0SpecWS1`: `written`'s family in `encode` (`WFam.fam`, `New_call_30`, `ProgramW.writtenTaskW`);
`aggregate_deferred_claims`' dot products (`ADFam.fam`, `New_call_69122d05`, `ProgramW.dotRowsTaskW`).
-/

namespace X86.Pilot.T0SpecWS

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.MTLiftS
open X86.End (stackWin)

@[expose] public section

variable [XHostV]

/-! ## `written` -/

section

open X86.Pilot.WFam

variable {P : Prm} {m m1 : MachineData} {s e : Nat}

omit [XHostV] in
/-- `New_call_30`'s write set lies in the family's: the range's items and the task's stack. -/
theorem wt_written (hA : At P m) (hi : TaskIn (fam P) m s e m1) (hs : s < e) (he : e ≤ nOf m) {p : BitVec 64}
    (hp : WrittenTask.Wt m1 p) : TaskW (fam P) m s e m1 p := by
  have hc := caps hA hi
  have hsN : WrittenTask.sOf m1 = s := by
    unfold WrittenTask.sOf; rw [show m1.regs.get64 .rsi = BitVec.ofNat 64 s from hi.start]
    exact tnl (by have := hA.nb; omega)
  have heN : WrittenTask.eOf m1 = e := by
    unfold WrittenTask.eOf; rw [show m1.regs.get64 .rdx = BitVec.ofNat 64 e from hi.stop]
    exact tnl (by have := hA.nb; omega)
  rcases hp with hp | hp
  · unfold WrittenTask.outR WrittenTask.oLen at hp
    rw [hc.ob, hsN, heN] at hp
    exact .inl ⟨he, hp⟩
  · exact .inr hp

/-- **`written`'s tasks, their stores named.** -/
theorem tasksWS_written {a : Int64} (h30 : SpecWS a WrittenTask.Pre WrittenTask.Wt WrittenTask.Post)
    (hc : callOf m = a) (hA : At P m) : TasksWS (fam P) m := by
  subst hc
  exact tasksWS_of h30 (fun _ _ _ hs he hi ↦ pre_of hA hi hs he)
    (fun _ _ _ _ hs he hi hp ↦ wt_written hA hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(out_of hA hi hs he hq).1, (out_of hA hi hs he hq).2.2⟩

theorem tasksWS_written_prog (h : Host.prog = X86.Code.prog)
    (hc : callOf m = Host.addrOf X86.Code.F.New_call_9b5348ec.offset) (hA : At P m) : TasksWS (fam P) m :=
  tasksWS_written (ProgramW.writtenTaskW h).specWS hc hA

end

/-! ## `aggregate_deferred_claims`' dot products -/

section

open X86.Pilot.ADFam

variable {a : Addr} {m : MachineData}

omit [XHostV] in
theorem nOf_ad (h : DAt a m) : DispatchKit.nOf m = a.nr := by
  unfold DispatchKit.nOf; rw [h.n, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := h.nr; omega)

/-- **The dot products' tasks, their stores named.** -/
theorem tasksWS_ad (h : DAt a m) (ht : SpecWS (callOf m) DotRowsTask.Pre DotRowsTask.Wt DotRowsTask.Post) :
    TasksWS (fam a (dvOf m.dmem a)) m := by
  have hn := nOf_ad h
  refine tasksWS_of ht (fun s e m1 hs he hi => pre_of h hi hs (by omega)) (fun s e m1 p hs he hi hp => ?_)
    fun s e m1 m1' hs he hi hq => ?_
  · have hS := same h hi hs (by omega)
    unfold DotRowsTask.Wt DotRowsTask.outR DotRowsTask.outAt DotRowsTask.oN at hp
    rw [hS.outB, hS.s, hS.e] at hp
    rcases hp with hp | hp
    · exact .inl hp
    · exact .inr hp
  · have he' : e ≤ a.nr := by omega
    have hS := same h hi hs he'
    obtain ⟨hv, -, hsv⟩ := hq
    refine ⟨fun i h1 h2 => ?_, hsv⟩
    obtain ⟨w0, w1⟩ := hv i (by rw [hS.s]; exact h1) (by rw [hS.e]; exact h2)
    unfold DotRowsTask.outAt at w0 w1
    rw [hS.outB] at w0 w1
    rw [← dot_eq h hi hs he' h2, ← w0, ← w1]
    rfl

theorem tasksWS_ad_prog (hp : Host.prog = X86.Code.prog) (h : DAt a m)
    (hc : callOf m = Host.addrOf X86.Code.F.New_call_69122d05.offset) : TasksWS (fam a (dvOf m.dmem a)) m :=
  tasksWS_ad h (hc ▸ (ProgramW.dotRowsTaskW hp).specWS)

end

end

end X86.Pilot.T0SpecWS
