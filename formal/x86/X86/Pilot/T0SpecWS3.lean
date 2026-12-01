module

public import X86.Pilot.MTLiftS
public import X86.Cfg.SpecWProgram8
public import X86.Pilot.LayoutBuildKiPre
public import X86.Pilot.LayoutBuildKoPre

/-!
# Families' tasks with their stores named (`TasksWS`), 3

As `T0SpecWS1`: the Keccak inputs' and outputs' families (`LayoutBuild.kiF`, `New_call_19`; `LayoutBuild.koF`,
`New_call_9`). The inputs' task has no contract yet, so `tasksWS_ki` takes it.
-/

namespace X86.Pilot.T0SpecWS

open X86 X86.Sym X86.Pilot.DispatchKit X86.Pilot.MTLiftS X86.Pilot.LayoutBuild
open X86.End (stackWin)

@[expose] public section

variable [XHostV] [AllocModel] {D : Nat} {V : Vals} {m d m1 : MachineData} {s e : Nat}

/-! ## Keccak inputs -/

section

variable {I : BitVec 64}

/-- `New_call_19`'s write set lies in the family's: the range's states and the task's stack. -/
theorem wt_ki (hD : KiD D V m d I) (hi : TaskIn (kiF m I) d s e m1) (hs : s < e) (he : e ≤ nOf d) {p : BitVec 64}
    (hp : KeccakInputsTask.Wt m1 p) : TaskW (kiF m I) d s e m1 p := by
  obtain ⟨hsI, heI, hcl⟩ := ki_se hD hi hs he
  have eR : KeccakInputsTask.outR m1 = I + BitVec.ofNat 64 (200 * s) := by
    unfold KeccakInputsTask.outR; rw [hcl.out, hsI]
  have eN : KeccakInputsTask.outN m1 = 200 * (e - s) := by
    unfold KeccakInputsTask.outN; rw [hsI, heI]
  rcases hp with hp | hp
  · rw [eR, eN] at hp
    exact .inl ⟨he, hp⟩
  · exact .inr hp

/-- **The Keccak inputs' tasks, their stores named.** -/
theorem tasksWS_ki {a : Int64}
    (h19 : SpecWS a KeccakInputsTask.Pre KeccakInputsTask.Wt KeccakInputsTask.Post) (hD : KiD D V m d I)
    (hc : callOf d = a) :
    TasksWS (kiF m I) d := by
  subst hc
  exact tasksWS_of h19 (fun _ _ _ hs he hi ↦ ki_pre hD hi hs he) (fun _ _ _ _ hs he hi hp ↦ wt_ki hD hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(ki_out hD hi hs he hq).1, (ki_out hD hi hs he hq).2.2⟩

end

/-! ## Keccak outputs -/

section

variable {O : BitVec 64}

/-- `New_call_9`'s write set lies in the family's: the range's lanes and the task's stack. -/
theorem wt_ko (hD : KoD D V m d O) (hi : TaskIn (koF m V O) d s e m1) (hs : s < e) (he : e ≤ nOf d)
    {p : BitVec 64} (hp : KeccakOutputs.Wt m1 p) : TaskW (koF m V O) d s e m1 p := by
  obtain ⟨hsI, heI, hbI, hwI, hlI⟩ := ko_se hD hi hs he
  rcases hp with hp | hp
  · unfold KeccakOutputs.OutR at hp
    rw [hsI, heI, hbI, hwI, hlI] at hp
    exact .inl ⟨he, hp⟩
  · exact .inr hp

/-- **The Keccak outputs' tasks, their stores named.** -/
theorem tasksWS_ko {a : Int64} (h9 : SpecWS a KeccakOutputs.Pre KeccakOutputs.Wt KeccakOutputs.Post)
    (hD : KoD D V m d O) (hc : callOf d = a) : TasksWS (koF m V O) d := by
  subst hc
  exact tasksWS_of h9 (fun _ _ _ hs he hi ↦ ko_pre hD hi hs he) (fun _ _ _ _ hs he hi hp ↦ wt_ko hD hi hs he hp)
    fun _ _ _ _ hs he hi hq ↦ ⟨(ko_out hD hi hs he hq).1, (ko_out hD hi hs he hq).2.2⟩

theorem tasksWS_ko_prog (h : Host.prog = X86.Code.prog) (hD : KoD D V m d O)
    (hc : callOf d = Host.addrOf X86.Code.F.New_call_b9e235f4.offset) : TasksWS (koF m V O) d :=
  tasksWS_ko (ProgramW.keccakOutputsTaskW h).specWS hD hc

end

end

end X86.Pilot.T0SpecWS
