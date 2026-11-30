module

public import X86.Cfg.Sim3BoundaryWalks
public import X86.Cfg.SimBoundaryEnd

/-!
# `boundary_blocks`' calls through the phase 3 bridges

`SimBoundary*`'s cuts again under `At3` (the registry carried by the framework): the `malloc` cut (`cut2`, 25 lines
there) and the `grow_amortized` cut (`cut3`, 190 lines there), each one bridge application and the cut's own facts.
-/

namespace X86.Cfg.Boundary3

open X86 X86.Sym X86.Cfg X86.Cfg.Boundary X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.MallocKit
open X86.Code.F.Layout_boundary_blocks (code jumps)

@[expose] public section

section
variable [AllocModel] [Host] {k : Nat} {m : MachineData}

/-- **`malloc(96)`** from the merge: one bridge. -/
theorem cut2 (hp : Placed code k) (hpre : Pre m)
    (hmal : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At3 k m 128 200 c4 (fun g _ => flagF m g) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At3 k m 128 200 cM1 (fun g _ => flagF m g) g' st2) st := by
  refine At2.walk hp hA vC4 (by walk_ret) ⟨fun st1 ⟨hm, _, hpc⟩ => X86.Eventually.mono
    (At3.malloc hA hpre.win (by decide) hm hpc hmal rfl okM shM.1 shM.2 (by decide) eqM fitM.1 fun _ _ =>
      flagF_congr (Boundary.gC_var (by decide) (by decide) infM (by decide))
        (Boundary.gC_var (by decide) (by decide) infM (by decide)) (Boundary.gC_var (by decide) (by decide) infM
        (by decide)) (Boundary.gC_var (by decide) (by decide) infM (by decide)) hA.p.2)
    fun _ h => ⟨_, h⟩, trivial⟩

/-- **`grow_amortized`**: the bytecode block, three coordinates, grows to sixteen; one bridge. -/
theorem cut3 (hp : Placed code k) (hpre : Pre m)
    (hga : Spec (Labels.label gaL) GrowAmortized.PreNN GrowAmortized.PostNN) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At3 k m 128 200 cM1 (fun g _ => flagF m g) g st) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At3 k m 128 200 cGA
      (fun g _ => flagF m g ∧ g 31 = BitVec.allOnes 64 ∧ g 27 = 16) g' st2) st := by
  obtain ⟨-, h25, -⟩ := (At3.lv hA).born 4 (by decide) _ _ (X86.Cfg.base_of (c := cM1.toCut) rfl g)
  refine At2.walk hp hA vM1 (by walk_ret)
    ⟨fun st' ⟨_, hc, _⟩ => (X86.Cfg.trapNull (c := cM1) (r := 4) rfl hc.1 h25).elim, fun st1 ⟨hm, _, hpc⟩ =>
      X86.Eventually.mono (At3.growAm (cap := 3) (e := 32) hA hpre.win (by decide) hpre.al (by decide) hm hpc hga rfl
        okG shG argG (by decide) eqG fitM.2 fun _ hcap hres => ⟨flagF_congr
          (Boundary.gC_var (by decide) (by decide) infG (by decide)) (Boundary.gC_var (by decide) (by decide) infG
          (by decide)) (Boundary.gC_var (by decide) (by decide) infG (by decide))
          (Boundary.gC_var (by decide) (by decide) infG (by decide)) hA.p.2, hres, hcap.trans (by decide)⟩)
        fun _ h => ⟨_, h⟩, trivial⟩

end

end

end X86.Cfg.Boundary3
