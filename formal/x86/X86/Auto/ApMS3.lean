module

public import X86.Auto.ApMS2
public meta import X86.Auto.ApMS2
public meta import X86.Sym

/-!
# `apply_map`: turn 0's square (`try_map`)
-/

namespace X86.Auto.ApM

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Code.F.Ring_switch_apply_map_4f483979
open X86.Pilot.LayerMulAdd (mulP pxor)

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- Back from `try_map`: the squared base in the frame, at 32 and 40. -/
def IZ (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  word d.dmem (W m + 32#64) = (sqP (g 24, g 25)).1 ∧ word d.dmem (W m + 40#64) = (sqP (g 24, g 25)).2

theorem s3 (hp : Placed code k) (hpre : PreV m) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2H k m 280 [] c3 (IM 0 m) g st) :
    Eventually stepX (fun st' => ∃ g', At2H k m 280 [] c4 (fun g' d => IM 0 m g' d ∧ g' 21 = g 21) g' st') st := by
  obtain ⟨⟨hK, hW, h21, hj, hacc, hbase⟩, hprod⟩ := id hA.p
  refine At2H.walkA hp hA rfl (halF hpre) w3 (by walk_ret) ?_
  auto_leaves cut (
    auto_to hA c4 (fun g' d => IM 0 m g' d ∧ g' 21 = g 21) [IM, IH, Keep] with k2 pre (
      have hW' : Wr m st'.data.dmem := Wr.step hW (At2H.leafFr hA rfl hm (by decide +kernel))))

end

end

end X86.Auto.ApM
