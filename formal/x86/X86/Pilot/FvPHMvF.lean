module

public import X86.Pilot.FvPHMv2

/-!
# `leanvm_fv_prove`'s guest: the pending blocks through the last group's move

`mv_F`: after `grow_one` on the last group's vector (`Mv`), every pending block's bytes and registry entry kept.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit
open X86.Pilot.DropCoord (bufB SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPCuts

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **The pending blocks kept** through the last group's move. -/
theorem mv_F {d d' : DataMem} {F : List (BitVec 64 × Nat)} {hs : List (Nat × List HintV)} {n' : Nat}
    (hS : HS m d F) (hh : HintsAt d (fa m 6384) hs) (hn : hs.length = n' + 1) (hM : Mv m d d' n') :
    ∀ b ∈ F, SameB d d' b.1 b.2 ∧ live d' b.1 = live d b.1 := by
  obtain ⟨hR, hoR, -, -, hlv, hby, -⟩ := rest_of hS hh hn hM
  have hle := hh.vec.le
  rw [hh.len, hn] at hle
  have hcap0 : capAt d (fa m 6384) ≠ 0 := by omega
  obtain ⟨hHb, hE⟩ := hints_own hS hh hcap0
  have hnw := hE.2.2.2.1
  dsimp only at hnw
  intro b hb
  have hm : b ∈ Rb m d n' F := by unfold Rb; exact List.mem_append_right _ hb
  refine ⟨fun i hi => hby b hm i hi ?_, hlv b hm⟩
  unfold Rb at hR
  have hd : FvPPg.DistR (ptrAt d (fa m 6384), capAt d (fa m 6384) * 32) b :=
    (List.pairwise_append.mp hR).2.2 _ (List.mem_append_left _ (List.mem_append_right _ (by
      rw [hHb]; exact List.mem_singleton_self _))) b hb
  have ha := (ap_sub hd.2 hnw (o := 32 * n' + 8) (w := 16) (by omega) (by decide)).symm
  rw [lastV_eq]
  exact not_inRange_of_apart ha (hoR b hm).2.2.2.1 (hnw.shift (by omega) (by decide)) hi

end

end

end X86.Pilot.FvPH
