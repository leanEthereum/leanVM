module

public import X86.Pilot.ProjModel

/-!
# `Terms::project`: the counts' arithmetic

The counts positive (`nB_pos`, `tpb_pos`, `per_pos`, `nR_pos`): the binary's `div_ceil` divisors are nonzero, so its
two `ud2`s after the first divisions never run.
-/

namespace X86.Pilot.Proj

@[expose] public section

theorem cdiv_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < cdiv a b := by
  unfold cdiv
  exact Nat.div_pos (by omega) hb

theorem nB_pos (m : MachineData) : 0 < nB m := Nat.two_pow_pos _

theorem tpb_pos (m : MachineData) : 0 < tpb m := cdiv_pos (by decide) (by omega)

theorem per_pos (m : MachineData) : 0 < per m := cdiv_pos (nB_pos m) (tpb_pos m)

theorem nR_pos (m : MachineData) : 0 < nR m := cdiv_pos (nB_pos m) (per_pos m)

end

end X86.Pilot.Proj
