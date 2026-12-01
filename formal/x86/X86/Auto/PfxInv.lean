module

public import X86.Auto.PfxDefs
public import X86.Auto.PfxWalks
public import X86.Auto.ViewEntry
public import X86.Auto.ViewCall
public import X86.Auto.ViewVec

/-!
# `path_fold`: the invariants and the entry's cells
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.KeccakF (rcL rcBytes tbl)
open X86.Code.F.Keccak256_path_fold_f50d39a1

@[expose] public section

section
variable [XHostV] [AllocModel] {k : Nat} {m : MachineData}

/-- The views at a cut: no block made. -/
abbrev VP (m : MachineData) (d : DataMem) : Prop := Views m.dmem d (ownP m) (roP m) []

/-- **The loop's head**: turn `z < 16`, the leaf's block holds the fold over the first `z` entries. -/
def Inv (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 16 ∧ VP m d.dmem ∧
    dgAt d.dmem (curOf m) = foldH (ppB m) (eOf m) (sibOf m) (leafOf m) (g 18).toNat

/-- Entry `z` of the path carved. -/
def InvS (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  Inv m g d ∧ g 19 = pathOf m + BitVec.ofNat 64 (16 * (g 18).toNat)

/-- Back from `th`: the block holds the fold over the first `z + 1` entries. -/
def InvC (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  (g 18).toNat < 16 ∧ VP m d.dmem ∧
    dgAt d.dmem (curOf m) = foldH (ppB m) (eOf m) (sibOf m) (leafOf m) ((g 18).toNat + 1)

/-! ## The entry's cells -/

theorem b0_eq (hpre : PreV m) : Wb m + BitVec.ofNat 64 1288 = b0 m := by
  have := hpre.sp
  unfold Wb
  rw [BitVec.sub_add_cancel]

/-- **The entry's cells** (the frame, the leaf's block, the output) from the precondition's, the window read-only. -/
theorem sepE (hpre : PreV m) :
    Sep m.dmem (entryCells m 168 [(4, 16), (5, 16)]) ((Wb m, 1288) :: roP m) := by
  have e : entryCells m 168 [(4, 16), (5, 16)] = [(b0 m, 176), (curOf m, 16), (outOf m, 16)] := rfl
  rw [e]
  have h := Sep.cut (pre := []) (x := Wb m) (n := 1464) (o := 1288) (post := [(curOf m, 16), (outOf m, 16)])
    hpre.sep (by decide)
  rw [b0_eq hpre] at h
  exact h.sub (I := [1, 2, 3]) (J := [0, 4, 5, 6]) (by decide) (by cells) (by cells) (by decide)

end

end

end X86.Auto.Pfx
