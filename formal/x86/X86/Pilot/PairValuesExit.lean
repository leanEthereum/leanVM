module

public import X86.Pilot.PairValuesDefs
public import X86.Pilot.PairValuesWalks
public import X86.Spec.Kit
public import X86.Spec.EnvKit

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the exit

From the restore (299, `X299`: the result's words and the rows written, nothing else but `Wr`) the pops and the
return (`exitStep`, the walk `wX` over the pushes and the return address through RBP).
-/

namespace X86.Pilot.PairValuesExit

open X86.Sym X86.Code.F.Table_pair_values_4db91217 X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks

@[expose] public section

theorem sa_add (m : MachineData) : SA m + BitVec.ofNat 64 48 = rspOf m := BitVec.sub_add_cancel _ _

section
variable [XHostV]

/-- **At the restore** (299): the result and the rows as the postcondition says, over this memory. -/
structure X299 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 299)
  fix : Fix m st
  frame : SameOutside m.dmem st.data.dmem (Wr m)
  out : ∀ j < 2, ∀ e < 4, word st.data.dmem (outP m + BitVec.ofNat 64 (32 * j + 8 * e)) =
    mulW (V m st.data.dmem j 0) (V m st.data.dmem j 1) (eqW m 0) (eqW m 1) e
  rows : RowsOk m st.data.dmem

theorem sa_nat {m : MachineData} (hpre : Pre m) : (SA m).toNat = (rspOf m).toNat - 48 := by
  have h := hpre.sp
  unfold SA
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem wb_nat {m : MachineData} (hpre : Pre m) : (Wb m).toNat = (rspOf m).toNat - 12224 := by
  have h := hpre.sp
  unfold Wb
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- The pushes and the return address: 56 bytes from `SA`, part of the stack the precondition maps. -/
theorem sa_part {m : MachineData} (hpre : Pre m) : Mapped m.dmem (SA m) 56 ∧ NoWrap (SA m) 56 := by
  have k0 := hpre.kNw
  have hk := hpre.sp
  unfold NoWrap at k0
  have hT : SA m = Wb m + BitVec.ofNat 64 12176 := by
    unfold SA Wb
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [hT]
  exact ⟨hpre.kMap.shift (by decide), hpre.kNw.shift (by decide) (by decide)⟩

/-- The return address is not written. -/
theorem ret_kept {m : MachineData} (hpre : Pre m) {d : DataMem} (h : SameOutside m.dmem d (Wr m)) :
    word d (SA m + BitVec.ofNat 64 48) = word m.dmem (rspOf m) := by
  rw [sa_add]
  refine h.word fun i hi hw => ?_
  have hs := hpre.sp
  have hw0 := wb_nat hpre
  have k0 := hpre.kNw
  have ok := hpre.oK
  have rk := hpre.rK
  have rn := hpre.rNw
  have on := hpre.oNw
  unfold NoWrap at k0 rn on
  unfold Apart at ok rk
  have hi' : (rspOf m + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases hw with hw | hw | hw <;> unfold InRange at hw <;> rw [BitVec.toNat_sub] at hw <;> rw [hi'] at hw
  · omega
  · by_cases hz : 16 * rowsN m = 0
    · omega
    · omega
  · omega

end

end

end X86.Pilot.PairValuesExit
