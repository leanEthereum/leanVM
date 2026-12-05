/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BlkGoals3

  **Part B36 as `total_of_parts`' goal** (wave B2): `Vx.b36_eval`, `Vx.b36_drop` and `Vx.b36_red` composed
  instantiate `GoalB36`.

  ## Main results

  * `goalB36`
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideBuf
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideRed
import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.TotalOfParts

namespace Rv64mc.ProofF.Bus.VerifyBusBalance

/-- **`GoalB36`** from the form's value and the product (`Form::evaluate`, three `clmul`), the form dropped
(`deallocate`) and the reduction into the partial total. -/
theorem goalB36 : GoalB36 := by
  intro _ _ _ _ _ _ _ _ _ l _ _ _ _ _ _ _ _ _ V C _ _ _ _ _ _ _ B _ fp0 fp1 _ _ k _ _ S j _ _ _ _ _ _ _ _ h k1 k2
  obtain ⟨nF, hF, hnF⟩ := C.formEval
  obtain ⟨nC, hC, hnC⟩ := C.clmul
  obtain ⟨nD, hD, hnD⟩ := C.dealloc
  have hmod := h.model.1
  have hlens := Blk.chkd_lens hmod.1
  have hfn := Blk.shp_blocksTo (l := l) (pt := B.mid.pt) (k := k)
    (sw := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1) (sb := (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2)
    (S := S) (bl := sideBlocks l k)
    (Blk.shp_sidesTo hmod.2.2.2).1 (j + 1)
  have sc := Blk.shp_caps hfn (Blk.shp_capsTo l k (j + 1))
  exact Blk.Vx.b36_eval V hF hnF hC hnC h fun _ _ hCo hFo hnf hPR r10 r23 fk =>
    Blk.Vx.b36_drop V hD hnD hFo h.model.2.1 (by rw [hlens.1]) (by rw [hlens.2.1]) sc.1 sc.2
      (fun _ _ _ hC2 fw hPR2 => Blk.Vx.b36_red V h hnf hC2
        ((fw 0x190 (by decide)).trans ((fk 0x190 (by decide)).trans h.blk.1))
        ((fw 0x188 (by decide)).trans ((fk 0x188 (by decide)).trans (congrArg Prod.snd h.part))) hPR2 k1 k2)
      hCo r10 r23 hPR

/-- info: 'Rv64mc.ProofF.Bus.VerifyBusBalance.goalB36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms goalB36

end Rv64mc.ProofF.Bus.VerifyBusBalance
