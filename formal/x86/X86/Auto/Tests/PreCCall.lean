module

public import X86.Auto.PRoundKit
public import X86.Auto.ViewContract

/-! # Test: `pre_c` at a call site (`position_round`'s `PRound.lmaPre`, its statement, by `pre_c`) -/

namespace X86.Auto.Tests.PreCCall

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot X86.Auto.V X86.Auto.PRound
open X86.Pilot.LayerMulAdd (AOf nAOf BOf nBOf COf nCOf)

section
variable [XHostV] [AllocModel] {m : MachineData}

example (hpre : PreV m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hw : Wr m d.dmem)
    (hsp : rspOf d = W m + BitVec.ofNat 64 96) {oa ob oc nA nB nC : Nat}
    (hA : AOf d = W m + BitVec.ofNat 64 oa) (hnA : nAOf d = nA) (hB : BOf d = W m + BitVec.ofNat 64 ob)
    (hnB : nBOf d = nB) (hC : COf d = W m + BitVec.ofNat 64 oc) (hnC : nCOf d = nC)
    (hl : 104 ≤ oa ∧ oa + 16 * nA ≤ 368 ∧ 104 ≤ ob ∧ ob + 16 * nB ≤ 368 ∧ 104 ≤ oc ∧
      oc + 16 * nC ≤ 368 ∧
      (oa + 16 * nA ≤ ob ∨ ob + 16 * nB ≤ oa) ∧ (oa + 16 * nA ≤ oc ∨ oc + 16 * nC ≤ oa) ∧
      (ob + 16 * nB ≤ oc ∨ oc + 16 * nC ≤ ob))
    (h1 : 1 ≤ nA) (h2 : 1 ≤ nB) (h3 : nA ≤ nC) : LMA.Pre d := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := hl
  have hn := nwW hpre
  unfold NoWrap at hn
  have e96 := toNat_add_ofNat (W m) 96 (by omega)
  have hT : word128 d.dmem LMA.T = EqTableSerial.gSpill := by
    rw [word128_congr (d := m.dmem) fun j hj =>
      (keep hpre hw (j := 3) (c := (LMA.T, 16)) rfl (by decide)) _ (in_off _ hj)]
    exact hpre.tV
  have := hpre.tAl
  pre_c (hpre.sep.kept hk) [LMA.F, hsp, hA, hnA, hB, hnB, hC, hnC]
  all_goals first | assumption | omega

end

end X86.Auto.Tests.PreCCall
