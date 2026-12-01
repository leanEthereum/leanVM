module

public import X86.Pilot.WitPH287

/-!
# `Witness::prove`'s head: `eq_sums`' sums are the model's words

`sumV317`: at a call whose point reads as the instance, whose columns are the committed words' chunks of
`2 ^ n_log`, `eq_sums`' sums (`EqSums.sumV`) are `eqSumsM`'s words (by `EqSums.Agree`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Model X86.Pilot.WitPModel
open X86.Pilot.EqTableSerial (El toV)

@[expose] public section

/-- **`eq_sums`' sums** at a call reading the instance and the committed chunks. -/
theorem sumV317 [XHostV] {m1 : MachineData} {sh : Shape} {inst : List V} {cm : List (BitVec 64)} {cnum : Nat}
    (hn : EqSums.nOf m1 = inst.length) (hrv : ∀ k < inst.length, EqSums.rV m1 k = elOf (inst.getD k 0))
    (hcN : EqSums.cN m1 = cnum) (hcm : cm.length / 2 ^ sh.nLog = cnum)
    (hcl : ∀ t < cnum, EqSums.colL m1 t = 2 ^ sh.nLog)
    (hcw : ∀ t < cnum, ∀ j < 2 ^ sh.nLog, EqSums.colW m1 t j = cm.getD (t * 2 ^ sh.nLog + j) 0) :
    ∀ t < cnum, EqSums.sumV m1 t = (eqSumsM sh cm inst).getD t 0 := by
  intro t ht
  have hlen : (eqSumsM sh cm inst).length = cnum := by simp [eqSumsM, hcm]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact ht), Option.getD_some]
  simp only [eqSumsM, List.getElem_map, List.getElem_range]
  rw [sumV_eq, hn, hcN, hcm]
  have A : EqSums.Agree (insF inst.length (EqSums.rV m1) cnum (EqSums.colL m1) (EqSums.colW m1))
      (insF inst.length (fun k => elOf (inst.getD k 0)) cnum (fun _ => 2 ^ sh.nLog)
        (fun t j => cm.getD (t * 2 ^ sh.nLog + j) 0)) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun t ht => ?_, fun t j ht hj => ?_, fun j e hj he => ?_,
      fun h hh => ?_⟩
    · have ht' : t < cnum := by simpa [EqSums.Ins.nz, insF] using ht
      exact hcl t ht'
    · have ht' : t < cnum := by simpa [EqSums.Ins.nz, insF] using ht
      have hj' : j < 2 ^ sh.nLog := by
        have := hcl t ht'
        simp only [insF] at hj
        omega
      exact hcw t ht' j hj'
    · simp only [insF]
      rw [EqTab.eqTab_congr (lbF inst.length) (fun i hi => hrv i (by unfold lbF at hi; omega)) j]
    · simp only [insF]
      rw [EqTab.eqTab_congr (nhF inst.length) (fun i hi => hrv (i + lbF inst.length)
        (by unfold nhF lbF at hi; unfold lbF; omega)) h]
  exact congrArg (NC39Model.xv _) (funext fun b => EqSums.Agree.slotV_eq A b t)

end

end X86.Pilot.WitPHead
