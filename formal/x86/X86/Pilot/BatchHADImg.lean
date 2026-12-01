module

public import X86.Pilot.BatchHAD
public import X86.Pilot.SdCall
public import X86.Pilot.SdImage

/-!
# The batching's values from the image

`imgVals`: in a loaded image, the streams' names are `bc_sumcheck_msgs` and `bc_star_hint`, and `hash_from_state` of
the label from the zero state (`ADDefs.labH`) is the label's Keccak-256 (`SdModel.final_eq_keccak256L`); with the
count's model `g_pow`'s value (`cnt`, a fact about the record), that is `BatchHAD.ImgVals`.
-/

namespace X86.Pilot.BatchHAD

open X86 X86.Model X86.Code X86.Pilot.ADCallees
open X86.Pilot.ADModel (ofW)
open X86.Pilot.NodeAggModel
open X86.Model.Aggregation.Deferred (msgsName starName label)

@[expose] public section

section
variable [XHostV]

theorem names {m : MachineData} (h : ImageLoaded m) : ADDefs.nmB m = msgsName ∧ ADDefs.nsB m = starName := by
  refine ⟨?_, ?_⟩
  · have hb : BytesAt m.dmem ADDefs.nmA msgsName :=
      X86.Loaded.bytesAt h (l := ".Lanon.d31108ae2da0") (by decide +kernel)
    show bytesOf m.dmem ADDefs.nmA 16 = msgsName
    rw [show (16 : Nat) = msgsName.length by decide +kernel]
    exact KeccakF.bytesOf_of_bytesAt hb
  · have hb : BytesAt m.dmem ADDefs.nsA starName :=
      X86.Loaded.bytesAt h (l := ".Lanon.8e5de037a2a8") (by decide +kernel)
    show bytesOf m.dmem ADDefs.nsA 12 = starName
    rw [show (12 : Nat) = starName.length by decide +kernel]
    exact KeccakF.bytesOf_of_bytesAt hb

theorem labLanes {m : MachineData} (h : ImageLoaded m) (j : Nat) :
    ADDefs.labH m j = (Keccak.lane (X86.Pilot.HasherModel.keccak256L label) j).toBitVec := by
  have hz : BytesAt m.dmem ADDefs.ivA (List.replicate 200 0) := X86.Loaded.bytesAt h SdImage.zb
  have hl : BytesAt m.dmem ADDefs.labA label :=
    X86.Loaded.bytesAt h (l := ".Lanon.d1cc003f66e9") (by decide +kernel)
  have h31 : label.length = 31 := by decide +kernel
  have hmap : Mapped m.dmem ADDefs.labA 31 := fun i hi => by
    rw [hl i (by rw [h31]; exact hi)]
    rfl
  have hst : HashFromState.stOf
      { m with regs := ((m.regs.set64 .rsi ADDefs.labA).set64 .rdx 31#64).set64 .rcx ADDefs.ivA } = ADDefs.ivA := by
    unfold HashFromState.stOf
    rw [X86.Sym.get64_set64_self]
  have hda : HashFromState.dataOf
      { m with regs := ((m.regs.set64 .rsi ADDefs.labA).set64 .rdx 31#64).set64 .rcx ADDefs.ivA } = ADDefs.labA := by
    unfold HashFromState.dataOf
    rw [X86.Sym.get64_set64_ne _ _ (by decide), X86.Sym.get64_set64_ne _ _ (by decide), X86.Sym.get64_set64_self]
  have hle : HashFromState.lenOf
      { m with regs := ((m.regs.set64 .rsi ADDefs.labA).set64 .rdx 31#64).set64 .rcx ADDefs.ivA } = 31 := by
    unfold HashFromState.lenOf
    rw [X86.Sym.get64_set64_ne _ _ (by decide), X86.Sym.get64_set64_self]
    rfl
  unfold ADDefs.labH
  rw [SdModel.final_eq_keccak256L (fun j hj => by rw [hst]; exact Sd.zeroW hz hj) (by rw [hda, hle]; exact hmap),
    hda, hle]
  show (Keccak.lane (X86.Pilot.HasherModel.keccak256L (bytesOf m.dmem ADDefs.labA 31)) j).toBitVec = _
  rw [← h31, KeccakF.bytesOf_of_bytesAt hl]

/-- **The batching's values from the image**, the count's model being `g_pow`'s value. -/
theorem imgVals {F : Fns} {m : MachineData} (h : ImageLoaded m)
    (hc : ∀ n < 2 ^ 32, ofW (ADDefs.gpowAt m n) = F.count n) : ImgVals F m :=
  ⟨hc, fun j _ => labLanes h j, (names h).1, (names h).2⟩

end

end

end X86.Pilot.BatchHAD
