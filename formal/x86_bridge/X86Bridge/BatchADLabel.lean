module

public import X86Bridge.BatchADPost
public import X86.Pilot.SdModel
public import X86.Pilot.ImageFacts

/-!
# `aggregate_deferred_claims`' label lanes from the loaded image

`ADDefs.labH m` is `hash_from_state` over the 31 bytes at `labA` from the state at `ivA`. The image holds
`batchingLabel` (`"leanvm/recursion-aggregation/v1"`) at `labA` and 200 zero bytes at `ivA` (`lab_bytes`,
`iv_bytes`), so `labH m` is Keccak-256 of the label (`SdModel.final_eq_keccak256L`): `label_of_image` is `InAt`'s
`label` field, from the precondition's `ImageLoaded` (`inAt_of_pre_img`).
-/

@[expose] public section

namespace X86Bridge.BatchAD

open X86 X86.Pilot
open LeanVM.Parameters
open LeanVM.Node (batchingLabel)

section
variable {hHost : XHost}

/-- The image's bytes at `labA`: the batching label. -/
theorem lab_bytes {m : MachineData} (himg : X86.Code.ImageLoaded m) : BytesAt m.dmem ADDefs.labA batchingLabel :=
  Loaded.bytesAt himg (by decide +kernel)

/-- The image's bytes at `ivA`: the zero state. -/
theorem iv_bytes {m : MachineData} (himg : X86.Code.ImageLoaded m) :
    BytesAt m.dmem ADDefs.ivA (List.replicate 200 0) :=
  Loaded.bytesAt himg (by decide +kernel)

/-- **The label's lanes**: `labH m` is Keccak-256 of `batchingLabel`, over the loaded image. -/
theorem labH_eq {m : MachineData} (himg : X86.Code.ImageLoaded m) (j : Nat) :
    ADDefs.labH m j = (X86.Model.Keccak.lane (HasherModel.keccak256L batchingLabel) j).toBitVec := by
  have hl := lab_bytes himg
  have hv := iv_bytes himg
  let d : MachineData := { m with regs := ((m.regs.set64 .rsi ADDefs.labA).set64 .rdx 31#64).set64 .rcx ADDefs.ivA }
  have hD : HashFromState.dataOf d = ADDefs.labA := by
    unfold HashFromState.dataOf
    rw [Sym.get64_set64_ne _ _ (by decide), Sym.get64_set64_ne _ _ (by decide), Sym.get64_set64_self]
  have hN : HashFromState.lenOf d = 31 := by
    unfold HashFromState.lenOf
    rw [Sym.get64_set64_ne _ _ (by decide), Sym.get64_set64_self]
    rfl
  have hS : HashFromState.stOf d = ADDefs.ivA := by
    unfold HashFromState.stOf
    rw [Sym.get64_set64_self]
  have hz : ∀ i < 25, word d.dmem (HashFromState.stOf d + BitVec.ofNat 64 (8 * i)) = 0 := by
    intro i hi
    rw [hS]
    have hb : BytesAt m.dmem (ADDefs.ivA + BitVec.ofNat 64 (8 * i)) (List.replicate 8 0) := fun k hk => by
      rw [List.length_replicate] at hk
      have := hv (8 * i + k) (by rw [List.length_replicate]; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
      rw [this, List.getElem_replicate, List.getElem_replicate]
    exact (ImageFacts.word_of_bytesAt hb (by decide)).trans (by decide)
  have hlen : batchingLabel.length = 31 := by decide +kernel
  have hm : Mapped d.dmem (HashFromState.dataOf d) (HashFromState.lenOf d) := by
    rw [hD, hN, ← hlen]
    exact Mapped.of_bytesAt hl
  unfold ADDefs.labH
  show (X86.Model.Keccak.lane (HashFromState.final d) j).toBitVec = _
  rw [SdModel.final_eq_keccak256L hz hm, hD, hN]
  rw [← hlen]
  exact congrArg (fun s => (X86.Model.Keccak.lane (HasherModel.keccak256L s) j).toBitVec)
    (KeccakF.bytesOf_of_bytesAt hl)

/-- **`InAt`'s `label` field** from the loaded image. -/
theorem label_of_image {m : MachineData} (himg : X86.Code.ImageLoaded m) :
    ∀ j < 4, (ADDefs.inOf m).h j =
      (X86.Model.Keccak.lane (HasherModel.keccak256L batchingLabel) j).toBitVec := by
  intro j _
  unfold ADDefs.inOf
  dsimp only
  exact labH_eq himg j

/-- **`InAt` from the precondition**, the label's lanes from its loaded image: what remains is what the caller states
of the children, the table and the sums. -/
theorem inAt_of_pre_img {hA : AllocModel} {Ks Kc : Nat} {m : MachineData} (hpre : ADDefs.Pre Ks Kc m)
    {table : Array K} {children : List LeanVM.Node.ChildClaims} {sums : List (Array E)}
    (hc : ChildrenAt (ADDefs.inOf m) children) (hs : table.size = (ADDefs.inOf m).nW)
    (htw : ∀ j < (ADDefs.inOf m).nW, table.getD j 0 = BF64.ofBitVec ((ADDefs.inOf m).tw j))
    (hsu : ARel (sums.foldl (· ++ ·) #[]) (ADDefs.inOf m).sums) : InAt (ADDefs.inOf m) table children sums :=
  inAt_of_pre hpre hc (label_of_image hpre.img) hs htw hsu

end

end X86Bridge.BatchAD

end
