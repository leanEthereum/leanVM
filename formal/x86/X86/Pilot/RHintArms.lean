module

public import X86.Pilot.RHintView
public import X86.Pilot.ApplyHintSpec
public import X86.Pilot.ApplyHintArmPrint
public import X86.Pilot.AHxArA
public import X86.Pilot.AHxAfDefs
public import X86.Pilot.AHxAaDefs
public import X86.Pilot.AHxCaDefs
public import X86.Pilot.AHxWit
public import X86.Pilot.AHxWhDefs
public import X86.Pilot.AHxLcDefs
public import X86.Pilot.AHxBdDefs
public import X86.Pilot.AHxInvDefs
public import X86.Pilot.AHxDgDefs
public import X86.Pilot.AHxWeDefs
public import X86.Pilot.AHxLimbDefs

/-!
# `rhintOf` reads what `apply_hint`'s arms read

`hintAt m`: the hint at RDI (`apply_hint`'s `RHint`) as `rhintOf` means it. For each tag `t`, under the arm's own
`BP.hMap` (the `RHint`'s first bytes mapped, as many as the arm reads), its kept words are the tag and the fields
`hintBP t` and `hintQ t` read, in the record's order (`armT`); an `AllocArm`'s sizes are `szAt` over `lenW` (under
`AHxAa.BP.aMap`), a name the bytes at the `String`'s pointer and length.
-/

namespace X86.Pilot.RHint

open X86 X86.Sym X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees
open X86.Pilot.ADCallees (bytesAt)

@[expose] public section

/-- The hint `apply_hint` runs (RDI), as `rhintOf` means it. -/
def hintAt (m : MachineData) : RH := rhintOf (rhView m.dmem (reg m .rdi)).1 (rhView m.dmem (reg m .rdi)).2

/-- A word's two `u32` halves. -/
theorem word_split {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) :
    (word d a).toNat = (wordN d a 4).toNat + 2 ^ 32 * (wordN d (a + BitVec.ofNat 64 4) 4).toNat := by
  rw [← u32M_wordN (fun i hi => hm i (by omega)), ← u32M_wordN (hm.shift (o := 4) (n' := 4) (by decide))]
  have h := loadInt_of_get? d a 8 (fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0) fun i hi => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm i hi)
    rw [hb]
    rfl
  have hl := natOfBytes_lt ((List.range 8).map fun i => (d.get? (a + BitVec.ofNat 64 i)).getD 0)
  simp only [List.length_map, List.length_range] at hl
  unfold word u32M
  rw [h, Option.getD_some, ofBytes_natCast, BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  simp only [← addr, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl,
    List.map_cons, List.map_nil, Nat.ofBytes, List.foldr_cons, List.foldr_nil, Nat.reduceAdd]
  omega

/-- The kept words at a known tag `t`, each field the memory's `wordN`. -/
theorem armW {m : MachineData} {t n : Nat} (ht : ApplyHint.tagOf m = t) (h16 : t < 16)
    (hm : Mapped m.dmem (reg m .rdi) n) (h4 : 4 ≤ n) (hn : ∀ f, ∀ p ∈ lay t f, p.2 + 4 ≤ n) :
    (hintAt m).1 = t :: (lay t ((wordN m.dmem (reg m .rdi + BitVec.ofNat 64 32) 4).toNat = 1)).map
      fun p => (wordN m.dmem (reg m .rdi + BitVec.ofNat 64 p.2) 4).toNat := by
  have htg : Drop4.tg m.dmem (reg m .rdi) = t := ht
  rw [hintAt, rhintOf_fstN hm h4 (htg ▸ h16) (htg ▸ hn), htg]

/-! ## The arms, by tag -/

variable {m : MachineData}

/-- `FrameAddress { offset }`: `Print.cellOf`. -/
theorem arm0 (ht : ApplyHint.tagOf m = 0) (hm : Mapped m.dmem (reg m .rdi) 8) :
    (hintAt m).1 = [0, (ApplyHint.Print.cellOf m).toNat] := by
  rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
  rfl

/-- `AllocFrames { ptr, size, end, start_inverse, tail }`: `start_inverse` the word `siLo` as two halves. -/
theorem arm1 (ht : ApplyHint.tagOf m = 1) (hm : Mapped m.dmem (reg m .rdi) 40) :
    (hintAt m).1 = [1, (AHxAr.ptW m).toNat, (AHxAr.szW m).toNat, (AHxAf.endW m).toNat,
      (wordN m.dmem (reg m .rdi + BitVec.ofNat 64 24) 4).toNat,
      (wordN m.dmem (reg m .rdi + BitVec.ofNat 64 28) 4).toNat, (AHxAf.tlW m).toNat] ∧
    (AHxAf.siLo m).toNat = (wordN m.dmem (reg m .rdi + BitVec.ofNat 64 24) 4).toNat +
      2 ^ 32 * (wordN m.dmem (reg m .rdi + BitVec.ofNat 64 28) 4).toNat := by
  refine ⟨?_, ?_⟩
  · rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
    rfl
  · rw [AHxAf.siLo, word_split (hm.shift (o := 24) (n' := 8) (by decide)), ← addr]

/-- `Alloc { ptr, size }` (arm 2) and `AllocDyn { ptr, size }` (arm 3): `AHxAr.ptW`, `szW`. -/
theorem arm2 (ht : ApplyHint.tagOf m = 2 ∨ ApplyHint.tagOf m = 3) (hm : Mapped m.dmem (reg m .rdi) 12) :
    (hintAt m).1 = [ApplyHint.tagOf m, (AHxAr.ptW m).toNat, (AHxAr.szW m).toNat] := by
  rcases ht with ht | ht <;>
  · rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide), ht]
    rfl

/-- `AllocArm { ptr, sel, sizes }`: `AHxAr.ptW`, `selW`; the sizes `szAt` below `lenW`. -/
theorem arm4 (ht : ApplyHint.tagOf m = 4) (hm : Mapped m.dmem (reg m .rdi) 40)
    (ha : Mapped m.dmem (AHxAa.spW m) (4 * (AHxAa.lenW m).toNat)) :
    (hintAt m).1 = [4, (AHxAr.ptW m).toNat, (AHxAa.selW m).toNat] ∧
      (hintAt m).2.1 = (List.range (AHxAa.lenW m).toNat).map fun K => (AHxAa.szAt m K).toNat := by
  have htg : Drop4.tg m.dmem (reg m .rdi) = 4 := ht
  refine ⟨?_, ?_⟩
  · rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
    rfl
  · rw [hintAt, rhintOf_snd (fun i hi => hm i (by omega)), htg]
    show u32s (rhView m.dmem (reg m .rdi)).2 = _
    rw [view_snd (o := 16) (e := 4) (by rw [htg]; rfl)]
    exact u32s_bytesAt _ _ _ ha

/-- `CellAddress { ptr, cell }`: `AHxCa.ptW`, `ceW`. -/
theorem arm5 (ht : ApplyHint.tagOf m = 5) (hm : Mapped m.dmem (reg m .rdi) 12) :
    (hintAt m).1 = [5, (AHxCa.ptW m).toNat, (AHxCa.ceW m).toNat] := by
  rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
  rfl

/-- `WitnessStack { name, base, len }`: `AHxWit.bsOf`, `lnOf`; the name at the `String` (pointer 24, length 32). -/
theorem arm6 (ht : ApplyHint.tagOf m = 6) (hm : Mapped m.dmem (reg m .rdi) 40) :
    (hintAt m).1 = [6, (AHxWit.bsOf m).toNat, (AHxWit.lnOf m).toNat] ∧
      (hintAt m).2.2 = bytesAt m.dmem (word m.dmem (reg m .rdi + BitVec.ofNat 64 24))
        (word m.dmem (reg m .rdi + BitVec.ofNat 64 32)).toNat := by
  have htg : Drop4.tg m.dmem (reg m .rdi) = 6 := ht
  refine ⟨?_, ?_⟩
  · rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
    rfl
  · rw [hintAt, rhintOf_snd (fun i hi => hm i (by omega)), htg]
    show (rhView m.dmem (reg m .rdi)).2 = _
    rw [view_snd (o := 16) (e := 1) (by rw [htg]; rfl), Nat.one_mul]

/-- `WitnessHeap { name, ptr, lo, len }`: `AHxWh.ptW`, `loW`, `lnW`; the name at the `String` (pointer 24, length
32). -/
theorem arm7 (ht : ApplyHint.tagOf m = 7) (hm : Mapped m.dmem (reg m .rdi) 40) :
    (hintAt m).1 = [7, (AHxWh.ptW m).toNat, (AHxWh.loW m).toNat, (AHxWh.lnW m).toNat] ∧
      (hintAt m).2.2 = bytesAt m.dmem (word m.dmem (reg m .rdi + BitVec.ofNat 64 24))
        (word m.dmem (reg m .rdi + BitVec.ofNat 64 32)).toNat := by
  have htg : Drop4.tg m.dmem (reg m .rdi) = 7 := ht
  refine ⟨?_, ?_⟩
  · rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
    rfl
  · rw [hintAt, rhintOf_snd (fun i hi => hm i (by omega)), htg]
    show (rhView m.dmem (reg m .rdi)).2 = _
    rw [view_snd (o := 16) (e := 1) (by rw [htg]; rfl), Nat.one_mul]

/-- `Log2Ceil { bits, dst, nbits, floor }`: `bits`' tag and offset `AHxLc.tgW`, `ofW`, then `dsW`, `nbW`, `flW`. -/
theorem arm8 (ht : ApplyHint.tagOf m = 8) (hm : Mapped m.dmem (reg m .rdi) 24) :
    (hintAt m).1 = [8, (AHxLc.tgW m).toNat, (AHxLc.ofW m).toNat, (AHxLc.dsW m).toNat, (AHxLc.nbW m).toNat,
      (AHxLc.flW m).toNat] := by
  rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
  rfl

/-- `BitDecompose` (arm 9) and `BitDecomposeExp` (arm 10) `{ value, bits, nbits }`: `AHxInv.valOf`, `bits`' tag and
offset `AHxBd.tagW`, `offW`, then `AHxBd.nbW`. -/
theorem arm9 (ht : ApplyHint.tagOf m = 9 ∨ ApplyHint.tagOf m = 10) (hm : Mapped m.dmem (reg m .rdi) 20) :
    (hintAt m).1 = [ApplyHint.tagOf m, (AHxInv.valOf m).toNat, (AHxBd.tagW m).toNat, (AHxBd.offW m).toNat,
      (AHxBd.nbW m).toNat] := by
  rcases ht with ht | ht <;>
  · rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide), ht]
    rfl

/-- `DigitDecomposeExp { value, dst, nbits, ndigits, digit_bits, start, start_cell }`: `AHxInv.valOf`, `dst`'s tag
and offset `AHxDg.tgW`, `ofW`, `AHxBd.nbW`, `AHxDg.ndW`, `dbW`, `stW`, `start_cell`'s flag `scT`, its cell `scW`
where set. -/
theorem arm11 (ht : ApplyHint.tagOf m = 11) (hm : Mapped m.dmem (reg m .rdi) 40) :
    (hintAt m).1 = [11, (AHxInv.valOf m).toNat, (AHxDg.tgW m).toNat, (AHxDg.ofW m).toNat, (AHxBd.nbW m).toNat,
      (AHxDg.ndW m).toNat, (AHxDg.dbW m).toNat, (AHxDg.stW m).toNat, (AHxDg.scT m).toNat] ++
      if (AHxDg.scT m).toNat = 1 then [(AHxDg.scW m).toNat] else [] := by
  rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
  show _ = _ ++ if (wordN m.dmem (reg m .rdi + BitVec.ofNat 64 32) 4).toNat = 1 then _ else _
  split
  · rename_i hf
    rw [decide_eq_true hf]
    rfl
  · rename_i hf
    rw [decide_eq_false hf]
    rfl

/-- `WindowsExp { value, dest, at, start, width, count }`: `AHxInv.valOf`, `dest`'s tag and offset `AHxWe.tgW`,
`ofW`, then `atW`, `stW`, `wdW`, `cnW`. -/
theorem arm12 (ht : ApplyHint.tagOf m = 12) (hm : Mapped m.dmem (reg m .rdi) 32) :
    (hintAt m).1 = [12, (AHxInv.valOf m).toNat, (AHxWe.tgW m).toNat, (AHxWe.ofW m).toNat, (AHxWe.atW m).toNat,
      (AHxWe.stW m).toNat, (AHxWe.wdW m).toNat, (AHxWe.cnW m).toNat] := by
  rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
  rfl

/-- `FieldLimbs { value, base, len }`: `AHxInv.valOf`, `AHxLimb.baseOf`, `lenW`. -/
theorem arm13 (ht : ApplyHint.tagOf m = 13) (hm : Mapped m.dmem (reg m .rdi) 16) :
    (hintAt m).1 = [13, (AHxInv.valOf m).toNat, (AHxLimb.baseOf m).toNat, (AHxLimb.lenW m).toNat] := by
  rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
  rfl

/-- `Inverse { value, dst }`: `AHxInv.valOf`, `dstOf`. -/
theorem arm14 (ht : ApplyHint.tagOf m = 14) (hm : Mapped m.dmem (reg m .rdi) 12) :
    (hintAt m).1 = [14, (AHxInv.valOf m).toNat, (AHxInv.dstOf m).toNat] := by
  rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
  rfl

/-- `Print { label, cell }`: `Print.cellOf`; the label at the `String` (pointer 16, length 24). -/
theorem arm15 (ht : ApplyHint.tagOf m = 15) (hm : Mapped m.dmem (reg m .rdi) 8) :
    (hintAt m).1 = [15, (ApplyHint.Print.cellOf m).toNat] ∧
      (hintAt m).2.2 = bytesAt m.dmem (word m.dmem (reg m .rdi + BitVec.ofNat 64 16))
        (word m.dmem (reg m .rdi + BitVec.ofNat 64 24)).toNat := by
  have htg : Drop4.tg m.dmem (reg m .rdi) = 15 := ht
  refine ⟨?_, ?_⟩
  · rw [armW ht (by decide) hm (by decide) (by intro f; cases f <;> decide)]
    rfl
  · rw [hintAt, rhintOf_snd (fun i hi => hm i (by omega)), htg]
    show (rhView m.dmem (reg m .rdi)).2 = _
    rw [view_snd (o := 8) (e := 1) (by rw [htg]; rfl), Nat.one_mul]

end

end X86.Pilot.RHint
