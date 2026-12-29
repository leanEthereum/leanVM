module

public import ProverAsm.Contract.Prove.TablesImage
import ProverAsm.Heavy

/-!
# `TablesImageSpec` from the contract that the code's proof states

The proof of `tables` from its code states `TablesSpecI`, whose precondition lists each fact that the code uses.
`tablesPreI_of_image` gives these facts from `TablesImagePre` and the one premise about the linked addresses,
`LayoutLinked`. `tablesImageSpec_of` gives `TablesImageSpec`.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Bus.X64.LayoutTables (LayoutLinked TablesPreI TablesPostI TablesSpecI tablesRodataI fmtTemplates VcJtAt
  VcJtOwn valueColumnJtLabel valueColumnArms strRefs)

public section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {m : MachineData}

/-- `value_column`'s jump table, from the image. -/
theorem ImageRead.vcJt {areas : List (BitVec 64 × Nat)} (h : ImageRead layoutImage σ S areas m) (hS : StackOk m S) :
    VcJtAt m S ∧ VcJtOwn σ := by
  have hj : (valueColumnJtLabel, valueColumnArms) ∈ layoutImage.jumps := by decide +kernel
  have hlen : valueColumnArms.length = 39 := by decide +kernel
  have hf := mem_fixed_jump hj
  dsimp only at hf
  rw [hlen] at hf
  refine ⟨⟨⟨h.map _ hf, h.noWrap hf, (h.offStack hS hf (show 0 < 4 * 39 by decide)).2⟩, fun j hj' ↦ ?_⟩, h.notOwn hf⟩
  obtain ⟨v, hv, e⟩ := h.file.jump _ hj j (by rw [hlen]; exact hj')
  refine ⟨v, hv, ?_⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen]; exact hj'), Option.getD_some]
  exact e

omit [Host] in
/-- A byte of the first 32 bytes of `String`'s `fmt::Write` table is one of a piece that `formatImage` lists. -/
theorem strVt_piece [Kraken.Labels] {i : Nat} (hi : i < 32) :
    ∃ r ∈ formatImage.fixed, ∃ j < r.2, addrOf strWriteVtLabel + BitVec.ofNat 64 i = r.1 + BitVec.ofNat 64 j := by
  have h1 : (addrOf strWriteVtLabel + BitVec.ofNat 64 0, 8) ∈ formatImage.fixed :=
    mem_fixed_slot (s := (strWriteVtLabel, 0, stringDropLabel)) List.mem_cons_self
  have h2 : (addrOf strWriteVtLabel + BitVec.ofNat 64 8, 16) ∈ formatImage.fixed :=
    mem_fixed_part (p := (strWriteVtLabel, 8, [24, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0])) List.mem_cons_self
  have h3 : (addrOf strWriteVtLabel + BitVec.ofNat 64 24, 8) ∈ formatImage.fixed :=
    mem_fixed_slot (s := (strWriteVtLabel, 24, writeStrLabel)) (List.mem_cons_of_mem _ List.mem_cons_self)
  rcases Nat.lt_or_ge i 8 with h | h
  · exact ⟨_, h1, i, h, by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.zero_add]⟩
  rcases Nat.lt_or_ge i 24 with h' | h'
  · exact ⟨_, h2, i - 8, show i - 8 < 16 by omega, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 + (i - 8) = i by omega]⟩
  · exact ⟨_, h3, i - 24, show i - 24 < 8 by omega, by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24 + (i - 24) = i by omega]⟩

/-- The regions of `format_inner`'s constants, from the image. -/
theorem ImageRead.fmtRegions {areas : List (BitVec 64 × Nat)} (h : ImageRead formatImage σ S areas m)
    (hS : StackOk m S) (hw : NoWrap (addrOf strWriteVtLabel) 32) :
    ∀ r ∈ fmtConstRegions, BufAt m S r.1 r.2 ∧ ∀ i < r.2, ¬ σ.own (r.1 + BitVec.ofNat 64 i) := by
  intro r hr
  simp only [fmtConstRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · have hf := mem_fixed_table (I := formatImage) (t := (fmtDigitsLabel, fmtDigits)) List.mem_cons_self
    dsimp only at hf
    rw [fmtDigits_length] at hf
    exact ⟨⟨h.map _ hf, h.noWrap hf, (h.offStack hS hf (show 0 < 200 by decide)).2⟩, h.notOwn hf⟩
  · have key : ∀ i < 32, (m.dmem.get? (addrOf strWriteVtLabel + BitVec.ofNat 64 i)).isSome ∧
        ¬ σ.own (addrOf strWriteVtLabel + BitVec.ofNat 64 i) ∧
        ¬ scratchRet m S (addrOf strWriteVtLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
      obtain ⟨r, hr, j, hj, e⟩ := strVt_piece hi
      have ho := h.off r hr _ (inRange_base hj)
      rw [e]
      exact ⟨h.map r hr j hj, ho.1, ho.2.1⟩
    refine ⟨⟨fun i hi ↦ (key i hi).1, hw, ?_⟩, fun i hi ↦ (key i hi).2.1⟩
    refine apart_of_disjoint hw ?_ (show 0 < 32 by decide) (Nat.succ_pos _) fun q hq hs ↦ ?_
    · have h1 := hS.1
      have h2 := hS.2.1
      have : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
        have := (rspOf m).isLt
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      unfold NoWrap
      show (rspOf m - BitVec.ofNat 64 S).toNat + _ ≤ _
      omega
    · have e : q = addrOf strWriteVtLabel + BitVec.ofNat 64 (q - addrOf strWriteVtLabel).toNat := by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e] at hs
      exact (key _ hq).2.2 hs

/-- **What the code's proof asks at the entry of `tables`**, from the image and the linked addresses. -/
theorem tablesPreI_of_image (hL : LayoutLinked) (h : TablesImagePre rt S σ m) : TablesPreI rt S σ m := by
  obtain ⟨⟨hrt, hal, hret, hmap, hreg, hdf, hc, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩, hI, hF⟩ := h
  have hS := hrt.1
  have hft : fmtTemplates ⊆ formatImage.tables := fun t ht ↦ List.mem_cons_of_mem _ ht
  have hf0 : ∀ t ∈ fmtTemplates, 0 < t.2.length := by decide +kernel
  have hts := hF.tablesAt hS hft hf0
  have hto := hF.tables_notOwn hft
  have hrw : NoWrap (reg m .rdi) 24 := (hreg.1 _ List.mem_cons_self).1.1
  have s6 := layoutImage_rodata.2.2.2.2.2.1
  have ht0 : ∀ t ∈ tablesRodata, 0 < t.2.length := by decide +kernel
  have hk : Keccak.keccakFTables ⊆ layoutImage.tables := by
    intro t ht
    unfold layoutImage
    simp only [List.mem_append, ht, true_or, or_true]
  have hk0 : ∀ t ∈ Keccak.keccakFTables, 0 < t.2.length := by decide +kernel
  have hhead : (addrOf keccakHeadLabel, 16 * (strRefs keccakHeadNames).length) ∈ layoutImage.fixed :=
    mem_fixed_read (slice_read (t := (keccakHeadLabel, strRefs keccakHeadNames)) List.mem_cons_self)
  have hapart : ∀ {r : BitVec 64 × Nat} {a : BitVec 64} {k : Nat}, Apart r.1 r.2 a k → Apart a k r.1 r.2 :=
    fun hx ↦ hx.symm
  refine ⟨hrt, hal, hret, hmap, hreg, hdf, hc, h1, h2, fun t ht ↦ ?_, fun t ht ↦ ?_, h5, h6, h7, h8, h9, h10, h11, h12,
    fun t ht ↦ ?_, ?_, hL, hI.tablesAt hS hk hk0, hI.tables_notOwn hk, (hI.vcJt hS).1, (hI.vcJt hS).2, hF.fmtConsts,
    hF.fmtRegions hS hL.2.2.2⟩
  · exact (List.mem_append.mp ht).elim (h3 t) (hts t)
  · exact (List.mem_append.mp ht).elim (h4 t) (hto t)
  · refine (List.mem_append.mp ht).elim (fun ht ↦ ?_) fun ht ↦ ?_
    · exact hapart (hI.apartArea (mem_fixed_table (s6 ht)) (ht0 t ht) List.mem_cons_self hrw (show 0 < 24 by decide))
    · exact hapart (hF.apartArea (mem_fixed_table (hft ht)) (hf0 t ht) List.mem_cons_self hrw (show 0 < 24 by decide))
  · exact hapart (hI.apartArea hhead
        (show 0 < 16 * (strRefs keccakHeadNames).length by decide +kernel) List.mem_cons_self hrw
            (show 0 < 24 by decide))

/-- **`TablesImageSpec`** from the contract of the code's proof, for an image linked as `LayoutLinked` says. -/
theorem tablesImageSpec_of (hL : LayoutLinked) (h : TablesSpecI rt S) : TablesImageSpec rt S := fun σ m hm ↦
  h σ m (tablesPreI_of_image hL hm)

end

#guard_axioms tablesPreI_of_image
#guard_axioms tablesImageSpec_of

end ProverAsm.Contract.Prove.EntryImage
