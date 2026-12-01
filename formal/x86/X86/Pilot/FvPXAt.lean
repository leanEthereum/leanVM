module

public import X86.Pilot.FvPXSep

/-!
# `leanvm_fv_prove`: the decoded data at the node's call

**`nodeX : NodeX M K Kn`**: between 1480 and the node's call only frame bytes outside the program change, so the guest,
the children's proofs and the raw signers' elements read through fresh bytes as at 1480 (`progV_congr`,
`proofOf_congr`, `els_eq`); their footprints are read-only ranges of the node's (`ro_frame`, `ro_heap`); the image is
loaded and apart from the node's writes (`img_wr`).
-/

namespace X86.Pilot.FvPX

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPCuts
open X86.Pilot.FvPOwn X86.Pilot.FvPNode

@[expose] public section

section
variable [AllocModel] {m : MachineData} {d d' : DataMem}

/-- **A vector's elements in a fresh block** read as before. -/
theorem els_eq (hf : FrS m d d') {v : BitVec 64} {e : Nat} {α : Type} {xs : List α} {f : α → List UInt8}
    (hv : VecOf (fun d a s => bytesAt d a e = f s) e d v xs) (hb : Fr m (blkR d v e).1 (blkR d v e).2) :
    (List.range (lenAt d v)).map (fun j => bytesAt d' (ptrAt d v + BitVec.ofNat 64 (e * j)) e) = xs.map f := by
  obtain ⟨hvv, hl, hel⟩ := hv
  have hle := hvv.le
  refine List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  have hj : j < xs.length := by simpa using h2
  have hj' : j < lenAt d v := by rw [hl]; exact hj
  have hc : capAt d v ≠ 0 := by omega
  simp only [blkR, blkAt, hc, ↓reduceIte] at hb
  rw [← hel j hj]
  unfold bytesAt
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  have hjt : e * j + t < capAt d v * e := by
    have : e * (j + 1) ≤ e * capAt d v := Nat.mul_le_mul_left e (by omega)
    rw [Nat.mul_succ] at this; rw [Nat.mul_comm (capAt _ _)]; omega
  rw [← add_ofNat_add, hf.same _ (hb _ hjt)]

omit [AllocModel] in
theorem proofOf_of {o : BitVec 64} {p : ProofV} (h : ProofAt d o p) : proofOf d o = p := by
  obtain ⟨h1, h2⟩ := h
  unfold proofOf
  rw [h1, h2]

omit [AllocModel] in
theorem add112 (p : BitVec 64) : p + 104#64 + BitVec.ofNat 64 8 = p + 112#64 := by
  rw [BitVec.add_assoc]; rfl

end

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms}

/-- **The decoded data at the node's call.** -/
theorem nodeX : NodeX M K Kn := by
  intro m d mn c r hpre ha hk hfr hc hi hn hx
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hf := frs hpre ha
  have hkn : Kept m.dmem mn.dmem := hk.trans ha.kept
  have hg : NodeAggDefs.gP mn = fa m 6152 := ha.rsi
  have hfoot := hx.foot
  -- The ranges past the program's head and the proofs' records: heap ranges apart from the node's writes.
  have hT : ∀ b ∈ (guestFoot d.dmem (fa m 6152)).tail ++ proofsFoot d.dmem (fa m 120), NodeAggDefs.RoOk Kn mn b := by
    intro b hb
    obtain ⟨hnw, hreg, hraw, hby⟩ := hfoot b hb
    have hhr : HR m mn.dmem b := ⟨fun t ht => (hby t ht).2, hnw,
      fun t ht => by rw [hf.same _ (hby t ht).2]; exact (hby t ht).1, fun _ => hreg⟩
    exact ⟨hhr.map, hnw, ro_heap hpre ha hhr (hraw _ (by simp)) (hraw _ (by simp))⟩
  -- The guest.
  have agG : AgL d.dmem mn.dmem (guestFoot d.dmem (fa m 6152)) := by
    intro x hxm
    have e : guestFoot d.dmem (fa m 6152) = (fa m 6152, 160) :: (guestFoot d.dmem (fa m 6152)).tail := rfl
    rw [e] at hxm
    rcases List.mem_cons.mp hxm with rfl | hxm
    · exact fun t ht => fr_keep hpre ha (o := 6152) (n := 160) (by omega) (by omega) (by omega) t ht
    · exact fun t ht => hf.same _ ((hfoot x (List.mem_append_left _ hxm)).2.2.2 t ht).2
  obtain ⟨pg, gf⟩ := progV_congr M.F agG
  have hguest : progV M.F mn.dmem (NodeAggDefs.gP mn) = guestOfC c := by rw [hg, pg]; exact hx.guest
  -- The children.
  have vC := hn.ch.1
  have hnc : NodeAggDefs.nCh mn = lenAt d.dmem (fa m 120) := by
    unfold NodeAggDefs.nCh lenAt; rw [ha.rcx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have hA : ∀ i, NodeAggDefs.chA mn i = ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) := fun i => by
    unfold NodeAggDefs.chA NodeAggDefs.chP; rw [ha.rdx]
  have agP : ∀ i < lenAt d.dmem (fa m 120),
      AgL d.dmem mn.dmem (proofFoot d.dmem (ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) + 112#64)) := by
    intro i hi x hxm
    have e : proofFoot d.dmem (ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) + 112#64) =
        (ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) + 112#64, 48) ::
          (proofFoot d.dmem (ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) + 112#64)).tail := rfl
    rw [e] at hxm
    rcases List.mem_cons.mp hxm with rfl | hxm
    · exact fun t ht => hf.same _ (((kid_fr vC hn.nf hi).sub (o := 112) (k := 48) (by omega)) t ht)
    · exact fun t ht => hf.same _ ((hfoot x (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hxm⟩))).2.2.2 t ht).2
  -- The children's records: heap ranges apart from the raw blocks.
  obtain ⟨-, -, -, -, sCX, sCS, -, -⟩ := hp_split hn.nf.sep
  have hC : HR m mn.dmem (blkR d.dmem (fa m 120) 160) := hp_hr ha.kept hn _ (by simp [hpL])
  have hc' := hC.sub (el_sub vC)
  have hRec : ∀ i < lenAt d.dmem (fa m 120),
      NodeAggDefs.RoOk Kn mn (ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) + 112#64, 48) := fun i hi => by
    have k1 : 160 * i + 160 ≤ (ptrAt d.dmem (fa m 120), 160 * lenAt d.dmem (fa m 120)).2 := by
      dsimp only; rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 160 hi
    have h1 := hr_off hc' k1
    have h2 := hr_off h1 (o := 112) (k := 48) (by omega)
    have s1 := sr_off (sr_off (sCX.sub (el_sub vC)) hc'.nw k1) h1.nw (o := 112) (k := 48) (by omega)
    have s2 := sr_off (sr_off (sCS.sub (el_sub vC)) hc'.nw k1) h1.nw (o := 112) (k := 48) (by omega)
    exact ⟨h2.map, h2.nw, ro_heap hpre ha h2 s1 s2⟩
  -- The raw signers.
  have hX : blkR d.dmem (fa m 144) 2468 ∈ hpL m d.dmem := by simp [hpL]
  have hS : blkR d.dmem (fa m 168) 7804 ∈ hpL m d.dmem := by simp [hpL]
  have hfr' : SameOutside m.dmem mn.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none) := fun q hq =>
    (ha.wr q fun hw => hq (.inl (wr_in hpre hw))).trans (hfr q hq)
  refine ⟨⟨FvPHd.img_at hpre hfr', hpre.atBinary, hx.lab, img_wr hpre ha hn, ?_, ?_⟩, hguest, ?_, ?_, ?_, ?_, ?_⟩
  · -- The guest's footprint.
    intro x hxm
    rw [hg, gf] at hxm
    have e : guestFoot d.dmem (fa m 6152) = (fa m 6152, 160) :: (guestFoot d.dmem (fa m 6152)).tail := rfl
    rw [e] at hxm
    rcases List.mem_cons.mp hxm with rfl | hxm
    · obtain ⟨h1, h2⟩ := frm hpre hkn (o := 6152) (n := 160) (by omega) (by omega)
      exact ⟨h1, h2, ro_frame hpre ha hn (by omega) (by omega) (by omega)⟩
    · exact hT x (List.mem_append_left _ hxm)
  · -- The proofs' footprints.
    intro i hi x hxm
    rw [hnc] at hi
    rw [hA, (proofOf_congr (agP i hi)).2] at hxm
    have e : proofFoot d.dmem (ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) + 112#64) =
        (ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) + 112#64, 48) ::
          (proofFoot d.dmem (ptrAt d.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) + 112#64)).tail := rfl
    rw [e] at hxm
    rcases List.mem_cons.mp hxm with rfl | hxm
    · exact hRec i hi
    · exact hT x (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hxm⟩))
  · -- The stacked words.
    have h := congrArg Guest.table hguest
    unfold progV at h
    unfold NodeAggDefs.tblWords NodeAggDefs.nTbl NodeAggDefs.tblP
    unfold lenAt ptrAt at h
    rw [add120, add112] at h
    exact h
  · -- The instructions' count.
    have h := congrArg (fun g : Guest => g.ops.length) hguest
    simp only [progV, guestOfC, List.length_map, List.length_range] at h
    exact h
  · -- The children's proofs.
    obtain ⟨-, hl, hel⟩ := hn.ch
    refine List.ext_getElem (by simp [hnc, hl]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_range]
    have hi : i < lenAt d.dmem (fa m 120) := by rw [← hnc]; simpa using h1
    have hi' : i < r.children.length := by rw [← hl]; exact hi
    rw [hA, (proofOf_congr (agP i hi)).1]
    obtain ⟨-, -, -, -, -, -, -, -, hp⟩ := hel i hi'
    exact proofOf_of hp
  · -- The leanXMSS elements.
    unfold NodeAggDefs.rawEls
    rw [show NodeAggDefs.rxH mn = fa m 400 from ha.r8, ha.hx.2.1, ha.hx.2.2]
    exact els_eq hf hx.xEl (hn.nf.fresh _ hX)
  · -- The leanSPHINCS elements.
    unfold NodeAggDefs.rawEls
    rw [show NodeAggDefs.rsH mn = fa m 432 from ha.r9, ha.hs.2.1, ha.hs.2.2]
    exact els_eq hf hx.sEl (hn.nf.fresh _ hS)

end

end

end X86.Pilot.FvPX
