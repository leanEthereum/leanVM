module

public import X86.Pilot.FvPXCongr
public import X86.Pilot.FvPNodePre3
public import X86.Pilot.FvPHdCall

/-!
# `leanvm_fv_prove`: the node's read ranges apart from its writes

At the node's call (`AtCall` after 1480's `NIn`): a frame range below 11792 (`ro_frame`) and a heap range apart from
the raw blocks (`ro_heap`) are apart from every range the node writes; no image byte is in one (`img_wr`). A part of
a heap range is one (`hr_off`, `sr_off`).
-/

namespace X86.Pilot.FvPX

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPCuts
open X86.Pilot.FvPOwn X86.Pilot.FvPNode

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- A part of a heap range is one. -/
theorem hr_off {d' : DataMem} {a : BitVec 64 × Nat} (h : HR m d' a) {o k : Nat} (hk : o + k ≤ a.2) :
    HR m d' (a.1 + BitVec.ofNat 64 o, k) := by
  have hnw := h.nw
  unfold NoWrap at hnw
  by_cases h0 : k = 0
  · subst h0
    exact ⟨fun t ht => by omega, by unfold NoWrap; have := (a.1 + BitVec.ofNat 64 o).isLt; omega,
      fun i hi => by omega, fun h' => absurd rfl h'⟩
  · have ht : (a.1 + BitVec.ofNat 64 o).toNat = a.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    refine ⟨h.fr.sub hk, by unfold NoWrap; dsimp only; omega,
      fun i hi => by rw [← add_ofNat_add]; exact h.map _ (by omega), fun _ => ?_⟩
    have := h.reg (by omega)
    unfold Apart at this ⊢
    dsimp only
    rw [ht]
    omega

omit [AllocModel] in
/-- A part of a range apart from `b` is. -/
theorem sr_off {a b : BitVec 64 × Nat} (h : SR a b) (hnw : NoWrap a.1 a.2) {o k : Nat} (hk : o + k ≤ a.2) :
    SR (a.1 + BitVec.ofNat 64 o, k) b := fun h1 h2 => by
  dsimp only at h1
  unfold NoWrap at hnw
  have ht : (a.1 + BitVec.ofNat 64 o).toNat = a.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have := h (by omega) h2
  unfold Apart at this ⊢
  dsimp only
  rw [ht]
  omega

end

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

/-- The node's window as numbers. -/
theorem wn_nat (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) :
    (MallocKit.W Kn mn).toNat = (rspOf m).toNat - 19664 - (stack + Kn) := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have h8 := g8_nat hpre
  unfold MallocKit.W
  rw [ha.rsp, toNat_below (by rw [h8]; omega), h8]

/-- A range of the window below the return address is in the writable ranges. -/
theorem win_any (hpre : Pre K Kn M m) {a q : BitVec 64} {n : Nat} (h1 : (MallocKit.W K m).toNat ≤ a.toNat)
    (h2 : a.toNat + n ≤ (rspOf m).toNat) (hq : InRange a n q) : InAny (wrL K m) q := by
  obtain ⟨n1, n2, n3, n4, -⟩ := nums hpre
  refine ⟨(MallocKit.W K m, stack + K), by simp [wrL], ?_⟩
  rw [inRange_iff (by omega)] at hq
  dsimp only
  rw [inRange_iff (by rw [n4]; omega), n4]
  omega

/-- An image byte is data memory at the entry. -/
theorem img_data (hpre : Pre K Kn M m) {q : BitVec 64} (hq : ImgByte q) : (m.dmem.get? q).isSome := by
  obtain ⟨l, ds, a, hf, hin⟩ := hq
  have hd := DataTree.All.find hpre.image hf
  have e : q = (Labels.label l).toBitVec + BitVec.ofNat 64 (q - (Labels.label l).toBitVec).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  rw [e]
  exact SOCImg.DirsAt.mapped hd _ hin

variable {d : DataMem} {mn : MachineData} {c : CompiledV} {r : InputW}

/-- **No image byte in a range the node writes.** -/
theorem img_wr (hpre : Pre K Kn M m) (ha : AtCall m d mn) (hn : NIn m d c r) :
    ImgApart (NodeAggDefs.wrL Kn mn) := by
  intro q hq ⟨w, hw, hin⟩
  rw [wrL_eq ha] at hw
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hW := wn_nat hpre ha
  have hwin : ∀ {a : BitVec 64} {n : Nat}, (MallocKit.W K m).toNat ≤ a.toNat → a.toNat + n ≤ (rspOf m).toNat →
      InRange a n q → False := fun h1 h2 h3 => hpre.imgSep q hq (win_any hpre h1 h2 h3)
  have hfresh : ∀ b ∈ hpL m d, InRange b.1 b.2 q → False := fun b hb hin' => by
    have e : q = b.1 + BitVec.ofNat 64 (q - b.1).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
    have h0 := hn.nf.fresh b hb _ hin'
    rw [← e] at h0
    have := img_data hpre hq
    rw [h0] at this
    exact absurd this (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hwin (by rw [fa_nat hpre (by omega)]; omega) (by rw [fa_nat hpre (by omega)]; omega) hin
  · exact hwin (by rw [hW]; omega) (by rw [hW]; omega) hin
  · exact hwin (by rw [fa_nat hpre (by omega)]; omega) (by rw [fa_nat hpre (by omega)]; omega) hin
  · exact hfresh _ (by simp [hpL]) hin
  · exact hfresh _ (by simp [hpL]) hin
  · exact hpre.imgSep q hq ⟨(base, size), by simp [wrL], hin⟩

/-- **A frame range below 11792** is apart from every range the node writes. -/
theorem ro_frame (hpre : Pre K Kn M m) (ha : AtCall m d mn) (hn : NIn m d c r) {o n : Nat} (h1 : 16 ≤ o)
    (h2 : o + n ≤ 11792) (h3 : 0 < n) : ∀ w ∈ NodeAggDefs.wrL Kn mn, SR (fa m o, n) w := by
  rw [wrL_eq ha]
  intro w hw
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hW := wn_nat hpre ha
  have hXr := hp_hr ha.kept hn _ (show blkR d (fa m 144) 2468 ∈ hpL m d by simp [hpL])
  have hSr := hp_hr ha.kept hn _ (show blkR d (fa m 168) 7804 ∈ hpL m d by simp [hpL])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact sr_ff hpre (by omega) (by omega) (by omega)
  · exact fun _ _ => by unfold Apart; dsimp only; rw [hW, fa_nat hpre (by omega)]; omega
  · exact sr_ff hpre (by omega) (by omega) (by omega)
  · exact (hXr.sr (fr_map hpre (by omega) h3)).symm
  · exact (hSr.sr (fr_map hpre (by omega) h3)).symm
  · exact fr_g hpre (by omega) h3

/-- **A heap range apart from the raw blocks** is apart from every range the node writes. -/
theorem ro_heap (hpre : Pre K Kn M m) (ha : AtCall m d mn) {x : BitVec 64 × Nat} (hx : HR m mn.dmem x)
    (s1 : SR x (blkR d (fa m 144) 2468)) (s2 : SR x (blkR d (fa m 168) 7804)) :
    ∀ w ∈ NodeAggDefs.wrL Kn mn, SR x w := by
  rw [wrL_eq ha]
  intro w hw
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hW := wn_nat hpre ha
  have wmap : Mapped m.dmem (MallocKit.W Kn mn) (stack + Kn + 8) :=
    (part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by rw [hW, n4]; omega) (by rw [hW, n4]; omega)).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hx.sr (fr_map hpre (by omega) (by omega))
  · exact hx.sr wmap
  · exact hx.sr (fr_map hpre (by omega) (by omega))
  · exact s1
  · exact s2
  · exact hx.srg

end

end

end X86.Pilot.FvPX
