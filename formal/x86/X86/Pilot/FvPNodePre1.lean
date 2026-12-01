module

public import X86.Pilot.FvPNodeSep

/-!
# `leanvm_fv_prove`: the node's entry

`AtCall m d mn`: the node's entry `mn` after 1480's memory `d` (RSP 8 below the frame, the arguments, the walk's
writes `Wr` in the return slot, the scratch at 272 and the raw headers at 400, the raw headers copied from 144 and
168, the rate at RSP + 8). From it: only frame bytes changed (`frs`), the frame's other bytes as at 1480 (`fr_keep`),
the program (`prog_at`), the children and signers as the node reads them (`kids_at`, `signers_at`), the node's
ranges as 1480's (`roL_eq`, `wrL_eq`).
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.NodeAggKit X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

/-- The walk's writes before the call: the return slot and the stack argument, the scratch at 272, the raw headers at
400. -/
def Wr (m : MachineData) (q : BitVec 64) : Prop :=
  InRange (G m - 8#64) 16 q ∨ InRange (fa m 272) 56 q ∨ InRange (fa m 400) 56 q

/-- **The node's entry** after 1480's memory `d`. -/
structure AtCall [AllocModel] (m : MachineData) (d : DataMem) (mn : MachineData) : Prop where
  rsp : rspOf mn = G m - 8#64
  rdi : reg mn .rdi = fa m 11792
  rsi : reg mn .rsi = fa m 6152
  rdx : reg mn .rdx = ptrAt d (fa m 120)
  rcx : reg mn .rcx = BitVec.ofNat 64 (lenAt d (fa m 120))
  r8 : reg mn .r8 = fa m 400
  r9 : reg mn .r9 = fa m 432
  df : mn.df = false
  wr : SameOutside d mn.dmem (Wr m)
  kept : Kept d mn.dmem
  rate : word mn.dmem (rspOf mn + 8#64) = word d (fa m 80)
  hx : HdrEq d (fa m 144) mn.dmem (fa m 400)
  hs : HdrEq d (fa m 168) mn.dmem (fa m 432)

section
variable [XHostV] [AllocModel] {K Kn : Nat} {M : Ms} {m : MachineData}

theorem g8_nat (hpre : Pre K Kn M m) : (G m - 8#64).toNat = (rspOf m).toNat - 19664 := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  rw [BitVec.toNat_sub, n5]; simp only [BitVec.toNat_ofNat]; omega

/-- The walk's writes as numbers. -/
theorem wr_nat (hpre : Pre K Kn M m) {q : BitVec 64} (h : Wr m q) :
    (rspOf m).toNat - 19664 ≤ q.toNat ∧ q.toNat < (rspOf m).toNat - 19656 + 456 := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have h8 := g8_nat hpre
  have f1 := fa_nat hpre (o := 272) (by omega)
  have f2 := fa_nat hpre (o := 400) (by omega)
  rcases h with h | h | h
  · rw [inRange_iff (by rw [h8]; omega), h8] at h; omega
  · rw [inRange_iff (by rw [f1]; omega), f1] at h; omega
  · rw [inRange_iff (by rw [f2]; omega), f2] at h; omega

theorem wr_data (hpre : Pre K Kn M m) {q : BitVec 64} (h : Wr m q) : (m.dmem.get? q).isSome := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have := wr_nat hpre h
  have hk := hpre.kLo
  unfold frame at hk
  exact win_data hpre (by rw [n4]; omega)

/-- **Only frame bytes changed.** -/
theorem frs (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) : FrS m d mn.dmem := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hk := hpre.kLo
  unfold frame at hk
  refine ⟨fun q hq => ha.wr q fun hw => ?_, fun q => congrFun (live_congr fun i hi => ha.wr _ fun hw => ?_) q,
    ha.kept⟩
  · have := wr_data hpre hw; rw [hq] at this; cases this
  · have := wr_nat hpre hw
    rw [toNat_add_ofNat _ _ (by omega)] at this
    omega

/-- **A frame byte the walk does not write.** -/
theorem fr_keep (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) {o n : Nat}
    (h1 : 8 ≤ o) (h2 : o + n ≤ 19656) (h3 : o + n ≤ 272 ∨ 328 ≤ o ∧ o + n ≤ 400 ∨ 456 ≤ o) :
    ∀ t < n, mn.dmem.get? (fa m o + BitVec.ofNat 64 t) = d.get? (fa m o + BitVec.ofNat 64 t) := by
  intro t ht
  refine ha.wr _ fun hw => ?_
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have := wr_nat hpre hw
  have hf := fa_nat hpre (o := o) (by omega)
  have h8 := g8_nat hpre
  have f1 := fa_nat hpre (o := 272) (by omega)
  have f2 := fa_nat hpre (o := 400) (by omega)
  rw [toNat_add_ofNat _ _ (by omega), hf] at this
  rcases hw with h | h | h
  · rw [inRange_iff (by rw [h8]; omega), h8, toNat_add_ofNat _ _ (by omega), hf] at h; omega
  · rw [inRange_iff (by rw [f1]; omega), f1, toNat_add_ofNat _ _ (by omega), hf] at h; omega
  · rw [inRange_iff (by rw [f2]; omega), f2, toNat_add_ofNat _ _ (by omega), hf] at h; omega

/-- A frame word the walk does not write. -/
theorem fw_keep (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) {o : Nat}
    (h1 : 8 ≤ o) (h2 : o + 8 ≤ 19656) (h3 : o + 8 ≤ 272 ∨ 328 ≤ o ∧ o + 8 ≤ 400 ∨ 456 ≤ o) :
    word mn.dmem (fa m o) = word d (fa m o) :=
  word_congr fun t ht => fr_keep hpre ha h1 h2 h3 t ht

omit [XHostV] [AllocModel] in
theorem fa_add (m : MachineData) (o j : Nat) : fa m o + BitVec.ofNat 64 j = fa m (o + j) := by
  unfold fa; rw [add_ofNat_add]

/-- A frame header the walk does not write. -/
theorem hdr_keep (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) {o : Nat}
    (h1 : 8 ≤ o) (h2 : o + 24 ≤ 19656) (h3 : o + 24 ≤ 272 ∨ 328 ≤ o ∧ o + 24 ≤ 400 ∨ 456 ≤ o) :
    HdrEq d (fa m o) mn.dmem (fa m o) := by
  refine ⟨fw_keep hpre ha h1 (by omega) (by omega), ?_, ?_⟩
  · unfold ptrAt; rw [fa_add, fw_keep hpre ha (by omega) (by omega) (by omega)]
  · unfold lenAt; rw [fa_add, fw_keep hpre ha (by omega) (by omega) (by omega)]

omit [XHostV] [AllocModel] in
theorem fa0 (m : MachineData) : fa m 0 = G m := BitVec.add_zero _

/-- **The program** as at 1480. -/
theorem prog_at (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) {v : ProgV}
    (h : ProgAt d (fa m 6152) v) : ProgAt mn.dmem (fa m 6152) v := by
  obtain ⟨hv, hl, hb⟩ := h
  have hf := frs hpre ha
  have e1 : fa m 6152 + 104#64 = fa m 6256 := fa_add m 6152 104
  have e2 : fa m 6152 + 128#64 = fa m 6280 := fa_add m 6152 128
  unfold ProgAt
  rw [e1] at hv hl ⊢
  rw [e2] at hb ⊢
  have hh := hdr_keep hpre ha (o := 6256) (by omega) (by omega) (by omega)
  refine ⟨hv.keep hh.1 hh.2.1 hh.2.2 hf.live hf.kept, hh.2.2.trans hl, ?_⟩
  rw [← hb]
  unfold bytesAt
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  rw [fr_keep hpre ha (o := 6280) (n := 32) (by omega) (by omega) (by omega) t ht]

omit [XHostV] in
/-- A child's bytes at 1480 were not data memory at the entry. -/
theorem kid_fr {d : DataMem} (hv : VecAt d (fa m 120) 160) (hnf : NF m d) {i : Nat} (hi : i < lenAt d (fa m 120)) :
    Fr m (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i)) 160 := by
  have hle := hv.le
  have hc : capAt d (fa m 120) ≠ 0 := by omega
  have hC : blkR d (fa m 120) 160 ∈ hpL m d := by simp [hpL]
  have hf := hnf.fresh _ hC
  simp only [blkR, blkAt, hc, ↓reduceIte] at hf
  exact Fr.sub hf (by rw [Nat.mul_comm (capAt _ _)]; exact Nat.le_trans (by omega) (Nat.mul_le_mul_left 160 hle))

omit [XHostV] [AllocModel] in
/-- A child's block is one of `hpL`'s. -/
theorem kid_mem {d : DataMem} {i : Nat} (hi : i < lenAt d (fa m 120)) :
    blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i)) 64 ∈ hpL m d ∧
      blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) + 24#64) 64 ∈ hpL m d ∧
      blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) + 88#64) 16 ∈ hpL m d := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩))

/-- **The children** as the node reads them. -/
theorem kids_at (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn)
    {cs : List (ClaimsW × ProofW)} (hch : VecOf ChildAt 160 d (fa m 120) cs) (hnf : NF m d) :
    VecOf ChildN 160 mn.dmem (fa m 120) cs := by
  have hf := frs hpre ha
  have hh := hdr_keep hpre ha (o := 120) (by omega) (by omega) (by omega)
  obtain ⟨hv, hl, he⟩ := hch
  refine ⟨hv.keep hh.1 hh.2.1 hh.2.2 hf.live hf.kept, hh.2.2.trans hl, fun j hj => ?_⟩
  rw [hh.2.1]
  have hj' : j < lenAt d (fa m 120) := by rw [hl]; exact hj
  obtain ⟨b1, b2, b3⟩ := kid_mem hj'
  exact childN_fr hf (childN_of (he j hj)) (kid_fr hv hnf hj') (hnf.fresh _ b1) (hnf.fresh _ b2) (hnf.fresh _ b3)

/-- **A signers' vector** as the node reads it. -/
theorem signers_at (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) {v : BitVec 64}
    {e : Nat} (he : 64 ≤ e) {ss : List (List UInt8 × List UInt8 × List UInt8)} (hs : VecOf SignerAt e d v ss)
    (hh : HdrEq d v mn.dmem v) (hb : Fr m (blkR d v e).1 (blkR d v e).2) : VecOf SignerAt e mn.dmem v ss := by
  have hf := frs hpre ha
  obtain ⟨hv, hl, hel⟩ := hs
  refine ⟨hv.keep hh.1 hh.2.1 hh.2.2 hf.live hf.kept, hh.2.2.trans hl, fun j hj => ?_⟩
  rw [hh.2.1]
  have hle := hv.le
  have hcap := hv.capOk
  have hj' : j < lenAt d v := by rw [hl]; exact hj
  have hc : capAt d v ≠ 0 := by omega
  simp only [blkR, blkAt, hc, ↓reduceIte] at hb
  have h1 := hel j hj
  unfold SignerAt at h1 ⊢
  rw [← h1]
  unfold bytesAt
  refine List.map_congr_left fun t ht => ?_
  rw [List.mem_range] at ht
  have hjt : e * j + t < capAt d v * e := by
    have : e * (j + 1) ≤ e * capAt d v := Nat.mul_le_mul_left e (by omega)
    rw [Nat.mul_succ] at this; rw [Nat.mul_comm (capAt _ _)]; omega
  rw [← add_ofNat_add, hf.same _ (hb _ hjt)]

/-- **The node's read-only ranges** as 1480's. -/
theorem roL_eq (hpre : Pre K Kn M m) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn)
    (hv : VecAt d (fa m 120) 160) (hnf : NF m d) :
    NodeAggDefs.roL mn = [(fa m 6152, 160), (ptrAt d (fa m 6256), 8 * lenAt d (fa m 6256)),
      (ptrAt d (fa m 120), 160 * lenAt d (fa m 120)), (fa m 400, 24), (fa m 432, 24)] ++
      ((List.range (lenAt d (fa m 120))).flatMap fun i =>
        [blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i)) 64,
          blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) + 24#64) 64,
          blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) + 88#64) 16]) := by
  have hf := frs hpre ha
  have hg : NodeAggDefs.gP mn = fa m 6152 := ha.rsi
  have ht : NodeAggDefs.tblP mn = ptrAt d (fa m 6256) := by
    unfold NodeAggDefs.tblP ptrAt
    rw [hg, fa_add, fa_add, fw_keep hpre ha (o := 6264) (by omega) (by omega) (by omega)]
  have hn : NodeAggDefs.nTbl mn = lenAt d (fa m 6256) := by
    unfold NodeAggDefs.nTbl lenAt
    rw [hg, fa_add, fa_add, fw_keep hpre ha (o := 6272) (by omega) (by omega) (by omega)]
  have hc : NodeAggDefs.chP mn = ptrAt d (fa m 120) := ha.rdx
  have hk : NodeAggDefs.nCh mn = lenAt d (fa m 120) := by
    unfold NodeAggDefs.nCh lenAt; rw [ha.rcx, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
  have hx : NodeAggDefs.rxH mn = fa m 400 := ha.r8
  have hs : NodeAggDefs.rsH mn = fa m 432 := ha.r9
  unfold NodeAggDefs.roL
  rw [hg, ht, hn, hc, hk, hx, hs]
  rw [List.flatMap_def, List.flatMap_def]
  congr 2
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have hA : NodeAggDefs.chA mn i = ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) := by
    unfold NodeAggDefs.chA; rw [hc]
  have hfr := kid_fr hv hnf hi
  rw [hA, blkR_move (hdr_fr hf (fun t ht => hfr t (by omega))),
    blkR_move (hdr_fr hf (hfr.sub (o := 24) (by omega))), blkR_move (hdr_fr hf (hfr.sub (o := 88) (by omega)))]

omit [XHostV] in
/-- **The node's writable ranges** as 1480's. -/
theorem wrL_eq {d : DataMem} {mn : MachineData} (ha : AtCall m d mn) :
    NodeAggDefs.wrL Kn mn = [(fa m 11792, 232), (MallocKit.W Kn mn, stack + Kn + 8), (fa m 0, 16),
      blkR d (fa m 144) 2468, blkR d (fa m 168) 7804, (base, size)] := by
  have h8 : rspOf mn + 8#64 = fa m 0 := by rw [ha.rsp, fa0, BitVec.sub_add_cancel]
  unfold NodeAggDefs.wrL NodeAggDefs.rawBlks NodeAggDefs.outOf NodeAggDefs.rxH NodeAggDefs.rsH
  rw [ha.rdi, h8, ha.r8, ha.r9, blkR_move ha.hx, blkR_move ha.hs]
  rfl

end

end

end X86.Pilot.FvPNode
