module

public import X86.Pilot.FvPHOwn

/-!
# `leanvm_fv_prove`'s guest: the pending drops from the hints' loop's blocks

`d4_ok`: `Drop4` of `n` elements at `a` pending, from its blocks owned, distinct and apart, and its elements in an
owned block apart from them (or none, at the dangling 8). `own_hs`: `HS` with nothing else pending and the two
vectors give the error path's pending drops (`Own` of `hintDrops`).
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Code X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.DropCoord (bufB szOf capOf ptrOf)
open X86.Pilot.DropKit X86.Pilot.DropCall
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem X86.Pilot.FvPOwn X86.Pilot.FvPCuts

@[expose] public section

section
variable [AllocModel]

/-- The hints' elements: `n` of 32 bytes at `a` in an owned block apart from the blocks `L`, or none at the dangling
8. -/
def ElOk (m : MachineData) (d : DataMem) (a : BitVec 64) (n : Nat) (L : List (BitVec 64 × Nat)) : Prop :=
  (∃ E, OwnF m d E ∧ E.1 = a ∧ 32 * n ≤ E.2 ∧ ∀ b ∈ L, FvPPg.DistR b E) ∨ (a = 8#64 ∧ n = 0)

variable [XHostV] {K Kn : Nat} {M : Ms} {m : MachineData}

omit [XHostV] in
/-- An owned block's byte: safe for any pending drop. -/
theorem own_safe {d : DataMem} {b : BitVec 64 × Nat} (h : OwnF m d b) {lo n i : Nat} (hi : i < b.2) :
    Safe K m lo n (b.1 + BitVec.ofNat 64 i) :=
  ⟨.inr (.inl (h.2.2.2.2.2.2 i hi)), not_inRange_of_apart h.2.2.2.2.1 h.2.2.2.1 base_nw hi⟩

/-- An owned block apart from a range of the stack window. -/
theorem own_win (hpre : Pre K Kn M m) {d : DataMem} {b : BitVec 64 × Nat} (h : OwnF m d b) {w : BitVec 64} {k : Nat}
    (h1 : (W K m).toNat ≤ w.toNat) (h2 : w.toNat + k ≤ (rspOf m).toNat + 8) (hk : 0 < k) : Apart b.1 b.2 w k :=
  FvPPg.safe_apart hpre (lo := 0) (n := 0) h.2.2.2.1 (fun _ hi => own_safe h hi)
    (fun _ _ => FvPPg.notIn_zero) h1 h2 hk fun h0 => absurd h0 h.2.2.2.2.2.1

/-- **`Drop4` of `n` elements at `a` pending**, from its blocks and elements. -/
theorem d4_ok (hpre : Pre K Kn M m) {d : MachineData} (hk : Kept m.dmem d.dmem) (hdf : d.df = false)
    (himg : ImageLoaded d) {a n : BitVec 64} (hg : Drop4.Good d.dmem a n.toNat)
    (hown : ∀ b ∈ Drop4.blks d.dmem a n.toNat, OwnF m d.dmem b)
    (hdist : (Drop4.blks d.dmem a n.toNat).Pairwise FvPPg.DistR)
    (hel : ElOk m d.dmem a n.toNat (Drop4.blks d.dmem a n.toNat)) : PdOk K m d (d4P a n) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
  have hkl := hpre.kLo
  have hkn := hpre.kN
  have hwl := hpre.wLo
  unfold frame at hkl
  have g8 := FvPNode.g8_nat hpre
  obtain ⟨ds, ja, hf, hlt, hle⟩ := FvPHd.item_le FvPG.jt4_item
  have hlab := FvPHd.lab_nat hpre.atBinary hf (by omega)
  have hjt : Drop4.jtT.toNat = ja := hlab
  have iw := hpre.imgW.find hf
  have ir := hpre.imgR.find hf
  have io := hpre.imgO.find hf
  rw [Apart, hlab] at iw ir io
  have hb := base_nw
  rw [NoWrap] at hb
  have hN : Drop4.N (vm m d (d4P a n)) = 32 * n.toNat := by unfold Drop4.N DropSeq.nM; rw [vm_rsi]; rfl
  have hP : DropSeq.pM (vm m d (d4P a n)) = a := vm_rdi _ _ _
  have hn0 : DropSeq.nM (vm m d (d4P a n)) = n.toNat := by unfold DropSeq.nM; rw [vm_rsi]; rfl
  have hB : Drop4.blkM (vm m d (d4P a n)) = Drop4.blks d.dmem a n.toNat := FvPHd.d4_blk a n
  have hK : DropSeq.K = stack + 64 := rfl
  have hW : (DropSeq.W (vm m d (d4P a n))).toNat = (rspOf m).toNat - 19664 - (stack + 64) := by
    unfold DropSeq.W; rw [vm_rsp, hK, toNat_below (by rw [g8]; omega), g8]
  have s := FvPPg.sub_win hpre hk (w := DropSeq.W (vm m d (d4P a n))) (k := DropSeq.K + 8) (by rw [hW, n4]; omega)
    (by rw [hW, hK]; omega)
  have hjm : Mapped m.dmem Drop4.jtT 128 := FvPHd.jt4_data hpre.image
  have hjnw : NoWrap Drop4.jtT 128 := by unfold NoWrap; omega
  have bW : ∀ b ∈ Drop4.blks d.dmem a n.toNat, Apart b.1 b.2 (DropSeq.W (vm m d (d4P a n))) (DropSeq.K + 8) :=
    fun b hb' => own_win hpre (hown b hb') (by rw [hW, n4]; omega) (by rw [hW, hK]; omega) (by omega)
  -- the elements' facts
  have el : Mapped d.dmem a (32 * n.toNat) ∧ NoWrap a (32 * n.toNat) ∧
      Apart a (32 * n.toNat) (DropSeq.W (vm m d (d4P a n))) (DropSeq.K + 8) ∧ Apart a (32 * n.toNat) base size ∧
      (∀ b ∈ Drop4.blks d.dmem a n.toNat, Apart b.1 b.2 a (32 * n.toNat)) ∧
      ∀ i < 32 * n.toNat, Safe K m 0 0 (a + BitVec.ofNat 64 i) := by
    rcases hel with ⟨E, hE, rfl, h32, hd⟩ | ⟨rfl, h0⟩
    · have ⟨_, _, hEm, hEnw, hEg, _, _⟩ := hE
      refine ⟨fun i hi => hEm i (by omega), hEnw.mono h32, ?_, hEg.mono h32 (Nat.le_refl _),
        fun b hb' => (hd b hb').2.mono (Nat.le_refl _) h32, fun i hi => own_safe hE (by omega)⟩
      exact (own_win hpre hE (by rw [hW, n4]; omega) (by rw [hW, hK]; omega) (by omega)).mono h32 (Nat.le_refl _)
    · rw [h0]
      refine ⟨fun i hi => absurd hi (by omega), by unfold NoWrap; decide, ?_, hpre.e8, fun b hb' => ?_,
        fun i hi => absurd hi (by omega)⟩
      · unfold Apart; rw [hW, hK]; simp only [BitVec.toNat_ofNat]; omega
      · rw [show Drop4.blks d.dmem 8#64 0 = [] by simp [Drop4.blks]] at hb'; cases hb'
  obtain ⟨eM, eN, eW, eG, eB, eS⟩ := el
  have hq : Drop4.Pre (vm m d (d4P a n)) := by
    refine ⟨⟨?_, ?_, s.2.1, s.2.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [vm_rsp, g8, hK]; omega
    · rw [vm_dmem]; exact s.1
    · rw [hP, hN, vm_dmem]; exact eM
    · rw [hP, hN]; exact eN
    · rw [hP, hN]; exact eW
    · rw [hP, hN]; exact eG
    · rw [vm_df]; exact hdf
    · intro b hb'
      rw [hB] at hb'
      obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hown b hb'
      refine ⟨h1, by rw [vm_dmem]; exact h2, by rw [vm_dmem]; exact h3, h4, h5, bW b hb', ?_⟩
      rw [hP, hN]; exact eB b hb'
    · rw [hB]; exact hdist
    · rw [hP, hn0, vm_dmem]; exact hg
    · rw [vm_dmem]; exact FvPHd.jt4_data himg
    · exact hjnw
    · intro t ht; rw [vm_dmem]; exact FvPG.jt4_words himg t ht
    · unfold Apart; rw [hW, hjt, hK]; omega
    · unfold Apart; rw [hjt]; omega
    · intro b hb'
      rw [hB] at hb'
      have hE := hown b hb'
      exact (ByteVecKit.fresh_apart hE.2.2.2.2.2.2 hE.2.2.2.1 hjm (Nat.pos_of_ne_zero hE.2.2.2.2.2.1)
        (by decide)).symm
  refine ⟨hq, fun r hr => ?_, ?_, .inl rfl, Nat.zero_le _, fun x hx i hi => ?_, fun b hb' i hi => ?_⟩
  · have : r ∈ [Reg64.rdi, .rsi] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    exact this
  · show DropSeq.K + 19656 + 16 ≤ stack + K
    unfold DropSeq.K; omega
  · rw [FvPHd.d4_foot] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact eS i hi
    rcases List.mem_cons.mp hx with rfl | hx
    · dsimp only at hi
      have e : (Drop4.jtT + BitVec.ofNat 64 i).toNat = ja + i := by
        rw [toNat_add_ofNat _ _ (by omega), hjt]
      refine ⟨.inr (.inr ⟨fun h => ?_, fun h => ?_⟩), fun h => ?_⟩
      · rw [inRange_iff (by rw [n4]; omega), e, n4] at h; omega
      · rw [inRange_iff n7, e] at h; omega
      · rw [inRange_iff hb, e] at h; omega
    · exact own_safe (hown x hx) hi
  · rw [FvPHd.d4_blk] at hb'
    exact (hown b hb').2.2.2.2.2.2 i hi

end

end

end X86.Pilot.FvPH
