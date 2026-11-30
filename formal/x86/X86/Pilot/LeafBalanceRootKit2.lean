module

public import X86.Pilot.LeafBalanceRootKit

/-!
# `prove_balance`: a tree's root, `Pop` through a call and `field::mul`'s table

`popKeep`: `Pop` through a walk and a callee writing only the call's return slot and below the frame. `tbl_at`:
`G_SPILL` at every cut, read only (`Pre.gs`); `fmPre`: `field::mul`'s precondition at a call from the body.
-/

namespace X86.Pilot.LeafBalanceRoot

open X86 X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.StackOpenModel
open X86.Pilot.LeafBalanceModel X86.Pilot.LeafBalanceDefs X86.Pilot.LeafBalanceCuts X86.Pilot.LeafBalanceCongr
open X86.Pilot.LeafBalanceLayer
open X86.Pilot.StackOpenDefs (at' psOf PsBytes esAt vecE)

@[expose] public section

section
variable [XHost] [AllocModel] {C : LeafBalanceModel.Callees} {I : In} {K : Nat} {m : MachineData}

/-- The bytes below the frame's base: the return slot and what callees write. -/
def Low (m : MachineData) (q : BitVec 64) : Prop := InRange (Stack K m).1 (Stack K m).2 q ∧ q.toNat < (B m).toNat

theorem fw_low (hpre : Pre C I K m) (hK : 32 ≤ K) {q : BitVec 64} (h : FW m [(0, 24, 32)] q) : Low (K := K) m q := by
  refine ⟨fwF_stack hpre hK (by decide) h, ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := h
  obtain ⟨e0, eB⟩ := b0_toNat hpre hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  simp only [] at h2
  omega

/-- Frame words are not below the frame's base. -/
theorem low_words (hpre : Pre C I K m) {ws : List (Nat × BitVec 64)} (hws : ∀ p ∈ ws, p.1 + 8 ≤ 2400) :
    ∀ p ∈ ws, ∀ i < 8, ¬Low (K := K) m (B m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
  intro p hp i hi hx
  have h := hx.2
  rw [b_add, fa_toNat hpre (by have := hws p hp; omega)] at h
  omega

/-- **`Pop` through writes below the frame's base**, the data memory kept. -/
theorem popKeep (hpre : Pre C I K m) {al : List V} {be : V} {t : Nat} {st st1 : MachineState}
    (h : Pop C I K m al be t st) (hf : SameOutside st.data.dmem st1.data.dmem (Low (K := K) m))
    (hk : Kept st.data.dmem st1.data.dmem) (hrsp : rspOf st1.data = B m) (hrbp : reg st1.data .rbp = reg st.data .rbp)
    (hdf : st1.data.df = st.data.df) : Pop C I K m al be t st1 ∧
      ptrAt st1.data.dmem (topE st1.data.dmem m t) = ptrAt st.data.dmem (topE st.data.dmem m t) ∧
      topE st1.data.dmem m t = topE st.data.dmem m t := by
  have hbd := h.bd
  have ht := h.lt
  have hF : ∀ o w, o + w ≤ 2400 → Ag st.data.dmem st1.data.dmem (fa m o) w := fun o w hw q hq => hf q fun hx => by
    rw [inF_iff hpre hw] at hq
    have := hx.2
    omega
  have fw : ∀ o, o + 8 ≤ 2400 → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho => by
    have := (hF o 8 ho).word (o := 0) (by decide); rwa [at_zero] at this
  have hown : Own K m st.data.dmem (treeBlks st.data.dmem (fa m 2080) ++ levsBlks st.data.dmem m ++
      [blkR st.data.dmem (topE st.data.dmem m t) 16]) := h.own
  have hag := Own.ag h.own hf (fun q hq => .inl hq.1) (LeafBalanceStepKit.stack_ok hpre).1 hpre.psN
  have hl : LiveK st.data.dmem st1.data.dmem := LiveK.of_eq (live_eq hf fun i hi hx =>
    LeafBalanceStepKit.stack_notBase hpre hx.1 (inRange_add base_nw hi))
  have hlB := liveB hl h.own hag
  obtain ⟨hb1, hL1, hT1, hO1, hX1, hps1⟩ := LeafBalanceRoot.levKeep hpre hbd h.lvs h.tr hown (W := Low (K := K) m)
    (fun q hq => hq.1) (bw_sv hpre (X := Low (K := K) m) fun q hq => hq.2)
    (bw_fix hpre (X := Low (K := K) m) fun q hq => hq.2)
    (fun q hq => by
      have := hq.2
      rw [inF_iff hpre (by decide), inF_iff hpre (by decide)]
      omega) hf hk hrsp hrbp hdf
  have e0 : word st1.data.dmem (fa m (1728 + 24 * t)) = word st.data.dmem (fa m (1728 + 24 * t)) := fw _ (by omega)
  have e8 : ptrAt st1.data.dmem (fa m (1728 + 24 * t)) = ptrAt st.data.dmem (fa m (1728 + 24 * t)) := by
    unfold ptrAt; rw [fa_add]; exact fw _ (by omega)
  have e16 : lenAt st1.data.dmem (fa m (1728 + 24 * t)) = lenAt st.data.dmem (fa m (1728 + 24 * t)) := by
    unfold lenAt; rw [fa_add, fw _ (by omega)]
  have ec : capAt st1.data.dmem (fa m (1728 + 24 * t)) = capAt st.data.dmem (fa m (1728 + 24 * t)) := by
    unfold capAt; rw [e0]
  have hTE : topE st1.data.dmem m t = topE st.data.dmem m t := by unfold topE; rw [e8, e16]
  -- the top's header, in the levels' block
  have hmem : blkR st.data.dmem (fa m (1728 + 24 * t)) 48 ∈ popBlks st.data.dmem m t :=
    List.mem_append_left _ (List.mem_append_right _ (mem_levs ht (mem_lev_blk _ _)))
  have hagT : Ag st.data.dmem st1.data.dmem (topE st.data.dmem m t) 48 := by
    have := hag _ hmem
    simp only [blkR, blkAt_eq] at this
    exact this.sub (o := 48 * lenAt st.data.dmem (fa m (1728 + 24 * t))) (by have := h.cap; omega)
  have t0 : word st1.data.dmem (topE st.data.dmem m t) = word st.data.dmem (topE st.data.dmem m t) := by
    have := hagT.word (o := 0) (by decide); rwa [at_zero] at this
  have t8 : ptrAt st1.data.dmem (topE st.data.dmem m t) = ptrAt st.data.dmem (topE st.data.dmem m t) :=
    hagT.word (o := 8) (by decide)
  have t16 : lenAt st1.data.dmem (topE st.data.dmem m t) = lenAt st.data.dmem (topE st.data.dmem m t) := by
    unfold lenAt; exact congrArg _ (hagT.word (o := 16) (by decide))
  have hvb : blkR st1.data.dmem (topE st.data.dmem m t) 16 = blkR st.data.dmem (topE st.data.dmem m t) 16 := by
    unfold blkR blkAt capAt; rw [t0, t8]
  have hmV : blkR st.data.dmem (topE st.data.dmem m t) 16 ∈ popBlks st.data.dmem m t :=
    List.mem_append_right _ (List.mem_cons_self ..)
  have hbV : Ag st.data.dmem st1.data.dmem (ptrAt st.data.dmem (topE st.data.dmem m t))
      (capAt st.data.dmem (topE st.data.dmem m t) * 16) := by
    have := hX1 _ (List.mem_cons_self ..); simpa only [blkR, blkAt_eq] using this
  obtain ⟨hv, he⟩ := h.top
  refine ⟨⟨hb1, ht, ?_, hT1, hL1, fun t' ht' => ?_, ?_, by rw [e16, ec]; exact h.cap, ?_, ?_⟩, by rw [hTE, t8], hTE⟩
  · rw [e16, hTE, t0, t8]
    exact h.ws.keep hf (low_words hpre fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
  · rw [fw _ (by omega), fw _ (by omega)]; exact h.roots t' ht'
  · rw [hTE]
    refine ⟨vecAt_move hv (by decide) t0 t8 (Nat.le_of_eq t16) (liveV hlB hmV (by decide)) hbV
      fun hc => (hv.own hc).2.2.2.2.2, ?_⟩
    rw [vecE_move hv t8 t16 (by rw [Nat.mul_comm]; exact hbV)]; exact he
  · unfold popBlks; rw [hTE, hvb]; exact hO1
  · unfold CT0; rw [hps1]; exact h.cont

/-- A byte of `field::mul`'s table, read only. -/
theorem tbl_rd (hpre : Pre C I K m) {q : BitVec 64} (hq : InRange FieldMul.tableAddr 16 q) : Rd K m q := by
  have := hpre.gs.2 _ (by unfold InRange at hq; exact hq)
  exact (LeafBalanceFree.at_off (p := FieldMul.tableAddr) (q := q)) ▸ this

/-- **`G_SPILL` at every cut**, as at the entry. -/
theorem tbl_at (hpre : Pre C I K m) {st : MachineState} (hbd : Body K m st) :
    Mapped st.data.dmem FieldMul.tableAddr 16 ∧ word128 st.data.dmem FieldMul.tableAddr = gS := by
  obtain ⟨hM, hG⟩ := ImageFacts.fieldMul_table hpre.img
  have hR : ∀ i < 16, Rd K m (FieldMul.tableAddr + BitVec.ofNat 64 i) := fun i hi => hpre.gs.2 i hi
  have hn : ∀ i < 16, ¬Wr K m (FieldMul.tableAddr + BitVec.ofNat 64 i) := fun i hi hw => by
    obtain ⟨h1, h2, h3, h4, h5, -, h7⟩ := hR i hi
    rcases hw with hw | hw | hw | hw | hw | hw
    · exact h4 hw
    · exact h2 hw
    · exact h3 hw
    · rw [hw] at h1; exact absurd h1 (by decide)
    · exact h5 hw
    · exact h7 hw
  exact ⟨fun i hi => hbd.ko _ (hR i hi).2.2.2.2.2.2 (hR i hi).1, by rw [hbd.fr.word128 hn, hG]; rfl⟩

/-- **`field::mul`'s precondition** at a call from the frame's base. -/
theorem fmPre (hpre : Pre C I K m) (hK : 32 ≤ K) {st : MachineState} (hbd : Body K m st) {d1 : MachineData}
    (hk1 : Kept st.data.dmem d1.dmem) (hs1 : (rspOf d1).toNat = (B m).toNat - 8) : FieldMul.Pre d1 := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := geo hpre
  obtain ⟨sM, sN⟩ := stack_part hpre hbd (b := rspOf d1) (n := 8) (by rw [hs1, g4]; omega) (by rw [hs1, g4, g5]; omega)
  have tN := hpre.gs.1
  refine ⟨(tbl_at hpre hbd).1.of_kept hk1, tN, hpre.gsA, sM.of_kept hk1, sN, ?_⟩
  refine apart_of_out tN (by decide) (by decide) fun i hi h => (tbl_rd hpre h).2.1 ?_
  rw [inStack_iff hpre, g4, g5, X86.Sym.toNat_add_ofNat _ _ (by unfold NoWrap at sN; omega), hs1]
  omega

end

end

end X86.Pilot.LeafBalanceRoot
