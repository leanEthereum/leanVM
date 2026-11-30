module

public import X86.Pilot.FvPNodePre2

/-!
# `leanvm_fv_prove`: the node's precondition

`nodePre`: at the node's entry (`AtCall`) after 1480's facts (`NIn`: the program, the children, the signers, the heap
blocks) and what the call needs past them (`NodeXAt`), `NodeAggDefs.Pre` holds, the node's input is the model's and its
guest `guestOfC`. `NodeX`: that 1480's facts with `NXd` give `NodeXAt` at the call (to be proved).
-/

namespace X86.Pilot.FvPNode

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees X86.Pilot.NodeAggModel
open X86.Pilot.NodeAggCallees X86.Pilot.NodeAggKit X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPMem
open X86.Pilot.FvPCuts X86.Pilot.FvPOwn

@[expose] public section

section
variable [XHost] [AllocModel] {K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- 1480's facts the node's precondition reads. -/
structure NIn (m : MachineData) (d : DataMem) (c : CompiledV) (r : InputW) : Prop where
  pg : ProgAt d (fa m 6152) (progOf c)
  ch : VecOf ChildAt 160 d (fa m 120) r.children
  x : VecOf SignerAt 2468 d (fa m 144) r.xmss
  s : VecOf SignerAt 7804 d (fa m 168) r.sphincs
  nf : NF m d

/-- **The decoded data at the node's call** (to be proved): from 1480's facts (`NIn`, `NXd`) and the frame, the call's
`NodeXAt`. -/
def NodeX (M : Ms) (K Kn : Nat) : Prop :=
  ∀ (m d mn : MachineData) (c : CompiledV) (r : InputW), Pre K Kn M m → AtCall m d.dmem mn → Kept m.dmem d.dmem →
    SameOutside m.dmem d.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none) →
    compiledOf (guestOf m) = some c → decodeW (inputOf m) = some r → NIn m d.dmem c r → NXd M m d c r →
    NodeXAt M Kn mn c r

omit [XHost] in
theorem vT_of {d : DataMem} {v : ProgV} (h : ProgAt d (fa m 6152) v) : VecAt d (fa m 6256) 8 := by
  have := h.1; rwa [show fa m 6152 + 104#64 = fa m 6256 from fa_add m 6152 104] at this

omit [XHost] in
/-- **Every block of `hpL` a heap range** at the node's entry. -/
theorem hp_hr {d d' : DataMem} (hk : Kept d d') {c : CompiledV} {r : InputW} (hn : NIn m d c r) :
    ∀ b ∈ hpL m d, HR m d' b := by
  intro b hb
  have hfr := hn.nf.fresh b hb
  simp only [hpL, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range, List.not_mem_nil,
    or_false] at hb
  rcases hb with ((rfl | rfl) | ⟨i, hi, hb⟩) | (rfl | rfl)
  · exact hr_of (vT_of hn.pg) hfr hk
  · exact hr_of hn.ch.1 hfr hk
  · have hi' : i < r.children.length := by rw [← hn.ch.2.1]; exact hi
    obtain ⟨v0, -, v1, -, -, -, v2, -⟩ := hn.ch.2.2 i hi'
    rcases hb with rfl | rfl | rfl
    · exact hr_of v0 hfr hk
    · exact hr_of v1 hfr hk
    · exact hr_of v2 hfr hk
  · exact hr_of hn.x.1 hfr hk
  · exact hr_of hn.s.1 hfr hk

/-- The walk's writes are within the stack below the return address. -/
theorem wr_in (hpre : Pre K Kn M m) {q : BitVec 64} (h : Wr m q) : InAny (wrL K m) q := by
  obtain ⟨n1, n2, n3, n4, n5, -⟩ := nums hpre
  have := wr_nat hpre h
  have hk := hpre.kLo
  unfold frame at hk
  refine ⟨(MallocKit.W K m, stack + K), by simp [wrL], ?_⟩
  dsimp only
  rw [inRange_iff (by rw [n4]; omega), n4]
  omega

/-- **The node's precondition** at its entry, and its input the model's. -/
theorem nodePre (hpre : Pre K Kn M m) (hKc : 1424 + Kc ≤ Kn) {d : DataMem} {mn : MachineData} (ha : AtCall m d mn)
    (hk : Kept m.dmem d) (hfr : SameOutside m.dmem d (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none))
    {c : CompiledV} {r : InputW} (hc : compiledOf (guestOf m) = some c) (hi : decodeW (inputOf m) = some r)
    (hn : NIn m d c r) (h80 : word d (fa m 80) = BitVec.ofNat 64 r.logInvRate) (hr : r.logInvRate < 2 ^ 64)
    (hXa : NodeXAt M Kn mn c r) :
    NodeAggDefs.Pre Kn Kc M.F mn ∧ NodeAggDefs.inOf mn = nodeIn (progOf c) r ∧
      progV M.F mn.dmem (NodeAggDefs.gP mn) = guestOfC c := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hal := hpre.al
  have hf := frs hpre ha
  have hkn : Kept m.dmem mn.dmem := hk.trans ha.kept
  have h8 := g8_nat hpre
  have hpg := prog_at hpre ha hn.pg
  have hch := kids_at hpre ha hn.ch hn.nf
  have hX : blkR d (fa m 144) 2468 ∈ hpL m d := by simp [hpL]
  have hS : blkR d (fa m 168) 7804 ∈ hpL m d := by simp [hpL]
  have hh120 := hdr_keep hpre ha (o := 120) (by omega) (by omega) (by omega)
  have hh144 := hdr_keep hpre ha (o := 144) (by omega) (by omega) (by omega)
  have hh168 := hdr_keep hpre ha (o := 168) (by omega) (by omega) (by omega)
  have hx := signers_at hpre ha (by omega) hn.x hh144 (hn.nf.fresh _ hX)
  have hs := signers_at hpre ha (by omega) hn.s hh168 (hn.nf.fresh _ hS)
  have hnc : NodeAggDefs.nCh mn = r.children.length := by
    unfold NodeAggDefs.nCh
    rw [ha.rcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lenAt; exact BitVec.isLt _), ← hn.ch.2.1]
  have hin : NodeAggDefs.inOf mn = nodeIn (progOf c) r :=
    inOf_eq (by rw [ha.rate, h80]) hr (by rw [show NodeAggDefs.gP mn = fa m 6152 from ha.rsi]; exact hpg) hch
      (by show reg mn .rdx = _; rw [ha.rdx, hh120.2.1]) hnc hx
      (by rw [show NodeAggDefs.rxH mn = fa m 400 from ha.r8, ha.hx.2.1, hh144.2.1])
      (by rw [show NodeAggDefs.rxH mn = fa m 400 from ha.r8, ha.hx.2.2, hh144.2.2]) hs
      (by rw [show NodeAggDefs.rsH mn = fa m 432 from ha.r9, ha.hs.2.1, hh168.2.1])
      (by rw [show NodeAggDefs.rsH mn = fa m 432 from ha.r9, ha.hs.2.2, hh168.2.2])
      hXa.table hXa.nOps hXa.proofs hXa.xEl hXa.sEl
  have hfr' : SameOutside m.dmem mn.dmem (fun q => InAny (wrL K m) q ∨ m.dmem.get? q = none) := fun q hq =>
    (ha.wr q fun hw => hq (.inl (wr_in hpre hw))).trans (hfr q hq)
  -- the ranges
  have hW : (MallocKit.W Kn mn).toNat = (rspOf m).toNat - 19664 - (stack + Kn) := by
    unfold MallocKit.W; rw [ha.rsp, toNat_below (by rw [h8]; omega), h8]
  have wmap : Mapped m.dmem (MallocKit.W Kn mn) (stack + Kn + 8) :=
    (part_ok hpre.stk.wMap hpre.stk.wNw (Kept.refl _) (by rw [hW, n4]; omega) (by rw [hW, n4]; omega)).1
  have vT := vT_of hn.pg
  have vC := hn.ch.1
  obtain ⟨sTC, sCB, sTX, sTS, sCX, sCS, sepCB, sXS⟩ := hp_split hn.nf.sep
  have hT : HR m mn.dmem (blkR d (fa m 6256) 8) := hp_hr ha.kept hn _ (by simp [hpL])
  have hC : HR m mn.dmem (blkR d (fa m 120) 160) := hp_hr ha.kept hn _ (by simp [hpL])
  have ht := hT.sub (el_sub vT)
  have hc' := hC.sub (el_sub vC)
  have hXr := hp_hr ha.kept hn _ hX
  have hSr := hp_hr ha.kept hn _ hS
  have hCB : ∀ b ∈ (List.range (lenAt d (fa m 120))).flatMap (fun i =>
      [blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i)) 64,
        blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) + 24#64) 64,
        blkR d (ptrAt d (fa m 120) + BitVec.ofNat 64 (160 * i) + 88#64) 16]), HR m mn.dmem b := fun b hb =>
    hp_hr ha.kept hn b (List.mem_append_left _ (List.mem_append_right _ hb))
  have swf : ∀ o n, o + n ≤ 19663 → SR (MallocKit.W Kn mn, stack + Kn + 8) (fa m o, n) := fun o n h _ _ => by
    unfold Apart; dsimp only; rw [hW, fa_nat hpre (by omega)]; omega
  have frameK : ∀ o n, 400 ≤ o → o + n ≤ 6312 → 0 < n → ∀ w ∈ [(fa m 11792, 232),
      (MallocKit.W Kn mn, stack + Kn + 8), (fa m 0, 16), blkR d (fa m 144) 2468, blkR d (fa m 168) 7804,
      (base, size)], SR (fa m o, n) w := by
    intro o n h1 h2 h3 w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact sr_ff hpre (by omega) (by omega) (by omega)
    · exact (swf o n (by omega)).symm
    · exact sr_ff hpre (by omega) (by omega) (by omega)
    · exact (hXr.sr (fr_map hpre (by omega) h3)).symm
    · exact (hSr.sr (fr_map hpre (by omega) h3)).symm
    · exact fr_g hpre (by omega) h3
  have heapK : ∀ x, HR m mn.dmem x → SR x (blkR d (fa m 144) 2468) → SR x (blkR d (fa m 168) 7804) →
      ∀ w ∈ [(fa m 11792, 232), (MallocKit.W Kn mn, stack + Kn + 8), (fa m 0, 16), blkR d (fa m 144) 2468,
      blkR d (fa m 168) 7804, (base, size)], SR x w := by
    intro x hx s1 s2 w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hx.sr (fr_map hpre (by omega) (by omega))
    · exact hx.sr wmap
    · exact hx.sr (fr_map hpre (by omega) (by omega))
    · exact s1
    · exact s2
    · exact hx.srg
  have hA : ∀ i, NodeAggDefs.chA mn i = ptrAt mn.dmem (fa m 120) + BitVec.ofNat 64 (160 * i) := fun i => by
    unfold NodeAggDefs.chA NodeAggDefs.chP; rw [ha.rdx, hh120.2.1]
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ha.df⟩, ?_, hKc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, names_at hpre hfr', ha.df, ?_,
    fok_at hpre hfr', hXa.x, by rw [hin, hXa.guest]; exact ok_of hc hi hpre.ok⟩, hin, hXa.guest⟩
  · rw [ha.rsp, h8]; omega
  · exact (part_ok hpre.stk.wMap hpre.stk.wNw hkn (by rw [hW, n4]; omega) (by rw [hW, n4]; omega)).1
  · unfold NoWrap; rw [hW]; omega
  · unfold Apart; rw [hW]; rw [n4] at n9; omega
  · rw [ha.rsp, h8]; omega
  · rw [ha.rsp, ← fa0, BitVec.sub_add_cancel]
    exact frm hpre hkn (by omega) (by omega)
  · rw [ha.rsp, h8]; omega
  · rw [show NodeAggDefs.outOf mn = fa m 11792 from ha.rdi]
    exact frm hpre hkn (by omega) (by omega)
  · -- wSep
    rw [wrL_eq ha]
    refine .cons (fun y hy => ?_) (.cons (fun y hy => ?_) (.cons (fun y hy => ?_) (.cons (fun y hy => ?_)
      (.cons (fun y hy => ?_) (.cons (fun _ h => nomatch h) .nil)))))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact (swf 11792 232 (by omega)).symm
      · exact sr_ff hpre (by omega) (by omega) (by omega)
      · exact (hXr.sr (fr_map hpre (by omega) (by omega))).symm
      · exact (hSr.sr (fr_map hpre (by omega) (by omega))).symm
      · exact fr_g hpre (by omega) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact swf 0 16 (by omega)
      · exact (hXr.sr wmap).symm
      · exact (hSr.sr wmap).symm
      · intro _ _; unfold Apart; dsimp only; rw [hW]; rw [n4] at n9; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact (hXr.sr (fr_map hpre (by omega) (by omega))).symm
      · exact (hSr.sr (fr_map hpre (by omega) (by omega))).symm
      · exact fr_g hpre (by omega) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact sXS
      · exact hXr.srg
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [hy]; exact hSr.srg
  · -- roMap
    rw [roL_eq hpre ha vC hn.nf]
    intro x hx
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx
    · exact frm hpre hkn (by omega) (by omega)
    · exact ⟨ht.map, ht.nw⟩
    · exact ⟨hc'.map, hc'.nw⟩
    · exact frm hpre hkn (by omega) (by omega)
    · exact frm hpre hkn (by omega) (by omega)
    · exact ⟨(hCB _ hx).map, (hCB _ hx).nw⟩
  · -- roSep
    rw [roL_eq hpre ha vC hn.nf, wrL_eq ha]
    intro x hx w hw
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl | rfl) | hx
    · exact frameK 6152 160 (by omega) (by omega) (by omega) w hw
    · exact heapK _ ht (sTX.sub (el_sub vT)) (sTS.sub (el_sub vT)) w hw
    · exact heapK _ hc' (sCX.sub (el_sub vC)) (sCS.sub (el_sub vC)) w hw
    · exact frameK 400 24 (by omega) (by omega) (by omega) w hw
    · exact frameK 432 24 (by omega) (by omega) (by omega) w hw
    · exact heapK _ (hCB _ hx) (sCB _ hx).2.2.1 (sCB _ hx).2.2.2 w hw
  · -- roAll
    rw [roL_eq hpre ha vC hn.nf]
    unfold ADCallees.Sep
    rw [List.pairwise_append]
    refine ⟨.cons (fun y hy => ?_) (.cons (fun y hy => ?_) (.cons (fun y hy => ?_) (.cons (fun y hy => ?_)
      (.cons (fun _ h => nomatch h) .nil)))), sepCB, fun a ha' b hb => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact (ht.sr (fr_map hpre (by omega) (by omega))).symm
      · exact (hc'.sr (fr_map hpre (by omega) (by omega))).symm
      · exact sr_ff hpre (by omega) (by omega) (by omega)
      · exact sr_ff hpre (by omega) (by omega) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact ((sTC.sub (el_sub vT)).symm.sub (el_sub vC)).symm
      · exact ht.sr (fr_map hpre (by omega) (by omega))
      · exact ht.sr (fr_map hpre (by omega) (by omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hc'.sr (fr_map hpre (by omega) (by omega))
      · exact hc'.sr (fr_map hpre (by omega) (by omega))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rw [hy]; exact sr_ff hpre (by omega) (by omega) (by omega)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl | rfl | rfl | rfl
      · exact ((hCB b hb).sr (fr_map hpre (by omega) (by omega))).symm
      · exact (sCB b hb).1.sub (el_sub vT)
      · exact (sCB b hb).2.1.sub (el_sub vC)
      · exact ((hCB b hb).sr (fr_map hpre (by omega) (by omega))).symm
      · exact ((hCB b hb).sr (fr_map hpre (by omega) (by omega))).symm
  · -- tags
    intro i hi'
    rw [hnc] at hi'
    obtain ⟨-, -, -, -, -, htg, -, -⟩ := hch.2.2 i hi'
    rw [hA]; exact htg
  · -- vecs
    have hap : ∀ {v : BitVec 64} {e : Nat} (o : Nat), blkR d v e ∈ hpL m d → 0 < e → o + 24 ≤ 19663 →
        capAt d v ≠ 0 → Apart (ptrAt d v) (capAt d v * e) (fa m o) 24 := fun {v e} o hb he ho h0 => by
      have h := (hp_hr ha.kept hn _ hb).sr (fr_map hpre (o := o) (n := 24) (by omega) (by omega))
      have h' := h (by simp only [blkR, blkAt, h0, ↓reduceIte]; exact Nat.mul_ne_zero h0 (by omega))
        (by show 24 ≠ 0; omega)
      simp only [blkR, blkAt, h0, ↓reduceIte] at h'
      exact h'
    refine ⟨?_, ?_, fun i hi' => ?_⟩
    · show VecAt mn.dmem (reg mn .r8) 2468
      rw [ha.r8]
      exact vec_move hn.x.1 ha.hx ha.kept (fun _ => by rw [hf.live]) (hap 400 hX (by decide) (by omega))
    · show VecAt mn.dmem (reg mn .r9) 7804
      rw [ha.r9]
      exact vec_move hn.s.1 ha.hs ha.kept (fun _ => by rw [hf.live]) (hap 432 hS (by decide) (by omega))
    · rw [hnc] at hi'
      obtain ⟨v0, -, v1, -, -, -, v2, -⟩ := hch.2.2 i hi'
      rw [hA]
      exact ⟨v0, v1, v2⟩
  · -- pow2
    rw [hin]
    have e2 : NodeAggDefs.nTbl mn = (progOf c).nTable := by
      have := hpg.2.1
      unfold lenAt at this
      rw [add120] at this
      unfold NodeAggDefs.nTbl NodeAggDefs.gP
      rw [ha.rsi]
      exact this
    rw [e2]
    exact pow2 hc r

end

end

end X86.Pilot.FvPNode
