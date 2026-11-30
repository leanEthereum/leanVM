module

public import X86.Pilot.FvPHC4

/-!
# `leanvm_fv_prove`'s guest: back from a new group's `malloc` (to 274)

`ops_keepX`: the instructions' vector through a change off its header and block keeping its block's registry entry.
`vb_eq`: the pending vector's block read where it is owned. `post274`: `malloc`'s contract (the block fresh, owned,
pending; `HS.keepX`, `hs_add`) gives `A274`. `s264`: `w264` and `malloc`.
-/

namespace X86.Pilot.FvPH

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.DropCoord (bufB szOf SameB)
open X86.Pilot.NodeAggModel X86.Pilot.FvPModel X86.Pilot.FvPDefs X86.Pilot.FvPCuts X86.Pilot.FvPOwn
open X86.Pilot.FvPG (FW)
open X86.Pilot.FvPHCWalks
open X86.Code.F.Leanvm_fv_prove (code jumps)

@[expose] public section

section
variable [AllocModel] {m : MachineData}

/-- **The instructions' vector** through a change off its header and block keeping its block's registry entry. -/
theorem ops_keepX {d d' : DataMem} {v : BitVec 64} {ops : List (List Nat)} (h : OpsAt d v ops)
    {X : BitVec 64 → Prop} (hs : SameOutside d d' X) (hv : ∀ i < 24, ¬X (v + BitVec.ofNat 64 i))
    (hb : capAt d v ≠ 0 → ∀ i < capAt d v * 40, ¬X (ptrAt d v + BitVec.ofNat 64 i))
    (hl : capAt d v ≠ 0 → live d' (ptrAt d v) = live d (ptrAt d v)) : OpsAt d' v ops := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (v + BitVec.ofNat 64 o) = word d (v + BitVec.ofNat 64 o) := fun o ho =>
    hs.word fun j hj => by rw [← add_ofNat_add]; exact hv _ (by omega)
  have hc : word d' v = word d v := by simpa using hw 0 (by omega)
  have hp : ptrAt d' v = ptrAt d v := hw 8 (by omega)
  have hlen : lenAt d' v = lenAt d v := by unfold lenAt; rw [hw 16 (by omega)]
  have hcap : capAt d' v = capAt d v := by unfold capAt; rw [hc]
  refine ⟨vec_keep h.vec hc hp hlen hl fun h0 i hi => ?_, by rw [hlen]; exact h.len, fun j hj => ?_,
    by rw [hcap, hp]; exact h.al⟩
  · rw [hs _ (hb h0 i hi)]; exact (h.vec.own h0).2.2.1 i hi
  obtain ⟨o1, o2, o3⟩ := h.op j hj
  have hle := h.vec.le
  have hl' := h.len
  have hc0 : capAt d v ≠ 0 := by omega
  have hs40 : ∀ i < 40, d'.get? (ptrAt d v + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 i) =
      d.get? (ptrAt d v + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 i) := fun i hi =>
    hs _ (by rw [← add_ofNat_add]; exact hb hc0 _ (by omega))
  rw [hp]
  exact ⟨(FvPHd.opAt_keep hs40).trans o1, FvPHd.opOk_keep o2 fun i hi => hs40 i (by omega), o3⟩

/-- The pending vector's block, read where it is owned. -/
theorem vb_eq {d d' : DataMem} {cap ptr : BitVec 64} (h : ∀ b ∈ vb d cap ptr, OwnF m d' b) :
    vb d' cap ptr = vb d cap ptr := by
  unfold vb at h ⊢
  by_cases h0 : cap = 0
  · simp only [h0, ite_true]
  · simp only [h0, ite_false] at h ⊢
    have := (h _ (List.mem_singleton_self _)).2.1
    unfold szOf at this ⊢
    rw [this]
    rfl

end

section
variable [XHost] [AllocModel] {k K Kn Kc : Nat} {M : Ms} {m : MachineData}

/-- **Back from `malloc`** at 274. -/
theorem post274 (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat} {ops : List (List Nat)} {l : Nat}
    {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV} {rest2 : List UInt8}
    {st : MachineState} (hA : A264 k K m j hd ops l hs rest pc h rest2 st) {d1 : MachineData}
    (c : C264 m j hd ops l hs rest pc (h.w.getD 0 0) rest2 st d1) {st2 : MachineState}
    (hpc2 : st2.pc = Host.addrOf (k + 274)) (hsp2 : rspOf st2.data = rspOf d1 + 8#64)
    (hpost : NonNull MallocPost d1 st2.data) : A274 k K m j hd ops l hs rest pc h rest2 st.data st2 := by
  have hP := hA.p
  have hB := hP.bd
  have hk1' : Kept m.dmem d1.dmem := hB.kept.trans c.kp
  obtain ⟨⟨-, hok, hsv⟩, h0⟩ := hpost
  have e40 : (reg d1 .rdi).toNat = 40 := by rw [c.rdi]; rfl
  obtain ⟨hF, -, hadd, hfr⟩ := hok h0
  rw [e40] at hF hadd hfr
  have hfr' : SameOutside d1.dmem st2.data.dmem (fun q => InRange (reg st2.data .rax) 40 q ∨ InRange base size q ∨
      InRange (win d1) stack q) := hfr
  obtain ⟨mX, mF, hRm⟩ := malX hpre hk1' c.sp hF.2.1
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, -⟩ := nums hpre
  have hkl := hpre.kLo
  unfold frame at hkl
  have hw := win_nat hpre c.sp
  have wk : ∀ o, o + 8 ≤ 19608 → word st2.data.dmem (fa m o) = word d1.dmem (fa m o) := fun o ho =>
    hfr'.word fun j hj => by rw [FvPNode.fa_add]; exact mF _ (by omega)
  have wkN : ∀ o n, o + n ≤ 19608 → wordN st2.data.dmem (fa m o) n = wordN d1.dmem (fa m o) n := fun o n ho =>
    wordN_congr fun j hj => hfr' _ (by rw [FvPNode.fa_add]; exact mF _ (by omega))
  obtain ⟨cap, ptr, hvr, hS1⟩ := c.vec
  have hh1 := c.hl.hints
  have hX : ∀ b ∈ hbl m d1.dmem ++ vb st.data.dmem cap ptr, ∀ i < b.2,
      ¬(InRange (reg st2.data .rax) 40 (b.1 + BitVec.ofNat 64 i) ∨ InRange base size (b.1 + BitVec.ofNat 64 i) ∨
        InRange (win d1) stack (b.1 + BitVec.ofNat 64 i)) := fun b hb i hi => by
    have ho := hS1.own b hb
    rintro (hq | hq | hq)
    · exact ByteVecKit.fresh_not hF.2.1 (ho.2.2.1 i hi) hq
    · exact not_inRange_of_apart ho.2.2.2.2.1 ho.2.2.2.1 base_nw hi hq
    · rw [inRange_iff (by rw [hw]; omega), hw] at hq
      have := win_data hpre (q := b.1 + BitVec.ofNat 64 i) ⟨by rw [n4]; omega, by omega⟩
      rw [ho.2.2.2.2.2.2 i hi] at this
      cases this
  have hne : ∀ b ∈ hbl m d1.dmem ++ vb st.data.dmem cap ptr, b.1 ≠ reg st2.data .rax := fun b hb e => by
    have := (hS1.own b hb).2.1
    rw [e, hadd.was] at this
    cases this
  have hlv : ∀ b ∈ hbl m d1.dmem ++ vb st.data.dmem cap ptr, live st2.data.dmem b.1 = live d1.dmem b.1 :=
    fun b hb => hadd.keep b.1 (hne b hb)
  obtain ⟨hS2, hh2, hbl2⟩ := HS.keepX hS1 hh1 hfr' hX hlv (wk 480 (by decide)) (wk 488 (by decide))
    (wk 6384 (by decide)) (wk 6392 (by decide)) (wk 6400 (by decide))
  have hR : OwnF m st2.data.dmem (reg st2.data .rax, 40) := ⟨h0, hadd.new, hF.2.2.1, hF.1, hF.2.2.2, by omega, hRm⟩
  have hS3 := hs_add hS2 hR (fun b hb i hi hin => by
      rw [hbl2] at hb
      obtain ⟨j', hj', e⟩ := ByteVecKit.of_inRange hin
      have := (hS1.own b hb).2.2.1 j' hj'
      rw [← e, hF.2.1 i hi] at this
      cases this)
    (fun b hb => by rw [hbl2] at hb; exact hne b hb)
  have hvb : vb st2.data.dmem cap ptr = vb st.data.dmem cap ptr :=
    vb_eq fun b hb => hS2.own b (List.mem_append_right _ hb)
  have hk2 : Kept m.dmem st2.data.dmem := hk1'.trans hsv.2.1
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, c.sp]; exact BitVec.sub_add_cancel _ _
  have g := FvPG.g16_nat hpre
  have hl264 : ∀ p ∈ lim264, 8 ≤ p.2.1 ∧ p.2.2 ≤ 19624 := by decide
  have hB2 := FvPG.bodyX' hB st2.pc hsp2' (hsv.2.2.trans c.df) (c.fw.trans hfr') (fun q hq => by
    rcases hq with ⟨p, hp, a, b⟩ | hq
    · have := hl264 p hp
      exact FvPG.win_q hpre (by omega) (by omega)
    · exact mX q hq) hk2
  obtain ⟨hwd, h112, h104⟩ := c.hl.hd
  have hd2 : HdAt m st2.data.dmem hd := by
    refine ⟨hwd.keep hfr' fun p hp j hj hq => ?_, (wkN 112 4 (by decide)).trans h112,
      (wkN 104 4 (by decide)).trans h104⟩
    have hp1 : p.1 ≤ 264 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    exact mF (p.1 + j) (by omega) (by rw [← FvPG.fa_eq]; exact hq)
  have hrd : RdAt m st2.data.dmem rest2 := by
    refine ⟨c.rd.ws.keep hfr' fun p hp j hj hq => ?_, c.rd.le, c.rd.sfx⟩
    have hp1 : p.1 ≤ 10616 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl
    exact mF (p.1 + j) (by omega) (by rw [← FvPG.fa_eq]; exact hq)
  have hops := c.hl.ops
  have hops2 : OpsAt st2.data.dmem (fa m 480) ops := by
    have hmem : capAt d1.dmem (fa m 480) ≠ 0 → (ptrAt d1.dmem (fa m 480), capAt d1.dmem (fa m 480) * 40) ∈
        hbl m d1.dmem ++ vb st.data.dmem cap ptr := fun h0 => by
      refine List.mem_append_left _ (List.mem_append_right _ ?_)
      rw [bufB480 hops h0]
      exact List.mem_singleton_self _
    exact ops_keepX hops hfr' (fun i hi hq => mF (480 + i) (by omega) (by rw [← FvPNode.fa_add]; exact hq))
      (fun h0 i hi => hX _ (hmem h0) i hi) fun h0 => hlv _ (hmem h0)
  refine ⟨hpc2, hB2, ⟨c.hl.run, c.hl.lt, hd2, hops2, hh2⟩, hP.step, hrd, (wkN 56 4 (by decide)).trans c.w56,
    (wkN 96 4 (by decide)).trans c.w96, hP.t16, hA.nw, ⟨cap, ptr, hvr, by rw [hvb]; exact hS3⟩,
    (wk 16 (by decide)).trans c.w16, (wk 24 (by decide)).trans c.w24, (wk 40 (by decide)).trans c.w40,
    (wkN 80 4 (by decide)).trans c.w80, (hsv.1 .rbx rfl).trans c.rbx, (hsv.1 .r12 rfl).trans c.r12,
    by show lo32 (st2.data.regs.get64 .r13) = _; rw [hsv.1 .r13 rfl]; exact c.r13, (hsv.1 .rbp rfl).trans c.rbp,
    (hsv.1 .r15 rfl).trans c.r15, by have := hP.edi; unfold lo32 at this; omega, ?_⟩
  -- the record: the frame's `u32`s and the vector's block kept
  have hfr1 : ∀ q, m.dmem.get? q = none → d1.dmem.get? q = st.data.dmem.get? q := fun q hq => c.fw q fun h1 => by
    have := (FvPG.fw_data hpre h1 hl264).1
    rw [hq] at this
    cases this
  have hlv1 : ∀ q, live d1.dmem q = live st.data.dmem q := congrFun (live_congr fun j hj =>
    c.fw (base + BitVec.ofNat 64 j) fun hq => (FvPG.fw_data hpre hq hl264).2 j hj rfl)
  have hF : ∀ b ∈ vb st.data.dmem cap ptr, SameB st.data.dmem st2.data.dmem b.1 b.2 ∧
      live st2.data.dmem b.1 = live st.data.dmem b.1 := fun b hb => by
    have hb' : b ∈ hbl m d1.dmem ++ vb st.data.dmem cap ptr := List.mem_append_right _ hb
    have ho := hS1.own b hb'
    exact ⟨fun i hi => (hfr' _ (hX b hb' i hi)).trans (hfr1 _ (ho.2.2.2.2.2.2 i hi)), (hlv b hb').trans (hlv1 _)⟩
  have f64 : wordN st2.data.dmem (fa m 64) 4 = wordN st.data.dmem (fa m 64) 4 :=
    (wkN 64 4 (by decide)).trans (FvPG.fw_wordN hpre c.fw (ps := [(80, 92)]) (by decide)
      (List.mem_singleton_self _) (o := 64) (by decide) (by decide) (by decide))
  have f72 : wordN st2.data.dmem (fa m 72) 4 = wordN st.data.dmem (fa m 72) 4 :=
    (wkN 72 4 (by decide)).trans (FvPG.fw_wordN hpre c.fw (ps := [(80, 92)]) (by decide)
      (List.mem_singleton_self _) (o := 72) (by decide) (by decide) (by decide))
  have e : rvOf m st2.data.dmem st.data (h.w.getD 0 0) = rvOf m st.data.dmem st.data (h.w.getD 0 0) :=
    rvOf_congr f64 f72 rfl rfl rfl rfl rfl rfl
  rw [e]
  exact rec_keep hP.rcd (hb_of_vb hvr hF)

/-- **A new group's block** (264 to 274). -/
theorem s264 (hp : Placed code k) (hc : FvPCalls.Calls M Kn Kc) (hpre : Pre K Kn M m) {j : Nat} {hd : List Nat}
    {ops : List (List Nat)} {l : Nat} {hs : List (Nat × List HintV)} {rest : List UInt8} {pc : Nat} {h : HintV}
    {rest2 : List UInt8} {st : MachineState} (hA : A264 k K m j hd ops l hs rest pc h rest2 st) :
    Eventually stepX (A274 k K m j hd ops l hs rest pc h rest2 st.data) st := by
  have hB := hA.p.bd
  have hk := hB.kept
  have hwf := E_wf hpre hk (Host.addrOf (k + 274)).toBitVec
  have hm := E_match (st := st) hB.rsp (Host.addrOf (k + 274)).toBitVec
  refine walk_then hp w264 hwf (by walk_ret) hA.pc' hm ⟨fun st1 hh1 => ?_, trivial⟩
  obtain ⟨hm1, -, hpc1⟩ := hh1
  have c := c264_of hpre hA hm1
  have pre := malPre hpre (hk.trans c.kp) c.sp (by rw [c.df]; exact hB.df.trans hpre.stk.df)
  exact call_leaf hpc1 hc.mal pre fun st2 hpc2 hsp2 hpost => .done _ (post274 hpre hA c hpc2 hsp2 hpost)

end

end

end X86.Pilot.FvPH
