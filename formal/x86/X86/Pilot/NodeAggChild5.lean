module

public import X86.Pilot.NodeAggChild4
import all X86.Pilot.NodeAggWalksChild
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 564 to 574

Walk `wC564` (child `i` as region 1): `2 i` to 64, `bytecode_sums(336, table, point)`; back at 574 the carried
claim's sums at 336 are `cSumsM`'s `i`-th, their block new and apart from the others (`c564Ok`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

theorem mul2 : ∀ i < 17, BinOp.apply .mul .W64 (BitVec.ofNat 64 (80 * i)) (BitVec.ofNat 64 2) =
    BitVec.ofNat 64 (160 * i) := by
  decide +kernel

theorem slot64 : ∀ o, Slot 64 8 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

theorem slot336 : ∀ o, Slot 336 24 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

omit [XHost] in
/-- A vector's block's range does not wrap. -/
theorem blkR_nw {d : DataMem} {o : BitVec 64} {e : Nat} (hv : VecAt d o e) : NoWrap (blkR d o e).1 (blkR d o e).2 := by
  by_cases h0 : capAt d o = 0
  · simp only [blkR, blkAt, ite_eq_left h0]; unfold NoWrap; have := (ptrAt d o).isLt; omega
  · simp only [blkR, blkAt, ite_eq_right h0]; exact (hv.own h0).2.2.2.1

theorem lim564_safe (hpre : Pre K Kc F m) {d : DataMem} :
    SafeG (Slot 64 8) m d (InLim m [(0, 24, 32), (0, 96, 104)]) :=
  lim_safeG hpre fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, by decide, fun x a b => .inl (by dsimp only at a b; omega)⟩
    · exact ⟨by decide, by decide, fun x a b => .inr (by unfold Slot; dsimp only at a b; omega)⟩

omit [XHost] in
/-- **A fresh vector joins `VSepX`**: its block not data memory before the change, the others mapped then. -/
theorem vsep_fresh {d d' : DataMem} {L P S L' P' S' : BitVec 64} {i : Nat} {ex : List (BitVec 64 × Nat)}
    (hM : MK F m d L P S) (hmap : MapB d (ex ++ vsBlks m d i)) (hs : VSepX m d' L' P' S' i ex)
    (hE1 : mkBlks m d' L' P' S' = mkBlks m d L P S) (hE2 : vsBlks m d' i = vsBlks m d i) {o : BitVec 64}
    (hv : VecAt d' o 16) (hn : NewBlk d 0 0 (blkR d' o 16)) : VSepX m d' L' P' S' i (blkR d' o 16 :: ex) := by
  have hfr : ∀ j < (blkR d' o 16).2, d.get? ((blkR d' o 16).1 + BitVec.ofNat 64 j) = none :=
    fun j hj => hn j hj (by unfold InRange; omega)
  refine vsepX_cons hs (fun x hx => ?_) (fun r hr => ?_)
  · rw [hE2] at hx
    exact fresh_apart hfr (blkR_nw hv) hmap x hx
  · rw [hE1] at hr
    exact mk_apart hM hfr (blkR_nw hv) r hr

/-- **`bytecode_sums`** (564 to 574). -/
theorem c564Ok : C564Ok F k K Kc D := by
  intro hp hc m hpre i st hA
  obtain ⟨hi0, L⟩ := hA.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hn16 := nch_le hpre
  have hal := hpre.al
  have hR := r0_map hpre hB.ko
  have hC := ro_kept hpre hB (r := (chP m, 160 * nCh m)) (by simp [roL])
  have hCn := (hpre.roMap (chP m, 160 * nCh m) (by simp [roL])).2
  obtain ⟨ca1, ca2, ca3⟩ := ro_ap hpre (r := (chP m, 160 * nCh m)) (by simp [roL]) (by dsimp only; omega)
  dsimp only at hC hCn ca1 ca2 ca3
  unfold Apart at ca1 ca2 ca3
  unfold NoWrap at hCn
  have hci : (chA m i).toNat = (chP m).toNat + 160 * i := by
    unfold chA; exact toNat_add_ofNat _ _ (by omega)
  have hCi := part_ok hC (by unfold NoWrap; omega) (Kept.refl _) (b := chA m i) (n := 160) (by omega) (by omega)
  let E := Env.ofMachine st.data [(R0 m, 1424), (chA m i, 160)] (fun _ => 0) (Host.addrOf (k + 574)).toBitVec
  have hwf : E.WF := by env_with [hR, hCi] [h1, h2, h3, hw, hr, h8, ca2, ca3, hCn, hci, hi]
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hsiE : E.regs .rsi = chP m := L.rsi
  have hbpE : E.regs .rbp = BitVec.ofNat 64 (80 * i) := L.rbp
  have hm : Match E C564 st.data := by
    match_with using [C564] [hrsp, hsiE, hbpE, mul2 i (by omega), addBB, chA] [hr, hal, h1, h2]
  have ld : ∀ (o x : Nat), x = o + 32 → o + 40 ≤ 1424 → E.load 0 x 8 = word st.data.dmem (fa m o) :=
    fun o x hx ho => by rw [load_eq (r := 0) rfl hR.1 (by omega), hx, r0_fa]
  have ld1 : ∀ o, o + 8 ≤ 160 → E.load 1 o 8 = word m.dmem (chA m i + BitVec.ofNat 64 o) := fun o ho => by
    rw [load_eq (r := 1) rfl hCi.1 (by omega), child_word hpre hB hi ho]
  ok_split wC564_ok with k0 cx0 dx0 si0 di0 sp0 r80 r140 r150 l24 l96 ww0 rg0
  refine walk_then hp wC564 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  intro st1 hl
  have hm1 := hl.1
  have hpc1 := hl.2.2
  clear hl
  dsimp -failIfUnchanged only at hm1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 96, 104)]) :=
    frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
  have hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24 := (reg_of hm1 sp0).trans (eval_ptr rfl 24)
  have hk01 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
  -- The walk keeps `MK`, `VS`, `VSep`.
  obtain ⟨M1, V1, S1, EM1, EV1⟩ := keepC hpre slot64 hB.ko (lim564_safe hpre) hf1 hk1 (fun q _ => hlv1 q)
    (Nat.le_of_lt hi) L.mem L.vs rfl L.sep
  have kw1 : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 64 ∨ 72 ≤ o) → word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) :=
    fun o ho h => wkeepL hpre hf1 ho fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (dsimp only; omega)
  have x248 : word st.data.dmem (fa m 248) = tblP m :=
    L.mem.ws (248, _) (by (iterate 10 apply List.Mem.tail); exact .head _)
  have x240 : word st.data.dmem (fa m 240) = nTblW m :=
    L.mem.ws (240, _) (by (iterate 9 apply List.Mem.tail); exact .head _)
  have hdi : st1.data.regs.get64 .rdi = fa m 336 := (reg_of hm1 di0).trans ((eval_ptr rfl 368).trans (r0_fa m 336))
  have hsi : st1.data.regs.get64 .rsi = tblP m := (reg_of hm1 si0).trans ((ld 248 280 rfl (by omega)).trans x248)
  have hdx : st1.data.regs.get64 .rdx = nTblW m := (reg_of hm1 dx0).trans ((ld 240 272 rfl (by omega)).trans x240)
  have hcx : st1.data.regs.get64 .rcx = word m.dmem (chA m i + 96#64) := (reg_of hm1 cx0).trans (ld1 96 (by omega))
  have hr8 : st1.data.regs.get64 .r8 = word m.dmem (chA m i + 104#64) := (reg_of hm1 r80).trans (ld1 104 (by omega))
  have e96 : chA m i + 88#64 + BitVec.ofNat 64 8 = chA m i + 96#64 := add3 _ 88 8
  have e104 : chA m i + 88#64 + BitVec.ofNat 64 16 = chA m i + 104#64 := add3 _ 88 16
  have htbl : BSumsH.tbl st1.data = (inOf m).table := by
    unfold BSumsH.tbl
    rw [show a2 st1.data = _ from hsi, show a3 st1.data = _ from hdx]
    exact tbl_eq hpre hB hf1 (by decide)
  have hpt : BSumsH.pt st1.data = (childOf m i).point := by
    unfold BSumsH.pt
    rw [show a4 st1.data = _ from hcx, show a5 st1.data = _ from hr8, ← e96, ← e104]
    exact pt_eq hpre hB hf1 (by decide) hi
  obtain ⟨s, v, p, hs1, hs2, -, -, -, -⟩ := ok_childM (F := F) hpre hi
  have hwr : BSumsH.wr st1.data = [(fa m 336, 24)] := by unfold BSumsH.wr; rw [show a1 st1.data = _ from hdi]
  have hPre : BSumsH.Pre F Kc st1.data := by
    refine cpreC hpre hB hf1 (by decide) hk1 hsp1 hm1.df hwr (by omega) (by rw [BSumsH.A, htbl, hpt, hs2]; rfl)
      fun r hr' => ?_
    simp only [BSumsH.rd, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl
    · rw [show a2 st1.data = _ from hsi, show a3 st1.data = _ from hdx]
      exact ro_map1 hpre hB hf1 (by decide) (r := (tblP m, 8 * nTbl m)) (by simp [roL])
    · rw [show a4 st1.data = _ from hcx, show a5 st1.data = _ from hr8, ← e96, ← e104]
      exact pt_map hpre hB hf1 (by decide) hi
  refine call_leaf hpc1 hc.bsums hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hRq, hf, hsv, hlv⟩ := hq
  rw [hwr] at hf
  have hkC : Kept st1.data.dmem st2.data.dmem := fun q hq' => hsv.2.1 q (fun ⟨_, h, _⟩ => by simp at h) hq'
  have hlvC : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
    fun q hq' => hlv q hq' fun ⟨_, h, _⟩ => by simp at h
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hS2 := frame_safeC (Kc := Kc) hpre hsp1 (o := 336) (sz := 24) (by omega)
  have hB2 : Body K m ⟨st2.data, st2.pc⟩ := body_call hpre hB hf1 (by decide) hk1 hsp1 (by omega) hf hkC
    (hsv.2.2.trans hm1.df) hsp2' fun q hq' => (hlvC q (hk01 q hq')).trans (hlv1 q)
  obtain ⟨M2, V2, S2, EM2, EV2⟩ := keepC hpre slot336 hk01 hS2 hf hkC hlvC (Nat.le_of_lt hi) M1 V1 rfl S1
  have kw : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 64 ∨ 72 ≤ o) → (o + 8 ≤ 336 ∨ 360 ≤ o) →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho a b =>
    (fwordG hpre hk01 hS2 hf ho fun j hj => by unfold Slot; omega).trans (kw1 o ho a)
  have hcs := hsv.1
  have ha1 : a1 st1.data = fa m 336 := hdi
  obtain ⟨⟨hV2, hN2⟩, hsum, hlen⟩ := hRq
  rw [ha1] at hV2 hN2 hsum hlen
  rw [htbl, hpt, hs2] at hsum
  have h64 : word st1.data.dmem (fa m 64) = BitVec.ofNat 64 (2 * i) := by
    rw [← r0_fa m 64, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega), l96]
    exact L.r14
  refine ⟨hpc2, hB2, hi0, ⟨⟨(hcs .rbp rfl).trans ((reg_all hm1 k0 (q := .rbp) (by simp)).trans L.rbp),
    (hcs .r12 rfl).trans ((reg_all hm1 k0 (q := .r12) (by simp)).trans L.r12),
    (kw 8 (by omega) (by omega) (by omega)).trans (L.w8.trans (by rw [kw 312 (by omega) (by omega) (by omega)])),
    (kw 40 (by omega) (by omega) (by omega)).trans L.w40, (kw 56 (by omega) (by omega) (by omega)).trans L.w56,
    (fwordG hpre hk01 hS2 hf (o := 64) (by omega) fun j hj => by unfold Slot; omega).trans h64⟩,
    (hcs .r14 rfl).trans ((reg_of hm1 r140).trans (ld1 96 (by omega))),
    (hcs .r15 rfl).trans ((reg_of hm1 r150).trans (ld1 104 (by omega))),
    (kw 16 (by omega) (by omega) (by omega)).trans L.w16, M2, V2, ⟨hV2, newblk_entry hk01 hN2⟩, ?_, ?_, ?_⟩⟩
  · rw [hs1]; exact hsum
  · exact vsep_fresh M1 (mapB_append (fun _ h _ => by simp at h) (vs_map V1)) S2 EM2 EV2 hV2 hN2
  · rw [List.getD_eq_getElem?_getD, hs1, Option.getD_some, Option.some.inj hsum]
    simpa [vecV, elV] using hlen

end

end X86.Pilot.NodeAggChild
