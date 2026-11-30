module

public import X86.Pilot.NodeAggChild7
import all X86.Pilot.NodeAggWalksChild
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 579 to 587

Walk `wC579`: the sums' block to 24, `from_sums(384, 928, sums)`; back at 587 the carried claim at 384 is the model's,
its point's block the copy's (moved from 928) (`c579Ok`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

theorem slot24 : ∀ o, Slot 24 8 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

theorem slot384 : ∀ o, Slot 384 40 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

/-- A vector's block's range from its pointer and capacity. -/
theorem blkR_eq {d d' : DataMem} {v v' : BitVec 64} {e : Nat} (hp : ptrAt d' v' = ptrAt d v)
    (hc : capAt d' v' = capAt d v) : blkR d' v' e = blkR d v e := by
  unfold blkR blkAt; rw [hp, hc]

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

theorem lim579_safe (hpre : Pre K Kc F m) {d : DataMem} :
    SafeG (Slot 24 8) m d (InLim m [(0, 24, 32), (0, 56, 64)]) :=
  lim_safeG hpre fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, by decide, fun x a b => .inl (by dsimp only at a b; omega)⟩
    · exact ⟨by decide, by decide, fun x a b => .inr (by unfold Slot; dsimp only at a b; omega)⟩

/-- **`from_sums`** (579 to 587). -/
theorem c579Ok : C579Ok F k K Kc D := by
  intro hp hc m hpre i st hA
  obtain ⟨hi0, L⟩ := hA.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hwf := envB (k := k) hpre hB 587
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 587) C0 st.data := by match_with using [C0] [hrsp] [hr, hal, h1, h2]
  have ld := ldB (k := k) hpre hB 587
  ok_split wC579_ok with k0 cx0 dx0 si0 di0 sp0 r130 r140 l24 l56 ww0 rg0
  refine walk_then hp wC579 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  intro st1 hl
  have hm1 := hl.1
  have hpc1 := hl.2.2
  clear hl
  dsimp -failIfUnchanged only at hm1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 56, 64)]) :=
    frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
  have hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24 := (reg_of hm1 sp0).trans (eval_ptr rfl 24)
  have hk01 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
  have hS1 := lim579_safe hpre (d := st.data.dmem)
  obtain ⟨N1, EN1, VN1⟩ := newvec_keepG hpre hB.ko hS1 hf1 hk1 (fun q _ => hlv1 q) (o := 336) (by omega)
    (fun j hj => by unfold Slot; omega) L.s336
  obtain ⟨C1, EC1, VC1⟩ := newvec_keepG hpre hB.ko hS1 hf1 hk1 (fun q _ => hlv1 q) (o := 928) (by omega)
    (fun j hj => by unfold Slot; omega) L.c928
  obtain ⟨M1, V1, S1, EM1, EV1⟩ := keepC hpre slot24 hB.ko hS1 hf1 hk1 (fun q _ => hlv1 q) (Nat.le_of_lt hi)
    L.mem L.vs (ex' := [blkR st1.data.dmem (fa m 928) 16, blkR st1.data.dmem (fa m 336) 16]) (by rw [EN1, EC1])
    L.sep
  have kw1 : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 24 ∨ 32 ≤ o) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho h =>
    wkeepL hpre hf1 ho fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (dsimp only; omega)
  -- The call's arguments.
  have hbx : st1.data.regs.get64 .rbx = fa m 928 := (reg_all hm1 k0 (q := .rbx) (by simp)).trans L.rbx
  have hdi : st1.data.regs.get64 .rdi = fa m 384 := (reg_of hm1 di0).trans ((eval_ptr rfl 416).trans (r0_fa m 384))
  have hsi : st1.data.regs.get64 .rsi = fa m 928 := (reg_of hm1 si0).trans L.rbx
  have hp336 : ptrAt st1.data.dmem (fa m 336) = word st.data.dmem (fa m 344) := by
    unfold PushKit.ptrAt; rw [fa_add]; exact kw1 344 (by omega) (by omega)
  have hl336 : word st1.data.dmem (fa m 352) = word st.data.dmem (fa m 352) := kw1 352 (by omega) (by omega)
  have hdx : st1.data.regs.get64 .rdx = ptrAt st1.data.dmem (fa m 336) :=
    (reg_of hm1 dx0).trans ((ld 344 376 rfl (by omega)).trans hp336.symm)
  have hcx : st1.data.regs.get64 .rcx = word st1.data.dmem (fa m 352) :=
    (reg_of hm1 cx0).trans ((ld 352 384 rfl (by omega)).trans hl336.symm)
  have hlen1 : (word st1.data.dmem (fa m 352)).toNat = lenAt st1.data.dmem (fa m 336) := by
    unfold lenAt; rw [fa_add]
  have hpt : FromSumsH.pt st1.data = (childOf m i).point := by
    unfold FromSumsH.pt; rw [show a2 st1.data = _ from hsi, VC1]; exact L.pt
  have hsums : FromSumsH.sums st1.data = vecV st.data.dmem (fa m 336) := by
    unfold FromSumsH.sums; rw [show a3 st1.data = _ from hdx, show a4 st1.data = _ from hcx, hlen1, ← VN1]; rfl
  obtain ⟨s, v, p, hs1, -, hc1, hv1, -, -⟩ := ok_childM (F := F) hpre hi
  have hsv : vecV st.data.dmem (fa m 336) = s := Option.some.inj (L.sv.symm.trans hs1)
  have hwr : FromSumsH.wr st1.data = [(fa m 384, 40)] := by unfold FromSumsH.wr; rw [show a1 st1.data = _ from hdi]
  have hPre : FromSumsH.Pre F Kc st1.data := by
    refine cpreC hpre hB hf1 (by decide) hk1 hsp1 hm1.df hwr (by omega)
      ⟨by rw [show a2 st1.data = _ from hsi]; exact C1.1, by rw [hpt, hsums, hsv, hv1]; rfl⟩ fun r hr' => ?_
    simp only [FromSumsH.rd, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · rw [show a2 st1.data = _ from hsi]
      have h928 := fa_nat hpre (o := 928) (by omega)
      exact (win_kept hpre hk01 (b := fa m 928) (n := 24) (by omega_only [h928, hw, hg, h1, h2])
        (by omega_only [h928, hg, h1, h2])).imp_right And.left
    · rw [show a2 st1.data = _ from hsi]
      by_cases h0 : (blkR st1.data.dmem (fa m 928) 16).2 = 0
      · rw [h0]; exact mz _ _
      · exact ⟨vec_map C1.1 _ (List.mem_singleton_self _) h0, blkR_nw C1.1⟩
    · rw [show a3 st1.data = _ from hdx, show a4 st1.data = _ from hcx, hlen1]
      dsimp only
      have hv := N1.1
      by_cases h0 : lenAt st1.data.dmem (fa m 336) = 0
      · rw [h0]; exact mz _ _
      · have hle := hv.le
        obtain ⟨-, -, o3, o4, -⟩ := hv.own (by omega)
        exact ⟨o3.mono (by omega), by unfold NoWrap at o4 ⊢; omega⟩
  refine call_leaf hpc1 hc.fsums hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hRq, hf, hsv2, hlv⟩ := hq
  rw [hwr] at hf
  have hkC : Kept st1.data.dmem st2.data.dmem := fun q hq' => hsv2.2.1 q (fun ⟨_, h, _⟩ => by simp at h) hq'
  have hlvC : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
    fun q hq' => hlv q hq' fun ⟨_, h, _⟩ => by simp at h
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hS2 := frame_safeC (Kc := Kc) hpre hsp1 (o := 384) (sz := 40) (by omega)
  have hB2 : Body K m ⟨st2.data, st2.pc⟩ := body_call hpre hB hf1 (by decide) hk1 hsp1 (by omega) hf hkC
    (hsv2.2.2.trans hm1.df) hsp2' fun q hq' => (hlvC q (hk01 q hq')).trans (hlv1 q)
  obtain ⟨N2, EN2, VN2⟩ := newvec_keepG hpre hk01 hS2 hf hkC hlvC (o := 336) (by omega)
    (fun j hj => by unfold Slot; omega) N1
  obtain ⟨C2, EC2, -⟩ := newvec_keepG hpre hk01 hS2 hf hkC hlvC (o := 928) (by omega)
    (fun j hj => by unfold Slot; omega) C1
  have ha1 : a1 st1.data = fa m 384 := hdi
  obtain ⟨v', hv', hD, hP, hC⟩ := hRq
  rw [ha1] at hD hP hC
  rw [show a2 st1.data = _ from hsi] at hP hC
  rw [hpt, hsums, hsv, hv1] at hv'
  have hvv : v' = v := (Option.some.inj hv').symm
  rw [hpt, hvv] at hD
  have e384 : blkR st2.data.dmem (fa m 384) 16 = blkR st.data.dmem (fa m 928) 16 :=
    (blkR_eq hP hC).trans EC1
  obtain ⟨M2, V2, S2, EM2, EV2⟩ := keepC hpre slot384 hk01 hS2 hf hkC hlvC (Nat.le_of_lt hi) M1 V1
    (ex' := [blkR st2.data.dmem (fa m 384) 16, blkR st2.data.dmem (fa m 336) 16]) (by rw [e384, EN2, EC1]) S1
  have kw : ∀ o, o + 8 ≤ 384 → (o + 8 ≤ 24 ∨ 32 ≤ o) →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho h =>
    (fwordG hpre hk01 hS2 hf (by omega) fun j hj => by unfold Slot; omega).trans (kw1 o (by omega) h)
  have hcs := hsv2.1
  have hcarr : (carried F m).getD i ([], 0) = ((childOf m i).point, v) := by
    rw [List.getD_eq_getElem?_getD, hc1]; rfl
  refine ⟨hpc2, hB2, hi0, ⟨⟨(hcs .rbp rfl).trans ((reg_all hm1 k0 (q := .rbp) (by simp)).trans L.lw.rbp),
    (hcs .r12 rfl).trans ((reg_all hm1 k0 (q := .r12) (by simp)).trans L.lw.r12),
    (kw 8 (by omega) (by omega)).trans (L.lw.w8.trans (by rw [kw 312 (by omega) (by omega)])),
    (kw 40 (by omega) (by omega)).trans L.lw.w40, (kw 56 (by omega) (by omega)).trans L.lw.w56,
    (kw 64 (by omega) (by omega)).trans L.lw.w64⟩, (hcs .rbx rfl).trans hbx,
    (hcs .r13 rfl).trans ((reg_of hm1 r130).trans ((ld 352 384 rfl (by omega)).trans ?_)),
    (hcs .r14 rfl).trans ((reg_of hm1 r140).trans ((eval_ptr rfl 416).trans (r0_fa m 384))),
    (kw 16 (by omega) (by omega)).trans L.w16, ?_, M2, V2, N2, by rw [VN2, VN1]; exact L.sv,
    ⟨by rw [hcarr]; exact hD, by rw [e384]; exact L.c928.2⟩, S2, L.n336⟩⟩
  · have e : lenAt st2.data.dmem (fa m 336) = (word st.data.dmem (fa m 352)).toNat := by
      unfold lenAt; rw [fa_add, (fwordG hpre hk01 hS2 hf (o := 352) (by omega) fun j hj => by unfold Slot; omega),
        hl336]
    rw [e]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (BitVec.isLt _)]
  · rw [fwordG hpre hk01 hS2 hf (o := 24) (by omega) fun j hj => by unfold Slot; omega]
    rw [← r0_fa m 24, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega), l56]
    show (EB k m st 587).load 0 376 8 = _
    rw [ld 344 376 rfl (by omega)]
    unfold PushKit.ptrAt
    rw [fa_add, (fwordG hpre hk01 hS2 hf (o := 344) (by omega) fun j hj => by unfold Slot; omega), kw1 344 (by omega)
      (by omega)]

end

end X86.Pilot.NodeAggChild
