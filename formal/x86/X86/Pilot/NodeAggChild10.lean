module

public import X86.Pilot.NodeAggChild9
import all X86.Pilot.NodeAggWalksChild
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 587 to 595

Walk `wC587`: the count left at 16 decremented (its zero test refuted: a child is left), `statement_digest(928,
guest, lists, root, claim)`; back at 595 the statement at 928 is the model's (`c587Ok`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

theorem slot16 : ∀ o, Slot 16 8 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

theorem slot928b : ∀ o, Slot 928 32 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

theorem lim587_safe (hpre : Pre K Kc F m) {d : DataMem} :
    SafeG (Slot 16 8) m d (InLim m [(0, 24, 32), (0, 48, 56)]) :=
  lim_safeG hpre fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, by decide, fun x a b => .inl (by dsimp only at a b; omega)⟩
    · exact ⟨by decide, by decide, fun x a b => .inr (by unfold Slot; dsimp only at a b; omega)⟩

/-- **`statement_digest`** (587 to 595). -/
theorem c587Ok : C587Ok F k K Kc D := by
  intro hp hc m hpre i st hA
  obtain ⟨hi0, L⟩ := hA.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hn16 := nch_le hpre
  have hwf := envB (k := k) hpre hB 595
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 595) C0 st.data := by match_with using [C0] [hrsp] [hr, hal, h1, h2]
  have ld := ldB (k := k) hpre hB 595
  ok_split wC587_ok with k0 cx0 dx0 si0 di0 sp0 r80 l24 l48 ww0 rg0
  refine walk_then hp wC587 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  repeat' apply And.intro
  all_goals
    intro st1 hl
    have hm1 := hl.1
    have hc1 := hl.2.1
    have hpc1 := hl.2.2
    clear hl
    dsimp -failIfUnchanged only at hm1 hc1 hpc1
  · exfalso
    have c : CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 ((EB k m st 595).load 0 48 8) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0) = true := hc1.1
    rw [ld 16 48 rfl (by omega), L.w16, dec_ne _ (by omega) (by omega)] at c
    exact absurd c (by decide)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32), (0, 48, 56)]) :=
    frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
  have hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24 := (reg_of hm1 sp0).trans (eval_ptr rfl 24)
  have hk01 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
  have hS1 := lim587_safe hpre (d := st.data.dmem)
  obtain ⟨N1, EN1, VN1⟩ := newvec_keepG hpre hB.ko hS1 hf1 hk1 (fun q _ => hlv1 q) (o := 336) (by omega)
    (fun j hj => by unfold Slot; omega) L.s336
  obtain ⟨D1, ED1⟩ := deferAt_keepG hpre hB.ko hS1 hf1 hk1 (fun q _ => hlv1 q) (o := 384) (by omega)
    (fun j hj => by unfold Slot; omega) L.c384
  obtain ⟨M1, V1, S1, EM1, EV1⟩ := keepC hpre slot16 hB.ko hS1 hf1 hk1 (fun q _ => hlv1 q) (Nat.le_of_lt hi)
    L.mem L.vs (ex' := [blkR st1.data.dmem (fa m 384) 16, blkR st1.data.dmem (fa m 336) 16]) (by rw [EN1, ED1])
    L.sep
  have kw1 : ∀ o, o + 8 ≤ 1376 → (o + 8 ≤ 16 ∨ 24 ≤ o) →
      word st1.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho h =>
    wkeepL hpre hf1 ho fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> (dsimp only; omega)
  -- The call's arguments.
  have e312 := kw1 312 (by omega) (by omega)
  have x184 : word st.data.dmem (fa m 184) = gP m :=
    L.mem.ws (184, _) (by (iterate 8 apply List.Mem.tail); exact .head _)
  have hdi : st1.data.regs.get64 .rdi = fa m 928 := (reg_of hm1 di0).trans L.rbx
  have hsi : st1.data.regs.get64 .rsi = gP m := (reg_of hm1 si0).trans ((ld 184 216 rfl (by omega)).trans x184)
  have hdx : st1.data.regs.get64 .rdx = lvA (word st1.data.dmem (fa m 312)) i 0 := by
    rw [reg_of hm1 dx0]
    show (EB k m st 595).load 0 40 8 = _
    rw [ld 8 40 rfl (by omega), L.lw.w8, e312]; rfl
  have hcx : st1.data.regs.get64 .rcx = chA m i + 48#64 := by
    rw [reg_of hm1 cx0]
    show (EB k m st 595).load 0 72 8 = _
    rw [ld 40 72 rfl (by omega), L.lw.w40]
    unfold chA; rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add3]
  have hr8 : st1.data.regs.get64 .r8 = fa m 384 := (reg_of hm1 r80).trans L.r14
  have hLs := M1.ls
  have hv0 := (hLs.vec i hi 0 (by simp)).1
  have hv24 := (hLs.vec i hi 24 (by simp)).1
  have e24 : lvA (word st1.data.dmem (fa m 312)) i 0 + 24#64 = lvA (word st1.data.dmem (fa m 312)) i 24 := by
    unfold lvA; rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, add3]
  obtain ⟨s, v, p, hs1, -, hc1, hv1, hp1, hdg⟩ := ok_childM (F := F) hpre hi
  have hcarr : (carried F m).getD i ([], 0) = ((childOf m i).point, v) := by
    rw [List.getD_eq_getElem?_getD, hc1]; rfl
  have hD := D1.1
  rw [hcarr] at hD
  have hiv : bytesAt st1.data.dmem (gP m + 128#64) 32 = (inOf m).iv :=
    ro_bytes1 hpre hB hf1 (by decide) (r := (gP m, 160)) (by simp [roL]) (a := 128) (n := 32) (by omega)
  have hval : SdH.val F st1.data = some p := by
    unfold SdH.val
    rw [show a2 st1.data = _ from hsi, show a3 st1.data = _ from hdx, show a4 st1.data = _ from hcx,
      show a5 st1.data = _ from hr8, e24, (hLs.val i hi).1, (hLs.val i hi).2, hD.2.1, hD.2.2,
      daAt_ro hpre hB hf1 (by decide) hi, hiv]
    exact hdg
  have hwr : SdH.wr st1.data = [(fa m 928, 32)] := by unfold SdH.wr; rw [show a1 st1.data = _ from hdi]
  have hLb : nCh m ≠ 0 → Blk m st1.data.dmem (word st1.data.dmem (fa m 312)) (48 * nCh m) := M1.blk
  have hPre : SdH.Pre F Kc st1.data := by
    refine cpreC hpre hB hf1 (by decide) hk1 hsp1 hm1.df hwr (by omega)
      ⟨by rw [show a3 st1.data = _ from hdx]; exact hv0,
      by rw [show a3 st1.data = _ from hdx, e24]; exact hv24, by rw [show a5 st1.data = _ from hr8]; exact hD.1,
      by rw [hval]; rfl⟩ fun r hr' => ?_
    simp only [SdH.rd, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show a2 st1.data = _ from hsi]
      exact ro_map1 hpre hB hf1 (by decide) (r := (gP m, 160)) (by simp [roL])
    · rw [show a3 st1.data = _ from hdx]
      have hb := hLb (by omega)
      dsimp only
      unfold lvA
      exact ⟨mapped_sub hb.map (by omega), nw_sub hb.nw (by omega)⟩
    · rw [show a4 st1.data = _ from hcx]
      obtain ⟨cM, cN⟩ := ro_map1 hpre hB hf1 (by decide) (r := (chP m, 160 * nCh m)) (by simp [roL])
      have e : chA m i + 48#64 = chP m + BitVec.ofNat 64 (160 * i + 48) := by
        unfold chA; rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, add3]
      rw [e]
      exact ⟨mapped_sub cM (by omega), nw_sub cN (by omega)⟩
    · rw [show a5 st1.data = _ from hr8]
      have h384 := fa_nat hpre (o := 384) (by omega)
      exact (win_kept hpre hk01 (b := fa m 384) (n := 40) (by omega_only [h384, hw, hg, h1, h2])
        (by omega_only [h384, hg, h1, h2])).imp_right And.left
    · rw [show a5 st1.data = _ from hr8]
      by_cases h0 : (blkR st1.data.dmem (fa m 384) 16).2 = 0
      · rw [h0]; exact mz _ _
      · exact ⟨vec_map hD.1 _ (List.mem_singleton_self _) h0, blkR_nw hD.1⟩
    · rw [show a3 st1.data = _ from hdx]
      by_cases h0 : (blkR st1.data.dmem (lvA (word st1.data.dmem (fa m 312)) i 0) 64).2 = 0
      · rw [h0]; exact mz _ _
      · exact ⟨vec_map hv0 _ (List.mem_singleton_self _) h0, blkR_nw hv0⟩
    · rw [show a3 st1.data = _ from hdx, e24]
      by_cases h0 : (blkR st1.data.dmem (lvA (word st1.data.dmem (fa m 312)) i 24) 64).2 = 0
      · rw [h0]; exact mz _ _
      · exact ⟨vec_map hv24 _ (List.mem_singleton_self _) h0, blkR_nw hv24⟩
  refine call_leaf hpc1 hc.sd hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hRq, hf, hsv2, hlv⟩ := hq
  rw [hwr] at hf
  have hkC : Kept st1.data.dmem st2.data.dmem := fun q hq' => hsv2.2.1 q (fun ⟨_, h, _⟩ => by simp at h) hq'
  have hlvC : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q :=
    fun q hq' => hlv q hq' fun ⟨_, h, _⟩ => by simp at h
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hS2 := frame_safeC (Kc := Kc) hpre hsp1 (o := 928) (sz := 32) (by omega)
  have hB2 : Body K m ⟨st2.data, st2.pc⟩ := body_call hpre hB hf1 (by decide) hk1 hsp1 (by omega) hf hkC
    (hsv2.2.2.trans hm1.df) hsp2' fun q hq' => (hlvC q (hk01 q hq')).trans (hlv1 q)
  obtain ⟨N2, EN2, VN2⟩ := newvec_keepG hpre hk01 hS2 hf hkC hlvC (o := 336) (by omega)
    (fun j hj => by unfold Slot; omega) N1
  obtain ⟨D2, ED2⟩ := deferAt_keepG hpre hk01 hS2 hf hkC hlvC (o := 384) (by omega)
    (fun j hj => by unfold Slot; omega) D1
  obtain ⟨M2, V2, S2, EM2, EV2⟩ := keepC hpre slot928b hk01 hS2 hf hkC hlvC (Nat.le_of_lt hi) M1 V1
    (ex' := [blkR st2.data.dmem (fa m 384) 16, blkR st2.data.dmem (fa m 336) 16]) (by rw [ED2, EN2]) S1
  have kw : ∀ o, o + 8 ≤ 928 → (o + 8 ≤ 16 ∨ 24 ≤ o) →
      word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho h =>
    (fwordG hpre hk01 hS2 hf (by omega) fun j hj => by unfold Slot; omega).trans (kw1 o (by omega) h)
  have hcs := hsv2.1
  have ha1 : a1 st1.data = fa m 928 := hdi
  have hR : SdH.R F st1.data st2.data := hRq
  unfold SdH.R at hR
  rw [hval, ha1] at hR
  have h16 : word st1.data.dmem (fa m 16) = BitVec.ofNat 64 (nCh m - i) := by
    rw [← r0_fa m 16, hm1.word hwf (r := 0) (sz' := 1424) (by rw [rg0]; rfl) rfl (by omega), l48]
    show BinOp.apply .sub .W64 ((EB k m st 595).load 0 48 8) (BitVec.ofNat 64 1) = _
    rw [ld 16 48 rfl (by omega), L.w16, dec1 _ (by omega) (by omega)]
    congr 1; omega
  refine ⟨hpc2, hB2, hi0, ⟨⟨(hcs .rbp rfl).trans ((reg_all hm1 k0 (q := .rbp) (by simp)).trans L.lw.rbp),
    (hcs .r12 rfl).trans ((reg_all hm1 k0 (q := .r12) (by simp)).trans L.lw.r12),
    (kw 8 (by omega) (by omega)).trans (L.lw.w8.trans (by rw [kw 312 (by omega) (by omega)])),
    (kw 40 (by omega) (by omega)).trans L.lw.w40, (kw 56 (by omega) (by omega)).trans L.lw.w56,
    (kw 64 (by omega) (by omega)).trans L.lw.w64⟩,
    (hcs .rbx rfl).trans ((reg_all hm1 k0 (q := .rbx) (by simp)).trans L.rbx),
    (hcs .r13 rfl).trans ((reg_all hm1 k0 (q := .r13) (by simp)).trans (L.r13.trans
      (by rw [lenAt_of_vecV (VN2.trans VN1)]))),
    (hcs .r14 rfl).trans ((reg_all hm1 k0 (q := .r14) (by simp)).trans L.r14),
    (fwordG hpre hk01 hS2 hf (o := 16) (by omega) fun j hj => by unfold Slot; omega).trans h16,
    (kw 24 (by omega) (by omega)).trans (L.w24.trans (congrArg Prod.fst (EN2.trans EN1)).symm), M2, V2, N2,
    by rw [VN2, VN1]; exact L.sv, D2, ?_, S2, L.n336⟩⟩
  · rw [List.getD_eq_getElem?_getD, hp1]
    exact (Option.some.inj hR).symm

end

end X86.Pilot.NodeAggChild
