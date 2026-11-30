module

public import X86.Pilot.NodeAggChild6
import all X86.Pilot.NodeAggWalksChild
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# `Node::__aggregate_with`: the children's loop, 574 to 579

Walk `wC574`: `clone(928, point)`; back at 579 the copy at 928 holds child `i`'s point, its block new and apart from
the others (`c574Ok_of`, given the case of a point of capacity zero, `C574ZOk`).
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan X86.Pilot.NodeAggWalks X86.Code.F.Node_aggregate_with

@[expose] public section

theorem slot928 : ∀ o, Slot 928 24 o → MKFree o ∧ ¬VSW o := fun o h => by
  unfold Slot at h; unfold MKFree VSW; omega

variable [XHost] [AllocModel] {F : Fns} {k K Kc D : Nat} {m : MachineData}

/-- A walk writing only the return address is safe for any `B`. -/
theorem lim24_safeB (hpre : Pre K Kc F m) (B : Nat → Prop) {d : DataMem} : SafeG B m d (InLim m [(0, 24, 32)]) :=
  lim_safeG hpre fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    exact ⟨by decide, by decide, fun x a b => .inl (by dsimp only at a b; omega)⟩

/-- **A vector new since the entry with its elements, through a `SafeG B` change missing its header.** -/
theorem newvec_keepG (hpre : Pre K Kc F m) {B : Nat → Prop} {d d' : DataMem} (hk0 : Kept m.dmem d)
    {X : BitVec 64 → Prop} (hS : SafeG B m d X) (hf : SameOutside d d' X) (hk : Kept d d')
    (hlv : ∀ q, (d.get? q).isSome → live d' q = live d q) {o : Nat} (ho : o + 24 ≤ 1376) (hB : ∀ j < 24, ¬B (o + j))
    (h : NewVec m d (fa m o) 16) :
    NewVec m d' (fa m o) 16 ∧ blkR d' (fa m o) 16 = blkR d (fa m o) 16 ∧ vecV d' (fa m o) = vecV d (fa m o) := by
  have hh : ∀ j < 24, ¬X (fa m o + BitVec.ofNat 64 j) := fun j hj => by
    rw [fa_add]; exact fbyteG hpre hk0 hS (by omega) (hB j hj)
  obtain ⟨h1, h2⟩ := newvec_keepX hf hk hlv h (by decide) hh
  exact ⟨h1, h2, vecV_keepX hf h.1 (hdr_eqX hf hh) fun q hq => vec_missX (freshOut_safeG hS) h.1 h.2 hq⟩

/-- **`clone`** (574 to 579), a point of capacity zero aside. -/
theorem c574Ok_of (hz : C574ZOk F k K Kc D) : C574Ok F k K Kc D := by
  intro hp hc m hpre i st hA
  by_cases hc0 : capAt m.dmem (chA m i + 88#64) = 0
  · exact hz hp hc m hpre i st hc0 hA
  obtain ⟨hi0, L⟩ := hA.inv
  have hi : i < nCh m := by rw [nC_eq] at hi0; exact hi0
  have hB := hA.bd
  obtain ⟨h1, h2, h3, hw, hg, hs', hr, h8⟩ := geo hpre
  have hal := hpre.al
  have hwf := envB (k := k) hpre hB 579
  have hrsp : st.data.regs.get64 .rsp = R0 m + BitVec.ofNat 64 32 := hB.rsp.trans (r0_g m).symm
  have hm : Match (EB k m st 579) C0 st.data := by match_with using [C0] [hrsp] [hr, hal, h1, h2]
  ok_split wC574_ok with k0 bx0 dx0 si0 di0 sp0 l24 ww0 rg0
  refine walk_then hp wC574 hwf ?_ hA.pc hm ?_
  · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true]
    all_goals first | exact trivial | with_reducible rfl | rfl
  simp only [AllOf, and_true]
  intro st1 hl
  have hm1 := hl.1
  have hpc1 := hl.2.2
  clear hl
  dsimp -failIfUnchanged only at hm1 hpc1
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InLim m [(0, 24, 32)]) := frR hm1 hwf ww0 (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q := live_lim hpre hf1 (by decide)
  have hsp1 : rspOf st1.data = R0 m + BitVec.ofNat 64 24 := (reg_of hm1 sp0).trans (eval_ptr rfl 24)
  have hk01 : Kept m.dmem st1.data.dmem := hB.ko.trans hk1
  have hS1 := lim24_safeB hpre (Slot 928 24) (d := st.data.dmem)
  obtain ⟨N1, EN1, VN1⟩ := newvec_keepG hpre hB.ko hS1 hf1 hk1 (fun q _ => hlv1 q) (o := 336) (by omega)
    (fun j hj => by unfold Slot; omega) L.s336
  obtain ⟨M1, V1, S1, EM1, EV1⟩ := keepC hpre slot928 hB.ko hS1 hf1 hk1 (fun q _ => hlv1 q) (Nat.le_of_lt hi)
    L.mem L.vs (ex' := [blkR st1.data.dmem (fa m 336) 16]) (by rw [EN1]) L.sep
  have hdi : st1.data.regs.get64 .rdi = fa m 928 := (reg_of hm1 di0).trans ((eval_ptr rfl 960).trans (r0_fa m 928))
  have hpt96 : ptrAt m.dmem (chA m i + 88#64) = word m.dmem (chA m i + 96#64) := by
    unfold PushKit.ptrAt; rw [add3]
  have hsi : st1.data.regs.get64 .rsi = ptrAt m.dmem (chA m i + 88#64) :=
    (reg_of hm1 si0).trans (L.r14.trans hpt96.symm)
  have hdx : st1.data.regs.get64 .rdx = word m.dmem (chA m i + 104#64) := (reg_of hm1 dx0).trans L.r15
  have hsM := (pt_map hpre hB hf1 (by decide) hi).1
  have hn : VecClone.nOf st1.data = lenAt m.dmem (chA m i + 88#64) := by
    unfold VecClone.nOf; rw [show reg st1.data .rdx = _ from hdx, len104]
  have hsrc : VecClone.srcOf st1.data = ptrAt m.dmem (chA m i + 88#64) := hsi
  have hl64 : lenAt m.dmem (chA m i + 88#64) < 64 := by
    rw [← len104, show chA m i + 104#64 = chA m i + BitVec.ofNat 64 104 from rfl, pt_len hpre hi, lt64 (by
      have := vars_lt m; omega)]
    exact vars_lt m
  have hPre := clonePre hpre hc.kc hk01 hsp1 (hm1.df.trans (hB.df.trans hpre.df)) hi hc0 hdi hsi hdx hsM
  refine call_leaf hpc1 hc.cl hPre fun st2 hpc2 hsp2 hq => .done _ ?_
  obtain ⟨hS, hf, hY, hkC, hlvC, hcs, hdf2, hV9, hN9, hv9⟩ :=
    clone_post hpre hc.kc hk01 hsp1 hdi (by rw [hn]; exact hl64) (by rw [hsrc, hn]; exact hsM) hq
  have hsp2' : rspOf st2.data = G m := by rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add, r0_g]
  have hB2 : Body K m ⟨st2.data, st2.pc⟩ := body_new hpre hB (hf1.trans hf) (fun q h => by
      rcases h with h | h
      · have := inLim_le (lo := 24) (hi := 32) (by decide) h
        exact .inl ⟨by omega, by omega⟩
      · exact hY q h) (hk1.trans hkC) (hdf2.trans hm1.df) hsp2'
    fun q hq' => (hlvC q (hk01 q hq')).trans (hlv1 q)
  obtain ⟨N2, EN2, VN2⟩ := newvec_keepG hpre hk01 hS hf hkC hlvC (o := 336) (by omega)
    (fun j hj => by unfold Slot; omega) N1
  obtain ⟨M2, V2, S2, EM2, EV2⟩ := keepC hpre slot928 hk01 hS hf hkC hlvC (Nat.le_of_lt hi) M1 V1
    (ex' := [blkR st2.data.dmem (fa m 336) 16]) (by rw [EN2]) S1
  have kw : ∀ o, o + 8 ≤ 928 → 0 < o → word st2.data.dmem (fa m o) = word st.data.dmem (fa m o) := fun o ho h0 =>
    (fwordG hpre hk01 hS hf (by omega) fun j hj => by unfold Slot; omega).trans
      (wkeepLim hpre hf1 (lo := 24) (hi := 32) (by decide) (by omega) (.inr (by omega)))
  refine ⟨hpc2, hB2, hi0, ⟨⟨(hcs .rbp rfl).trans ((reg_all hm1 k0 (q := .rbp) (by simp)).trans L.lw.rbp),
    (hcs .r12 rfl).trans ((reg_all hm1 k0 (q := .r12) (by simp)).trans L.lw.r12),
    (kw 8 (by omega) (by omega)).trans (L.lw.w8.trans (by rw [kw 312 (by omega) (by omega)])),
    (kw 40 (by omega) (by omega)).trans L.lw.w40, (kw 56 (by omega) (by omega)).trans L.lw.w56,
    (kw 64 (by omega) (by omega)).trans L.lw.w64⟩,
    (hcs .rbx rfl).trans ((reg_of hm1 bx0).trans ((eval_ptr rfl 960).trans (r0_fa m 928))),
    (kw 16 (by omega) (by omega)).trans L.w16, M2, V2, N2, ?_, ⟨hV9, newblk_entry hk01 hN9⟩, ?_, ?_⟩⟩
  · rw [VN2, VN1]; exact L.sv
  · rw [hv9, hsrc, hn]; exact pt_eq hpre hB hf1 (by decide) hi
  · exact vsep_fresh M1 (by rw [EN2]; exact mapB_append (vec_map N1.1) (vs_map V1)) S2 EM2 EV2 hV9 hN9

end

end X86.Pilot.NodeAggChild
