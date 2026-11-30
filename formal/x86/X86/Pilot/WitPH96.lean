module

public import X86.Pilot.WitPH90
public import X86.Pilot.WitPHFree2
public import X86.Pilot.WitPHWalks96

/-!
# `Witness::prove`'s head: `mu` copied to the frame, its block freed (walk `w96`, cut 96 to 119)

Walk `w96` (`mu.len() == 16`, else the `ud2`; its sixteen elements copied to frame 8224; its capacity nonzero, else
past the `free`), then `free` of `mu`'s block (`hfCall`).
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept stkR nb2 run_ok)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`mu` to the frame, its block freed** (96 to 119). -/
theorem s96 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 400 ≤ K)
    (hfree : Spec (Labels.label "free") FreePre FreePost) : HStep C R K (H96 C R K k) (H119 C R K k) := by
  intro m hpre seg rl st a
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have bd := a.hk.bd
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  -- `mu`'s vector
  have mu0 : OwnV m st.data.dmem (at' (B m) 33856) (eqL ((instOf m).take 4)) := a.mu
  rw [aG] at mu0
  simp only [Nat.reduceAdd] at mu0
  obtain ⟨mV, mE, mF⟩ := mu0
  have hok := run_ok hpre
  have hn9 := hpre.sh.nLog
  have hlen : lenAt st.data.dmem (G m + BitVec.ofNat 64 33888) = 16 := by
    have e1 : (eqL ((instOf m).take 4)).length = 16 := by
      simp only [eqL, List.length_map, List.length_range, List.length_take, WitPChal.instOf_length, hok.1]
      rw [Nat.min_eq_left (by omega)]
    rw [← e1, ← mE]; simp [vecE, esAt]
  have hcap0 : capAt st.data.dmem (G m + BitVec.ofNat 64 33888) ≠ 0 := by have := mV.le; omega
  obtain ⟨mP0, mLv, mM, mN, mG, -⟩ := mV.own hcap0
  have h256 : 256 ≤ capAt st.data.dmem (G m + BitVec.ofNat 64 33888) * 16 := by have := mV.le; omega
  have mFr : FreshB m (ptrAt st.data.dmem (G m + BitVec.ofNat 64 33888))
      (capAt st.data.dmem (G m + BitVec.ofNat 64 33888) * 16) := mF hcap0
  have mA : Apart (ptrAt st.data.dmem (G m + BitVec.ofNat 64 33888)) 256 (G m) 87936 :=
    (freshApart hK hpre (by decide) (by decide) (fun i hi => mFr i (by omega)) (by omega) (by omega))
  rw [Apart] at mA
  have mN' := mN
  unfold NoWrap at mN'
  let E := Env.ofMachine st.data [(G m, 87936), (ptrAt st.data.dmem (G m + BitVec.ofNat 64 33888), 256)]
    (fun _ => 0) (Host.addrOf (k + 119)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩, ⟨mM.mono h256, mN.mono h256⟩] [hg, h0, h8, a1, a2, mA, mN', h256]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hm : Match E S96c st.data := by
    match_with using [S96c] [hrsp] [hg, h0, h8, a1, a2, hga]
    show E.load 0 33896 8 = _
    rw [load_eq (r := 0) rfl gM (by decide), Env.base_eq (r := 1) rfl]
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    show _ = _ + 0#64
    rw [BitVec.add_zero]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  have hL : E.load 0 33904 8 = 16#64 := by
    rw [hld 33904 (by decide)]
    apply BitVec.eq_of_toNat_eq
    have := hlen
    unfold lenAt at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
    exact this
  have hC : E.load 0 33888 8 ≠ 0#64 := fun h0 => by
    rw [hld 33888 (by decide)] at h0
    exact hcap0 (by unfold capAt; rw [h0]; rfl)
  walk_keep hp w96c hwf a.pc hm as st1 hm1 hc1 hpc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hL] at hc1
  · exfalso
    simp [CondsOk, AllOf, SBool.eval, Sym.eval, CmpOp.apply, hL, hC] at hc1
  ok_split w96c_ok with cs kp di sp l24 sy ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8488) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 8512) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8488 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hdi : reg st1.data .rdi = ptrAt st.data.dmem (G m + BitVec.ofNat 64 33888) := by
    refine (reg_of hm1 di).trans ?_
    show E.load 0 33896 8 = _
    rw [hld 33896 (by decide)]
    unfold ptrAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ob := a.ob
  rw [show ab m 33856 = G m + BitVec.ofNat 64 33888 from aG m 33856] at ob
  obtain ⟨hA, hP, ob1⟩ := ob.head
  have hwW := words_walk hm1 hwf (r := 0) (sz := 87936) (by rw [rg]; rfl) rfl w96c_keep
  have hwM := words_walk hm1 hwf (r := 0) (sz := 87936) (by rw [rg]; rfl) rfl sy
  have kb : ∀ x ∈ keep96, 24 ≤ x ∧ x + 8 ≤ 87936 := by decide
  have kw1 : ∀ x ∈ keep96, word st1.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) :=
    fun x hx => by
      rw [hwW (x, (Sym.load 0 x 8).eval E) (List.mem_map.mpr ⟨(x, .load 0 x 8), List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)]
      exact hld x (kb x hx).2
  have mw1 : ∀ j < 32, word st1.data.dmem (G m + BitVec.ofNat 64 (8256 + 8 * j)) =
      word st.data.dmem (ptrAt st.data.dmem (G m + BitVec.ofNat 64 33888) + BitVec.ofNat 64 (8 * j)) := fun j hj => by
    rw [hwM (8256 + 8 * j, (Sym.load 1 (8 * j) 8).eval E) (List.mem_map.mpr ⟨(8256 + 8 * j, .load 1 (8 * j) 8),
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, rfl⟩)]
    exact load_eq (r := 1) rfl (mM.mono h256) (by omega)
  refine hfCall hK hfree hpre bd a.hk.sep h (Nat.mul_pos (Nat.pos_of_ne_zero hcap0) (by decide)) hdi mP0 mLv mM mN mG
    mFr hP hpc1 fun st2 hpc2 hsp2 hf hko hlvO hcs2 bd2 sep2 hps => ?_
  have kw : ∀ x ∈ keep96, word st2.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) :=
    fun x hx => (hfWord1 hK hpre bd h mFr hf (kb x hx).1 (kb x hx).2).trans (kw1 x hx)
  have kf : ∀ o, 32 + o ∈ keep96 → fw m st2.data.dmem o = fw m st.data.dmem o := fun o ho => by
    unfold fw; rw [aG]; exact kw _ ho
  have cr : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs2 q hq).trans (reg_cs hm1 cs hq)
  have hpos : 0 < capAt st.data.dmem (G m + BitVec.ofNat 64 33888) * 16 :=
    Nat.mul_pos (Nat.pos_of_ne_zero hcap0) (by decide)
  have own : ∀ v xs, v + 0 ∈ keep96 → v + 8 ∈ keep96 → v + 16 ∈ keep96 →
      vb st.data.dmem (G m + BitVec.ofNat 64 v) ∈ [vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem →
      OwnV m st.data.dmem (G m + BitVec.ofNat 64 v) xs → OwnV m st2.data.dmem (G m + BitVec.ofNat 64 v) xs :=
    fun v xs h0 h8 h16 hv hO => hfOwn hK hpre h hpos mN hf hlvO hO
      (fun x hx => by
        rcases hx with rfl | rfl | rfl
        · exact kw _ h0
        · exact kw _ h8
        · exact kw _ h16)
      fun hc0 => (hA _ hv (by simp only [vb]; omega) (by simp only [vb]; exact Nat.mul_ne_zero hc0 (by decide))).symm
  have sg := a.hk.seg
  have rlv := a.hk.rl
  have lnv : OwnV m st.data.dmem (at' (B m) 3040) (eqL rl) := a.lanes
  rw [aG] at sg rlv lnv
  have mem784 : vb st.data.dmem (G m + BitVec.ofNat 64 816) ∈ [vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem := by
    simp only [old, aG]; simp
  have mem808 : vb st.data.dmem (G m + BitVec.ofNat 64 840) ∈ [vb st.data.dmem (ab m 3040)] ++ old m st.data.dmem := by
    simp only [old, aG]; simp
  have mem3040 : vb st.data.dmem (G m + BitVec.ofNat 64 3072) ∈ [vb st.data.dmem (ab m 3040)] ++
      old m st.data.dmem := by
    simp only [old, aG]; simp
  refine .done _ ⟨hpc2, ⟨bd2, sep2, a.hk.sgL, a.hk.rlL, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_,
      FsZ.keep hps a.hk.fz,
      onp_keep hps (fun o ho => by
        rcases ho with rfl | rfl | rfl | rfl <;> exact kf _ (by decide)) a.hk.onp⟩,
    hfTr hK hpre h hpos hP hps hko hlvO a.tr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [aG]; exact own _ _ (by decide) (by decide) (by decide) mem784 sg
  · rw [aG]; exact own _ _ (by decide) (by decide) (by decide) mem808 rlv
  · exact (kf 32 (by decide)).trans a.hk.sg
  · exact (kf 552 (by decide)).trans a.hk.sl
  · exact (kf 80 (by decide)).trans a.hk.args.ps
  · exact (kf 336 (by decide)).trans a.hk.args.self
  · exact (kf 184 (by decide)).trans a.hk.args.depth
  · exact (kf 136 (by decide)).trans a.hk.args.seg
  · exact (kf 160 (by decide)).trans a.hk.args.inst
  · exact (kf 208 (by decide)).trans a.hk.args.cmp
  · exact (kf 192 (by decide)).trans a.hk.args.cmn
  · exact (cr .rbp rfl).trans a.hk.rbp
  · exact (cr .rbx rfl).trans a.rbx
  · exact (cr .r13 rfl).trans a.r13
  · exact (cr .r15 rfl).trans (a.r15.trans (kf 792 (by decide)).symm)
  · exact (cr .r12 rfl).trans (a.r12.trans (kf 800 (by decide)).symm)
  · show OwnV m st2.data.dmem (at' (B m) 3040) _
    rw [aG]; exact own _ _ (by decide) (by decide) (by decide) mem3040 lnv
  · show esAt st2.data.dmem (at' (B m) 8224) 16 = _
    rw [aG, ← mE]
    unfold vecE
    rw [hlen]
    unfold esAt
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < 16 := List.mem_range.mp hj
    unfold eAt
    have w2 : ∀ x, x < 256 → x % 8 = 0 → word st2.data.dmem (G m + BitVec.ofNat 64 (32 + 8224) + BitVec.ofNat 64 x) =
        word st.data.dmem (ptrAt st.data.dmem (G m + BitVec.ofNat 64 33888) + BitVec.ofNat 64 x) := fun x hx h8' => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, hfWord1 hK hpre bd h mFr hf (by omega) (by omega)]
      have := mw1 (x / 8) (by omega)
      rw [show 8256 + 8 * (x / 8) = 32 + 8224 + x by omega, show 8 * (x / 8) = x by omega] at this
      exact this
    rw [w2 _ (by omega) (by omega), w2 _ (by omega) (by omega)]
  · rw [old_eq fun o ho => kf o (by rcases ho with rfl | rfl | rfl | rfl <;> decide),
      vb_fw (kf 3040 (by decide)) (kf 3048 (by decide))]
    exact ob1.keep hps

end

end

end X86.Pilot.WitPHead
