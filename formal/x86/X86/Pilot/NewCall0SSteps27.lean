module

public import X86.Pilot.NewCall0SKit10
public import X86.Pilot.NewCall0SKit16
public import X86.Pilot.NewCall0SSteps14
public import X86.Pilot.NewCall0XSteps5
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a digit hint pushed

Given `Hints::push` on the streams with liveness (`STHLv.PH 328`, from a nonempty registry): `s1043`, hint `g`'s two
words (R12, R15) stored in the fresh block, the vector `[block, 1, 1]` at 2240, pushed as stream `digits`' entry
(`ph_callS`). The digits' vector's block (R13) stays, apart from the new hints' blocks (`bsep_push`).
-/

namespace X86.Pilot.NewCall0SSteps27

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Code.F.New_call X86.Pilot.NewCall0Model
  X86.Pilot.ADCallees X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit
  X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit2 X86.Pilot.NewCall0SKit6 X86.Pilot.NewCall0SKit7
  X86.Pilot.NewCall0SKit8 X86.Pilot.NewCall0SKit9 X86.Pilot.NewCall0SKit10 X86.Pilot.NewCall0SKit16
  X86.Pilot.NewCall0SBytes X86.Pilot.NewCall0SSteps7 X86.Pilot.NewCall0SSteps14 X86.Pilot.NewCall0W4

@[expose] public section

theorem elV_getD {d : DataMem} {p : BitVec 64} {n g : Nat} (hg : g < n) :
    (elV d p n).getD g 0 = word128 d (p + BitVec.ofNat 64 (16 * g)) := by
  simp [elV, hg]

variable [AllocModel] [XHost] {m : MachineData} {i : Nat} {d0 : DataMem}

/-- **A digit hint's push** (1043 to 1055). -/
theorem s1043 {k : Nat} (hp : Placed code k) (hph : 0 < size → STHLv.PH 328) : S1043 k := by
  intro m hpre hP i d0 ⟨l, g⟩ st hX
  dsimp only at hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  have hkm := hX.sh.sb.cf.kept
  obtain ⟨hmR, hnR⟩ := mapR hpre hkm
  have hl3 : l < 3 := hX.gk.pk.lf.lt
  have hg : g < 22 := hX.gk.lt
  obtain ⟨hp0, fb⟩ := hX.blk'
  have fb13 := hX.gk.blk
  have hcap := hX.gk.cap
  have hmR0 : Mapped d0 (R m) 3392 :=
    (part_ok (z_d0 hpre hX.sh.sb) hpre.kNw (Kept.refl _) (b := R m) (n := 3392) (by omega) (by omega)).1
  have aRB : Apart (R m) 3392 (st.data.regs.get64 .rax) 16 := by
    have := apart_fresh fb.pos (by decide) fb.nw fb.fresh hmR0
    unfold Apart at this ⊢
    omega
  let E := Env.ofMachine st.data [(R m, 3392), (st.data.regs.get64 .rax, 16)] (fun _ => 0)
    (Host.addrOf (k + 1055)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmR, hnR⟩, ⟨fb.map, fb.nw⟩, trivial⟩ (List.pairwise_pair.mpr aRB)
  have hal : (Sym.reg .rax).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [Env.base_eq (b := st.data.regs.get64 .rax) (n := 16) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl,
      BitVec.add_zero]
    rfl
  have hm : Match E S1043 st.data := by
    have h0 : Match E (init [3392, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact (h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])).withAlias
      hal
  obtain ⟨N, hN, hN0, hNl⟩ : ∃ N, st.data.regs.get64 .rax = BitVec.ofNat 64 N ∧ N ≠ 0 ∧ N < 2 ^ 64 :=
    ⟨(st.data.regs.get64 .rax).toNat, by simp, fun h => hp0 (BitVec.eq_of_toNat_eq (by simp [h])), BitVec.isLt _⟩
  ok_split w1043_ok with cs0 kp0 sp0 mem0 rg0 cs1 kp cx dx si di sp ra l72 l64 l56 b8 b0 ww rg
  walk_open hp w1043 hwf hX.pc hm [hN] [hN0, hNl] as st1 hm1 hc1 hpc1
  have hf : SameOutside st.data.dmem st1.data.dmem fun q =>
      WY m ([(0, 8, 16), (0, 2256, 2280), (1, 0, 16)].filter fun p => p.1 == 0) q ∨
        InRange (st.data.regs.get64 .rax) 16 q :=
    fr2 hm1 hwf ww (by decide) fb.nw
  have hk1 := hm1.kept hwf
  let stv : MachineState := { st with data := { st.data with dmem := st1.data.dmem } }
  obtain ⟨hshv, hbv, hsepv, hblv⟩ := sh_blk (st' := stv) hpre hX.sh ⟨hp0, fb⟩ hX.sep hf (fun q hq => by
    rcases hq with hq | hq
    · exact .inl (stk_wy hpre (by decide) (by decide) hq)
    · exact .inr hq) hk1 rfl hX.sh.sb.rsp
  have W : ∀ o, o + 8 ≤ 3392 → word st1.data.dmem (R m + BitVec.ofNat 64 o) = (loadSym w1043.S1.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 3392) (by rw [rg]; rfl) rfl ho
  have Wb : ∀ o, o + 8 ≤ 16 →
      word st1.data.dmem (st.data.regs.get64 .rax + BitVec.ofNat 64 o) = (loadSym w1043.S1.mem 1 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 1) (o := o) (sz := 16) (by rw [rg]; rfl) rfl ho
  have w56 := W 2256 (by decide)
  have w64 := W 2264 (by decide)
  have w72 := W 2272 (by decide)
  rw [l56] at w56
  rw [l64] at w64
  rw [l72] at w72
  have wb0 := Wb 0 (by decide)
  have wb8 := Wb 8 (by decide)
  rw [b0] at wb0
  rw [b8] at wb8
  have e2240 : ∀ o, SP m + BitVec.ofNat 64 2240 + BitVec.ofNat 64 o = R m + BitVec.ofNat 64 (2256 + o) := fun o => by
    rw [sp_r, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hv0 : Mapped d0 (SP m + BitVec.ofNat 64 2240) 24 := by
    rw [sp_r]
    exact mapped_shift hmR0 (by decide)
  have hrbp : st.data.regs.get64 .rbp = 1 := hX.gk.pk.rbp
  have hV := vat1 hbv hv0 (by rw [sp_r]; exact w56.trans hrbp) (by rw [e2240]; exact w64)
    (by rw [e2240]; exact w72.trans hrbp)
  have hcap1 : capAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = 1 := by
    unfold capAt
    rw [sp_r, w56]
    exact congrArg BitVec.toNat hrbp
  have hptr : ptrAt st1.data.dmem (SP m + BitVec.ofNat 64 2240) = st.data.regs.get64 .rax := by
    unfold ptrAt; rw [e2240]; exact w64
  have hD : DSep st1.data.dmem (SP m + BitVec.ofNat 64 96) (SP m + BitVec.ofNat 64 2240)
      (hsDig m.dmem (sT m i) l (enL m i l) g (hsOf m i l)) := fun x hx hne _ => by
    rw [hptr, hcap1, Nat.one_mul]
    exact hsepv x hx hne
  have a8 : st.data.regs.get64 .rax + BitVec.ofNat 64 0 + BitVec.ofNat 64 8 =
      st.data.regs.get64 .rax + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hes : word128 st1.data.dmem (st.data.regs.get64 .rax + BitVec.ofNat 64 0) =
      (digS m.dmem (enL m i l)).getD g 0 := by
    rw [← hX.gk.els, elV_getD hg, ← hX.gk.rbx, word128, word128, a8, wb0, wb8]
    rw [← hX.r12, ← hX.r15]
    rfl
  have hlab := hP.lab 24 (by simp)
  refine ph_callS (hph hP.sz) hpre hP hshv (fit_dig m i hl3 hg) (by decide) (by decide) hV hD
    (st1 := st1) (fun _ _ => rfl) (Kept.refl _) hm1.df ((reg_of hm1 sp).trans (eval_ptr rfl 8))
    ((reg_of hm1 di).trans ((eval_ptr rfl 112).trans (sp_r m 96).symm)) sizeS24
    (nameS 24 "digits" (by simp) hP.img) (by decide +kernel) (by decide) (by decide) hlab
    ((reg_of hm1 si).trans (NewCall0XSteps5.trunc_lab _ hlab)) (reg_of hm1 dx)
    ((reg_of hm1 cx).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)) hpc1
    fun st2 hpc2 hsh2 hcs hfk hkB hnb => .done _ ?_
  rw [hes] at hsh2 hnb
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 2256, 2280), (0, 112, 136)]) :=
    (hf.trans (fks_wz hpre hfk)).mono fun q hq => by
      rcases hq with (hq | hq) | hq
      · exact wz_of_wy (by decide) hq
      · rw [inRange_iff fb.nw] at hq
        unfold Apart at aRB
        exact .inr (by omega)
      · rcases hq with hq | hq
        · exact wz_of_wy (by decide) hq
        · exact .inr hq
  have R : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs q hq).trans (reg_cs hm1 cs1 hq)
  have e13 := R .r13 rfl
  have hw24 : word st2.data.dmem (SP m + BitVec.ofNat 64 24) = word st.data.dmem (SP m + BitVec.ofNat 64 24) :=
    word_wz hpre hfA (by decide)
  -- The digits' vector's block through the walk and the push.
  have nw13 := fb13.nw
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk2 hpre hf (by decide) fb.nw fb.rg
  have hK13 : ∀ q, InRange (st.data.regs.get64 .r13) ((word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16) q →
      st2.data.dmem.get? q = st.data.dmem.get? q ∧ live st2.data.dmem q = live st.data.dmem q := fun q hq => by
    have hq0 : d0.get? q = none := fresh_at fb13.fresh hq
    have hnr : ¬InRange (st.data.regs.get64 .rax) 16 q := notIn_apart nw13 fb.nw hq
      (by have := hX.ap; unfold Apart at this ⊢; omega)
    have e1 : st1.data.dmem.get? q = st.data.dmem.get? q := fresh_walk2 hpre hX.sh.sb hf (by decide) hq0 hnr
    have hm0 : (st.data.dmem.get? q).isSome := by
      have := fb13.map _ hq
      rwa [inRange_at] at this
    have hnin : ¬InAny (hBlksOf stv.data.dmem (SP m + BitVec.ofNat 64 96)
        (hsDig m.dmem (sT m i) l (enL m i l) g (hsOf m i l))) q := fun ⟨r, hr, hin⟩ => by
      rw [hblv] at hr
      have hr0 : r.2 ≠ 0 := fun e => by unfold InRange at hin; omega
      exact notIn_apart nw13 (hX.sh.h.2.2 r hr hr0).nw hq (hX.db r hr hr0) hin
    obtain ⟨k1, k2⟩ := hkB q (show (st1.data.dmem.get? q).isSome by rw [e1]; exact hm0) hq0 hnin
      (notIn_apart nw13 base_nw hq fb13.rg)
    exact ⟨k1.trans e1, k2.trans (by show live st1.data.dmem q = _; rw [hlv1])⟩
  have hK13' : ∀ j < (word st.data.dmem (SP m + BitVec.ofNat 64 24)).toNat * 16,
      st2.data.dmem.get? (st.data.regs.get64 .r13 + BitVec.ofNat 64 j) =
        st.data.dmem.get? (st.data.regs.get64 .r13 + BitVec.ofNat 64 j) := fun j hj =>
    (hK13 _ (by
      have := fb13.nw
      unfold NoWrap at this
      unfold InRange
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      omega)).1
  have hlv13 : live st2.data.dmem (st.data.regs.get64 .r13) = live st.data.dmem (st.data.regs.get64 .r13) :=
    (hK13 _ (by unfold InRange; rw [BitVec.sub_self]; simp only [BitVec.toNat_zero]; omega)).2
  refine ⟨hpc2, by rw [hsDig_succ]; exact hsh2, ⟨pk_wz hpre hfA (by decide) hX.gk.pk (R .rbp rfl), hg,
    by rw [hw24]; exact hcap, ?_, ?_, by rw [R .r14 rfl, e13]; exact hX.gk.r14,
    by rw [R .rbx rfl, e13]; exact hX.gk.rbx⟩, ?_⟩
  · rw [e13, ← hX.gk.els]
    refine List.map_congr_left fun t ht => word128_congr fun j hj => ?_
    have := List.mem_range.mp ht
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hK13' _ (by omega)
  · rw [e13, hw24]
    exact ⟨fb13.pos, fb13.nw, fun j hj => by rw [hK13' j hj]; exact fb13.map j hj, fb13.rg, fb13.fresh,
      by rw [hlv13]; exact fb13.lv⟩
  · show BSep m st2.data.dmem (hsDig m.dmem (sT m i) l (enL m i l) (g + 1) (hsOf m i l)) _ _
    rw [e13, hw24, hsDig_succ]
    refine bsep_push (d := st1.data.dmem) (by omega) nw13 (fb13.map.of_kept hk1) (fun x hx hx0 => ?_)
      (fun x hx hx0 => (hsh2.h.2.2 x hx hx0).nw) hnb
    rcases List.mem_cons.mp hx with rfl | hx
    · have hb : blkR stv.data.dmem (SP m + BitVec.ofNat 64 2240) 16 = (st.data.regs.get64 .rax, 16) := by
        show (ptrAt st1.data.dmem _, blkAt st1.data.dmem _ 16) = _
        unfold blkAt
        rw [hptr, hcap1]
        rfl
      rw [hb]
      refine ⟨fb.nw, ?_⟩
      have := hX.ap
      dsimp only
      unfold Apart at this ⊢
      omega
    · rw [hblv] at hx
      exact ⟨(hX.sh.h.2.2 x hx hx0).nw, hX.db x hx hx0⟩

end

end X86.Pilot.NewCall0SSteps27
