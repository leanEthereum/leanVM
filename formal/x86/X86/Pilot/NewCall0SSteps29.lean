module

public import X86.Pilot.NewCall0SKit17
public import X86.Pilot.NewCall0SSteps28
public import X86.Code.F.Hints_digit_hints
import all X86.Pilot.NewCall0W4
public meta import X86.Code.F.New_call
public meta import X86.Sym

/-!
# `__aggregate_with`'s witness task (`New_call`): a layer's `digit_hints`

Given `digit_hints`' contract (`DigH`): `s1024`, `digit_hints(layer l's 64 digits at 1216, 3)` into the vector at
frame 2240 (`digS_of`, its block fresh and apart from the hints'). `g_pow`'s tables from the image.
-/

namespace X86.Pilot.NewCall0SSteps29

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Code.F.New_call X86.Pilot.NewCall0Model X86.Pilot.NewCall0Steps1 X86.Pilot.NewCall0XModel
  X86.Pilot.NewCall0XCuts X86.Pilot.NewCall0XKit X86.Pilot.NewCall0XKit2 X86.Pilot.NewCall0XKit4 X86.Pilot.NewCall0XKit8
  X86.Pilot.NewCall0XKit9 X86.Pilot.NewCall0SModel X86.Pilot.NewCall0SCuts X86.Pilot.NewCall0SComp
  X86.Pilot.NewCall0SKit X86.Pilot.NewCall0SKit5 X86.Pilot.NewCall0SKit7 X86.Pilot.NewCall0SKit8
  X86.Pilot.NewCall0SKit17 X86.Pilot.NewCall0SSteps9 X86.Pilot.NewCall0SSteps14 X86.Pilot.NewCall0W4
  X86.Pilot.PushLoopKit

@[expose] public section

variable [AllocModel] [XHost]

/-- **`digit_hints`** (1024 to 1029). -/
theorem s1024 {k : Nat} (hp : Placed code k)
    (hdh : Spec (Labels.label X86.Code.F.Hints_digit_hints.sym) DigH.Pre DigH.Post) : S1024 k := by
  intro m hpre hP i d0 l st hX
  obtain ⟨g0, -, g2, g3, g4, g5, g6⟩ := geo hpre
  have hK : KS = 65536 := rfl
  let E := Env.ofMachine st.data [(R m, 3392)] (fun _ => 0) (Host.addrOf (k + 1029)).toBitVec
  have hwf : E.WF := env0 hpre hX.sh.sb.cf.kept _
  have hm : Match E S1024 st.data := by
    have h0 : Match E (init [3392] [(.r12, .ptr 0 1232), (.r13, .ptr 0 1247), (.r14, .ptr 0 2256),
        (.r15, .ptr 0 192), (.rbx, .ptr 0 2256), (.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨(hX.pr.r12.trans (sp_r m 1216)).trans (eval_ptr rfl 1232).symm,
        (hX.pr.r13.trans (sp_r m 1231)).trans (eval_ptr rfl 1247).symm,
        (hX.pr.r14.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        (hX.pr.r15.trans (sp_r m 176)).trans (eval_ptr rfl 192).symm,
        (hX.rbx.trans (sp_r m 2240)).trans (eval_ptr rfl 2256).symm,
        hX.sh.sb.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 4) (by rw [Env.base_eq (b := R m) (n := 3392) rfl]; omega_only [g5])
  ok_split w1024_ok with kp bx cx dx si di sp r12 r13 r14 r15 ra ww rg
  walk_open hp w1024 hwf hX.pc hm [] [] as st1 hm1 hc1 hpc1
  have hB := hX.sh.sb
  have hf1 := frR hm1 hwf ww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hsp1 : rspOf st1.data = R m + BitVec.ofNat 64 8 := (reg_of hm1 sp).trans (eval_ptr rfl 8)
  have hrdi : reg st1.data .rdi = SP m + BitVec.ofNat 64 2240 :=
    (reg_of hm1 di).trans ((eval_ptr rfl 2256).trans (sp_r m 2240).symm)
  have hrsi : reg st1.data .rsi = SP m + BitVec.ofNat 64 1216 :=
    (reg_of hm1 si).trans ((eval_ptr rfl 1232).trans (sp_r m 1216).symm)
  have hrdx : reg st1.data .rdx = BitVec.ofNat 64 64 := reg_of hm1 dx
  have hrcx : reg st1.data .rcx = BitVec.ofNat 64 3 := reg_of hm1 cx
  have hl64 : DigH.lenOf st1.data = 64 := by unfold DigH.lenOf; rw [hrdx]; rfl
  have hs3 : DigH.szOf st1.data = 3 := by unfold DigH.szOf; rw [hrcx]; rfl
  have hR8 : (R m + BitVec.ofNat 64 8).toNat = (R m).toNat + 8 := r_off hpre (by decide)
  have hv : (SP m + BitVec.ofNat 64 96).toNat = (R m).toNat + 112 := by rw [sp_r]; exact r_off hpre (by decide)
  have he : (SP m + BitVec.ofNat 64 2240).toNat = (R m).toNat + 2256 := by rw [sp_r]; exact r_off hpre (by decide)
  have hc2 : (SP m + BitVec.ofNat 64 1216).toNat = (R m).toNat + 1232 := by rw [sp_r]; exact r_off hpre (by decide)
  have hW1 : (MallocKit.W 312 st1.data).toNat = (R m).toNat + 8 - (stack + 312) := by
    unfold MallocKit.W
    rw [hsp1]
    rw [toNat_below (by rw [hR8]; omega_only [g0, g3, hK]), hR8]
  have hW1' : (DigH.W st1.data).toNat = (R m).toNat + 8 - (stack + 312) := hW1
  have kG := hpre.kG
  unfold Apart at kG
  have hk01 : Kept d0 st1.data.dmem := hB.kp.trans hk1
  have hkm1 : Kept m.dmem st1.data.dmem := hB.k0.trans hk01
  have hlv1 : live st1.data.dmem = live st.data.dmem := live_walk hpre hf1 (by decide)
  have hfr0 : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (d0.get? q).isSome :=
    fun q h1 h2 => STKAt.mapped_in (z_d0 hpre hB) (r_in_Z hpre h1 h2)
  have tl := name_walk hpre hP hB hf1 loImg (by decide) (ImageFacts.gPow_tables hP.img).1 lo_len
  have th := name_walk hpre hP hB hf1 hiImg (by decide) (ImageFacts.gPow_tables hP.img).2 hi_len
  obtain ⟨gl, gh, gm⟩ := hP.gNw
  have hZ : ∀ {l : Label} {n : Nat}, ((X86.Code.image.find l).map fun p => usizes p.1) = some n → 0 < n →
      n < 2 ^ 64 → Apart (Labels.label l).toBitVec n (Z m) (stack + KS + 8) := fun hz h0 h1 =>
    ADEqT.apart_img hz h0 h1 hP.imgK (r := (Z m, stack + KS + 8)) List.mem_cons_self hpre.kNw
      (by show 0 < stack + KS + 8; omega_only [hK])
  have hG : ∀ {l : Label} {n : Nat}, ((X86.Code.image.find l).map fun p => usizes p.1) = some n → 0 < n →
      n < 2 ^ 64 → Apart (Labels.label l).toBitVec n base size := fun hz h0 h1 =>
    ADEqT.apart_img hz h0 h1 hP.imgK (r := (base, size)) (List.mem_cons_of_mem _ List.mem_cons_self) base_nw
      (Nat.pos_of_ne_zero (Nat.pos_iff_ne_zero.mp hP.sz))
  have zl : Apart GPow.loT 524288 (Z m) (stack + KS + 8) := hZ loImg (by decide) (by decide)
  have zh : Apart GPow.hiT 524288 (Z m) (stack + KS + 8) := hZ hiImg (by decide) (by decide)
  have zm : Apart GPow.mT 8 (Z m) (stack + KS + 8) := hZ mImg (by decide) (by decide)
  have hwin : ∀ {a : BitVec 64} {n : Nat}, Apart a n (Z m) (stack + KS + 8) →
      Apart a n (DigH.W st1.data) (stack + 320) := fun h => by
    unfold Apart at h ⊢; omega_only [h, hW1', g0, g2, g3, hK]
  have hcw : DigH.cwOf st1.data = SP m + BitVec.ofNat 64 1216 := hrsi
  have hout : DigH.outOf st1.data = SP m + BitVec.ofNat 64 2240 := hrdi
  have hdf1 : st1.data.df = false := hm1.df.trans (hB.cf.df.trans hpre.df)
  have hpre1 : DigH.Pre st1.data := by
    refine ⟨⟨by rw [hsp1, hR8]; omega_only [g0, g3, hK], ?_, ?_, ?_, hdf1⟩, by rw [hsp1, hR8]; omega_only [g5],
      by rw [hs3]; decide, by rw [hl64]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gl, ?_, gh,
      name_walk (l := GPow.mL) (bs := GPow.mBytes) hpre hP hB hf1 mImg (by decide)
        (Loaded.bytesAt (l := GPow.mL) (bs := GPow.mBytes) hP.img (by decide +kernel)) (by decide), gm, hP.gA,
      hwin zl, hwin zh, hwin zm, hG loImg (by decide) (by decide), hG hiImg (by decide) (by decide),
      hG mImg (by decide) (by decide), by unfold DigH.nG; rw [hl64, hs3]; decide⟩
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK])
        (by omega_only [hW1, g0, g2, g3, hK])).1
    · exact (part_ok hpre.kMap hpre.kNw hkm1 (by omega_only [hW1, g0, g2, g3, hK])
        (by omega_only [hW1, g0, g2, g3, hK])).2
    · unfold Apart; omega_only [hW1, kG, g0, g2, g3, hK]
    · rw [hcw, hl64]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hc2]; omega_only [g0, g2, g3, hK])
        (by rw [hc2]; omega_only [g0, g2, g3, hK])).1
    · rw [hcw, hl64]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [hc2]; omega_only [g0, g2, g3, hK])
        (by rw [hc2]; omega_only [g0, g2, g3, hK])).2
    · rw [hcw, hl64]; unfold Apart; rw [hc2]; omega_only [hW1', g0, g3, hK]
    · rw [hcw, hl64]; unfold Apart; rw [hc2]; omega_only [kG, g0, g2, g3, hK]
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK])
        (by rw [he]; omega_only [g0, g2, g3, hK])).1
    · rw [hout]
      exact (part_ok hpre.kMap hpre.kNw hkm1 (by rw [he]; omega_only [g0, g2, g3, hK])
        (by rw [he]; omega_only [g0, g2, g3, hK])).2
    · rw [hout]; unfold Apart; rw [he]; omega_only [hW1', g0, g3, hK]
    · rw [hout]; unfold Apart; rw [he]; omega_only [kG, g0, g2, g3, hK]
    · have := Mapped.of_bytesAt tl
      rwa [lo_len] at this
    · have := Mapped.of_bytesAt th
      rwa [hi_len] at this
  have hcw1 : DgAt st1.data.dmem (SP m + BitVec.ofNat 64 1216) (enL m i l) :=
    dg_walk hpre hf1 (by decide) hX.pk.dg
  refine call_leaf hpc1 hdh hpre1 fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨hvr, hel, hf2, hcs, hk2, hdf2⟩ := hQ
  rw [hout] at hvr hel hf2
  obtain ⟨-, hvv⟩ := digS_of (mc := st1.data) (dm := m.dmem) (by rw [hcw]; exact hcw1) hl64 hs3
    (gpE_eq tl th (ImageFacts.gPow_tables hP.img).1 (ImageFacts.gPow_tables hP.img).2) hel
  have hvN : NoWrap (SP m + BitVec.ofNat 64 96) 24 := by unfold NoWrap; rw [hv]; omega_only [g0, g6]
  have heN : NoWrap (SP m + BitVec.ofNat 64 2240) 24 := by unfold NoWrap; rw [he]; omega_only [g0, g6]
  have hWN : NoWrap (DigH.W st1.data) (stack + 312) := by unfold NoWrap; omega_only [hW1', g0, g3, g6, hK]
  have hbnw := base_nw (self := ‹AllocModel›)
  unfold NoWrap at hbnw
  -- The new block's bytes were not data memory at the call.
  have hnb : ∀ q, InRange (ptrAt st2.data.dmem (SP m + BitVec.ofNat 64 2240))
      (capAt st2.data.dmem (SP m + BitVec.ofNat 64 2240) * 16) q → st1.data.dmem.get? q = none :=
    fun q h => fresh_at (fun j hj => hvr.nb j hj not_in0) h
  have hfm : ∀ q, (R m).toNat ≤ q.toNat → q.toNat < (R m).toNat + 3392 → (st1.data.dmem.get? q).isSome :=
    fun q h1 h2 => hk01 q (hfr0 q h1 h2)
  refine (hat_move2 hX.sh.h (hf1.trans hf2) ?hv ?hB ?hlv).elim fun H2 hbl => ?_
  case hv =>
    intro k hk hq
    have hq' : (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 k).toNat = (R m).toNat + 112 + k := by
      rw [sp_add, r_off hpre (by omega_only [hk])]
      omega_only []
    rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      rw [hq'] at h2
      omega
    · rw [inRange_iff heN, he, hq'] at hq
      omega
    · have h1 := hfm (SP m + BitVec.ofNat 64 96 + BitVec.ofNat 64 k) (by rw [hq']; omega) (by rw [hq']; omega)
      rw [hnb _ hq] at h1
      exact absurd h1 (by decide)
    · rw [inRange_iff hbnw, hq'] at hq
      omega_only [hq, kG, g0, g2, g3, hK, hk]
    · rw [inRange_iff hWN, hW1', hq'] at hq
      omega_only [hq, g0, g3, hK, hk]
  case hB =>
    intro r hr hne k hk hq
    have fb := hX.sh.h.2.2 r hr hne
    have hf0 := fb.fresh k hk
    have hnw := fb.nw
    unfold NoWrap at hnw
    have hq' : (r.1 + BitVec.ofNat 64 k).toNat = r.1.toNat + k := toNat_add_ofNat _ _ (by omega)
    rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      dsimp only at h1 h2
      have h := hfr0 (r.1 + BitVec.ofNat 64 k) (by omega_only [h1]) (by omega_only [h2])
      rw [hf0] at h
      exact absurd h (by decide)
    · rw [inRange_iff heN, he] at hq
      have h := hfr0 (r.1 + BitVec.ofNat 64 k) (by omega_only [hq]) (by omega_only [hq])
      rw [hf0] at h
      exact absurd h (by decide)
    · have h := hk1 _ (fb.map k hk)
      rw [hnb _ hq] at h
      exact absurd h (by decide)
    · have hrg := fb.rg
      unfold Apart at hrg
      rw [inRange_iff hbnw, hq'] at hq
      omega_only [hq, hrg, hk]
    · rw [inRange_iff hWN, hW1'] at hq
      have h : (d0.get? (r.1 + BitVec.ofNat 64 k)).isSome :=
        STKAt.mapped_in (z_d0 hpre hB) (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
      rw [hf0] at h
      exact absurd h (by decide)
  case hlv =>
    intro r hr hne
    have fb := hX.sh.h.2.2 r hr hne
    have h0' := fb.map 0 fb.pos
    rw [BitVec.add_zero] at h0'
    rw [vr_live hvr (by decide) (hk1 _ h0'), hlv1]
  have hB2 : SB m i d0 st2 := by
    refine sb_move hpre hB (hf1.trans hf2) (fun q hq => ?_) (fun q hq => ?_) (hk01.trans hk2)
      (hdf2.trans hm1.df) (by rw [hsp2, hsp1, BitVec.add_assoc]; rfl)
      (fun q hq => by rw [vr_live hvr (by decide) (hk01 q hq), hlv1])
    · rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (r_in_Z hpre (by omega_only [h1]) (by omega_only [h2]))
      · rw [inRange_iff heN, he] at hq
        exact .inl (r_in_Z hpre (by omega_only [hq]) (by omega_only [hq]))
      · exact .inr (.inr (STPush.none_of_kept hk01 (hnb q hq)))
      · exact .inr (.inl hq)
      · rw [inRange_iff hWN, hW1'] at hq
        exact .inl (by rw [inRange_iff g4]; omega_only [hq, g0, g2, g3, hK])
    · intro o' ho'
      have h832 : 832 ≤ o' ∧ o' + 8 ≤ 3392 := by
        simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
      rcases hq with ⟨p, hp, h1, h2⟩ | hq | hq | hq | hq
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        exact .inl (by omega_only [h2, h832])
      · rw [inRange_iff heN, he] at hq
        have hfar : o' + 8 ≤ 2256 ∨ 2280 ≤ o' := by
          simp only [xbO, List.mem_cons, List.not_mem_nil, or_false] at ho'; omega
        rcases hfar with h | h
        · exact .inr (by omega_only [hq, h])
        · exact .inl (by omega_only [hq, h])
      · have hc : capAt st2.data.dmem (SP m + BitVec.ofNat 64 2240) ≠ 0 := fun hc => by
          rw [hc, Nat.zero_mul] at hq; exact not_in0 hq
        obtain ⟨-, -, -, o4, -, -⟩ := hvr.vec.own hc
        exact fresh_sbO hpre hB (Nat.mul_pos (Nat.pos_of_ne_zero hc) (by decide)) o4
          (fun j hj => STPush.none_of_kept hk01 (hvr.nb j hj not_in0)) hq o' ho'
      · rw [inRange_iff hbnw] at hq
        omega_only [hq, kG, g0, g2, g3, hK, h832]
      · rw [inRange_iff hWN, hW1'] at hq
        exact .inl (by omega_only [hq, h832, g0, g3, hK])
  have hfA : SameOutside st.data.dmem st2.data.dmem (WZ m [(0, 8, 16), (0, 2256, 2280)]) :=
    fun q hq => (hf1.trans hf2) q fun hy => by
      simp only [WZ, WY, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, not_or,
        Nat.not_lt, Nat.not_le] at hq
      rcases hy with ⟨p, hp, h1, h2⟩ | hy | hy | hy | hy
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        subst hp
        dsimp only at h1 h2
        omega
      · rw [inRange_iff heN, he] at hy
        omega
      · have h1 := hfm q (by omega) (by omega)
        rw [hnb _ hy] at h1
        exact absurd h1 (by decide)
      · rw [inRange_iff hbnw] at hy
        omega_only [hy, hq, kG, g0, g2, g3, hK]
      · rw [inRange_iff hWN, hW1'] at hy
        omega_only [hy, hq, g0, g3, hK]
  have R : ∀ q ∈ [Reg64.rbp, .rbx, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (hcs .rbp rfl).trans (reg_all hm1 kp (q := .rbp) (by simp))
      · exact (hcs .rbx rfl).trans ((reg_of hm1 bx).trans ((eval_ptr rfl 2256).trans
          ((sp_r m 2240).symm.trans hX.rbx.symm)))
      · exact (hcs .r12 rfl).trans ((reg_of hm1 r12).trans ((eval_ptr rfl 1232).trans
          ((sp_r m 1216).symm.trans hX.pr.r12.symm)))
      · exact (hcs .r13 rfl).trans ((reg_of hm1 r13).trans ((eval_ptr rfl 1247).trans
          ((sp_r m 1231).symm.trans hX.pr.r13.symm)))
      · exact (hcs .r14 rfl).trans ((reg_of hm1 r14).trans ((eval_ptr rfl 2256).trans
          ((sp_r m 2240).symm.trans hX.pr.r14.symm)))
      · exact (hcs .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 192).trans
          ((sp_r m 176).symm.trans hX.pr.r15.symm)))
  exact .done _ ⟨hpc2, ⟨hB2, H2⟩, pk_wz hpre hfA (by decide) hX.pk (R .rbp (by simp)),
    ⟨(R .r13 (by simp)).trans hX.pr.r13, (R .r14 (by simp)).trans hX.pr.r14, (R .r15 (by simp)).trans hX.pr.r15,
      (R .r12 (by simp)).trans hX.pr.r12⟩,
    vat_new hvr hk01 hvv, dsep_new hX.sh.h hk1 hbl hvr, (R .rbx (by simp)).trans hX.rbx⟩

end

end X86.Pilot.NewCall0SSteps29
