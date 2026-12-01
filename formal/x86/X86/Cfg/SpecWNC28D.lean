module

public import X86.Pilot.NC28Steps17
public import X86.Cfg.SpecWNC28C
public import X86.Cfg.SpecWMemcpy

/-!
# `Dense::table`'s pool task, every step's writes confined: the products, the copy, the fold, the output
-/

namespace X86.Pilot.NC28Steps13

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10 X86.Pilot.NC28Steps11 X86.Pilot.NC28Steps12

@[expose] public section

section
variable [XHostV]

/-- **A product** `j < 3` added to its accumulator, through product `j + 1`. -/
theorem ustepW {k : Nat} (hp : Placed code k)
  (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {b t q j : Nat} (hj : j < 3) (st : MachineState) (hU : U247 k m b t q j st) :
    Eventually (X86.wstep (Wt m)) (U247 k m b t q (j + 1)) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hU.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 247)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E (SU j) st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.r12, .lit (256 * (j + 1))), (.r13, .lit (256 * j)),
        (.r14, .ptr 0 (440 + 16 * j)), (.r15, .ptr 0 1632)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hU.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hU.r12, hU.r13, hU.r14.trans (eval_ptr rfl _).symm,
        hU.r15.trans (eval_ptr rfl _).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  obtain ⟨l, heq, hrbx, hl⟩ := uLeaf hj
  ok_split hl with s0 hc hdi hsi hdx h12 h13 h14 h15 hau hww hrg
  refine walk_thenW hp heq hwf ⟨by show Stop.RetOk E k l.stop; rw [s0]; rfl, trivial⟩
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) heq (wU_w j hj) rfl (by decide) (covG hpre)) hU.pc hm
    ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  rw [s0] at hpc1
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by lim_dec)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hW1 := ww_keep hpre hf1 (by lim_dec) hrbp1 hm1.df (hm1.kept hwf) hW (by lim_dec) (by lim_dec)
  have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym l.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hCh1 := ch_keep hpre hU.ch hf1 (by lim_dec) (by lim_dec)
  have hOp1 := op_keep hpre hU.op hf1 (by lim_dec) (by lim_dec)
  have hacc : ∀ w < 32, fw m st1.data.dmem (2656 + 256 * j + 8 * w) =
      fw m st.data.dmem (1632 + 8 * w) ^^^ fw m st.data.dmem (2656 + 256 * j + 8 * w) := fun w hw => by
    rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hau w (List.mem_range.mpr hw))]
    show BinOp.apply .xor .W64 ((Sym.load 0 (1632 + 8 * w) 8).eval E)
      ((Sym.load 0 (2656 + 256 * j + 8 * w) 8).eval E) = _
    rw [hld _ (by omega), hld _ (by omega)]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hoth : ∀ i < 4, i ≠ j → ∀ o, 2656 + 256 * i ≤ o → o + 8 ≤ 2912 + 256 * i →
      fw m st1.data.dmem o = fw m st.data.dmem o := fun i hi hij o ho1 ho2 =>
    fwL hpre hf1 (lo := 2656 + 256 * i) (hi := 2912 + 256 * i) (by lim_dec) ho1 ho2 (by omega)
  obtain ⟨oa1, oa2, oa3, oc1, oc2, oc3, oac⟩ := opsOk (i := j + 1) (by omega)
  refine mcallW (a := opA.getD (j + 1) 0) (c := opB.getD (j + 1) 0) hmul hpre oa1 oa2 oa3 oc1 oc2 oc3 oac hpc1
    hW1.rw.iv.it.bk.fx.cf hsp1 ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl _))
    ((hm1.regs .rsi _ hsi).trans ((hld _ (by omega)).trans (hU.op.pa (j + 1) (by omega))))
    ((hm1.regs .rdx _ hdx).trans ((hld _ (by omega)).trans (hU.op.pb (j + 1) (by omega))))
    fun st2 hpc2 hsp2 hprod hf2 hcf2 hsv => .done _ ?_
  refine ⟨hpc2, hU.lt, by omega, hsp2, (hsv.1 .rbx rfl).trans ((hm1.regs .rbx _ hrbx).trans hU.rbx),
    (hsv.1 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans (by
      rw [show j + 2 = j + 1 + 1 by omega]; rfl)), (hsv.1 .r13 rfl).trans (hm1.regs .r13 _ h13),
    (hsv.1 .r14 rfl).trans ((hm1.regs .r14 _ h14).trans ((eval_ptr rfl _).trans (by
      rw [show 456 + 16 * j = 440 + 16 * (j + 1) by omega]))),
    (hsv.1 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans (eval_ptr rfl _)),
    ww_keep hpre hf2 (by decide) (hsv.1 .rbp rfl) hsv.2.2 hsv.2.1 hW1 (by decide) (by decide),
    ac_next hU.ac hU.prod hacc hoth fun o ho1 ho2 =>
      fwL hpre hf2 (lo := 2656) (hi := 3680) (by decide) ho1 ho2 (by omega),
    ch_keep hpre hCh1 hf2 (by decide) (by decide), op_keep hpre hOp1 hf2 (by decide) (by decide),
    fun e he cc hc h hh => ?_⟩
  obtain ⟨a0, a1, b0, b1⟩ := opsW (i := j + 1) (by omega) hCh1 hOp1 he
  rw [hprod e he cc hc h hh, a0, a1, b0, b1]
  rfl

end

end

end X86.Pilot.NC28Steps13

namespace X86.Pilot.NC28Steps14

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps7
open X86.Pilot.NC28Steps8 X86.Pilot.NC28Steps9 X86.Pilot.NC28Steps10 X86.Pilot.NC28Steps11 X86.Pilot.NC28Steps12
open X86.Pilot.NC28Steps13

@[expose] public section

section
variable [XHostV]

/-- **A chunk's end**: the next chunk's head, or the item's sums. -/
theorem wstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b t q : Nat} (st : MachineState)
    (hU : U247 k m b t q 3 st) :
    Eventually (X86.wstep (Wt m)) (fun st' => C119 k m b t (q + 1) st' ∨ F279 k m b t st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hW := hU.ww
  have hB := hW.rw.iv.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SU 3) st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.r12, .lit (256 * (3 + 1))), (.r13, .lit (256 * 3)),
        (.r14, .ptr 0 (440 + 16 * 3)), (.r15, .ptr 0 1632)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hU.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hU.r12, hU.r13, hU.r14.trans (eval_ptr rfl _).symm,
        hU.r15.trans (eval_ptr rfl _).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wU3_ok with r0 f0 hau r14 rsi rbx ww
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have hcl : cnt m t - q - 1 < 2 ^ 64 := by have := cntLt (m := m) t; omega
  have hcU : cU.eval E = !decide (cnt m t - q - 1 = 0) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((Sym.load 0 152 8).eval E) ((Sym.load 0 152 8).eval E))
      (BitVec.ofNat 64 0)) = _
    rw [hld 152 (by decide), hU.ch.w152, eqz hcl]
  have key : ∀ st1 : MachineState, Match E wU3.S0 st1.data →
      rspOf st1.data = G m + BitVec.ofNat 64 128 ∧ st1.data.regs.get64 .rbx = BitVec.ofNat 64 (strd m) ∧
      st1.data.regs.get64 .r14 = BitVec.ofNat 64 (cAt m t (q + 1)) ∧
      st1.data.regs.get64 .rsi = BitVec.ofNat 64 (cnt m t - (q + 1)) ∧ Ww m b t st1 ∧
      Ac m t (q + 1) 0 st1.data.dmem := by
    intro st1 hm1
    have hf1 := frW hm1 hwf ww (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wU3.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [r0]; rfl) rfl ho
    have hacc : ∀ w < 32, fw m st1.data.dmem (2656 + 256 * 3 + 8 * w) =
        fw m st.data.dmem (1632 + 8 * w) ^^^ fw m st.data.dmem (2656 + 256 * 3 + 8 * w) := fun w hw => by
      rw [hw1 _ (by omega), beq_iff_eq.mp (List.all_eq_true.mp hau w (List.mem_range.mpr hw))]
      show BinOp.apply .xor .W64 ((Sym.load 0 (1632 + 8 * w) 8).eval E)
        ((Sym.load 0 (2656 + 256 * 3 + 8 * w) 8).eval E) = _
      rw [hld _ (by omega), hld _ (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hoth : ∀ i < 4, i ≠ 3 → ∀ o, 2656 + 256 * i ≤ o → o + 8 ≤ 2912 + 256 * i →
        fw m st1.data.dmem o = fw m st.data.dmem o := fun i hi hij o ho1 ho2 =>
      fwL hpre hf1 (lo := 2656 + 256 * i) (hi := 2912 + 256 * i) (by lim_dec) ho1 ho2 (by omega)
    refine ⟨(hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128), (hm1.regs .rbx _ rbx).trans hU.rbx, ?_, ?_,
      ww_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hW (by decide) (by decide),
      ac_four (ac_next hU.ac hU.prod hacc hoth fun _ _ _ => rfl)⟩
    · rw [hm1.regs .r14 _ r14, hld 144 (by decide), hU.ch.w144]
      unfold cAt
      rw [show 4096 * kk m t + 8 * q + 8 = 4096 * kk m t + 8 * (q + 1) by omega]
    · rw [hm1.regs .rsi _ rsi, hld 152 (by decide), hU.ch.w152, Nat.sub_sub]
  refine walk_thenW hp wU3 hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wU3 wU3_w rfl (by decide) (covG hpre)) hU.pc hm
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hc : cU.eval E = true := hc1.1
    rw [hcU] at hc
    have hlt : q + 1 < cnt m t := by
      have := hU.lt
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      omega
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := key st1 hm1
    exact ⟨hpc1, hlt, k1, k2, k3, k4, k5, k6⟩
  · have hc : cU.eval E = false := hc1.1
    rw [hcU] at hc
    have heq : q + 1 = cnt m t := by
      have := hU.lt
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
      omega
    obtain ⟨k1, -, -, -, k5, k6⟩ := key st1 hm1
    rw [heq] at k6
    exact ⟨hpc1, k1, k5.rw.iv, k6⟩

end

end

end X86.Pilot.NC28Steps14

namespace X86.Pilot.NC28Steps15

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps9

@[expose] public section

section
variable [XHostV]

/-- **The accumulators copied** to 1632. -/
theorem fstepW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState) (hF : F279 k m b t st) :
    Eventually (X86.wstep (Wt m)) (G288 k m b t) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hF.iv
  have hB := hV.it.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 288)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E SF st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hF.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  ok_split wF_ok with hc hdi hsi hdx hbx h14 hww hrg
  refine walk_thenW hp wF hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wF wF_w rfl (by decide) (covG hpre)) hF.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  unfold callOk at hc
  ok_split hc with hsp hbp
  have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
  have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
  have hV1 := iv_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hV (by decide) (by decide)
  have hAc1 := ac_keep hpre hF.ac hf1 (by decide)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 120 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 120)
  have hk1 : Kept m.dmem st1.data.dmem := hV1.it.bk.fx.cf.kept
  have hdi1 : Memcpy.dst st1.data = G m + BitVec.ofNat 64 1632 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1632)
  have hsi1 : Memcpy.src st1.data = G m + BitVec.ofNat 64 2656 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 2656)
  have hz1 : Memcpy.zone st1.data = G m + BitVec.ofNat 64 80 := by
    unfold Memcpy.zone
    rw [hsp1]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, g_add hpre (by decide), g_add hpre (by decide), BitVec.toNat_ofNat]
    omega
  have hlen : Memcpy.len st1.data = 1024 := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  obtain ⟨hmG1, hnG1⟩ := mapG hpre hk1
  have hd := frame_part hmG1 hnG1 (Kept.refl _) (o := 1632) (n := 1024) (by decide) (by decide)
  have hs := frame_part hmG1 hnG1 (Kept.refl _) (o := 2656) (n := 1024) (by decide) (by decide)
  have hzz := frame_part hmG1 hnG1 (Kept.refl _) (o := 80) (n := 48) (by decide) (by decide)
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlen, hdi1]; exact hd.1
    · rw [hlen, hdi1]; exact hd.2
    · rw [hlen, hsi1]; exact hs.1
    · rw [hlen, hsi1]; exact hs.2
    · rw [hlen, hdi1, hsi1]; exact frame_apart hnG1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hz1]; exact hzz.1
    · rw [hz1]; exact hzz.2
    · rw [hlen, hdi1, hz1]; exact frame_apart hnG1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hlen, hsi1, hz1]; exact frame_apart hnG1 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [hsp1, g_add hpre (by decide)]; omega
    · exact hm1.df.trans (hB.fx.cf.df.trans hpre.df)
  have hX : ∀ p, (InRange (Memcpy.dst st1.data) (Memcpy.len st1.data) p ∨ InRange (Memcpy.zone st1.data) 40 p) →
      limF m [(0, 1632, 2656), (0, 80, 120)] p := by
    intro p h
    rw [hlen, hdi1, hz1] at h
    exact inR2 hpre (by decide) (by decide) h
  refine CallFrame.stepW hV1.it.bk.fx.cf hpc1 hmc hP (fun p h => limW hpre (by decide) (hX p h))
    (X := limF m [(0, 1632, 2656), (0, 80, 120)])
    (fun d' hq => ⟨hq.2.2.1.mono hX, hq.2.2.2⟩) (ws_notF hpre (by decide))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hbytes, -, hf2', hsv2⟩ := hq
  have hf2 := hf2'.mono hX
  rw [hlen, hdi1, hsi1] at hbytes
  refine ⟨hpc2, by rw [rsp_back hsp1 hsp2], ?_, ?_,
    iv_keep hpre hf2 (by decide) (hcs2 .rbp rfl) hsv2.2.2 hsv2.2.1 hV1 (by decide) (by decide), ?_⟩
  · rw [hcs2 .rbx rfl, hm1.regs .rbx _ hbx]; exact eval_ptr rfl 1632
  · rw [hcs2 .r14 rfl, hm1.regs .r14 _ h14]
    show BinOp.apply .add .W64 ((Sym.load 0 232 8).eval E) (BitVec.ofNat 64 1) = _
    have hld : (Sym.load 0 232 8).eval E = fw m st.data.dmem 232 := load_eq (r := 0) rfl hmG (by decide)
    rw [hld, hV.w232, addB]
  · intro i hi e he cc hcc h hh
    have ho : 256 * i + accOff e cc h + 8 ≤ 1024 := by unfold accOff; omega
    have hc1 := hAc1 i hi e he cc hcc h hh
    simp only [Nat.not_lt_zero, ↓reduceIte] at hc1
    rw [← hc1]
    unfold fw
    rw [show G m + BitVec.ofNat 64 (1632 + 256 * i + accOff e cc h) =
        G m + BitVec.ofNat 64 1632 + BitVec.ofNat 64 (256 * i + accOff e cc h) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc],
      show G m + BitVec.ofNat 64 (2656 + 256 * i + accOff e cc h) =
        G m + BitVec.ofNat 64 2656 + BitVec.ofNat 64 (256 * i + accOff e cc h) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]]
    exact word_of_bytesOf hbytes hs.1 (hd.1.of_kept hsv2.2.1) ho

end

end

end X86.Pilot.NC28Steps15

namespace X86.Pilot.NC28Steps16

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps4 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps9
open X86.Pilot.XmulXAt (redX_eval)
open X86.Pilot.VecLanes (lanes4_lane)
open X86.Pilot.LayerMulAdd (xor128)

@[expose] public section

section
variable [XHostV]

/-- **An item's values** added to the partial: the next item, or the block's output. -/
theorem gstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b t : Nat} (st : MachineState)
    (hG : G288 k m b t st) :
    Eventually (X86.wstep (Wt m)) (fun st' => I43 k m b (t + 1) st' ∨ S370 k m b st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hV := hG.iv
  have hT := hV.it
  have hB := hT.bk
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  unfold NoWrap at hnG hnS
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E SG st.data := by
    have h0 : Match E (init [3712, 56] (F0 ++ [(.rbx, .ptr 0 1632)])) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hG.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, hG.rbx.trans (eval_ptr rfl 1632).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)
  have hld : ∀ o, o + 8 ≤ 3712 → E.load 0 o 8 = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hcoef : ∀ i < 4, ∀ cc < 2, (coefQ i cc).eval E = valW m t i cc := fun i hi cc hcc =>
    coefQ_eval E fun e he h hh => by
      rw [hld _ (by unfold accOff; omega)]
      exact hG.cp i hi e he cc hcc h hh
  obtain ⟨-, hhi, -, hhb⟩ := bnd hpre hB.lt
  have htl := hT.lt
  have htg := hT.ge
  have hcG : cG.eval E = !decide (t + 1 = hiB m b) := by
    show (!CmpOp.apply .eq .W64 ((Sym.reg .r14).eval E) ((Sym.load 0 224 8).eval E)) = _
    rw [show (Sym.reg .r14).eval E = _ from hG.r14, show (Sym.load 0 224 8).eval E = _ from hld 224 (by decide),
      hT.w224]
    simp only [CmpOp.apply, low_W64]
    rw [eqN (by omega) (by omega)]
  ok_split wG_ok with r0 f0 hkp hpo hww
  unfold frOk at f0
  ok_split f0 with hsp hbp
  have key : ∀ st1 : MachineState, Match E wG.S0 st1.data →
      rspOf st1.data = G m + BitVec.ofNat 64 128 ∧ st1.data.regs.get64 .r14 = BitVec.ofNat 64 (t + 1) ∧
      Bk m b st1 ∧ fw m st1.data.dmem 224 = BitVec.ofNat 64 (hiB m b) ∧ fw m st1.data.dmem 216 = ncP m ∧
      fw m st1.data.dmem 160 = mP m ∧ Pw m b (t + 1 - loB m b) st1.data.dmem := by
    intro st1 hm1
    have hf1 := frW hm1 hwf hww (m := m) (sz := 3712) rfl (by decide)
    have hrbp1 : st1.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      ((hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40)).trans hB.fx.rbp.symm
    have hw1 : ∀ o, o + 8 ≤ 3712 → fw m st1.data.dmem o = (loadSym wG.S0.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 3712) (by rw [r0]; rfl) rfl ho
    refine ⟨(hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128), (kp_reg hm1 hkp (by simp)).trans hG.r14,
      bk_keep hpre hf1 (by decide) hrbp1 hm1.df (hm1.kept hwf) hB (by decide),
      (fwL hpre hf1 (o := 224) (lo := 160) (hi := 232) (by decide) (by decide) (by decide) (by decide)).trans hT.w224,
      (fwL hpre hf1 (o := 216) (lo := 160) (hi := 232) (by decide) (by decide) (by decide) (by decide)).trans hT.w216,
      (fwL hpre hf1 (o := 160) (lo := 160) (hi := 232) (by decide) (by decide) (by decide) (by decide)).trans hT.w160,
      fun i hi cc hcc => ?_⟩
    have hx := List.all_eq_true.mp (List.all_eq_true.mp hpo i (List.mem_range.mpr hi)) cc (List.mem_range.mpr hcc)
    rw [hw1 _ (by omega), beq_iff_eq.mp hx]
    show BinOp.apply .xor .W64 ((coefQ i cc).eval E) (E.load 0 (320 + 16 * i + 8 * cc) 8) = _
    rw [hcoef i hi cc hcc, hld _ (by omega), hT.pw i hi cc hcc]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact part_succ htg
  refine walk_thenW hp wG hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 3712) wG wG_w rfl (by decide) (covG hpre)) hG.pc hm
      ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hc : cG.eval E = true := hc1.1
    rw [hcG] at hc
    have hlt : t + 1 < hiB m b := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      omega
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := key st1 hm1
    exact ⟨hpc1, k1, k2, ⟨k3, by omega, hlt, k4, k5, k6, k7⟩⟩
  · have hc : cG.eval E = false := hc1.1
    rw [hcG] at hc
    have heq : t + 1 = hiB m b := by
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
      exact hc
    obtain ⟨k1, -, k3, -, -, -, k7⟩ := key st1 hm1
    rw [heq] at k7
    exact ⟨hpc1, k1, k3, k7⟩

end

end

end X86.Pilot.NC28Steps16

namespace X86.Pilot.NC28Steps17

open X86.Sym X86.Code.F.New_call_256db43a X86.Pilot.NC28Walks X86.Pilot.NC28Model X86.Pilot.NC28Kit X86.Pilot.NC28Steps2
open X86.Pilot.NC28Steps3 X86.Pilot.NC28Steps5 X86.Pilot.NC28Steps6 X86.Pilot.NC28Steps9

@[expose] public section

section
variable [XHostV]

/-- **A block's output**: the next block's head, or the return. -/
theorem sstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {b : Nat} (st : MachineState)
    (hS : S370 k m b st) : Eventually (X86.wstep (Wt m)) (fun st' => H22 k m (b + 1) st' ∨ Ret m st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hB := hS.bk
  have h1 := hB.ge
  have h2 := hB.lt
  have hk := hB.fx.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hs0 := slot0 hpre h1 h2
  have hsa := slA hpre h1 h2
  have o0 := hpre.oNw
  unfold NoWrap oN at o0
  have hsb : 64 * (b - sOf m) + 64 ≤ 64 * (eOf m - sOf m) := by omega
  obtain ⟨hmL, hnL⟩ := part_ok hpre.oMap hpre.oNw hk (b := slotA m b) (n := 64) (by omega) (by unfold oN; omega)
  have hwf0 : (Env.ofMachine st.data [(G m, 3712), (SA m, 56), (slotA m b, 64)] (fun _ => 0) 0).WF := by
    refine Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmS, hnS⟩, ⟨hmL, hnL⟩, trivial⟩ ?_
    unfold NoWrap at hnG hnS hnL
    simp only [Env.ofMachine_regions]
    pairwise_apart
  let E := Env.ofMachine st.data [(G m, 3712), (SA m, 56), (slotA m b, 64)] (fun _ => 0) 0
  have hwf : E.WF := hwf0
  have hld : ∀ o, o + 8 ≤ 3712 → (Sym.load 0 o 8).eval E = fw m st.data.dmem o :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hm : Match E SS st.data := by
    have h0 : Match E (init [3712, 56, 64] (F0 ++ [])) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hS.rsp.trans (eval_ptr rfl 128).symm,
        hB.fx.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 3712) rfl]; omega)).withAlias ?_
    rw [Env.base_eq (b := slotA m b) (n := 64) rfl]
    show BinOp.apply .add .W64 ((Sym.load 0 176 8).eval E)
      (BinOp.apply .shl .W64 ((Sym.load 0 208 8).eval E) (BitVec.ofNat 64 6)) = _
    rw [hld 176 (by decide), hld 208 (by decide), hB.fx.c176, hB.w208, shlN _ 6 rfl]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold slotA
    simp
  have hE : eOf m < 2 ^ 64 := Nat.lt_of_le_of_lt hpre.eB (word m.dmem (bP m)).isLt
  have hb1 : b + 1 < 2 ^ 64 := by omega
  have hcS : cS.eval E = !decide (b + 1 = eOf m) := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 ((Sym.load 0 208 8).eval E) (BitVec.ofNat 64 1))
      ((Sym.load 0 200 8).eval E)) = _
    rw [hld 208 (by decide), hld 200 (by decide), hB.w208, hB.fx.c200, addB, toN (m.regs.get64 .rdx)]
    simp only [CmpOp.apply, low_W64]
    exact congrArg (!·) (eqN hb1 hE)
  have hX : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.regions = [3712, 56, 64] →
      slOk S = true → writesWithin S sLim = true → SameOutside st.data.dmem st'.data.dmem (XS m b) ∧
      ∀ i < 4, ∀ cc < 2, word st'.data.dmem (slotA m b + BitVec.ofNat 64 (16 * i + 8 * cc)) = outV m b i cc := by
    intro S st' hm' hr hsl hw
    refine ⟨(hm'.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, q1, q2⟩ => ?_,
      fun i hi cc hcc => ?_⟩
    · simp only [sLim, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · cases hbq
        exact .inl ⟨q1, q2⟩
      · cases hbq
        exact .inr ⟨q1, q2⟩
    · have hx := beq_iff_eq.mp (List.all_eq_true.mp hsl (2 * i + cc) (List.mem_range.mpr (by omega)))
      have hw2 : word st'.data.dmem (slotA m b + BitVec.ofNat 64 (8 * (2 * i + cc))) =
          (loadSym S.mem 2 (8 * (2 * i + cc)) 8).eval E :=
        hm'.word hwf (r := 2) (sz := 64) (by rw [hr]; rfl) rfl (by omega)
      rw [show 16 * i + 8 * cc = 8 * (2 * i + cc) by omega, hw2, hx, hld _ (by omega),
        show 320 + 8 * (2 * i + cc) = 320 + 16 * i + 8 * cc by omega]
      exact hS.pw i hi cc hcc
  ok_split wS_ok with r0 r1 f0 rcx sl0 ww0 ex1 sl1 ww1
  refine walk_thenW hp wS hwf (by walk_ret)
    (allWithin_cov wS wS_w (covFS hpre h1 h2 rfl rfl)) hS.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), trivial⟩
  · have hc : cS.eval E = true := hc1.1
    rw [hcS] at hc
    have hlt : b + 1 < eOf m := by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
      omega
    obtain ⟨hf, hsl⟩ := hX wS.S0 st1 hm1 r0 sl0 ww0
    unfold frOk at f0
    ok_split f0 with hsp hbp
    have hcf1 := hB.fx.cf.keep hf (xs_ws hpre h1 h2) hm1.df (hm1.kept hwf)
    have hfw : ∀ o, o + 8 ≤ 1632 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho =>
      fw_keep hpre hf (by omega) (xs_fw hpre h1 h2 ho)
    refine ⟨hpc1, by omega, hlt, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 128), ?_,
      ⟨(hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40), hcf1, (hfw 168 (by decide)).trans hB.fx.c168,
        (hfw 176 (by decide)).trans hB.fx.c176, (hfw 184 (by decide)).trans hB.fx.c184,
        (hfw 192 (by decide)).trans hB.fx.c192, (hfw 200 (by decide)).trans hB.fx.c200⟩,
      dn_next hpre h1 h2 hB.dn hf hsl⟩
    rw [hm1.regs .rcx _ rcx]
    show BinOp.apply .add .W64 ((Sym.load 0 208 8).eval E) (BitVec.ofNat 64 1) = _
    rw [hld 208 (by decide), hB.w208, addB]
  · have hc : cS.eval E = false := hc1.1
    rw [hcS] at hc
    have heq : b + 1 = eOf m := by
      simp only [Bool.not_eq_false', decide_eq_true_eq] at hc
      exact hc
    obtain ⟨hf, hsl⟩ := hX wS.S1 st1 hm1 r1 sl1 ww1
    have hcf1 := hB.fx.cf.keep hf (xs_ws hpre h1 h2) hm1.df (hm1.kept hwf)
    have hD := dn_next hpre h1 h2 hB.dn hf hsl
    rw [heq] at hD
    unfold exitOk at ex1
    ok_split ex1 with hsp hpop
    refine ⟨exit_ret (r := 1) rfl hmS (o := 48) (by decide) (hB.fx.cf.word_at (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp (k := 56) (by rw [← sa48 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      hD.done, hD.frame, exit_saved hm1 rfl hmS hpop (fun p hp => ?_) (fun q hq hn => ?_), hcf1.kept, hcf1.df⟩
    · simp only [pops, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
      · exact ⟨by decide, hB.fx.cf.word_at (by simp [ws])⟩
    · have := calleeSaved_mem hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact absurd (by simp [pops]) hn

end

end

end X86.Pilot.NC28Steps17
