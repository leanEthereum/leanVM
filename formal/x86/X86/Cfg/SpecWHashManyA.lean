module

public import X86.Cfg.SpecWHashManyKit

/-!
# `hash_many_from_state_uninit`, every step's writes confined: the setup, a group's head, the blocks

The pilot's `entryE`, `entryP`, `gHead` (`memset`), `bcast` (`memcpy`), `start`, `kcall` (`permute::<Avx2>`),
`kturn`, `kstep`, `knext`, `words`, `blocks` over `wstep (Wt m)`.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.HashFromState (hiS blkS hiS_eval blkS_eval div136)
open X86.Pilot.KeccakF (tbl)

@[expose] public section

section
variable [XHostV]

theorem entryEW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (P10 k m) ⟨m, Host.addrOf k⟩ := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  obtain ⟨hmS, hnS⟩ := mapSA hpre (Kept.refl m.dmem)
  let E := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SE m := match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa_add m)).symm, trivial⟩
    trivial trivial trivial
  ok_split wE_ok with hsp hbp hkp h0 h8 h16 h24 h32 h40 hww hr
  refine walk_thenW hp wE hwf (by walk_ret)
    (allWithin_box wE wE_w (r := 0) (lo := 0) (hi := 48) rfl (by decide) (covSA hpre)) rfl hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (SA m) 48) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 56) (lo := 0) (hi := 48) rfl (hnS.mono (by omega))
      (by decide)
    simpa only [BitVec.add_zero, Nat.sub_zero, E, Env.ofMachine_mem0] using h
  have hW : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (SA m + BitVec.ofNat 64 o) = (loadSym wE.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 56) (by rw [hr]; rfl) rfl ho
  have hreg : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9] ++ [.rbx, .r12, .r13, .r14, .r15],
      st1.data.regs.get64 q = m.regs.get64 q := fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  refine ⟨hpc1, ⟨fun p hp => ?_, hm1.df, hm1.kept hwf⟩, (hm1.regs .rsp _ hsp).trans ?_,
    (hm1.regs .rbp _ hbp).trans (eval_ptr rfl 40), fun q hq => hreg q (List.mem_append_left _ hq), hf1⟩
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hW 0 (by decide), h0]; rfl
    · rw [hW 8 (by decide), h8]; rfl
    · rw [hW 16 (by decide), h16]; rfl
    · rw [hW 24 (by decide), h24]; rfl
    · rw [hW 32 (by decide), h32]; rfl
    · rw [hW 40 (by decide), h40]; rfl
    · refine (hf1.word fun t ht => ?_).trans (by rw [sa_add])
      unfold NoWrap at hnS
      range_omega
  · show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E)
      (BitVec.ofNat 64 18446744073709551584)) (BitVec.ofNat 64 1920) = F m
    rw [ptr0 rfl]
    rfl

/-- **The setup**: the asserts, the frame's words; to the first group's head, or past the groups. -/
theorem entryPW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) (st : MachineState) (h : P10 k m st) :
    Eventually (wstep (Wt m)) (fun st => H72 k m 0 st ∨ R304 k m st) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hk : Kept m.dmem st.data.dmem := h.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have eN := hpre.eNw
  have eK := hpre.eK
  unfold NoWrap at eN
  unfold Apart at eK
  have hEb : BytesAt st.data.dmem (tbl endL) endBytes := hpre.eAt.of_sameOutside h.frame fun j hj hin => by
    rw [inRange_iff (by omega)] at hin
    have hj' : j < 8 := hj
    rw [toNat_add_ofNat _ _ (by omega)] at hin
    omega
  have hmE : Mapped st.data.dmem (tbl endL) 8 := X86.Mapped.of_bytesAt hEb
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56), (tbl endL, 8)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm : Match E SP st.data := by
    have h0 : Match E (init [2112, 56, 8] [(.rsp, .ptr 0 1024)] [(endL, 2)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
        ⟨h.rsp.trans (by rw [fg]; exact (eval_ptr rfl 1024).symm), trivial⟩
        ⟨Env.base_eq rfl, trivial⟩ trivial trivial
    exact (h0.withAlign (r := 0) (k := 5) (by align_omega)).withKnownTable (r := 2)
      (by rw [Env.base_eq (b := tbl endL) (n := 8) rfl]; exact hEb) endW_ok
  have hreg : ∀ q ∈ [Reg64.rdi, .rsi, .rdx, .rcx, .r8, .r9], E.regs q = m.regs.get64 q := h.regs
  have hrdi := hreg .rdi (by simp)
  have hrsi := hreg .rsi (by simp)
  have hrdx := hreg .rdx (by simp)
  have hrcx := hreg .rcx (by simp)
  have hr8 := hreg .r8 (by simp)
  have hr9 := hreg .r9 (by simp)
  have hol := hpre.oAl
  have holt := hpre.oLt
  have hdl := P.dl
  unfold olenOf at hol holt
  unfold dlenOf nOf olenOf lenOf at hdl
  have hmask : maskS.eval E = BitVec.ofNat 64 (128 * ngOf m) := by
    show BitVec.ofNat 64 9223372036854775680 &&& E.regs .r9 = _
    rw [hr9, mask63 _ holt]
    unfold ngOf nOf olenOf
    rw [Nat.div_div_eq_div_mul]
  have hng : 128 * ngOf m < 2 ^ 64 := by unfold ngOf nOf olenOf; omega
  have hframe : ∀ (S : SState) (st' : MachineState), Match E S st'.data →
      writesWithin S [(0, 1048, 1312)] = true →
      SameOutside m.dmem st'.data.dmem (Wr m 0) ∧ CallFrame m (SA m) (ws m) st'.data := fun S st' hm' hww => by
    have hf := hm'.sameOutside_range hwf hww (r := 0) (sz := 2112) (lo := 1048) (hi := 1312) rfl
      (hnG.mono (by omega)) (by decide)
    refine ⟨(h.frame.trans hf).mono fun q hq => .inr (hq.elim (saT hpre) (gT hpre (by omega))),
      h.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)⟩
  refine walk_thenW hp wP hwf (by walk_ret)
    (allWithin_box wP wP_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) h.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · exfalso
    have hc1 : (SBool.not (SBool.cmp .eq .W8 (.bin .and .W8 (.reg .r9) (.lit 31)) (.lit 0))).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, hr9, al32 _ hol, Bool.not_true] at hc1
    exact Bool.false_ne_true hc1
  · exfalso
    have hc1 : (SBool.not (SBool.cmp .eq .W64 (.reg .rsi) (.bin .mul .W64 (.bin .shr .W64 (.reg .r9) (.lit 5))
      (.reg .rdx)))).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hr9, hrsi, hrdx, shrN _ (show 5 < 64 by decide),
      Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at hc1
    apply hc1
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have := (m.regs.get64 .rsi).isLt
    rw [Nat.mod_eq_of_lt (show (m.regs.get64 .r9).toNat / 2 ^ 5 < 2 ^ 64 by omega), ← hdl, Nat.mod_eq_of_lt this]
  · -- Past the groups.
    ok_split wP_2 with hsp h12 h15 hsi hkp hw96 hw104 hw112 hw120 hw128 hww hr
    have hc1 : (SBool.cmp .eq .W64 maskS (.lit 0)).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hmask, beq_iff_eq] at hc1
    have hng0 : ngOf m = 0 := by
      have := congrArg BitVec.toNat hc1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hng] at this
      omega
    obtain ⟨hfr, hcf⟩ := hframe _ st' hm' (by
      refine List.all_eq_true.mpr fun w hw => ?_
      have := List.all_eq_true.mp hww w hw
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at this ⊢
      omega)
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S2.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', hcf, ⟨fun p hp => ?_, hm'.df.trans h.cf.df, h.cf.kept.trans (hm'.kept hwf)⟩,
      (hm'.regs .rsp _ hsp).trans (by rw [fg]; exact eval_ptr rfl 1024), (hkq .rbp (by simp)).trans h.rbp,
      (hm'.regs .r12 _ h12).trans hrdx, (hm'.regs .r15 _ h15).trans hrcx, (hm'.regs .rsi _ hsi).trans hrsi,
      fun i hi => absurd hi (by omega), by rw [hng0]; exact hfr⟩
    simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · rw [hW 1096 (by decide), hw96]; exact hr9
    · rw [hW 1104 (by decide), hw104]
      show BinOp.apply .shr .W64 (E.regs .r9) (BitVec.ofNat 64 5) = _
      rw [hr9, shrN _ (by decide)]; rfl
    · rw [hW 1112 (by decide), hw112]; exact hrsi
    · rw [hW 1120 (by decide), hw120]; exact hrdi
    · rw [hW 1128 (by decide), hw128]; exact hr8
  · -- The first group.
    ok_split wP_3 with hsp hdx hdi hbx h12 h13 h15 hsi hkp hsl hww hr
    have hc1 : (SBool.cmp .eq .W64 maskS (.lit 0)).eval E = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hmask, beq_eq_false_iff_ne, ne_eq] at hc1
    have hng1 : 1 ≤ ngOf m := by
      rcases Nat.eq_zero_or_pos (ngOf m) with h0 | h0
      · exact absurd (by rw [h0]) hc1
      · exact h0
    obtain ⟨hfr, hcf⟩ := hframe _ st' hm' hww
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S3.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    simp only [slotsP, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hsl
    obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, s17, s18, s19, s20, s21, s22,
      s23⟩ := hsl
    have hL := (m.regs.get64 .rdx).isLt
    have hcc : WordsAt st'.data.dmem (G m) (cs m ++ gw m 0) := by
      intro p hp
      simp only [cs, gw, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hW 1048 (by decide), s1, ptS_eval, hrdx]; rfl
      · rw [hW 1088 (by decide), s2]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 1088) (BinOp.apply .add .W64 ((Sym.ptr 0 1024).eval E)
          (w32S.eval E)) = _
        rw [show (Sym.ptr 0 1024).eval E = G m + BitVec.ofNat 64 1024 from eval_ptr rfl 1024, w32S_eval, hrdx]
        show _ = F m + _
        rw [fo]
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold wOf lenOf
        omega
      · rw [hW 1096 (by decide), s3]; exact hr9
      · rw [hW 1104 (by decide), s4]
        show BinOp.apply .shr .W64 (E.regs .r9) (BitVec.ofNat 64 5) = _
        rw [hr9, shrN _ (by decide)]; rfl
      · rw [hW 1112 (by decide), s5]; exact hrsi
      · rw [hW 1120 (by decide), s6]; exact hrdi
      · rw [hW 1128 (by decide), s7]; exact hr8
      · rw [hW 1144 (by decide), s8]
        show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (l5S.eval E) (w8S.eval E)) (blkS.eval E) = _
        rw [l5S_eval, w8S_eval, blkS_eval, hrdx]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [ofNat_sub' _ _ (by omega), ofNat_sub' _ _ (by omega)]; rfl
      · rw [hW 1152 (by decide), s9]
        show BinOp.apply .add .W64 (blkS.eval E) (w8S.eval E) = _
        rw [w8S_eval, blkS_eval, hrdx]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_add]; rfl
      · rw [hW 1160 (by decide), s10]
        show BinOp.apply .sub .W64 (l5S.eval E) (blkS.eval E) = _
        rw [l5S_eval, blkS_eval, hrdx]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [ofNat_sub' _ _ (by omega)]; rfl
      · rw [hW 1168 (by decide), s11, blkS_eval, hrdx]; rfl
      · rw [hW 1176 (by decide), s12, w32S_eval, hrdx]; rfl
      · rw [hW 1208 (by decide), s13, nb_eval, hrdx]; rfl
      · rw [hW 1248 (by decide), s14]; rfl
      · rw [hW 1256 (by decide), s15]; rfl
      · rw [hW 1264 (by decide), s16]; rfl
      · rw [hW 1272 (by decide), s17]; rfl
      · rw [hW 1280 (by decide), s18, padS_eval, hrdx]; rfl
      · rw [hW 1288 (by decide), s19, padS_eval, hrdx]; rfl
      · rw [hW 1296 (by decide), s20, padS_eval, hrdx]; rfl
      · rw [hW 1304 (by decide), s21, padS_eval, hrdx]; rfl
      · rw [hW 1064 (by decide), s22]
        show E.regs .rdi = inp m (4 * 0)
        rw [hrdi]; simp [inp, datOf]
      · rw [hW 1080 (by decide), s23]
        show BinOp.apply .add .W64 (E.regs .rdi) (blkS.eval E) = _
        rw [hrdi, blkS_eval, hrdx]
        simp [inp, datOf, nbOf, lenOf, BinOp.apply, low_W64, ext_W64]
    have hkq : ∀ q ∈ [Reg64.rbp], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    refine ⟨hpc', ⟨by unfold ngOf at hng1; omega, hcf,
      ⟨hcc, hm'.df.trans h.cf.df, h.cf.kept.trans (hm'.kept hwf)⟩,
      (hm'.regs .rsp _ hsp).trans (by rw [fg]; exact eval_ptr rfl 1024), (hkq .rbp (by simp)).trans h.rbp,
      (hm'.regs .r12 _ h12).trans hrdx, (hm'.regs .r13 _ h13).trans ?_, (hm'.regs .rbx _ hbx).trans ?_,
      fun i hi => absurd hi (by omega), by simpa only [Nat.mul_zero] using hfr⟩,
      (hm'.regs .rdx _ hdx).trans rfl, (hm'.regs .rsi _ hsi).trans hrsi,
      (hm'.regs .rdi _ hdi).trans (by rw [hmask]; rfl), (hm'.regs .r15 _ h15).trans hrcx⟩
    · show BinOp.apply .mul .W64 (E.regs .rdx) (BitVec.ofNat 64 4) = _
      rw [hrdx]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat]
      unfold lenOf
      omega
    · show E.regs .r8 = _
      rw [hr8]; simp [outOf]

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.KeccakF (tbl lanesAt)

@[expose] public section

section
variable [XHostV]

/-- **A group's head**: the bounds checks, the next group's words, `memset` of the splat's buffer. -/
theorem gHeadW {k : Nat} (hp : Placed code k) (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hH : H72 k m g st) :
    Eventually (wstep (Wt m)) (A92 k m g) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hH.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) (Host.addrOf (k + 92)).toBitVec
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have hdx : E.regs .rdx = BitVec.ofNat 64 g := hH.rdx
  have hsi : E.regs .rsi = m.regs.get64 .rsi := hH.rsi
  have h12 : E.regs .r12 = m.regs.get64 .rdx := hgc.r12
  have h13 : E.regs .r13 = BitVec.ofNat 64 (4 * lenOf m) := hgc.r13
  have hlt := hgc.lt
  have hdl := P.dl
  have d1 := P.d1
  have hgl : (4 * g + 4) * lenOf m ≤ dlenOf m := by rw [hdl]; exact Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.mul_assoc] at hgl
  have hg64 : g < 2 ^ 64 := by have := P.olt; have := P.ol; omega
  have hX : BinOp.apply .shl .W64 (BinOp.apply .mul .W64 (E.regs .rdx) (E.regs .r12)) (BitVec.ofNat 64 2) =
      BitVec.ofNat 64 (4 * (g * lenOf m)) := by
    rw [shlN _ (by decide), hdx, h12]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hg64]
    unfold lenOf at hgl ⊢
    omega
  have hsiN : (m.regs.get64 .rsi).toNat = dlenOf m := rfl
  refine walk_thenW hp wG hwf (by walk_ret)
    (allWithin_box wG wG_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hH.pc hm
      ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  · exfalso
    have hc1 : (SBool.cmp .ult .W64 (.reg .rsi) (.bin .shl .W64 (.bin .mul .W64 (.reg .rdx) (.reg .r12))
      (.lit 2))).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq] at hc1
    rw [hX, hsi, hsiN, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hc1
    omega
  · exfalso
    have hc1 : (SBool.and (SBool.not (SBool.cmp .ult .W64 (.reg .r13) (.bin .sub .W64 (.reg .rsi)
      (.bin .shl .W64 (.bin .mul .W64 (.reg .rdx) (.reg .r12)) (.lit 2)))))
      (SBool.not (SBool.cmp .eq .W64 (.reg .r13) (.bin .sub .W64 (.reg .rsi)
      (.bin .shl .W64 (.bin .mul .W64 (.reg .rdx) (.reg .r12)) (.lit 2)))))).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, beq_eq_false_iff_ne, ne_eq] at hc1
    have hsub : BinOp.apply .sub .W64 (m.regs.get64 .rsi) (BitVec.ofNat 64 (4 * (g * lenOf m))) =
        BitVec.ofNat 64 (dlenOf m - 4 * (g * lenOf m)) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [toN (m.regs.get64 .rsi), ofNat_sub' _ _ (by unfold dlenOf at hgl; omega)]
      rfl
    rw [hX, hsi, h13, hsub] at hc1
    obtain ⟨h1, h2⟩ := hc1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at h1
    apply h2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at *
    simp only [Width.bits] at *
    omega
  · ok_split wG_2 with hdi hsi0 hdx0 hsp1 hkp h192 h200 h184 hww hr
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 2112) := frameW hm1 hwf hww (by decide)
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wG.S2.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    have hcf1 : CallFrame m (SA m) (ws m) st1.data := hgc.cf.walk hm1 hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)
    have hcc1 : CallFrame m (G m) (cs m ++ gw m g) st1.data :=
      hgc.cc.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
    have hng : g + 1 ≤ ngOf m := by unfold ngOf; omega
    have hc21 : CallFrame m (G m) (gw2 m g) st1.data := by
      refine ⟨fun p hp => ?_, hm1.df.trans hgc.cf.df, hgc.cf.kept.trans hk1⟩
      simp only [gw2, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [hW 1184 (by decide), h184]
        show BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 128) = _
        rw [show E.regs .rbx = _ from hgc.rbx]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      · rw [hW 1192 (by decide), h192]
        show BinOp.apply .add .W64 (E.regs .rdx) (BitVec.ofNat 64 1) = _
        rw [hdx]
        simp only [BinOp.apply, low_W64, ext_W64]
        rw [← BitVec.ofNat_add]
      · rw [hW 1200 (by decide), h200]
        show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551488) (E.regs .rdi) = _
        rw [show E.regs .rdi = _ from hH.rdi]
        apply BitVec.eq_of_toNat_eq
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
        have := P.olt; have := P.ol
        unfold ngOf at hng ⊢
        omega
    have hsp1' : rspOf st1.data = G m + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 1016)
    have hd : Memset.dst st1.data = G m + BitVec.ofNat 64 1312 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1312)
    have hn : Memset.len st1.data = 800 := by
      unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx0]; rfl
    have hz : Memset.zone st1.data = G m + BitVec.ofNat 64 976 := zoneG hsp1'
    have hP : Memset.Pre st1.data := by
      have g0 := hnG
      unfold NoWrap at g0
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd, hn, hz]
      · exact (hmG.shift (by omega)).of_kept hk1
      · exact hnG.shift (by omega) (by omega)
      · exact (hmG.shift (by omega)).of_kept hk1
      · exact hnG.shift (by omega) (by omega)
      · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
      · rw [hsp1', toNat_add_ofNat _ _ (by omega)]; omega
      · rw [hm1.df]; exact hgc.cf.df.trans hpre.df
    refine CallFrame.stepW hcf1 hpc1 hms hP
      (fun p h => by simp only [Memset.Wt, hd, hn, hz] at h; exact gWin2 hpre (by decide) (by decide) p h)
      (X := fun p => InRange (G m + BitVec.ofNat 64 1312) 800 p ∨ InRange (G m + BitVec.ofNat 64 976) 40 p)
      (fun d' hq => by obtain ⟨-, -, hf, hsv⟩ := hq; rw [hd, hn, hz] at hf; exact ⟨hf, hsv⟩)
      (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
    obtain ⟨-, -, hf2, hsv2⟩ := hq
    rw [hd, hn, hz] at hf2
    have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => (hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hkq q hq)
    refine ⟨hpc2, GC.step hpre hgc hcf2 (hcc1.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl))
      (by rw [rsp_back hsp1' hsp2, fG])
      (hreg .rbp (by simp)) (hreg .r12 (by simp)) (hreg .r13 (by simp)) (hreg .rbx (by simp)) (hf1.trans hf2) ?_,
      hc21.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl), (hreg .r15 (by simp)).trans hH.r15⟩
    rintro p (h | h | h)
    · exact gT0 hpre (by decide) h
    · exact gT hpre (by decide) h
    · exact gT hpre (by decide) h

/-- **The broadcast**: the state splatted into the buffer, then copied to the lanes. -/
theorem bcastW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hA : A92 k m g st) :
    Eventually (wstep (Wt m)) (A105 k m g) st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hA.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have hmG2 : Mapped st.data.dmem (G m) 2112 := hmG.mono (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmT : Mapped st.data.dmem (stOf m) 200 := hpre.sMap.of_kept hk
  have s1 := P.s1
  have sT := P.sT
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56), (stOf m, 200)] (fun _ => 0)
    (Host.addrOf (k + 105)).toBitVec
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56, 200] [(.rsp, .ptr 0 1024), (.r15, .ptr 2 0)]) st.data :=
    match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm),
      hA.r15.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SS st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  ok_split wS_ok with hdi hsi hdx hsp hkp h15 hld hww hr
  refine walk_thenW hp wS hwf (by walk_ret)
    (allWithin_box wS wS_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m) 2112) := frameW hm1 hwf hww (by decide)
  have hW : ∀ o, o + 8 ≤ 2112 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wS.S0.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
  have hcf1 : CallFrame m (SA m) (ws m) st1.data := hgc.cf.walk hm1 hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc1 : CallFrame m (G m) (cs m ++ gw m g) st1.data :=
    hgc.cc.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hc21 : CallFrame m (G m) (gw2 m g) st1.data := hA.c2.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 1016)
  have hd : Memcpy.dst st1.data = G m + BitVec.ofNat 64 2112 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 2112)
  have hs : Memcpy.src st1.data = G m + BitVec.ofNat 64 1312 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 1312)
  have hn : Memcpy.len st1.data = 800 := by
    unfold Memcpy.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hdx]; rfl
  have hz : Memcpy.zone st1.data = G m + BitVec.ofNat 64 976 := zoneG hsp1
  have g0 := hnG
  unfold NoWrap at g0
  have hP : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try simp only [hd, hs, hn, hz]
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hm1.df]; exact hgc.cf.df.trans hpre.df
  refine CallFrame.stepW hcf1 hpc1 hmc hP
    (fun p h => by simp only [Memcpy.Wt, hd, hn, hz] at h; exact gWin2 hpre (by decide) (by decide) p h)
    (X := fun p => InRange (G m + BitVec.ofNat 64 2112) 800 p ∨ InRange (G m + BitVec.ofNat 64 976) 40 p)
    (fun d' hq => by obtain ⟨-, -, hf, hsv⟩ := hq; rw [hd, hn, hz] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hb, -, hf2, hsv2⟩ := hq
  rw [hd, hs, hn] at hb
  rw [hd, hn, hz] at hf2
  have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => (hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hkq q hq)
  refine ⟨hpc2, GC.step hpre hgc hcf2 (hcc1.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl))
    (by rw [rsp_back hsp1 hsp2, fG]) (hreg .rbp (by simp)) (hreg .r12 (by simp)) (hreg .r13 (by simp))
    (hreg .rbx (by simp)) (hf1.trans hf2) ?_, hc21.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl),
    (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans ((ptr0 rfl).trans hA.r15.symm) |>.trans hA.r15), ?_⟩
  · rintro p (h | h | h)
    · exact gT0 hpre (by decide) h
    · exact gT hpre (by decide) h
    · exact gT hpre (by decide) h
  · intro j hj s hs
    have hmd1 : Mapped st1.data.dmem (G m + BitVec.ofNat 64 1312) 800 := (hmG.shift (by omega)).of_kept hk1
    have hmd2 : Mapped st2.data.dmem (G m + BitVec.ofNat 64 2112) 800 :=
      (hmG.shift (by omega)).of_kept (hk1.trans hsv2.2.1)
    rw [fo, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + (32 * j + 8 * s) by omega, add_ofNat_add,
      word_of_bytesOf hb hmd1 hmd2 (o := 32 * j + 8 * s) (by omega), ← add_ofNat_add,
      show 1312 + (32 * j + 8 * s) = 1312 + 32 * j + 8 * s by omega, hW _ (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hld j (List.mem_range.mpr hj)) s (List.mem_range.mpr hs))]
    show E.load 2 (8 * j) 8 = _
    rw [load_eq (r := 2) rfl hmT (by omega), stW hpre hgc.frame (by have := hgc.lt; omega) (by omega)]
    show _ = (lane (lanesAt m.dmem (stOf m)) j).toBitVec
    unfold lanesAt
    rw [lane_ofFn (by omega)]

/-- **To the blocks**: block 0's first word, or past the blocks when `len < 136`. -/
theorem startW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hA : A105 k m g st) : Eventually (wstep (Wt m)) (fun st' => K207 k m g 0 0 st' ∨ C107 k m g st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hA.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have h12 : E.regs .r12 = m.regs.get64 .rdx := hgc.r12
  have hL := (m.regs.get64 .rdx).isLt
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box wM wM_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split wM_0 with hax hcx hdx hdi h14 hsp hkp hv1 h48 h16 h192 hww hr
    have hc1 : (SBool.not (SBool.cmp .ult .W64 (.reg .r12) (.lit 136))).eval E = true := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true',
      decide_eq_false_iff_not, h12, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod] at hc1
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wM.S0.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    have hin : E.load 0 1064 8 = inp m (4 * g) := (load_eq (r := 0) rfl hmG (by decide)).trans
      (hgc.cc.word_at (by simp [cs, gw]))
    have hl5 : l5R.eval E = BitVec.ofNat 64 (5 * lenOf m) := by
      apply BitVec.eq_of_toNat_eq
      simp only [l5R, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
        h12]
      unfold lenOf; omega
    refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
      (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
      hA.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), (hkq .r15 (by simp)).trans hA.r15,
      by unfold nbOf lenOf; omega, by decide, (hm'.regs .rax _ hax).trans rfl,
      (hm'.regs .rcx _ hcx).trans (by rw [hl5]; rfl),
      (hm'.regs .rdx _ hdx).trans (by rw [show (Sym.load 0 1064 8).eval E = E.load 0 1064 8 from rfl, hin]; simp),
      (hm'.regs .rdi _ hdi).trans rfl,
      (hm'.regs .r14 _ h14).trans (by rw [show (Sym.load 0 1064 8).eval E = E.load 0 1064 8 from rfl, hin]; simp),
      (hm'.vregs _ _ hv1).trans eval_zeroLanes, by rw [hW 1216 (by decide), h192]; rfl,
      by rw [hW 1040 (by decide), h16]; rfl, by rw [hW 1072 (by decide), h48, hl5]; rfl, ?_⟩
    intro j hj s hs
    rw [stAtK hA.st hf (fun j hj s hs t ht => stLo hpre hj hs ht) j hj s hs]
    simp [stK]
  · ok_split wM_1 with hmem hsp hkp
    have hc1 : (SBool.not (SBool.cmp .ult .W64 (.reg .r12) (.lit 136))).eval E = false := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq,
      h12, BitVec.toNat_ofNat, Width.bits, Nat.reducePow, Nat.reduceMod] at hc1
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    have hnb : nbOf m = 0 := by unfold nbOf lenOf; omega
    refine ⟨hpc', GC.step hpre hgc ⟨hd ▸ hgc.cf.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ⟨hd ▸ hgc.cc.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) (SameOutside.of_eq hd (fun _ => False)) (fun _ h => h.elim),
      ⟨hd ▸ hA.c2.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩, (hkq .r15 (by simp)).trans hA.r15, ?_⟩
    rw [hd, hnb]
    exact hA.st

end

end

end X86.Pilot.HashMany

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit_ef7f690a
open X86.Pilot.KeccakF (rcL rcBytes tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)
open X86.Pilot.HashFromState (xorBlock)

@[expose] public section

section
variable [XHostV]

/-- **Block `b`'s permutation**: from word 16's turn, `permute::<Avx2>`; the states are block `b + 1`'s. -/
theorem kcallW {k : Nat} (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g b i : Nat} {st : MachineState} (hK : K207 k m g b i st) (hi : i = 16)
    {st1 : MachineState} (hm1 : Match (EK k m st.data g b i) wK.S9 st1.data)
    (hpc1 : Stop.Ok (EK k m st.data g b i) k st1 (.call permL 240)) :
    Eventually (wstep (Wt m)) (A240 k m g b) st1 := by
  subst hi
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hK.gc
  have hk := hgc.cf.kept
  have hwf := ek_wf hpre hK
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2944) (by decide)
  have g0 := hnG
  unfold NoWrap at g0
  have eI : (G m + BitVec.ofNat 64 (2112 + 32 * 16)).toNat = (G m).toNat + (2112 + 32 * 16) :=
    toNat_add_ofNat _ _ (by omega)
  ok_split wK_9 with hdi hsp hkp hxor hww hr
  have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
  have hf1 := ek_xt hpre hK hm1 hww (by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · exact .inl ⟨rfl, by decide, by decide⟩
    · exact .inl ⟨rfl, by decide, by decide⟩
    · exact .inr ⟨rfl, by decide⟩)
  have hst1 := ek_post hpre hK hm1 hxor hr hf1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hcf1 := hgc.cf.walk hm1 hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap)
  have hcc1 := hgc.cc.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hc21 := hK.c2.walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hkw1 := (kwCF hK).walk hm1 hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap)
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 1016)
  have ha : X86.Pilot.KeccakF.a st1.data = G m + BitVec.ofNat 64 2112 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 2112)
  have hG1 : PermuteAvx2.G st1.data = G m + BitVec.ofNat 64 176 := by
    unfold PermuteAvx2.G
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 176 + BitVec.ofNat 64 840 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hfr1 : SameOutside m.dmem st1.data.dmem (Wr m (4 * g)) := wrK hgc.frame hf1 (fun p h => xt_T hpre (by omega) h)
  have hc4 : 4 * g ≤ nOf m := by have := hgc.lt; omega
  have rN := hpre.rcNw
  have m0N := hpre.m0Nw
  have m1N := hpre.m1Nw
  have rK := hpre.rcK
  have m0K := hpre.m0K
  have m1K := hpre.m1K
  unfold NoWrap at rN m0N m1N
  unfold Apart at rK m0K m1K
  have hP : PermuteAvx2.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hpre.rcNw, ?_, hpre.m0Nw, hpre.m0Al, ?_, hpre.m1Nw, hpre.m1Al, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, hpre.rcM0, hpre.rcM1, hpre.m0M1⟩ <;> try simp only [ha, hG1]
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
    · exact (hmG.shift (by omega)).of_kept hk1
    · exact hnG.shift (by omega) (by omega)
    · exact tblK hpre hfr1 hc4 hpre.rcAt (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcNw)
        (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcK)
        (by rw [X86.Pilot.KeccakF.rcBytes_length]; exact hpre.rcO)
    · exact tblK hpre hfr1 hc4 hpre.m0At (by rw [mask_len]; exact hpre.m0Nw) (by rw [mask_len]; exact hpre.m0K)
        (by rw [mask_len]; exact hpre.m0O)
    · exact tblK hpre hfr1 hc4 hpre.m1At (by rw [mask_len]; exact hpre.m1Nw) (by rw [mask_len]; exact hpre.m1K)
        (by rw [mask_len]; exact hpre.m1O)
    · exact frame_apart hnG (by omega) (by omega) (by omega) (by omega) (by omega)
    all_goals (unfold Apart; rw [toNat_add_ofNat _ _ (by omega)]; omega)
  refine CallFrame.stepW hcf1 hpc1 hpm hP
    (fun p h => by simp only [PermuteAvx2.Wt, ha, hG1] at h; exact gWin2 hpre (by decide) (by decide) p h)
    (X := fun p => InRange (G m + BitVec.ofNat 64 2112) 800 p ∨ InRange (G m + BitVec.ofNat 64 176) 840 p)
    (fun d' hq => by obtain ⟨-, hf, hsv⟩ := hq; rw [ha, hG1] at hf; exact ⟨hf, hsv⟩)
    (fun p hp j hj hin => hin.elim (saNot hpre (by omega) p hp j hj) (saNot hpre (by omega) p hp j hj))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hlanes, hf2, hsv2⟩ := hq
  rw [ha, hG1] at hf2
  have hreg : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => (hcs2 q (by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (hkq q hq)
  have hkw2 := hkw1.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl)
  refine ⟨hpc2, GC.step hpre hgc hcf2 (hcc1.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl))
    (by rw [rsp_back hsp1 hsp2, fG]) (hreg .rbp (by simp)) (hreg .r12 (by simp)) (hreg .r13 (by simp))
    (hreg .rbx (by simp)) (hf1.trans hf2) ?_, hc21.call hsv2 hf2 (words_off2 hnG (by omega) (by omega) rfl rfl),
    (hreg .r15 (by simp)).trans hK.r15, hK.bl, (hreg .r14 (by simp)).trans hK.r14, hkw2.word_at (by simp [kw]),
    hkw2.word_at (by simp [kw]), hkw2.word_at (by simp [kw]), fun j hj s hs => ?_⟩
  · rintro p (h | h | h)
    · exact xt_T hpre (by omega) h
    · exact gT hpre (by omega) h
    · exact gT hpre (by omega) h
  · rw [show F m + BitVec.ofNat 64 (1088 + 32 * j + 8 * s) = G m + BitVec.ofNat 64 2112 +
      BitVec.ofNat 64 (32 * j + 8 * s) by
        rw [fo, ← add_ofNat_add, show 1024 + (1088 + 32 * j + 8 * s) = 2112 + (32 * j + 8 * s) by omega],
      ← ha, hlanes s hs j hj, at_xor (m := m) (i' := 4 * g + s) (b := b) (s := s) fun j' hj' => ?_]
    · rfl
    · rw [ha, ← add_ofNat_add, show 2112 + (32 * j' + 8 * s) = 1024 + (1088 + 32 * j' + 8 * s) by omega, ← fo]
      exact hst1 j' hj' s hs

/-- **A block's word**: word `i` of block `b` of the four inputs into lane `i`; to the next word, or after word 16
the permutation. -/
theorem kturnW {k : Nat} (hp : Placed code k)
    {m : MachineData} (hpre : Pre m) {g b i : Nat} (st : MachineState) (hK : K207 k m g b i st)
    (hcall : ∀ st1, i = 16 → Match (EK k m st.data g b i) wK.S9 st1.data →
      Stop.Ok (EK k m st.data g b i) k st1 (.call permL 240) → Eventually (wstep (Wt m)) (A240 k m g b) st1) :
    Eventually (wstep (Wt m)) (fun st' => K207 k m g b (i + 1) st' ∨ A240 k m g b st') st := by
  obtain ⟨hb17, hgl, h4L, he, hmL⟩ := kplaces hpre hK
  have hil := hK.il
  have hax : (Sym.reg .rax).eval (EK k m st.data g b i) = BitVec.ofNat 64 (136 * b + 8 * i) := hK.rax
  have h12 : (Sym.reg .r12).eval (EK k m st.data g b i) = BitVec.ofNat 64 (lenOf m) := hK.gc.r12.trans (toN _)
  have h13 : (Sym.reg .r13).eval (EK k m st.data g b i) = BitVec.ofNat 64 (4 * lenOf m) := hK.gc.r13
  have hcx : (Sym.reg .rcx).eval (EK k m st.data g b i) = BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i) := hK.rcx
  have hX1 : (Sym.bin .add .W64 (.reg .rax) (.reg .r12)).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (136 * b + 8 * i + lenOf m) := by
    show BinOp.apply .add .W64 _ _ = _; rw [hax, h12, bvAdd]
  have hX2 : (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.reg .r12) (.reg .r12))).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (136 * b + 8 * i + (lenOf m + lenOf m)) := by
    show BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ _) = _; rw [hax, h12, bvAdd, bvAdd]
  have hX3 : (Sym.bin .add .W64 (.reg .rax) (.bin .add .W64 (.reg .r12) (.bin .add .W64 (.reg .r12) (.reg .r12)))).eval
      (EK k m st.data g b i) = BitVec.ofNat 64 (136 * b + 8 * i + (lenOf m + (lenOf m + lenOf m))) := by
    show BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ (BinOp.apply .add .W64 _ _)) = _
    rw [hax, h12, bvAdd, bvAdd, bvAdd]
  have hZ1 : (Sym.bin .sub .W64 (.reg .rcx) (.reg .r12)).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i - lenOf m) := by
    show BinOp.apply .sub .W64 _ _ = _; rw [hcx, h12, bvSub (by omega)]
  have hZ2 : (Sym.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12)).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _ = _; rw [hcx, h12, bvSub (by omega), bvSub (by omega)]
  have hZ3 : (Sym.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12)) (.reg .r12)).eval
      (EK k m st.data g b i) = BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i - lenOf m - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _) _ = _
    rw [hcx, h12, bvSub (by omega), bvSub (by omega), bvSub (by omega)]
  have hZ4 : (Sym.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.bin .sub .W64 (.reg .rcx) (.reg .r12)) (.reg .r12))
      (.reg .r12)) (.reg .r12)).eval (EK k m st.data g b i) =
      BitVec.ofNat 64 (5 * lenOf m - 136 * b - 8 * i - lenOf m - lenOf m - lenOf m - lenOf m) := by
    show BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .sub .W64 _ _) _) _) _ = _
    rw [hcx, h12, bvSub (by omega), bvSub (by omega), bvSub (by omega), bvSub (by omega)]
  refine walk_thenW hp wK (ek_wf hpre hK) (by walk_ret)
    (NC15Model.cov2 wK wK_w rfl rfl (covG hpre) (covLane hpre (by omega))) hK.pc (ek_match hpre hK)
    ⟨fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hax h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ1 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX1 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ2 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX2 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ3 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ =>
      absurd ((gtFalse hX3 h13 (by omega) (by omega) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun _ ⟨_, hc, _⟩ => absurd ((ltFalse hZ4 (by omega) (by decide) (by omega)).symm.trans hc.1) Bool.false_ne_true,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl (kloop hpre hK ?_ hm' hpc')),
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.monoW (hcall st1 ?_ hm1 hpc1) fun _ h => .inr h, trivial⟩
  · have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, show
      (EK k m st.data g b i).regs .rdi = _ from hK.rdi, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq,
      ← BitVec.ofNat_add] at hc1
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc1
    omega
  · have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low_W64, ext_W64, show
      (EK k m st.data g b i).regs .rdi = _ from hK.rdi, Bool.not_eq_false', beq_iff_eq, ← BitVec.ofNat_add] at hc1
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hc1
    omega

/-- A block's words and permutation. -/
theorem kstepW {k : Nat} (hp : Placed code k)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g b i : Nat} (st : MachineState) (hK : K207 k m g b i st) :
    Eventually (wstep (Wt m)) (fun st' => K207 k m g b (i + 1) st' ∨ A240 k m g b st') st :=
  kturnW hp hpre st hK fun _ hi hm1 hpc1 => kcallW hpm hpre hK hi hm1 hpc1

/-- **Back from a block's permutation**: the next block's first word, or past the blocks. -/
theorem knextW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g b : Nat} (st : MachineState)
    (hA : A240 k m g b st) :
    Eventually (wstep (Wt m)) (fun st' => K207 k m g (b + 1) 0 st' ∨ C107 k m g st') st := by
  have P := pn hpre
  obtain ⟨gsa, gf, gg, gt, glo, ghi⟩ := P.geo
  have hgc := hA.gc
  have hk : Kept m.dmem st.data.dmem := hgc.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk (n := 2112) (by decide)
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  let E := Env.ofMachine st.data [(G m, 2112), (SA m, 56)] (fun _ => 0) 0
  have hwf : E.WF := by simp only [E]; env_wf
  have hm0 : Match E (init [2112, 56] [(.rsp, .ptr 0 1024)]) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hgc.rsp.trans (by rw [fG]; exact (eval_ptr rfl 1024).symm), trivial⟩ trivial trivial trivial
  have hm : Match E SF st.data := hm0.withAlign (r := 0) (k := 5) (by align_omega)
  have hbl := hA.bl
  have hL := (m.regs.get64 .rdx).isLt
  have hnb : nbOf m < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hL
  have h1216 : E.load 0 1216 8 = BitVec.ofNat 64 (b + 1) := (load_eq (r := 0) rfl hmG (by decide)).trans hA.w192
  have h1208 : E.load 0 1208 8 = BitVec.ofNat 64 (nbOf m) := (load_eq (r := 0) rfl hmG (by decide)).trans
    (hgc.cc.word_at (by simp [cs, gw]))
  have h1040 : E.load 0 1040 8 = BitVec.ofNat 64 (136 * b) := (load_eq (r := 0) rfl hmG (by decide)).trans hA.w16
  have h1072 : E.load 0 1072 8 = BitVec.ofNat 64 (5 * lenOf m - 136 * b) :=
    (load_eq (r := 0) rfl hmG (by decide)).trans hA.w48
  have hb1 : 136 * (b + 1) ≤ lenOf m := by unfold nbOf at hbl; omega
  refine walk_thenW hp wK2 hwf (by walk_ret)
    (allWithin_box wK2 wK2_w (r := 0) (lo := 0) (hi := 2944) rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · ok_split wK2_0 with hax hcx hdx hdi h14 hsp hkp hv1 h48 h16 h192 hww hr
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h1216, h1208, Bool.not_eq_true', beq_eq_false_iff_ne,
      ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hc1
    have hb2 : b + 1 < nbOf m := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnb] at hc1; omega
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hf : SameOutside st.data.dmem st'.data.dmem (InRange (G m) 2112) := frameW hm' hwf hww (by decide)
    have hW : ∀ o, o + 8 ≤ 2112 →
        word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wK2.S0.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2112) (by rw [hr]; rfl) rfl ho
    have hrcx : BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551480) (E.load 0 1072 8) =
        BitVec.ofNat 64 (5 * lenOf m - 136 * (b + 1) - 8 * 0) := by
      rw [h1072]
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hr14 : BinOp.apply .add .W64 (BitVec.ofNat 64 136) (E.regs .r14) =
        inp m (4 * g) + BitVec.ofNat 64 (136 * (b + 1) + 8 * 0) := by
      rw [show E.regs .r14 = _ from hA.r14, show 136 * (b + 1) + 8 * 0 = 136 * b + 136 by omega]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hrax : BinOp.apply .add .W64 (BitVec.ofNat 64 136) (E.load 0 1040 8) =
        BitVec.ofNat 64 (136 * (b + 1) + 8 * 0) := by
      rw [h1040, bvAdd, show 136 * (b + 1) + 8 * 0 = 136 + 136 * b by omega]
    have h192' : word st'.data.dmem (G m + BitVec.ofNat 64 1216) = BitVec.ofNat 64 (b + 1 + 1) := by
      rw [hW 1216 (by decide), h192]
      show BinOp.apply .add .W64 (E.load 0 1216 8) (BitVec.ofNat 64 1) = _
      rw [h1216, bvAdd]
    have h16' : word st'.data.dmem (G m + BitVec.ofNat 64 1040) = BitVec.ofNat 64 (136 * (b + 1)) := by
      rw [hW 1040 (by decide), h16]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 136) (E.load 0 1040 8) = _
      rw [h1040, bvAdd, show 136 * (b + 1) = 136 + 136 * b by omega]
    have h48' : word st'.data.dmem (G m + BitVec.ofNat 64 1072) = BitVec.ofNat 64 (5 * lenOf m - 136 * (b + 1)) := by
      rw [hW 1072 (by decide), h48]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551480) (E.load 0 1072 8) = _
      rw [hrcx, Nat.mul_zero, Nat.sub_zero]
    refine ⟨hpc', GC.step hpre hgc (hgc.cf.walk hm' hwf hww (r := 1) (sz := 56) rfl rfl (by cf_hap))
      (hgc.cc.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap))
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) hf (fun p h => gT0 hpre (by decide) h),
      hA.c2.walk hm' hwf hww (r := 0) (sz := 2112) rfl rfl (by cf_hap), (hkq .r15 (by simp)).trans hA.r15, hb2,
      by decide, (hm'.regs .rax _ hax).trans hrax, (hm'.regs .rcx _ hcx).trans hrcx, (hm'.regs .rdx _ hdx).trans hr14,
      (hm'.regs .rdi _ hdi).trans rfl, (hm'.regs .r14 _ h14).trans (hr14.trans (by simp)),
      (hm'.vregs _ _ hv1).trans eval_zeroLanes, h192', h16', h48', ?_⟩
    · intro j hj s hs
      rw [stAtK hA.st hf (fun j hj s hs t ht => stLo hpre hj hs ht) j hj s hs]
      simp [stK]
  · ok_split wK2_1 with hmem hsp hkp
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, h1216, h1208, Bool.not_eq_false', beq_iff_eq,
      ← BitVec.toNat_inj, BitVec.toNat_ofNat] at hc1
    have hb2 : b + 1 = nbOf m := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hnb] at hc1; omega
    have hkq : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkp q hq))
    have hd : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf hmem
    refine ⟨hpc', GC.step hpre hgc ⟨hd ▸ hgc.cf.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ⟨hd ▸ hgc.cc.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩
      ((hm'.regs .rsp _ hsp).trans (by rw [fG]; exact eval_ptr rfl 1024)) (hkq .rbp (by simp)) (hkq .r12 (by simp))
      (hkq .r13 (by simp)) (hkq .rbx (by simp)) (SameOutside.of_eq hd (fun _ => False)) (fun _ h => h.elim),
      ⟨hd ▸ hA.c2.words, hm'.df.trans hgc.cf.df, hd ▸ hgc.cf.kept⟩, (hkq .r15 (by simp)).trans hA.r15, ?_⟩
    rw [hd, ← hb2]
    exact hA.st

/-- **Block `b`'s seventeen words and its permutation.** -/
theorem wordsW {k : Nat} (hp : Placed code k)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g b : Nat} (st : MachineState) (hK : K207 k m g b 0 st) :
    Eventually (wstep (Wt m)) (A240 k m g b) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := A240 k m g b) (fun j st => ∃ i, j = 17 - i ∧ K207 k m g b i st)
    (fun _ st ⟨i, hj, hK⟩ => Eventually.monoW (kstepW hp hpm hpre st hK) fun st' h =>
      h.elim (fun hK' => .inr ⟨17 - (i + 1), by have := hK.il; omega, i + 1, rfl, hK'⟩) .inl)
    ⟨0, rfl, hK⟩

/-- **Every whole block absorbed** into the four states. -/
theorem blocksW {k : Nat} (hp : Placed code k)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hK : K207 k m g 0 0 st) :
    Eventually (wstep (Wt m)) (C107 k m g) st :=
  Sym.loop (tr := wstep (Wt m)) (Q := C107 k m g) (fun j st => ∃ b, j = nbOf m - b ∧ K207 k m g b 0 st)
    (fun _ st ⟨b, hj, hK⟩ => Eventually.bindW (wordsW hp hpm hpre st hK) fun st1 hA =>
      Eventually.monoW (knextW hp hpre st1 hA) fun st' h =>
        h.elim (fun hK' => .inr ⟨nbOf m - (b + 1), by have := hK.bl; omega, b + 1, rfl, hK'⟩) .inl)
    ⟨0, rfl, hK⟩

end

end

end X86.Pilot.HashMany
