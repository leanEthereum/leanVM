module

public import X86.Pilot.HashManySetup

/-!
# Pilot: `hash_many_from_state_uninit`, a group's setup

A group's head to `memset` (`wG`, its bounds checks refuted by `out.len() / 32 * len = data.len()`), the broadcast to
`memcpy` (`wS`): the state splatted into the four lanes of each word.
-/

namespace X86.Pilot.HashMany

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_hash_many_from_state_uninit
open X86.Pilot.KeccakF (tbl lanesAt)

@[expose] public section

theorem shlN (x : BitVec 64) {k : Nat} (hk : k < 64) :
    BinOp.apply .shl .W64 x (BitVec.ofNat 64 k) = BitVec.ofNat 64 (x.toNat * 2 ^ k) := by
  have hs : shiftCount .W64 (BitVec.ofNat 64 k) = k := by
    simp only [shiftCount, low, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits, shiftMask]
    rw [show (63 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [BinOp.apply, low_W64, ext_W64, hs]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

section
variable [Host]

/-- **A group's head**: the bounds checks, the next group's words, `memset` of the splat's buffer. -/
theorem gHead {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label "memset") Memset.Pre Memset.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hH : H72 k m g st) :
    Eventually (step1 Host.exe) (A92 k m g) st := by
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
  refine walk_then hp wG hwf (by walk_ret) hH.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_, fun _ ⟨_, hc, _⟩ => ?_,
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
    refine CallFrame.step hcf1 hpc1 hms hP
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
theorem bcast {k : Nat} (hp : Placed code k) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState) (hA : A92 k m g st) :
    Eventually (step1 Host.exe) (A105 k m g) st := by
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
  refine walk_then hp wS hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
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
  refine CallFrame.step hcf1 hpc1 hmc hP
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
theorem start {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {g : Nat} (st : MachineState)
    (hA : A105 k m g st) : Eventually (step1 Host.exe) (fun st' => K207 k m g 0 0 st' ∨ C107 k m g st') st := by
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
  refine walk_then hp wM hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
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
