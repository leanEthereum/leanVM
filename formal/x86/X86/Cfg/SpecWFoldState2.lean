module

public import X86.Cfg.SpecWFoldState

/-!
# `fold_state`'s pool task, every step's writes confined: `reduce`, an element's end, the entry and the contract
-/

namespace X86.Pilot.FoldStateTask

open X86.Sym X86.Code.F.New_call_f5c4ae36
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.EndRun (and_m32 mapped_sub)

@[expose] public section

section
variable [XHostV]

/-- **An element's second call**: `reduce` of the product. -/
theorem mcallW {k : Nat} (hp : Placed code k)
  (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : PreR m) {i j : Nat} (st : MachineState) (hA : AtM k m i j st) :
    Eventually (wstep (WtR m)) (AtR k m i j) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨cr0, cr1⟩ := cnt_range hpre hA.ge hA.lt
  have hi1 := hA.ge
  have hi2 := hA.lt
  have hj := hA.jl
  obtain ⟨hx, hy⟩ := el_bounds hpre hi1 hi2 hj
  obtain ⟨hmG, hnG⟩ := mapG hpre hA.fix.kept
  let E := Env.ofMachine st.data [(G m, 800)] (fun _ => 0) (Host.addrOf (k + 96)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have h0 : Match E (init [800] [(.rsp, .ptr 0 32), (.r14, .ptr 0 512)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 32).symm, hA.r14.trans (eval_ptr rfl 512).symm, trivial⟩
      trivial trivial trivial
  have hm : Match E SM st.data := h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 800) rfl]; omega)
  have hok := wM_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hdi, hsi⟩, hsp⟩, h14⟩, hk5⟩, hww⟩, hrg⟩ := hok
  refine walk_thenW hp wM hwf (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 800) wM wM_w rfl (by decide) (covG hpre)) hA.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 800) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 24, 32)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
      (G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32 := fun p hp => inLim (by decide) hp
  have hk1m : Kept m.dmem st1.data.dmem := hA.fix.kept.trans (hm1.kept hwf)
  have ha1 : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 512 := (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 512)
  have ho1 : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 256 := (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 256)
  have hk1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
  have e256 := g_add hpre.kLo (o := 256) (by decide)
  have e512 := g_add hpre.kLo (o := 512) (by decide)
  have e24 := g_add hpre.kLo (o := 24) (by decide)
  have tK := hpre.tK
  have lT := hpre.lT
  have t0' := hpre.tNw
  unfold Apart at tK lT
  unfold NoWrap at t0'
  have htab : ∀ o, o + 8 ≤ 16 → word st1.data.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho => by
    have ea : (AccReduce.T + BitVec.ofNat 64 o).toNat = AccReduce.T.toNat + o := toNat_add_ofNat _ _ (by omega)
    rw [keepW hf1 (by rw [ea]; omega) fun p hp => by have := hX1 p hp; rw [ea]; omega,
      keepW hA.frame (by rw [ea]; omega) fun p hp => by
        rw [ea]; rcases hp with h | h
        · have : Wn m * i + j ≤ Ln m := by omega
          omega
        · omega]
  have hpreR : AccReduce.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.tMap.of_kept hk1m, hpre.tNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ha1]; exact (mapT hpre hk1m (by decide)).1
    · rw [ha1]; exact (mapT hpre hk1m (by decide)).2
    · rw [ho1]; exact (mapT hpre hk1m (by decide)).1
    · rw [ho1]; exact (mapT hpre hk1m (by decide)).2
    · rw [hk1]; exact (mapT hpre hk1m (by decide)).1
    · rw [hk1]; exact (mapT hpre hk1m (by decide)).2
    · have := htab 0 (by decide)
      rw [BitVec.add_zero] at this
      rw [this]; exact hpre.t0
    · rw [htab 8 (by decide)]; exact hpre.t1
    · rw [ha1, e512]; omega
    · rw [ho1, e256]; omega
    · rw [ha1, ho1]; unfold Apart; rw [e512, e256]; omega
    · rw [ha1, hk1]; unfold Apart; rw [e512, e24]; omega
    · rw [ha1]; unfold Apart; rw [e512]; omega
    · rw [ho1, hk1]; unfold Apart; rw [e256, e24]; omega
    · rw [ho1]; unfold Apart; rw [e256]; omega
    · rw [hk1]; unfold Apart; rw [e24]; omega
  refine call_leafW hpc1 hred hpreR (fun p h => inG hpre (o := 256) (n := 128) (by decide) p (by rw [← ho1]; exact h))
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hfQ, hsvQ⟩ := hQ
  rw [ho1] at hfQ
  have hfQ' : SameOutside st1.data.dmem st2.data.dmem
    (fun p => (G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 384) :=
    hfQ.mono fun p h => by
      rw [inRange_iff (mapT hpre hk1m (o := 256) (n := 128) (by decide)).2, e256] at h
      exact ⟨h.1, by omega⟩
  have hf := hf1.trans hfQ'
  have hX : ∀ p : BitVec 64, ((∃ q ∈ [(0, 24, 32)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) ∨
      ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 384)) →
      ((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
        ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 384) :=
    fun p hp => hp.elim (fun h => .inl (hX1 p h)) .inr
  have hXG : ∀ p : BitVec 64, (((G m).toNat + 24 ≤ p.toNat ∧ p.toNat < (G m).toNat + 32) ∨
      ((G m).toNat + 256 ≤ p.toNat ∧ p.toNat < (G m).toNat + 384)) →
      ((G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) ∧ ¬LA m p ∧
        ((T m).toNat ≤ p.toNat ∧ p.toNat < (T m).toNat + 880) :=
    fun p hp => frG hpre (lo := 24) (hi := 384) (by decide) (by omega)
  have hk : ∀ q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
  have hcs : ∀ q, calleeSaved q = true → st2.data.regs.get64 q = st1.data.regs.get64 q := hsvQ.1
  refine ⟨hpc2, hi1, hi2, hj, (hcs .r12 rfl).trans ((hk .r12 (by simp)).trans hA.r12),
    (hcs .r13 rfl).trans ((hk .r13 (by simp)).trans hA.r13),
    (hcs .r14 rfl).trans ((hm1.regs .r14 _ h14).trans (eval_ptr rfl 512)),
    (hcs .r15 rfl).trans ((hk .r15 (by simp)).trans hA.r15), (hcs .rbx rfl).trans ((hk .rbx (by simp)).trans hA.rbx),
    hsp2.trans (by rw [hk1, BitVec.add_assoc]; rfl),
    fix_keep hpre hA.fix hf (fun p hp => .inl (hXG p (hX p hp)).1) ((hcs .rbp rfl).trans (hk .rbp (by simp)))
      (hsvQ.2.2.trans hm1.df) ((hm1.kept hwf).trans hsvQ.2.1),
    cst_keep hpre hA.cst hf
      (fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inr (.inl ⟨by omega, by omega⟩))),
    tf_keep hpre hA.tf hf (fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inl ⟨by omega, by omega⟩)),
    (w120_keep hpre hf fun p hp => (hX p hp).elim (fun h => .inl h) fun h => .inr (.inl ⟨by omega, by omega⟩)).trans
      hA.w120,
    (hA.frame.trans hf).mono fun p hp => hp.elim id fun h => .inr (hXG p (hX p h)).2.2,
    prog_keep hpre (by omega) hA.done hf fun p hp h => (hXG p (hX p hp)).2.1 ⟨h.1, by omega⟩, fun w hw => ?_,
    fun w hw => ?_⟩
  · rw [keepG hpre hf (o := svO w) (by unfold svO; omega) fun p hp => by have := hX p hp; unfold svO; omega]
    exact hA.sv w hw
  · have h0 := hout (w / 2) (by omega) (w % 2) (Nat.mod_lt _ (by decide))
    rw [ho1, BitVec.add_assoc, ← BitVec.ofNat_add, show 256 + (16 * (w / 2) + 8 * (w % 2)) = 256 + 8 * w by omega] at h0
    rw [h0]
    have hacc : ∀ h < 2, AccReduce.accW st1.data (w / 2) (w % 2) h =
        (MulUnreduced.kar (w % 2) (rW m (2 * (w / 2))) (rW m (2 * (w / 2) + 1)) (sW m i j (2 * (w / 2)))
          (sW m i j (2 * (w / 2) + 1))).extractLsb' (64 * h) 64 := fun h hh => by
      unfold AccReduce.accW
      rw [ha1, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [keepG hpre hf1 (o := 512 + (64 * (w / 2 / 2) + 32 * (w % 2) + 16 * (w / 2 % 2) + 8 * h)) (by omega)
        fun p hp => by have := hX1 p hp; omega]
      exact hA.pr (w / 2) (by omega) (w % 2) (Nat.mod_lt _ (by decide)) h hh
    rw [hacc 0 (by decide), hacc 1 (by decide), Nat.mul_zero, Nat.mul_one]
    rfl

/-- **An element's end**: `lo + reduce(...)` stored; the next element, or the task's end. -/
theorem ibackW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) {i j : Nat} (st : MachineState)
    (hR : AtR k m i j st) : Eventually (wstep (WtR m)) (fun st' => IH k m i (j + 1) st' ∨ TE k m i st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hi1 := hR.ge
  have hi2 := hR.lt
  have hj := hR.jl
  obtain ⟨hx, hy⟩ := el_bounds hpre hi1 hi2 hj
  have hcl := cnt_le hpre hi1 hi2
  obtain ⟨hmG, hnG⟩ := mapG hpre hR.fix.kept
  obtain ⟨mlo, _⟩ := mapEI hpre hi1 hi2 hj hR.fix.kept
  have lK := hpre.lK
  have l0 := hpre.lNw
  have la := hpre.lAl
  unfold NoWrap at l0
  obtain ⟨b0, b1⟩ := el_range hpre hi1 hi2 hj
  have el := loE_nat hpre (x := Wn m * i + j) hx
  let E := Env.ofMachine st.data [(G m, 800), (loE m (Wn m * i + j), 128)] (fun _ => 0) 0
  have hn1 : NoWrap (loE m (Wn m * i + j)) 128 := by unfold NoWrap; rw [el]; omega
  have a1 : Apart (G m) 800 (loE m (Wn m * i + j)) 128 := by unfold Apart; rw [el]; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨mlo, hn1⟩, trivial⟩ (by simp [E, a1])
  have h0 : Match E (init [800, 128] [(.rsp, .ptr 0 32), (.r14, .ptr 0 512)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨hR.rsp.trans (eval_ptr rfl 32).symm, hR.r14.trans (eval_ptr rfl 512).symm, trivial⟩
      trivial trivial trivial
  have hm : Match E SB st.data := by
    refine ((h0.withAlias ?_).withAlign (r := 0) (k := 5) ?_).withAlign (r := 1) (k := 5) ?_
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .r15) = _
      rw [hR.r13, hR.r15, loA_eq, Env.base_eq (b := loE m (Wn m * i + j)) (n := 128) rfl]
    · rw [Env.base_eq (b := G m) (n := 800) rfl]; omega
    · rw [Env.base_eq (b := loE m (Wn m * i + j)) (n := 128) rfl, el]; omega
  have hld : ∀ o, o + 8 ≤ 800 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hok := wB_ok
  unfold backOk at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hbx, hdx⟩, h15⟩, h11⟩, h12⟩, hdi⟩, hsp⟩, hk5⟩, hmem⟩, hww⟩, hrg⟩ := hok
  have hc1 : 1 ≤ cnt m i - j := by omega
  have hcn : cnt m i < 2 ^ 64 := by have : Ln m < 2 ^ 64 := (Lw m).isLt; omega
  have hcond : ∀ b : Bool, jC.eval E = b → (b = true ↔ j + 1 < cnt m i) := by
    intro b hb
    have e1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .sub .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0))) = b := hb
    rw [hR.rbx, subW _ (by rw [lt64 (by omega)]; omega), lt64 (by omega)] at e1
    simp only [CmpOp.apply, low_W64] at e1
    rw [← e1, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofN_eq (by omega), BitVec.toNat_ofNat]
    omega
  have common : ∀ st' : MachineState, Match E wB.S0 st'.data →
      (∀ w < 16, word st'.data.dmem (loE m (Wn m * i + j) + BitVec.ofNat 64 (8 * w)) = newW m i j w) ∧
      SameOutside st.data.dmem st'.data.dmem (fun q => ∃ p ∈ [(1, 0, 128)],
        (loE m (Wn m * i + j)).toNat + p.2.1 ≤ q.toNat ∧ q.toNat < (loE m (Wn m * i + j)).toNat + p.2.2) := by
    intro st' hm'
    refine ⟨fun w hw => ?_, frR hm' hwf hww (r := 1) rfl (by decide)⟩
    rw [hm'.word hwf (r := 1) (o := 8 * w) (sz := 128) (by rw [hrg]; rfl) rfl (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hmem w (List.mem_range.mpr hw))]
    show BinOp.apply .xor .W64 _ _ = _
    rw [hld _ (by unfold svO; omega), hld _ (by omega), hR.sv w hw, hR.rd w hw]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hXl : ∀ q : BitVec 64, (∃ p ∈ [(1, 0, 128)], (loE m (Wn m * i + j)).toNat + p.2.1 ≤ q.toNat ∧
      q.toNat < (loE m (Wn m * i + j)).toNat + p.2.2) →
      (loP m).toNat + 128 * (Wn m * i + j) ≤ q.toNat ∧ q.toNat < (loP m).toNat + 128 * (Wn m * i + j) + 128 := by
    rintro q ⟨p, hp, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    rw [el] at h1 h2
    simp only at h1 h2
    omega
  have hLA : ∀ q : BitVec 64, ((loP m).toNat + 128 * (Wn m * i + j) ≤ q.toNat ∧
      q.toNat < (loP m).toNat + 128 * (Wn m * i + j) + 128) → LA m q := fun q h => ⟨by omega, by omega⟩
  have nextI : ∀ st' : MachineState, Match E wB.S0 st'.data → st'.pc = Host.addrOf (k + 71) → j + 1 < cnt m i →
      IH k m i (j + 1) st' := by
    intro st' hm' hpc' hn
    obtain ⟨hnew, hf⟩ := common st' hm'
    have hk : ∀ q ∈ [Reg64.rsi, .rbp, .r8, .r10, .r13], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
    refine ⟨hpc', hi1, hi2, hn, (hm'.regs .rdi _ hdi).trans (eval_ptr rfl 512), (hm'.regs .rdx _ hdx).trans hR.r12,
      (hm'.regs .r11 _ h11).trans ((hld 112 (by decide)).trans hR.cst.c112),
      (hm'.regs .r12 _ h12).trans ((hld 120 (by decide)).trans hR.w120), (hk .r13 (by simp)).trans hR.r13, ?_, ?_,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      fix_keep hpre hR.fix hf (fun q hq => .inr (hLA q (hXl q hq))) (hk .rbp (by simp)) hm'.df (hm'.kept hwf),
      cst_keep hpre hR.cst hf (fun q hq => .inr (.inr (.inr (.inl (hLA q (hXl q hq)))))),
      tf_keep hpre hR.tf hf (fun q hq => .inr (.inr (.inl (hLA q (hXl q hq))))),
      (w120_keep hpre hf fun q hq => .inr (.inr (.inl (hLA q (hXl q hq))))).trans hR.w120,
      (hR.frame.trans hf).mono fun q hq => ?_, prog_step hpre hx hR.done hf (fun q hq => (hXl q hq).1) hnew⟩
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r15) (BitVec.ofNat 64 18446744073709551488) = _
      rw [hR.r15]
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .sub .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 1) = _
      rw [hR.rbx, subW _ (by rw [lt64 (by omega)]; omega), lt64 (by omega), Nat.sub_sub]
    · rcases hq with hq | hq
      · exact fr_mono (by omega) hq
      · have := hXl q hq
        exact .inl ⟨by omega, by omega⟩
  refine walk_thenW hp wB hwf (by walk_ret)
    (allWithin_box (r := 1) (lo := 0) (hi := 128) wB wB_w rfl (by decide)
      (fun q h1 h2 => covL hpre (by omega) (by omega))) hR.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · exact nextI st' hm' hpc' ((hcond _ hc.1).mp rfl)
  · have hn : ¬j + 1 < cnt m i := fun h => absurd ((hcond _ hc.1).mpr h) (by decide)
    have hcj : cnt m i = j + 1 := by omega
    obtain ⟨hnew, hf⟩ := common st' hm'
    have hk : ∀ q ∈ [Reg64.rsi, .rbp, .r8, .r10, .r13], st'.data.regs.get64 q = st.data.regs.get64 q :=
      fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
    refine ⟨hpc', hi1, hi2, (hm'.regs .rdi _ hdi).trans (eval_ptr rfl 512), (hm'.regs .rdx _ hdx).trans hR.r12,
      (hm'.regs .r11 _ h11).trans ((hld 112 (by decide)).trans hR.cst.c112),
      (hm'.regs .r12 _ h12).trans ((hld 120 (by decide)).trans hR.w120), (hk .r13 (by simp)).trans hR.r13,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      fix_keep hpre hR.fix hf (fun q hq => .inr (hLA q (hXl q hq))) (hk .rbp (by simp)) hm'.df (hm'.kept hwf),
      cst_keep hpre hR.cst hf (fun q hq => .inr (.inr (.inr (.inl (hLA q (hXl q hq)))))),
      tf_keep hpre hR.tf hf (fun q hq => .inr (.inr (.inl (hLA q (hXl q hq))))), ?_, ?_⟩
    · rw [hcj]
      refine (hR.frame.trans hf).mono fun q hq => ?_
      rcases hq with hq | hq
      · exact fr_mono (by omega) hq
      · have := hXl q hq
        exact .inl ⟨by omega, by omega⟩
    · rw [hcj]
      exact prog_step hpre hx hR.done hf (fun q hq => (hXl q hq).1) hnew

/-- **The entry**: the prologue; no tasks and the exit, or the first task's head. -/
theorem entryW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : PreR m) :
    Eventually (wstep (WtR m)) (fun st => OH k m (sOf m) st ∨ EX k m st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  have hok := wE_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hsp1, hbp1⟩, hdi1⟩, hsi1⟩, hdx1⟩, hsv1⟩, hww1⟩, hrg1⟩ := hok
  refine walk_thenW hp wE hwf0 (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 48) wE wE_w rfl (by decide) (covSA hpre)) rfl hm0
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (SA m).toNat + q.2.2) →
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := by
    rintro p ⟨q, hq, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simp only at h1 h2
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 32 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 768) = _
    rw [show (Sym.ptr 0 0).eval E0 = SA m from (eval_ptr rfl 0).trans (BitVec.add_zero _)]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold G
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
    generalize (SA m &&& BitVec.ofNat 64 18446744073709551584).toNat = a
    omega
  have hrdi1 : st1.data.regs.get64 .rdi = clOf m := hm1.regs .rdi _ hdi1
  have hrsi1 : st1.data.regs.get64 .rsi = m.regs.get64 .rsi := hm1.regs .rsi _ hsi1
  have hrdx1 : st1.data.regs.get64 .rdx = m.regs.get64 .rdx := hm1.regs .rdx _ hdx1
  have hrbp1 : st1.data.regs.get64 .rbp = SA m + BitVec.ofNat 64 40 := (hm1.regs .rbp _ hbp1).trans (eval_ptr rfl 40)
  -- What stays as at the entry: the closure, `chunk`.
  have cK := hpre.cK
  have pK := hpre.pK
  have cP := hpre.cP
  have c0 := hpre.cNw
  have p0 := hpre.pNw
  unfold Apart at cK pK cP
  unfold NoWrap at c0 p0
  have hcl1 : ∀ o, o + 8 ≤ 56 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = word m.dmem
    (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  have hcp1 : word st1.data.dmem (cpOf m) = word m.dmem (cpOf m) :=
    keepW hf1 (by omega) fun p hp => by have := hX1 p hp; omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  let EP := Env.ofMachine st1.data [(G m, 800), (clOf m, 56), (cpOf m, 8)] (fun _ => 0) 0
  have a1 : Apart (G m) 800 (clOf m) 56 := by unfold Apart; omega
  have a2 : Apart (G m) 800 (cpOf m) 8 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of
    ⟨⟨hmG, hnG⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, ⟨hpre.pMap.of_kept hk1, hpre.pNw⟩, trivial⟩
    (by simp [EP, a1, a2, hpre.cP])
  have hl1 : ∀ o, o + 8 ≤ 56 → (Sym.load 1 o 8).eval EP = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hl2 : (Sym.load 2 0 8).eval EP = Cw m := by
    show EP.load 2 0 8 = _
    rw [load_eq (r := 2) rfl (hpre.pMap.of_kept hk1) (by decide), BitVec.add_zero, hcp1]
    rfl
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [800, 56, 8] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm,
        hrdi1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show EP.load 1 16 8 = EP.base 2 + BitVec.ofInt 64 0
      rw [show EP.load 1 16 8 = _ from hl1 16 (by decide), Env.base_eq (b := cpOf m) (n := 8) rfl]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := G m) (n := 800) rfl]; omega
  have hld : ∀ o, o + 8 ≤ 800 → (Sym.load 0 o 8).eval EP = word st1.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hok0 := wP_0
  simp only [Bool.and_eq_true, beq_iff_eq] at hok0
  obtain ⟨⟨hbp0, hww0⟩, hrg0⟩ := hok0
  have hokr := wP_r
  simp only [Bool.and_eq_true, beq_iff_eq] at hokr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rsi', rdi'⟩, rdx'⟩, rsp'⟩, rbp'⟩, r8'⟩, r10'⟩, rbx'⟩, r11'⟩, r12'⟩, r13'⟩, r14'⟩ := hokr
  have hokm := wP_m
  simp only [Bool.and_eq_true, beq_iff_eq] at hokm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨m32, m40⟩, m48⟩, m56⟩, m64⟩, m72⟩, m80⟩, m112⟩, wwm⟩, rgm⟩ := hokm
  have hs : sOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
    (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  -- The saves and the return address, past the frame's writes.
  have hsave : ∀ (st' : MachineState) (X : BitVec 64 → Prop), SameOutside st1.data.dmem st'.data.dmem X →
      (∀ p, X p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 800) →
      st'.data.regs.get64 .rbp = st1.data.regs.get64 .rbp → st'.data.df = st1.data.df →
      Kept st1.data.dmem st'.data.dmem → Fix m st' := by
    intro st' X hf hX hb hdf hk
    have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st1.data.dmem
      (SA m + BitVec.ofNat 64 o) :=
      fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
    refine ⟨hb.trans hrbp1, fun i hi => ?_, ?_, hdf.trans hm1.df, hk1.trans hk⟩
    · rw [hw _ (by omega), hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
      rfl
    · rw [hw 48 (by decide), keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega, sa48]
  refine Eventually.bindW (walk_thenW hp wP hwfP (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 800) wP wP_w rfl (by decide) (covG hpre)) hpc1 hmP
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩) fun st h => .done _ h
  · -- No tasks.
    have hes := (hcond _ hc.1).mp rfl
    have hf := frR hm' hwfP hww0 (r := 0) (b := G m) (sz := 800) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 80, 88)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 80 ≤ p.toNat ∧ p.toNat < (G m).toNat + 88 := fun p hp => inLim (by decide) hp
    refine ⟨hpc', hsave st' _ hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ hbp0) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun p hp => .inr ?_, fun i h1 h2 => absurd h2 (by omega)⟩
    rw [inRange_iff (show NoWrap (T m) 880 by unfold NoWrap; omega)]
    rcases hp with hp | hp
    · have := hX1 p hp; omega
    · have := hX p hp; omega
  · -- The first task's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hv := hpre.vB (sOf m) (Nat.le_refl _) hlt
    have hh := hpre.hB (sOf m) (Nat.le_refl _) hlt
    have hL : Ln m < 2 ^ 64 := (Lw m).isLt
    have hHn : Hn m < 2 ^ 64 := (Hw m).isLt
    have hf := frR hm' hwfP wwm (r := 0) (b := G m) (sz := 800) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 32, 88), (0, 112, 120)], (G m).toNat + q.2.1 ≤ p.toNat ∧
        p.toNat < (G m).toNat + q.2.2) → (G m).toNat + 32 ≤ p.toNat ∧ p.toNat < (G m).toNat + 120 :=
      fun p hp => inLim (by decide) hp
    have hsi : m.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) := toN _
    have hw : ∀ o, o + 8 ≤ 800 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 800) (by rw [rgm]; rfl) rfl ho
    have mC : BinOp.apply .mul .W64 (Cw m) (BitVec.ofNat 64 (sOf m)) = BitVec.ofNat 64 (Cn m * sOf m) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
      rfl
    have mW : BinOp.apply .mul .W64 (Ww m) (BitVec.ofNat 64 (sOf m)) = BitVec.ofNat 64 (Wn m * sOf m) := by
      simp only [BinOp.apply, low_W64, ext_W64]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
      rfl
    have e40 : (Sym.load 1 40 8).eval EP = Ww m := hl1 40 (by decide)
    have e8 : (Sym.load 1 8 8).eval EP = Hw m := hl1 8 (by decide)
    have e48 : (Sym.load 1 48 8).eval EP = Lw m := hl1 48 (by decide)
    have e24 : (Sym.load 1 24 8).eval EP = rP m := hl1 24 (by decide)
    have e32 : (Sym.load 1 32 8).eval EP = loP m := hl1 32 (by decide)
    have e0 : (Sym.load 1 0 8).eval EP = hiP m := (hl1 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    have esi : (Sym.reg .rsi).eval EP = BitVec.ofNat 64 (sOf m) := hrsi1.trans hsi
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .rsi _ rsi').trans esi, (hm'.regs .rdi _ rdi').trans (eval_ptr rfl 512),
      (hm'.regs .rdx _ rdx').trans (eval_ptr rfl 384), (hm'.regs .r8 _ r8').trans e40, ?_, ?_,
      (hm'.regs .r11 _ r11').trans e24, ?_, ?_, (hm'.regs .r14 _ r14').trans hl2,
      (hm'.regs .rsp _ rsp').trans (eval_ptr rfl 32),
      hsave st' _ hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ rbp') hm'.df (hm'.kept hwfP),
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (hf1.trans hf).mono fun p hp => .inr ?_, ?_⟩
    · rw [hm'.regs .r10 _ r10']
      show BinOp.apply .sub .W64 ((Sym.load 1 8 8).eval EP) (BinOp.apply .mul .W64 ((Sym.load 2 0 8).eval EP)
        ((Sym.reg .rsi).eval EP)) = _
      rw [e8, hl2, esi, mC, subW _ hh]
      rfl
    · rw [hm'.regs .rbx _ rbx']
      show BinOp.apply .sub .W64 ((Sym.load 1 48 8).eval EP) (BinOp.apply .mul .W64 ((Sym.load 1 40 8).eval EP)
        ((Sym.reg .rsi).eval EP)) = _
      rw [e48, e40, esi, mW, subW _ hv]
      rfl
    · rw [hm'.regs .r12 _ r12']
      show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (BinOp.apply .mul .W64 ((Sym.load 2 0 8).eval EP) ((Sym.reg .rsi).eval EP)) (BitVec.ofNat 64 7))
        ((Sym.load 1 0 8).eval EP)) = _
      rw [hl2, esi, mC, shl7, e0, lt64 (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold hiB
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hm'.regs .r13 _ r13']
      show BinOp.apply .add .W64 (BitVec.ofNat 64 96) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (BinOp.apply .mul .W64 ((Sym.load 1 40 8).eval EP) ((Sym.reg .rsi).eval EP)) (BitVec.ofNat 64 7))
        ((Sym.load 1 32 8).eval EP)) = _
      rw [e40, esi, mW, shl7, e32, lt64 (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold loB
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    · rw [hw 32 (by decide), m32]
      show BinOp.apply .shl .W64 ((Sym.load 1 40 8).eval EP) (BitVec.ofNat 64 7) = _
      rw [e40, shl7]
      rfl
    · rw [hw 40 (by decide), m40]
      show BinOp.apply .shl .W64 ((Sym.load 2 0 8).eval EP) (BitVec.ofNat 64 7) = _
      rw [hl2, shl7]
      rfl
    · rw [hw 48 (by decide), m48]; exact hl2
    · rw [hw 56 (by decide), m56]; exact e48
    · rw [hw 64 (by decide), m64]; exact e40
    · rw [hw 72 (by decide), m72]; exact e8
    · rw [hw 80 (by decide), m80]; exact hrdx1
    · rw [hw 112 (by decide), m112]; exact e24
    · rcases hp with hp | hp
      · have := hX1 p hp; omega
      · have := hX p hp; omega
    · intro i' h1 h2 j' hj
      obtain rfl : i' = sOf m := by omega
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.not_lt_zero] at hj

/-- **The contract on the tasks' own elements**: placed anywhere, the task folds its chunks' elements,
`lo + r * (lo + hi)`. -/
theorem specWR {k : Nat} (hp : Placed code k)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) :
    SpecW (Host.addrOf k) PreR WtR PostR := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => h.elim (fun hO => ?_) fun hX => exitW hp hpre st hX
  refine Sym.loop (tr := wstep (WtR m)) (Q := Ret m) (fun n st => (∃ i, OH k m i st ∧ n = Mo m i) ∨
      (∃ i j, IH k m i j st ∧ n = Mo m i - 1 - j) ∨ (∃ i, TE k m i st ∧ n = Mo m i - (Wn m + 2)))
    (fun n st hI => ?_) (.inl ⟨_, hO, rfl⟩)
  rcases hI with ⟨i, hO, rfl⟩ | ⟨i, j, hI, rfl⟩ | ⟨i, hT, rfl⟩
  · have hm := mo_succ hO.lt
    exact Eventually.monoW (oheadW hp hpre st hO) fun st' h => .inr (h.elim
      (fun hI => ⟨_, by omega, .inr (.inl ⟨i, 0, hI, rfl⟩)⟩) fun hT => ⟨_, by omega, .inr (.inr ⟨i, hT, rfl⟩)⟩)
  · have hm := mo_succ hI.lt
    have hcl := cnt_le hpre hI.ge hI.lt
    have hj := hI.jl
    exact Eventually.bindW (icallW hp hmul hpre st hI) fun st1 h1 => Eventually.bindW (mcallW hp hred hpre st1 h1)
      fun st2 h2 => Eventually.monoW (ibackW hp hpre st2 h2) fun st3 h3 => .inr (h3.elim
        (fun hI' => ⟨_, by omega, .inr (.inl ⟨i, j + 1, hI', rfl⟩)⟩) fun hT => ⟨_, by omega, .inr (.inr ⟨i, hT, rfl⟩)⟩)
  · have hm := mo_succ hT.lt
    exact Eventually.bindW (tailW hp hpre st hT) fun st' h => h.elim
      (fun hO' => .done _ (.inr ⟨_, by omega, .inl ⟨i + 1, hO', rfl⟩⟩)) fun hX => Eventually.monoW
        (exitW hp hpre st' hX)
        fun _ h => .inl h

/-- **The contract**: placed anywhere, the task folds its chunks' elements, `lo + r * (lo + hi)`. -/
theorem specW {k : Nat} (hp : Placed code k)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) :
    SpecW (Host.addrOf k) Pre WtR Post :=
  (specWR hp hmul hred).mono (fun _ h => h.toR) (fun _ _ h => h) fun _ _ h hq => hq.toPost h

end

end

end X86.Pilot.FoldStateTask
