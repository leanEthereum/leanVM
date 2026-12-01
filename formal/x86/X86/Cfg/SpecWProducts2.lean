module

public import X86.Cfg.SpecWProducts

/-!
# `gkr::products`' pool task, every step's writes confined: the last products, the store and the contract
-/

namespace X86.Pilot.ProductsTask

open X86.Sym X86.Code.F.New_call_9e4341ad
open X86.Pilot.LayerMulAdd (mulE)
open X86.Pilot.EndRun (and_m32 mapped_sub offE)
open X86.Pilot.FoldStateTask (mulL redL keepW frR ofN_eq toN subW lt64 shl7)

@[expose] public section

section
variable [XHostV]

/-- **The second reduction**: `v[4p + 2] * v[4p + 3]`. -/
theorem r2W {kk : Nat} (hp : Placed code kk) (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt
  AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 102 st)
    (hP : ElD m 224 (p01 m k) st.data.dmem) (hA : AccD m (ch2 m k) (ch3 m k) st.data.dmem) :
    Eventually (wstep (Wt m)) (fun st' => Mid kk m k 105 st' ∧ ElD m 224 (p01 m k) st'.data.dmem ∧
      ElD m 352 (p23 m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, -, -⟩ := envF hpre hM.base.fix.kept hM.rsp (Host.addrOf (kk + 105)).toBitVec
  have hm := matchR hpre hM.rsp hM.r13 (Host.addrOf (kk + 105)).toBitVec
  have hok := wR2_ok
  unfold redOk at hok
  ok_split hok with hkr hdi hsi hsp h13 hww hrg
  refine walk_thenW hp wR2 hwf (by walk_ret) (allWithin_box (r := 0) (lo := 0) (hi := 1280) wR2 wR2_w rfl (by decide)
    (covG hpre)) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hM.base.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  refine redCallW hred hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 992))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 352)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide)
    (by decide) (by decide)
    (fun o ho => tabKeep hpre hM.base.ke hM.base.frame hf1 (fun p hp => lwLim (by decide) hp) ho)
    (accKeep hpre hf1 (fun p hp => outLim (o := 992) (n := 256) (by decide) hp) hA)
    fun st2 hpc2 hsp2 hel hfQ hsv => .done _ ⟨?_, ?_, hel⟩
  · exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
      ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
      (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
      (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)
  · exact elKeep hpre (hf1.trans hfQ) (o := 224) (by decide)
      (fun p hp => hp.elim (fun h => outLim (o := 224) (n := 128) (by decide) h) fun h => by omega) hP

/-- **The last product**: the two products' product. -/
theorem m3W {kk : Nat} (hp : Placed code kk) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
  MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 105 st)
    (hP : ElD m 224 (p01 m k) st.data.dmem) (hQ' : ElD m 352 (p23 m k) st.data.dmem) :
    Eventually (wstep (Wt m)) (fun st' => Mid kk m k 109 st' ∧ AccD m (p01 m k) (p23 m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, -, -⟩ := envF hpre hM.base.fix.kept hM.rsp (Host.addrOf (kk + 109)).toBitVec
  have hm := matchR hpre hM.rsp hM.r13 (Host.addrOf (kk + 109)).toBitVec
  ok_split wM_ok with hkr hdi hsi hdx hsp h13 hww hrg
  refine walk_thenW hp wM hwf (by walk_ret) (allWithin_box (r := 0) (lo := 0) (hi := 1280) wM wM_w rfl (by decide)
    (covG hpre)) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hM.base.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  refine mulCallW hmul hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 224))
    ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 352)) ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 992))
    ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
    (elKeep hpre hf1 (o := 224) (by decide) (fun p hp => outLim (o := 224) (n := 128) (by decide) hp) hP)
    (elKeep hpre hf1 (o := 352) (by decide) (fun p hp => outLim (o := 352) (n := 128) (by decide) hp) hQ')
    fun st2 hpc2 hsp2 hacc hfQ hsv => .done _ ⟨?_, hacc⟩
  exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
    ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
    (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
    (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)

/-- **The last reduction**: the item's eight products. -/
theorem r3W {kk : Nat} (hp : Placed code kk) (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt
  AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState) (hM : Mid kk m k 109 st)
    (hA : AccD m (p01 m k) (p23 m k) st.data.dmem) :
    Eventually (wstep (Wt m)) (fun st' => Mid kk m k 112 st' ∧ ElD m 96 (prd m k) st'.data.dmem) st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, -, -⟩ := envF hpre hM.base.fix.kept hM.rsp (Host.addrOf (kk + 112)).toBitVec
  have hm := matchR hpre hM.rsp hM.r13 (Host.addrOf (kk + 112)).toBitVec
  have hok := wR3_ok
  unfold redOk at hok
  ok_split hok with hkr hdi hsi hsp h13 hww hrg
  refine walk_thenW hp wR3 hwf (by walk_ret) (allWithin_box (r := 0) (lo := 0) (hi := 1280) wR3 wR3_w rfl (by decide)
    (covG hpre)) hM.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf hww (r := 0) (b := G m) (sz := 1280) rfl (by decide)
  have hk1m : Kept m.dmem st1.data.dmem := hM.base.fix.kept.trans (hm1.kept hwf)
  have hkq : ∀ q ∈ keepR, st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  refine redCallW hred hpre hpc1 hk1m ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl 992))
    ((hm1.regs .rdi _ hdi).trans (eval_ptr rfl 96)) ((hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)) (by decide)
    (by decide) (by decide)
    (fun o ho => tabKeep hpre hM.base.ke hM.base.frame hf1 (fun p hp => lwLim (by decide) hp) ho)
    (accKeep hpre hf1 (fun p hp => outLim (o := 992) (n := 256) (by decide) hp) hA)
    fun st2 hpc2 hsp2 hel hfQ hsv => .done _ ⟨?_, hel⟩
  exact mid_after hpre hM hpc2 hsp2 (fun q hq => (hsv.1 q (keepR_cs q hq)).trans (hkq q hq))
    ((hsv.1 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 992))) (hf1.trans hfQ)
    (fun p hp => hp.elim (fun h => lw2Lim (by decide) h) fun h => by unfold LW2; omega)
    (hsv.2.2.trans hm1.df) ((hm1.kept hwf).trans hsv.2.1)

/-- **To the store**, the products in place. -/
theorem bstepW {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState)
    (hM : Mid kk m k 112 st) (hR : ElD m 96 (prd m k) st.data.dmem) :
    Eventually (wstep (Wt m)) (AtS kk m k) st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  obtain ⟨hwf, hm, hld⟩ := envF hpre hM.base.fix.kept hM.rsp 0
  ok_split wB_ok with hkr hdx hsp hmem
  refine walk_thenW hp wB hwf (by walk_ret) (allWithin_cov wB wB_nil nofun) hM.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hkq : ∀ q ∈ keepR, st'.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm'.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hkr q hq))
  have hf : SameOutside st.data.dmem st'.data.dmem (fun _ => False) := fun p _ => by rw [hd]
  refine ⟨hpc', hM.ge, hM.lt, (hkq .r12 (by simp [keepR])).trans hM.r12,
    (hm'.regs .rdx _ hdx).trans ((hld 48 (by decide)).trans hM.w48), (hkq .r15 (by simp [keepR])).trans hM.r15,
    (hkq .rbx (by simp [keepR])).trans hM.rbx, (hkq .r14 (by simp [keepR])).trans hM.r14,
    (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
    base_keep hpre hM.base hf (fun _ h => h.elim) (hkq .rbp (by simp [keepR])) hm'.df (hd ▸ Kept.refl _),
    fun e he c hc => ?_⟩
  rw [hd, hR e he c hc]
  unfold outW
  have hv := hM.vl
  simp only [hM.nk, Bool.false_eq_true, or_false, show ¬vN m ≤ 32 * k by omega, ↓reduceIte]

/-- **An item's store**: the next item's head, or past the last. -/
theorem tailW {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) {k : Nat} (st : MachineState)
    (hS : AtS kk m k st) : Eventually (wstep (Wt m)) (fun st' => OH kk m (k + 1) st' ∨ EX kk m st') st := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  have hk1 := hS.ge
  have hk2 := hS.lt
  have heB := hpre.eB
  have hkd := hS.base.fix.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hkd
  have uK := hpre.uK
  have u0 := hpre.uNw
  unfold Apart at uK
  unfold NoWrap at u0
  have eu := uE_nat hpre hk1 hk2 (o := 0) (by decide)
  rw [BitVec.add_zero] at eu
  have hmU : Mapped st.data.dmem (uE m k) 128 :=
    (mapped_sub hpre.uMap hpre.uNw (b := uE m k) (n' := 128) (by omega) (by omega)).of_kept hkd
  have hnU : NoWrap (uE m k) 128 := by unfold NoWrap; omega
  let E := Env.ofMachine st.data [(G m, 1280), (uE m k, 128)] (fun _ => 0) 0
  have a1 : Apart (G m) 1280 (uE m k) 128 := by unfold Apart; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmU, hnU⟩, trivial⟩ (by simp [E, a1])
  have hld : ∀ o, o + 8 ≤ 1280 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hm : Match E SO st.data := by
    have h0 : Match E (init [1280, 128] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hS.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) ?_
    · show BinOp.apply .add .W64 ((Sym.load 0 72 8).eval E) (BinOp.apply .shl .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 7)) = E.base 1 + BitVec.ofInt 64 0
      rw [hld 72 (by decide), hS.base.cst.c72, hS.r12, shl7, lt64 (by omega), Env.base_eq (b := uE m k) (n := 128) rfl,
        show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl, BitVec.add_zero]
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega
  ok_split wT_ok with h12 hdx h15 hbx h14 hsp hbp hout hww hrg
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r12) (.lit 1)) (.load 0 88
    8))).eval E =
      b → (b = true ↔ k + 1 ≠ eOf m) := by
    intro b hb
    have e1 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1))
        ((Sym.load 0 88 8).eval E))) = b := hb
    rw [hld 88 (by decide), hS.base.cst.c88, hS.r12] at e1
    simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add] at e1
    rw [← e1, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, ofN_eq (by omega)]
    rfl
  have common : ∀ st' : MachineState, Match E wT.S0 st'.data → st'.pc = st'.pc →
      SameOutside st.data.dmem st'.data.dmem (fun q => (uE m k).toNat ≤ q.toNat ∧ q.toNat < (uE m k).toNat + 128) ∧
      (∀ p < 8, ∀ c < 2, word st'.data.dmem (uE m k + BitVec.ofNat 64 (16 * p + 8 * c)) = outW m k p c) := by
    intro st' hm' _
    refine ⟨(frR hm' hwf hww (r := 1) (b := uE m k) (sz := 128) rfl (by decide)).mono fun q ⟨r, hr, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      subst hr
      exact ⟨by simp only at h1; omega, by simp only at h2; omega⟩, fun p hp c hc => ?_⟩
    rw [hm'.word hwf (r := 1) (sz := 128) (by rw [hrg]; rfl) rfl (o := 16 * p + 8 * c) (by omega),
      show 16 * p + 8 * c = 8 * (2 * p + c) by omega,
      beq_iff_eq.mp (List.all_eq_true.mp hout (2 * p + c) (List.mem_range.mpr (by omega))),
      show (Sym.load 0 (96 + 8 * (2 * p + c)) 8).eval E = _ from hld _ (by omega),
      show 96 + 8 * (2 * p + c) = 96 + 16 * p + 8 * c by omega]
    exact hS.res p hp c hc
  refine walk_thenW hp wT hwf (by walk_ret) (allWithin_box (r := 1) (lo := 0) (hi := 128) wT wT_w rfl (by decide)
    (covU hpre hk1 hk2)) hS.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · have hn : k + 1 < eOf m := by have := (hcond _ hc.1).mp rfl; omega
    obtain ⟨hf, hw⟩ := common st' hm' rfl
    refine ⟨hpc', by omega, hn, ?_, ?_, ?_, ?_, ?_, (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32),
      base_next hpre hk1 hk2 hS.base hf hw (hm'.regs .rbp _ hbp) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .r12 _ h12]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
      rw [hS.r12]
      simp only [BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
    · rw [hm'.regs .rdx _ hdx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (st.data.regs.get64 .rdx) = _
      rw [hS.rdx, vB_next]
    · rw [hm'.regs .r15 _ h15]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (st.data.regs.get64 .r15) = _
      rw [hS.r15, vB_next]
    · rw [hm'.regs .rbx _ hbx]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (st.data.regs.get64 .rbx) = _
      rw [hS.rbx, vB_next]
    · rw [hm'.regs .r14 _ h14]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 512) (st.data.regs.get64 .r14) = _
      rw [hS.r14, vB_next]
  · have hn : k + 1 = eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    obtain ⟨hf, hw⟩ := common st' hm' rfl
    have hB := base_next hpre hk1 hk2 hS.base hf hw (hm'.regs .rbp _ hbp) hm'.df (hm'.kept hwf)
    refine ⟨hpc', hB.fix, hB.frame.mono fun p hp => ?_, hn ▸ hB.done⟩
    rcases hp with h | h
    · exact .inl ((inRange_iff hpre.uNw).mpr ⟨h.1, by omega⟩)
    · exact .inr ((inRange_iff (show NoWrap (T m) 1360 by unfold NoWrap; omega)).mpr ⟨h.1, h.2⟩)

/-- **Past the last item**: the pops and the return. -/
theorem exitW {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (st : MachineState) (hX : EX kk m st) :
    Eventually (wstep (Wt m)) (Ret m) st := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := gp hpre
  have hmS : Mapped st.data.dmem (SA m) 56 :=
    (mapped_sub hpre.kMap hpre.kNw (by omega) (by omega)).of_kept hX.fix.kept
  let E := Env.ofMachine st.data [(SA m, 56)] (fun _ => 0) 0
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  have hwf : E.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SX st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hX.fix.rbp.trans (eval_ptr rfl 40).symm, trivial⟩ trivial trivial trivial
  ok_split wX_ok with hsp hsv hmem
  have hld : ∀ o, o + 8 ≤ 56 → (Sym.load 0 o 8).eval E = word st.data.dmem (SA m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmS ho
  refine walk_thenW hp wX hwf (by walk_ret) (allWithin_cov wX wX_nil nofun) hX.pc hm
    ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hreg : ∀ i < 6, st'.data.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) =
      m.regs.get64 ([Reg64.rbx, .r12, .r13, .r14, .r15, .rbp].getD i .rax) := fun i hi =>
    (hm'.regs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hsv i (by simp; omega)))).trans
      ((hld _ (by omega)).trans (hX.fix.sv i hi))
  refine ⟨?_, ?_, ⟨fun i h1' h2' p hp c hc => hd ▸ hX.done i h1' h2' p hp c hc, hd ▸ hX.frame, fun q hq => ?_,
    hd ▸ hX.fix.kept, hm'.df.trans hX.fix.df⟩⟩
  · have hpc0 : st'.pc = Int64.ofBitVec ((Sym.load 0 48 8).eval E) := hpc'
    rw [hpc0, hld 48 (by decide), hX.fix.ret]
    rfl
  · rw [show rspOf st'.data = _ from hm'.regs .rsp _ hsp]
    refine (eval_ptr (env := E) (r := 0) (sz := 56) rfl 56).trans ?_
    rw [← sa48 m, BitVec.add_assoc]
    rfl
  · have hc : q = .rbx ∨ q = .r12 ∨ q = .r13 ∨ q = .r14 ∨ q = .r15 ∨ q = .rbp := by
      cases q <;> simp_all [calleeSaved]
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hreg 0 (by decide)
    · exact hreg 1 (by decide)
    · exact hreg 2 (by decide)
    · exact hreg 3 (by decide)
    · exact hreg 4 (by decide)
    · exact hreg 5 (by decide)

/-- **The entry**: the prologue, the closure read, the first item's head (or no items). -/
theorem entryW {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) :
    Eventually (wstep (Wt m)) (fun st => OH kk m (sOf m) st ∨ EX kk m st) ⟨m, Host.addrOf kk⟩ := by
  obtain ⟨hga, g1, g2W, g3, g4, g5⟩ := gp hpre
  obtain ⟨hsa, hg, ht⟩ := geo hpre.kLo
  have hmS : Mapped m.dmem (SA m) 56 := mapped_sub hpre.kMap hpre.kNw (b := SA m) (n' := 56) (by omega) (by omega)
  have hnS : NoWrap (SA m) 56 := by unfold NoWrap; omega
  let E0 := Env.ofMachine m [(SA m, 56)] (fun _ => 0) 0
  have hwf0 : E0.WF := Env.wf_of ⟨⟨hmS, hnS⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm0 : Match E0 SE m :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨((eval_ptr rfl 48).trans (sa48 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wE_ok with hsp1 hbp1 hdi1 hsi1 hdx1 hsv1 hww1 hrg1
  refine walk_thenW hp wE hwf0 (by walk_ret) (allWithin_box (r := 0) (lo := 0) (hi := 48) wE wE_w rfl (by decide)
    (covSA hpre)) rfl hm0 ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := frR hm1 hwf0 hww1 (r := 0) (b := SA m) (sz := 56) rfl (by decide)
  have hX1 : ∀ p : BitVec 64, (∃ q ∈ [(0, 0, 48)], (SA m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (SA m).toNat + q.2.2) →
      (SA m).toNat ≤ p.toNat ∧ p.toNat < (SA m).toNat + 48 := fun p hp => by
    have := inLim (lo := 0) (hi := 48) (by decide) hp
    omega
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf0
  have hrsp1 : rspOf st1.data = G m + BitVec.ofNat 64 32 := by
    rw [show rspOf st1.data = _ from hm1.regs .rsp _ hsp1]
    show BinOp.apply .sub .W64 (BinOp.apply .and .W64 ((Sym.ptr 0 0).eval E0) (BitVec.ofNat 64 18446744073709551584))
      (BitVec.ofNat 64 1248) = _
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
  have cK := hpre.cK
  have c0 := hpre.cNw
  unfold Apart at cK
  unfold NoWrap at c0
  have hcl1 : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (clOf m + BitVec.ofNat 64 o) = word m.dmem (clOf m + BitVec.ofNat
    64 o) :=
    fun o ho => keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
      have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
  obtain ⟨hmG, hnG⟩ := mapG hpre hk1
  let EP := Env.ofMachine st1.data [(G m, 1280), (clOf m, 40)] (fun _ => 0) 0
  have a1 : Apart (G m) 1280 (clOf m) 40 := by unfold Apart; omega
  have hwfP : EP.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hpre.cMap.of_kept hk1, hpre.cNw⟩, trivial⟩ (by simp [EP, a1])
  have hl1 : ∀ o, o + 8 ≤ 40 → (Sym.load 1 o 8).eval EP = word m.dmem (clOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 1) rfl (hpre.cMap.of_kept hk1) ho).trans (hcl1 o ho)
  have hmP : Match EP SP st1.data := by
    have h0 : Match EP (init [1280, 40] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]) st1.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hrsp1.trans (eval_ptr rfl 32).symm,
        hrdi1.trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 1280) rfl]; omega)
  have hok0 := wP_0
  simp only [Bool.and_eq_true, beq_iff_eq] at hok0
  obtain ⟨⟨hbp0, hww0⟩, hrg0⟩ := hok0
  ok_split wP_1 with r12' rdx' r15' rbx' r14' rsp' rbp' m56 m64 m72 m80 m88 wwm rgm
  have hs : sOf m < 2 ^ 64 := (m.regs.get64 .rsi).isLt
  have he : eOf m < 2 ^ 64 := (m.regs.get64 .rdx).isLt
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rsi) (.reg .rdx))).eval EP = b →
      (b = true ↔ eOf m ≤ sOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult] at hb
    rw [← hb, show (Sym.reg .rsi).eval EP = _ from hrsi1, show (Sym.reg .rdx).eval EP = _ from hrdx1]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt]
    rfl
  have hsave : ∀ (st' : MachineState) (X : BitVec 64 → Prop), SameOutside st1.data.dmem st'.data.dmem X →
      (∀ p, X p → (G m).toNat ≤ p.toNat ∧ p.toNat < (G m).toNat + 1280) →
      st'.data.regs.get64 .rbp = st1.data.regs.get64 .rbp → st'.data.df = st1.data.df →
      Kept st1.data.dmem st'.data.dmem → Fix m st' := by
    intro st' X hf hX hb hdf hk
    have hw : ∀ o, o + 8 ≤ 56 → word st'.data.dmem (SA m + BitVec.ofNat 64 o) = word st1.data.dmem (SA m +
      BitVec.ofNat 64 o) :=
      fun o ho => keepW hf (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega
    refine ⟨hb.trans hrbp1, fun i hi => ?_, ?_, hdf.trans hm1.df, hk1.trans hk⟩
    · rw [hw _ (by omega), hm1.word hwf0 (r := 0) (o := 8 * i) (sz := 56) (by rw [hrg1]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hsv1 i (by simp; omega))]
      rfl
    · rw [hw 48 (by decide), keepW hf1 (by rw [toNat_add_ofNat _ _ (by omega)]; omega) fun p hp => by
        have := hX1 p hp; rw [toNat_add_ofNat _ _ (by omega)]; omega, sa48]
  refine Eventually.bindW (walk_thenW hp wP hwfP (by walk_ret)
    (allWithin_box (r := 0) (lo := 0) (hi := 1280) wP wP_w rfl (by decide) (covG hpre)) hpc1 hmP
    ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩)
    fun st h => .done _ h
  · -- No items.
    have hes := (hcond _ hc.1).mp rfl
    have hf := frR hm' hwfP hww0 (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 88, 96)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 88 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96 := fun p hp => inLim (by decide) hp
    refine ⟨hpc', hsave st' _ hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ hbp0) hm'.df (hm'.kept hwfP),
      (hf1.trans hf).mono fun p hp => .inr ?_, fun i h1 h2 => absurd h2 (by omega)⟩
    rw [inRange_iff (show NoWrap (T m) 1360 by unfold NoWrap; omega)]
    rcases hp with hp | hp
    · have := hX1 p hp; omega
    · have := hX p hp; omega
  · -- The first item's head.
    have hlt : sOf m < eOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_le] at this
      exact this
    have hf := frR hm' hwfP wwm (r := 0) (b := G m) (sz := 1280) rfl (by decide)
    have hX : ∀ p : BitVec 64, (∃ q ∈ [(0, 56, 96)], (G m).toNat + q.2.1 ≤ p.toNat ∧ p.toNat < (G m).toNat + q.2.2) →
        (G m).toNat + 56 ≤ p.toNat ∧ p.toNat < (G m).toNat + 96 := fun p hp => inLim (by decide) hp
    have hsi : m.regs.get64 .rsi = BitVec.ofNat 64 (sOf m) := toN _
    have hw : ∀ o, o + 8 ≤ 1280 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wP.S1.mem 0 o 8).eval EP :=
      fun o ho => hm'.word hwfP (r := 0) (sz := 1280) (by rw [rgm]; rfl) rfl ho
    have e0 : (Sym.load 1 0 8).eval EP = vP m := (hl1 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)
    have hvp : ∀ c, (vpS c).eval EP = vB m (sOf m) + BitVec.ofNat 64 c := fun c => by
      show BinOp.apply .add .W64 (BitVec.ofNat 64 c) (BinOp.apply .add .W64 (BinOp.apply .shl .W64
        (st1.data.regs.get64 .rsi) (BitVec.ofNat 64 9)) ((Sym.load 1 0 8).eval EP)) = _
      rw [hrsi1, hsi, shl9, e0, lt64 hs]
      simp only [BinOp.apply, low_W64, ext_W64]
      unfold vB
      ac_rfl
    refine ⟨hpc', Nat.le_refl _, hlt, (hm'.regs .r12 _ r12').trans (hrsi1.trans hsi),
      (hm'.regs .rdx _ rdx').trans (hvp 8),
      (hm'.regs .r15 _ r15').trans (hvp 24), (hm'.regs .rbx _ rbx').trans (hvp 40),
      (hm'.regs .r14 _ r14').trans (hvp 56), (hm'.regs .rsp _ rsp').trans (eval_ptr rfl 32),
      ⟨by omega, hsave st' _ hf (fun p hp => by have := hX p hp; omega) (hm'.regs .rbp _ rbp') hm'.df (hm'.kept hwfP),
        ⟨?_, ?_, ?_, ?_, ?_⟩, (hf1.trans hf).mono fun p hp => .inr ?_, ?_⟩⟩
    · rw [hw 56 (by decide), m56]; exact hl1 24 (by decide)
    · rw [hw 64 (by decide), m64]; exact hl1 16 (by decide)
    · rw [hw 72 (by decide), m72]; exact hl1 32 (by decide)
    · rw [hw 80 (by decide), m80]; exact hl1 8 (by decide)
    · rw [hw 88 (by decide), m88]; exact hrdx1
    · rcases hp with hp | hp
      · have := hX1 p hp; omega
      · have := hX p hp; omega
    · intro k' h1 h2
      omega

/-- **The contract**: placed anywhere, the task writes each item's eight products. -/
theorem specW {kk : Nat} (hp : Placed code kk) (hkn : SpecW (Labels.label knL) GkrKnown.Pre GkrKnown.Wt GkrKnown.Post)
    (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post) : SpecW (Host.addrOf
      kk) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => h.elim (fun hO => ?_) fun hX => exitW hp hpre st hX
  refine Sym.loop (tr := wstep (Wt m)) (Q := Ret m) (fun n st => ∃ k,
    OH kk m k st ∧ n = eOf m - k) (fun n st hI => ?_) ⟨_, hO, rfl⟩
  obtain ⟨k, hO, hn⟩ := hI
  have hlt := hO.lt
  have after : ∀ st', AtS kk m k st' → Eventually (wstep (Wt m))
      (fun s => Ret m s ∨ ∃ n' < n, ∃ k', OH kk m k' s ∧ n' = eOf m - k') st' := fun st' hS =>
    Eventually.bindW (tailW hp hpre st' hS) fun s h => h.elim
      (fun hO' => .done _ (.inr ⟨eOf m - (k + 1), by omega, k + 1, hO', rfl⟩))
      fun hX => Eventually.monoW (exitW hp hpre s hX) fun _ h => .inl h
  exact Eventually.bindW (oheadW hp hkn hpre st hO) fun st1 h1 => h1.elim (after st1) fun hK =>
    Eventually.bindW (kstepW hp hmul hpre st1 hK) fun st2 h2 => h2.elim (after st2) fun ⟨hM, hA⟩ =>
      Eventually.bindW (r1W hp hred hpre st2 hM hA) fun st3 ⟨hM3, hP⟩ =>
      Eventually.bindW (g2W hp hmul hpre st3 hM3 hP) fun st4 ⟨hM4, hP4, hA4⟩ =>
      Eventually.bindW (r2W hp hred hpre st4 hM4 hP4 hA4) fun st5 ⟨hM5, hP5, hQ5⟩ =>
      Eventually.bindW (m3W hp hmul hpre st5 hM5 hP5 hQ5) fun st6 ⟨hM6, hA6⟩ =>
      Eventually.bindW (r3W hp hred hpre st6 hM6 hA6) fun st7 ⟨hM7, hR7⟩ =>
      Eventually.bindW (bstepW hp hpre st7 hM7 hR7) fun st8 hS => after st8 hS

end

end

end X86.Pilot.ProductsTask
