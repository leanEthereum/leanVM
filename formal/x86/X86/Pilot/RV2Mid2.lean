module

public import X86.Pilot.RV2Alloc
public import X86.Code.F.Whir_sample_queries_4a2092a6
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: a level below the last, its queries

`s107`: back from `grind_check(QUERY_GRINDING_BITS)`, its error to the exit, or `sample_queries(block_length,
queries[level])` (the count read through the table's slice, region 1 of `E2`; the bounds check refuted by the slice's
length), back at 119 with the queries' block (`P119`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

def sqL : Label := X86.Code.F.Whir_sample_queries_4a2092a6.sym

variable [AllocModel] [XHostV]

omit [AllocModel] in
/-- The level's `log2(block_length)`: below 64, at least one. -/
theorem k_lt {m : MachineData} (hok : OkCfg m) {l : Nat} (hl : l ≤ (wpOf m).R) :
    (wpOf m).k l < 64 ∧ 1 ≤ (wpOf m).k l := by
  obtain ⟨⟨s1, s2, s3, s4⟩, -⟩ := hok
  have : l ≤ (nOf m - 8) / 4 := hl
  show nOf m - (6 + 4 * l) + WdcModel.rateAt (rOf m) l < 64 ∧ 1 ≤ nOf m - (6 + 4 * l) + WdcModel.rateAt (rOf m) l
  unfold WdcModel.rateAt
  omega

omit [AllocModel] in
theorem bl_lt {m : MachineData} (hok : OkCfg m) {l : Nat} (hl : l ≤ (wpOf m).R) :
    2 ≤ (wpOf m).bl l ∧ (wpOf m).bl l < 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := k_lt hok hl
  exact ⟨Nat.pow_le_pow_right (n := 2) (by decide) h2, Nat.pow_lt_pow_right (by decide) h1⟩

/-- The level's query count: from 1 to `2 ^ 20`. -/
theorem qc_le {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {l : Nat} (hl : l < LOf m) :
    1 ≤ (wpOf m).qc l ∧ (wpOf m).qc l ≤ 2 ^ 20 :=
  hpre.qv hok.1 l (by rw [hok.2]; exact hl)

/-- Back at 119 from `sample_queries`, the state `y` before it, the queries' block `q`. -/
structure P119 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (y : WS) (q : BitVec 64) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + 119)
  b : PtB m c st
  run : runOf m = (merk (wpOf m) l (sq (wpOf m) l y).1 (smp (sq (wpOf m) l y).2)).bind (Kl m l)
  regs : RM m l st.data
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((wpOf m).bl l)
  w64 : X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = BitVec.ofNat 64 ((wpOf m).qc l)
  w72 : X86.word st.data.dmem (B m + BitVec.ofNat 64 72) = q
  w80 : X86.word st.data.dmem (B m + BitVec.ofNat 64 80) = BitVec.ofNat 64 ((wpOf m).qc l)
  w128 : X86.word st.data.dmem (B m + BitVec.ofNat 64 128) = BitVec.ofNat 64 (lw l)
  qb : QB m q (sq (wpOf m) l y).1 st.data.dmem
  qa : QA c q (8 * (sq (wpOf m) l y).1.length)
  len : (sq (wpOf m) l y).1.length = (wpOf m).qc l
  mem : Mem m (sq (wpOf m) l y).2.1 (sq (wpOf m) l y).2.2.1 (sq (wpOf m) l y).2.2.2 st.data.dmem

def A119 (k : Nat) (m : MachineData) (c : Cfg) (l : Nat) (st : MachineState) : Prop :=
  l < (wpOf m).R ∧ ∃ y q, P119 k m c l y q st

/-- The walk's environment at 107: the frame, the level's query count in the table's slice. -/
abbrev E2 (m d : MachineData) (l : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine d [(B m, 280), (qpOf m + BitVec.ofNat 64 (8 * l), 8)] (fun _ => 0) ret

theorem s107 {k : Nat} (hp : Placed code k) (hsq : Spec (Labels.label sqL) WsqModel.Pre WsqModel.Post)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {l : Nat} {st : MachineState}
    (hB7 : B107 k m c l st) : Eventually stepX (fun st' => At189 k m c st' ∨ A119 k m c l st') st := by
  obtain ⟨hl, y0, hB⟩ := hB7
  obtain ⟨hRM, hbx⟩ := hB.regs
  have hlL : l < LOf m := by unfold LOf; exact Nat.lt_succ_of_lt hl
  have ro := hpre.qs hok.1
  have hql : l < qlOf m := by rw [hok.2]; exact hlL
  have qN := ro.N
  unfold NoWrap at qN
  obtain ⟨hB0, hW0, h00, w00⟩ := geo hpre
  have sM : Mapped st.data.dmem (qpOf m + BitVec.ofNat 64 (8 * l)) 8 := (ro.M.of_kept hB.b.ko).shift (by omega)
  have sN : NoWrap (qpOf m + BitVec.ofNat 64 (8 * l)) 8 := ro.N.shift (by omega) (by decide)
  have sT : (qpOf m + BitVec.ofNat 64 (8 * l)).toNat = (qpOf m).toNat + 8 * l := toNat_add_ofNat _ _ (by omega)
  have sA : Apart (B m) 280 (qpOf m + BitVec.ofNat 64 (8 * l)) 8 := by
    have a := ro.W
    unfold Apart at a ⊢
    rw [hB0, sT]
    rw [hW0] at a
    omega_only [a, h00, w00, hql, qN]
  have hwf : (E2 m st.data l (Host.addrOf (k + 119)).toBitVec).WF := by
    obtain ⟨bM, bN⟩ := B_ok hpre hB.b.ko
    exact Env.wf_of ⟨⟨bM, bN⟩, ⟨sM, sN⟩, trivial⟩ (.cons (fun e he => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; subst he; exact sA) (List.pairwise_singleton _ _))
  have e16 : (Sym.load 0 16 8).eval (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) = qpOf m := by
    rw [show (Sym.load 0 16 8).eval (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) = _ from
      load_eq (r := 0) rfl (B_ok hpre hB.b.ko).1 (by decide)]
    exact w16 hB.b.words
  have hm : Match (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) S107 st.data := by
    have h0 : Match (E2 m st.data l (Host.addrOf (k + 119)).toBitVec)
        (init [280, 8] [(.rbx, .ptr 0 64), (.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hbx.trans (eval_ptr rfl 64).symm, hB.b.rsp.trans (eval_ptr rfl 8).symm,
        trivial⟩ trivial trivial trivial
    refine Match.withAlias h0 ?_
    show BinOp.apply .add .W64 ((Sym.load 0 16 8).eval _) (BinOp.apply .mul .W64 (reg st.data .r13)
      (BitVec.ofNat 64 8)) = (qpOf m + BitVec.ofNat 64 (8 * l)) + BitVec.ofInt 64 0
    rw [e16, hRM.2.2.1, mulN, Nat.mul_comm]
    simp [BinOp.apply]
  have e24 : (Sym.load 0 24 8).eval (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) = qlW m := by
    rw [show (Sym.load 0 24 8).eval (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) = _ from
      load_eq (r := 0) rfl (B_ok hpre hB.b.ko).1 (by decide)]
    exact w24 hB.b.words
  have hL6 := LOf_le hok.1
  have hl64 : l < 2 ^ 64 := by omega
  ok_split w107_ok with k0 bx0 bp0 sp0 mem0 rg0 k1 bx1 sp1 m128' ww1 rg1 k2 ax2 bx2 cx2 dx2 si2 di2 sp2 ra2 m128 ww2
    rg2
  refine walk_then hp w107 hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- the grind's error
    have hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval
        (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) = true := hc1.1
    rw [err_test _ _ hB.rax] at hc
    obtain ⟨e, he⟩ : ∃ e, gr (wpOf m) 17 y0 = .error e := by
      cases h : gr (wpOf m) 17 y0 with
      | ok x =>
        rw [h, show resWord (Except.ok x : Res) = 18446744073709551615#64 from rfl, ok_word] at hc
        exact absurd hc (by decide)
      | error e => exact ⟨e, rfl⟩
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem0
    refine .done _ (.inl ⟨hpc1, hB.b.same hd (reg_all hm1 k0 (q := .r14) (by simp))
      ((reg_of hm1 sp0).trans (eval_ptr rfl 8)) hm1.df, e, ?_, by rw [hB.run, he]; rfl⟩)
    rw [show reg st1.data .rbp = _ from reg_of hm1 bp0]
    show reg st.data .rax = e
    rw [hB.rax, he]
    rfl
  · -- the bounds check, refuted
    have hc : CmpOp.apply .eq .W64 (reg st.data .r13) ((Sym.load 0 24 8).eval
        (E2 m st.data l (Host.addrOf (k + 119)).toBitVec)) = true := hc1.1
    rw [e24, hRM.2.2.1, eqN, lt64 hl64] at hc
    simp only [decide_eq_true_eq] at hc
    exfalso
    have : l = qlOf m := hc
    omega
  · -- `sample_queries`
    have hc : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 18446744073709551615))).eval
        (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) = false := hc1.2.1
    rw [err_test _ _ hB.rax] at hc
    obtain ⟨y, hy⟩ : ∃ y, gr (wpOf m) 17 y0 = .ok y := by
      cases h : gr (wpOf m) 17 y0 with
      | ok y => exact ⟨y, rfl⟩
      | error e =>
        rw [h] at hc
        have := hB.ne e h
        simp only [resWord, CmpOp.apply, low_W64, Bool.not_eq_false', beq_iff_eq] at hc
        exact absurd hc this
    obtain ⟨hMy, -⟩ := hB.ok y hy
    have hf1 := walk_frameR hpre hB.b.ko rfl hwf hm1 ww2 (by decide)
    have hk1 := hm1.kept hwf
    have hw1 : WordsAt st1.data.dmem (B m) (ws m c) :=
      WordsAt.walk1 hB.b.words hm1 hwf ww2 (r := 0) (sz := 280) rfl rfl (by decide)
    have hcs : ∀ q ∈ [Reg64.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 k2 hq
    have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 64 := (reg_of hm1 di2).trans (eval_ptr rfl 64)
    have hsi1 : reg st1.data .rsi = selfOf m := (reg_of hm1 si2).trans hB.b.r14
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp2).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf1 : st1.data.df = false := hm1.df.trans (hB.b.df.trans hpre.stk.df)
    have e32 : (Sym.load 0 32 8).eval (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) =
        BitVec.ofNat 64 ((wpOf m).bl l) := by
      rw [show (Sym.load 0 32 8).eval (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) = _ from
        load_eq (r := 0) rfl (B_ok hpre hB.b.ko).1 (by decide)]
      exact hRM.2.2.2 (32, BitVec.ofNat 64 ((wpOf m).bl l)) (by simp [mW])
    have e1 : (Sym.load 1 0 8).eval (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) =
        BitVec.ofNat 64 ((wpOf m).qc l) := by
      rw [show (Sym.load 1 0 8).eval (E2 m st.data l (Host.addrOf (k + 119)).toBitVec) = _ from
        load_eq (r := 1) rfl sM (by decide), add_ofNat_zero, ro.word hpre hB.b.fr (o := 8 * l) (by omega)]
      exact word_ofNat_toNat _
    obtain ⟨hbl2, hbl64⟩ := bl_lt hok (Nat.le_of_lt hl)
    obtain ⟨hq1, hq20⟩ := qc_le hpre hok hlL
    have hblN : WsqModel.blOf st1.data = 2 ^ (wpOf m).k l := by
      unfold WsqModel.blOf
      rw [show reg st1.data .rdx = _ from reg_of hm1 dx2, e32, lt64 hbl64]
      rfl
    have hcN : WsqModel.cntOf st1.data = (wpOf m).qc l := by
      unfold WsqModel.cntOf
      rw [show reg st1.data .rcx = _ from reg_of hm1 cx2, e1, lt64 (by omega)]
    have hM1 := hMy.frame hpre hf1 hk1
    refine call_leaf hpc1 hsq (sqPre hpre hM1 hdi1 hsi1 hsp1 hdf1 (by rw [hblN]; exact hbl2) (by rw [hcN]; exact hq20))
      fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨hl, y, X86.word st2.data.dmem (B m + BitVec.ofNat 64 72), ?_⟩)
    obtain ⟨h64, h80, hlen, hq0, hal, hfresh, hadds, hvals, hsg, ho336, ho344, hfr2, hsv⟩ :=
      sqStep hpre hM1 hdi1 hsi1 hsp1 hblN hcN (by omega) hq
    obtain ⟨hw2, hfr, hko, hlv, hcf, hm0, hqa⟩ := after_alloc hpre hB.b hf1 hk1 hw1 (by omega) hfresh.1 hfresh.2.1
      hfr2 hsv.2.1 hadds.2
    have hw1' : ∀ {t : List (Nat × BitVec 64)}, offOk t = true → WordsAt st1.data.dmem (B m) t →
        WordsAt st2.data.dmem (B m) t := fun hok' hw => words_alloc hpre hok' hw (B_ok hpre (hB.b.ko.trans hk1)).1
      hfresh.2.1 hfr2
    have hmW : WordsAt st1.data.dmem (B m) (mW m l) :=
      WordsAt.walk1 hRM.2.2.2 hm1 hwf ww2 (r := 0) (sz := 280) rfl rfl (by decide)
    have h128 : WordsAt st1.data.dmem (B m) [(128, BitVec.ofNat 64 (lw l))] := by
      intro p hp
      rw [List.mem_singleton.mp hp]
      exact (wwordR rfl hwf hm1 (by rw [rg2]; rfl) (o := 128) (by decide)).trans (by rw [m128]; exact hRM.2.1)
    refine ⟨hpc2, ⟨(hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans hB.b.r14), by rw [hsp2, hsp1], hw2,
      hsv.2.2.trans (hm1.df.trans hB.b.df), hfr, hko, hlv, hcf⟩, by rw [hB.run, hy]; rfl,
      ⟨(hsv.1 .r12 rfl).trans ((hcs .r12 (by simp)).trans hRM.1),
        (hsv.1 .rbp rfl).trans ((hcs .rbp (by simp)).trans hRM.2.1),
        (hsv.1 .r13 rfl).trans ((hcs .r13 (by simp)).trans hRM.2.2.1), hw1' (mW_off m l) hmW⟩,
      (hsv.1 .rbx rfl).trans ((reg_of hm1 bx2).trans e32), h64, rfl, h80,
      hw1' rfl h128 (128, _) (List.mem_singleton_self _), ?_, ?_, hlen, ?_⟩
    · have hl' : (sq (wpOf m) l y).1.length = (wpOf m).qc l := hlen
      refine ⟨hq0, by rw [hl']; exact hadds.1, by rw [hl']; exact hfresh.2.2.1, by rw [hl']; exact hfresh.1,
        by rw [hl']; exact hfresh.2.2.2, by rw [hl']; exact hm0, fun t ht => hvals t (by rw [← hl']; exact ht), hal⟩
    · have hl' : (sq (wpOf m) l y).1.length = (wpOf m).qc l := hlen
      rw [hl']
      exact hqa
    · refine ⟨hsg, go_pend _ _ _ hMy.pend, ?_, hMy.olt, ?_, hMy.oolt, hfr, hko, hlv⟩
      · rw [ho336, keepw hpre hf1 (j := 336) (by omega) fun q h _ => .inl (by
          have := B_in hpre h; unfold InRange at *; omega)]
        exact hMy.off
      · rw [ho344, keepw hpre hf1 (j := 344) (by omega) fun q h _ => .inl (by
          have := B_in hpre h; unfold InRange at *; omega)]
        exact hMy.oow

end

end X86.Pilot.RV2
