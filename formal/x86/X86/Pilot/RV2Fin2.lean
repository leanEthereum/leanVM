module

public import X86.Pilot.RV2Fin1
public meta import X86.Code.F.Whir_replay_whir_ccdce52b
public meta import X86.Sym

/-!
# `whir::replay_whir`: the last level, its queries and openings

`s185`: back from `grind_check(QUERY_GRINDING_BITS)`, its error to the exit, the bounds check refuted, or
`sample_queries(block_length, queries[last])` (the count read through the table's slice, region 1 of `E2` at the last
level), back at 216 (`P216`). `s216`: its error refuted, `merkle_paths` (the queries' pointer saved at 8), back at 229
(`P229`).
-/

namespace X86.Pilot.RV2

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Model.Sponge
open X86.Pilot.SpongeModel (spongeOf)
open X86.Pilot.RV2Walks X86.Code.F.Whir_replay_whir_ccdce52b

@[expose] public section

variable [AllocModel] [XHostV]

omit [AllocModel] in
theorem w48 {m : MachineData} {c : Cfg} {d : DataMem} (h : WordsAt d (B m) (ws m c)) :
    X86.word d (B m + BitVec.ofNat 64 48) = BitVec.ofNat 64 (LOf m) :=
  h ((wsC m c)[3]'(by rw [wsC_len]; decide)) (List.mem_append_right _ (List.getElem_mem _))

/-- Back at 216 from `sample_queries` at the last level. -/
structure P216 (k : Nat) (m : MachineData) (c : Cfg) (y : WS) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 216)
  b : PtB m c st
  run : runOf m = (merk (wpOf m) (wpOf m).R (sq (wpOf m) (wpOf m).R y).1 (sq (wpOf m) (wpOf m).R y).2).bind
    (fn4 (wpOf m) (wpOf m).R)
  r12 : reg st.data .r12 = BitVec.ofNat 64 ((wpOf m).mu (wpOf m).R)
  r13 : reg st.data .r13 = BitVec.ofNat 64 (lw (wpOf m).R)
  rbp : reg st.data .rbp = BitVec.ofNat 64 ((wpOf m).bl (wpOf m).R)
  r15 : reg st.data .r15 = B m + BitVec.ofNat 64 64
  w64 : X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = BitVec.ofNat 64 ((wpOf m).qc (wpOf m).R)
  w72 : X86.word st.data.dmem (B m + BitVec.ofNat 64 72) = q
  w80 : X86.word st.data.dmem (B m + BitVec.ofNat 64 80) = BitVec.ofNat 64 ((wpOf m).qc (wpOf m).R)
  qb : QB m q (sq (wpOf m) (wpOf m).R y).1 st.data.dmem
  qa : QA c q (8 * (sq (wpOf m) (wpOf m).R y).1.length)
  len : (sq (wpOf m) (wpOf m).R y).1.length = (wpOf m).qc (wpOf m).R
  mem : Mem m (sq (wpOf m) (wpOf m).R y).2.1 (sq (wpOf m) (wpOf m).R y).2.2.1 (sq (wpOf m) (wpOf m).R y).2.2.2
    st.data.dmem
  gnd : X86.word st.data.dmem (selfOf m) = 0

def A216 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop := ∃ y q, P216 k m c y q st

/-- Back at 229 from `merkle_paths` at the last level. -/
structure P229 (k : Nat) (m : MachineData) (c : Cfg) (y : WS) (q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 229)
  b : PtB m c st
  run : runOf m = (merk (wpOf m) (wpOf m).R (sq (wpOf m) (wpOf m).R y).1 (sq (wpOf m) (wpOf m).R y).2).bind
    (fn4 (wpOf m) (wpOf m).R)
  r12 : reg st.data .r12 = BitVec.ofNat 64 ((wpOf m).mu (wpOf m).R)
  rbx : reg st.data .rbx = BitVec.ofNat 64 ((wpOf m).qc (wpOf m).R)
  rbp : reg st.data .rbp = B m + BitVec.ofNat 64 64
  w8 : X86.word st.data.dmem (B m + BitVec.ofNat 64 8) = q
  qb : QB m q (sq (wpOf m) (wpOf m).R y).1 st.data.dmem
  qa : QA c q (8 * (sq (wpOf m) (wpOf m).R y).1.length)
  len : (sq (wpOf m) (wpOf m).R y).1.length = (wpOf m).qc (wpOf m).R
  ok : ∀ x, merk (wpOf m) (wpOf m).R (sq (wpOf m) (wpOf m).R y).1 (sq (wpOf m) (wpOf m).R y).2 = .ok x →
    X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = 0 ∧ Mem m x.1 x.2.1 x.2.2 st.data.dmem ∧
    X86.word st.data.dmem (selfOf m) = 0
  err : ∀ e, merk (wpOf m) (wpOf m).R (sq (wpOf m) (wpOf m).R y).1 (sq (wpOf m) (wpOf m).R y).2 = .error e →
    X86.word st.data.dmem (B m + BitVec.ofNat 64 64) = 1 ∧ X86.word st.data.dmem (B m + BitVec.ofNat 64 72) = e

def A229 (k : Nat) (m : MachineData) (c : Cfg) (st : MachineState) : Prop := ∃ y q, P229 k m c y q st

theorem s185 {k : Nat} (hp : Placed code k) (hsq : Spec (Labels.label sqL) WsqModel.Pre WsqG)
    {m : MachineData} (hpre : Pre m) (hok : OkCfg m) {c : Cfg} {st : MachineState}
    (hB5 : B185 k m c st) : Eventually stepX (fun st' => At189 k m c st' ∨ A216 k m c st') st := by
  obtain ⟨y0, hB⟩ := hB5
  obtain ⟨hr12, hr13, hw32⟩ := hB.regs
  have hlL : (wpOf m).R < LOf m := Nat.lt_succ_self _
  have ro := hpre.qs hok.1
  have hql : (wpOf m).R < qlOf m := by rw [hok.2]; exact hlL
  have qN := ro.N
  unfold NoWrap at qN
  obtain ⟨hB0, hW0, h00, w00⟩ := geo hpre
  have sM : Mapped st.data.dmem (qpOf m + BitVec.ofNat 64 (8 * (wpOf m).R)) 8 :=
    (ro.M.of_kept hB.b.ko).shift (by omega)
  have sN : NoWrap (qpOf m + BitVec.ofNat 64 (8 * (wpOf m).R)) 8 := ro.N.shift (by omega) (by decide)
  have sT : (qpOf m + BitVec.ofNat 64 (8 * (wpOf m).R)).toNat = (qpOf m).toNat + 8 * (wpOf m).R :=
    toNat_add_ofNat _ _ (by omega)
  have sA : Apart (B m) 280 (qpOf m + BitVec.ofNat 64 (8 * (wpOf m).R)) 8 := by
    have a := ro.W
    unfold Apart at a ⊢
    rw [hB0, sT]
    rw [hW0] at a
    omega_only [a, h00, w00, hql, qN]
  have hwf : (E2 m st.data (wpOf m).R (Host.addrOf (k + 216)).toBitVec).WF := by
    obtain ⟨bM, bN⟩ := B_ok hpre hB.b.ko
    exact Env.wf_of ⟨⟨bM, bN⟩, ⟨sM, sN⟩, trivial⟩ (.cons (fun e he => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at he; subst he; exact sA) (List.pairwise_singleton _ _))
  have el : ∀ {o : Nat}, o + 8 ≤ 280 → (Sym.load 0 o 8).eval (E2 m st.data (wpOf m).R
      (Host.addrOf (k + 216)).toBitVec) = X86.word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun ho => load_eq (r := 0) rfl (B_ok hpre hB.b.ko).1 ho
  have hL6 := LOf_le hok.1
  have hm : Match (E2 m st.data (wpOf m).R (Host.addrOf (k + 216)).toBitVec) S185 st.data := by
    have h0 : Match (E2 m st.data (wpOf m).R (Host.addrOf (k + 216)).toBitVec)
        (init [280, 8] [(.rsp, .ptr 0 8)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.b.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ trivial trivial
        trivial
    refine Match.withAlias h0 ?_
    show BinOp.apply .add .W64 ((Sym.load 0 16 8).eval _) (BinOp.apply .mul .W64 ((Sym.load 0 48 8).eval _)
      (BitVec.ofNat 64 8)) = (qpOf m + BitVec.ofNat 64 (8 * (wpOf m).R)) + BitVec.ofInt 64 8
    rw [el (by decide), el (by decide), w16 hB.b.words, w48 hB.b.words, mulN,
      show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
      show 8 * (wpOf m).R + 8 = LOf m * 8 by unfold LOf; show 8 * WdcModel.rounds (nOf m) + 8 = _; omega]
    simp [BinOp.apply]
  ok_split w185_ok with cs0 k0 ax0 sp0 mem0 rg0 k1 ax1 cx1 dx1 si1 di1 bp1 sp1 r15' ra1 ww1 rg1 k2 bp2 sp2 mem2 rg2
  refine walk_then hp w185 hwf (by walk_ret) hB.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- the bounds check, refuted
    have hc : (!(CmpOp.apply .ult .W64 ((Sym.load 0 40 8).eval (E2 m st.data (wpOf m).R
        (Host.addrOf (k + 216)).toBitVec)) ((Sym.load 0 24 8).eval (E2 m st.data (wpOf m).R
        (Host.addrOf (k + 216)).toBitVec)))) = true := hc1.1
    rw [el (by decide), el (by decide), w40 hB.b.words, w24 hB.b.words, ultN, lt64 (n := LOf m - 1) (by omega)] at hc
    have : (qlW m).toNat = LOf m := hok.2
    rw [this] at hc
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hc
    exfalso
    unfold LOf at hc
    omega
  · -- `sample_queries`
    have hc : CmpOp.apply .eq .W64 (reg st.data .rax) (BitVec.ofNat 64 18446744073709551615) = true := hc1.2.1
    obtain ⟨y, hy⟩ : ∃ y, gr (wpOf m) 17 y0 = .ok y := by
      cases h : gr (wpOf m) 17 y0 with
      | ok y => exact ⟨y, rfl⟩
      | error e =>
        rw [hB.rax, h] at hc
        have := hB.ne e h
        simp only [resWord, CmpOp.apply, low_W64, beq_iff_eq] at hc
        exact absurd hc this
    obtain ⟨hMy, -⟩ := hB.ok y hy
    have hf1 := walk_frameR hpre hB.b.ko rfl hwf hm1 ww1 (by decide)
    have hk1 := hm1.kept hwf
    have hw1 : WordsAt st1.data.dmem (B m) (ws m c) :=
      WordsAt.walk1 hB.b.words hm1 hwf ww1 (r := 0) (sz := 280) rfl rfl (by decide)
    have hcs : ∀ q ∈ [Reg64.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14], reg st1.data q = reg st.data q :=
      fun q hq => reg_all hm1 k1 hq
    have hdi1 : reg st1.data .rdi = B m + BitVec.ofNat 64 64 := (reg_of hm1 di1).trans (eval_ptr rfl 64)
    have hsi1 : reg st1.data .rsi = selfOf m := (reg_of hm1 si1).trans hB.b.r14
    have hsp1 : rspOf st1.data = B m := (reg_of hm1 sp1).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hdf1 : st1.data.df = false := hm1.df.trans (hB.b.df.trans hpre.stk.df)
    have e32 : (Sym.load 0 32 8).eval (E2 m st.data (wpOf m).R (Host.addrOf (k + 216)).toBitVec) =
        BitVec.ofNat 64 ((wpOf m).bl (wpOf m).R) := by
      rw [el (by decide)]; exact hw32 (32, _) (List.mem_singleton_self _)
    have e1 : (Sym.load 1 0 8).eval (E2 m st.data (wpOf m).R (Host.addrOf (k + 216)).toBitVec) =
        BitVec.ofNat 64 ((wpOf m).qc (wpOf m).R) := by
      rw [show (Sym.load 1 0 8).eval (E2 m st.data (wpOf m).R (Host.addrOf (k + 216)).toBitVec) = _ from
        load_eq (r := 1) rfl sM (by decide), add_ofNat_zero, ro.word hpre hB.b.fr (o := 8 * (wpOf m).R) (by omega)]
      exact word_ofNat_toNat _
    obtain ⟨hbl2, hbl64⟩ := bl_lt hok (Nat.le_refl _)
    obtain ⟨hq1, hq20⟩ := qc_le hpre hok hlL
    have hblN : WsqModel.blOf st1.data = 2 ^ (wpOf m).k (wpOf m).R := by
      unfold WsqModel.blOf
      rw [show reg st1.data .rdx = _ from reg_of hm1 dx1, e32, lt64 hbl64]
      rfl
    have hcN : WsqModel.cntOf st1.data = (wpOf m).qc (wpOf m).R := by
      unfold WsqModel.cntOf
      rw [show reg st1.data .rcx = _ from reg_of hm1 cx1, e1, lt64 (by omega)]
    have hM1 := hMy.frame hpre hf1 hk1
    refine call_leaf hpc1 hsq (sqPre hpre hM1 hdi1 hsi1 hsp1 hdf1 (by rw [hblN]; exact hbl2) (by rw [hcN]; exact hq20))
      fun st2 hpc2 hsp2 hq => .done _ (.inr ⟨y, X86.word st2.data.dmem (B m + BitVec.ofNat 64 72), ?_⟩)
    obtain ⟨hq, hgq⟩ := hq
    obtain ⟨h64, h80, hlen, hq0, hal, hfresh, hadds, hvals, hsg, ho336, ho344, hfr2, hsv⟩ :=
      sqStep hpre hM1 hdi1 hsi1 hsp1 hblN hcN (by omega) hq
    obtain ⟨hw2, hfr, hko, hlv, hcf, hm0, hqa⟩ := after_alloc hpre hB.b hf1 hk1 hw1 (by omega) hfresh.1 hfresh.2.1
      hfr2 hsv.2.1 hadds.2
    have hl' : (sq (wpOf m) (wpOf m).R y).1.length = (wpOf m).qc (wpOf m).R := hlen
    refine ⟨hpc2, ⟨(hsv.1 .r14 rfl).trans ((hcs .r14 (by simp)).trans hB.b.r14), by rw [hsp2, hsp1], hw2,
      hsv.2.2.trans (hm1.df.trans hB.b.df), hfr, hko, hlv, hcf⟩, by rw [hB.run, hy]; rfl,
      (hsv.1 .r12 rfl).trans ((hcs .r12 (by simp)).trans hr12),
      (hsv.1 .r13 rfl).trans ((hcs .r13 (by simp)).trans hr13), (hsv.1 .rbp rfl).trans ((reg_of hm1 bp1).trans e32),
      (hsv.1 .r15 rfl).trans ((reg_of hm1 r15').trans (eval_ptr rfl 64)), h64, rfl, h80,
      ⟨hq0, by rw [hl']; exact hadds.1, by rw [hl']; exact hfresh.2.2.1, by rw [hl']; exact hfresh.1,
        by rw [hl']; exact hfresh.2.2.2, by rw [hl']; exact hm0, fun t ht => hvals t (by rw [← hl']; exact ht),
        hal⟩,
      by rw [hl']; exact hqa, hlen, ⟨hsg, go_pend _ _ _ hMy.pend, ?_, hMy.olt, ?_, hMy.oolt, hfr, hko, hlv⟩,
      by rw [← hsi1]; exact hgq (by rw [hcN]; omega) ⟨_, hblN⟩⟩
    · rw [ho336, keepw hpre hf1 (j := 336) (by omega) fun q h _ => .inl (by
        have := B_in hpre h; unfold InRange at *; omega)]
      exact hMy.off
    · rw [ho344, keepw hpre hf1 (j := 344) (by omega) fun q h _ => .inl (by
        have := B_in hpre h; unfold InRange at *; omega)]
      exact hMy.oow
  · -- the grind's error
    have hc : CmpOp.apply .eq .W64 (reg st.data .rax) (BitVec.ofNat 64 18446744073709551615) = false := hc1.1
    obtain ⟨e, he⟩ : ∃ e, gr (wpOf m) 17 y0 = .error e := by
      cases h : gr (wpOf m) 17 y0 with
      | ok x =>
        rw [hB.rax, h, show resWord (Except.ok x : Res) = 18446744073709551615#64 from rfl, ok_word] at hc
        exact absurd hc (by decide)
      | error e => exact ⟨e, rfl⟩
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf mem2
    refine .done _ (.inl ⟨hpc1, hB.b.same hd (reg_all hm1 k2 (q := .r14) (by simp))
      ((reg_of hm1 sp2).trans (eval_ptr rfl 8)) hm1.df, e, ?_, by rw [hB.run, he]; rfl⟩)
    rw [show reg st1.data .rbp = _ from reg_of hm1 bp2]
    show reg st.data .rax = e
    rw [hB.rax, he]
    rfl

end

end X86.Pilot.RV2
