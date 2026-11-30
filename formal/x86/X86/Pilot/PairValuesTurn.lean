module

public import X86.Pilot.PairValuesStore

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): a `Table` turn's stores and the loop control (203 to 176
or 261)

`s203`: the turn's eight rows `l + reduce(challenge (l + h))` stored, then the next turn (176), the next chunk (176),
or past the last chunk `Summand::pair` over the rows' two halves (then 244 to the tail) when there are `2 BITS` rows,
else zero values (to the tail).
-/

namespace X86.Pilot.PairValuesTurn

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesEntryDefs X86.Pilot.PairValuesStore
open X86.Pilot.PairValuesCongr (Xo V_congr RowsOk_congr)

@[expose] public section

/-- `Summand::pair`'s label. -/
def pairL : Label := "_RNvMs_NtCs11sAhps5gAM_17stable_keccak_gkr5tableNtB4_7Summand4pair"

/-- The values past the last chunk with `2 BITS` rows: `Summand::pair` over the rows' halves. -/
theorem V_tab {m : MachineData} (ht : IsTab m) (hr : 3200 ≤ rowsN m) (d : DataMem) (j c : Nat) :
    V m d j c = pairV d (smP m) (rowsP m) (rowsP m + BitVec.ofNat 64 25600) j c := by
  unfold V
  rw [ite_eq_left ht, ite_eq_left hr]

/-- A `BitVec` equality of two small numbers. -/
theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) :
    a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

variable [XHost]

theorem s203 {k : Nat} (hp : Placed code k)
    (hpr : Spec (Labels.label pairL) (fun d => PairModel.Pre d ∧ PairSteps.Apt d) PairModel.Post) : S203 k := by
  intro m hpre r i st hB
  have hb := hB.base
  have tb := hB.tb
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have hsp' := hpre.sp
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  obtain ⟨m1, n1, a01, hv1, hle1⟩ := rB_ok hpre tb.rlt tb.ilt hk
  let E := Env.ofMachine st.data [(F0 m, 5664), (rB m r i, 128)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨m0, n0⟩, ⟨m1, n1⟩, trivial⟩ (List.pairwise_pair.mpr a01)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664), (rB m r i, 128)])
    (ret := (Host.addrOf (k + 244)).toBitVec) hpre hb.rsp rfl
  have hm0 : Match E (init [5664, 128] [(.r12, .ptr 0 1536), (.rbx, .ptr 0 448), (.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨tb.r12.trans ((f0_ptr m 1504).symm.trans (eval_ptr rfl 1536).symm),
      tb.rbx.trans ((f0_ptr m 416).symm.trans (eval_ptr rfl 448).symm), hr0, trivial⟩ trivial trivial trivial
  have hm : Match E S203 st.data := by
    refine (hm0.withAlign hal).withAlias ?_
    show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (st.data.regs.get64 .r15) =
      E.base 1 + BitVec.ofInt 64 96
    rw [Env.base_eq (b := rB m r i) (n := 128) rfl, tb.r13, tb.r15]
    simp only [BinOp.apply, low_W64, ext_W64]
    unfold rB
    rw [show BitVec.ofInt 64 96 = BitVec.ofNat 64 96 from rfl, BitVec.add_assoc, BitVec.add_assoc,
      ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    congr 2
    omega
  have hL : ∀ o, 32 + o + 8 ≤ 5664 → (Sym.load 0 (32 + o) 8).eval E = fwd m st.data.dmem o :=
    fun o ho => ld0 rfl m0 ho
  have h16 : (Sym.load 0 48 8).eval E = BitVec.ofNat 64 (128 * i + 128) := (hL 16 (by decide)).trans hB.c16
  have hrows : 1600 * nch m ≤ rowsN m := by unfold nch; omega
  have hr9 : rowsN m < 2 ^ 64 := (m.regs.get64 .r9).isLt
  have hi1 : ∀ b, (SBool.not (.cmp .eq .W64 (.load 0 48 8) (.lit 25600))).eval E = b → (b = false ↔ i = 199) := by
    intro b hc
    rw [← hc, neq_eval, h16]
    have := tb.ilt
    constructor
    · intro h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      have := ofNat_inj (by omega) (by decide) h
      omega
    · intro h
      subst h
      simp only [Bool.not_eq_false', decide_eq_true_eq]
      rfl
  have hadd : (Sym.bin .add .W64 (.load 0 80 8) (.lit 1)).eval E = BitVec.ofNat 64 (r + 1) := by
    show BinOp.apply .add .W64 ((Sym.load 0 (32 + 48) 8).eval E) (BitVec.ofNat 64 1) = _
    rw [hL 48 (by decide), tb.c48]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  have h72 : (Sym.load 0 72 8).eval E = BitVec.ofNat 64 (nch m) := (hL 40 (by decide)).trans tb.c40
  have hr1 : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.load 0 80 8) (.lit 1)) (.load 0 72 8))).eval E = b →
      (b = false ↔ r + 1 = nch m) := by
    intro b hc
    rw [← hc, neq_eval, hadd, h72]
    have := tb.rlt
    constructor
    · intro h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      exact ofNat_inj (by omega) (by omega) h
    · intro h
      rw [h]
      simp only [Bool.not_eq_false', decide_eq_true_eq]
  have h64 : (Sym.load 0 64 8).eval E = m.regs.get64 .r9 := (hL 32 (by decide)).trans hb.c32
  have hl3199 : ((Sym.lit 3199).eval E).toNat = 3199 := by
    show (BitVec.ofNat 64 3199).toNat = 3199
    rw [BitVec.toNat_ofNat]
  have hwr : ∀ {S : SState} {d' : MachineData}, Match E S d' →
      SameOutside st.data.dmem d'.dmem (fun p => Wl m p ∨ InRange (rB m r i) 128 p) →
      SameOutside st.data.dmem d'.dmem (Wf m) := fun _ hw =>
    hw.mono fun _ h => h.elim .inl fun h => .inr (.inr (rB_rows hpre tb.rlt tb.ilt h))
  ok_split w203a_ok with ahsp ahbp ahkp ah12 ahbx ah15 ah10 ahww ahrg ahrw ahkw
  ok_split w203b_ok with bhsp bhbp bh13 bh14 bh12 bhbx bh15 bh10 bhww bhrg bhrw bh80 bhkw
  ok_split w203c_ok with chsp chbp ch14 chdi chsi chdx chcx ch8 chww chrg chrw
  ok_split w203d_ok with dhsp dhbp dh14 dhww dhrg dhrw dhv
  refine walk_then hp w203 hwf (by walk_ret) hB.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · -- the next turn
    have hne : i ≠ 199 := fun h => absurd ((hi1 _ hc.1).mpr h) (by decide)
    have hw := turn_same hpre n1 hm' hwf ahww (by decide)
    have hrg0 : w203.S0.regions[0]? = some 5664 := by rw [ahrg]; rfl
    have kp : ∀ o, 32 + o ∈ ([32, 40, 56, 64, 72, 80, 88] : List Nat) →
        fwd m st'.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_keep hm' hwf rfl m0 hrg0 (by simp at ho; omega) (beq_iff_eq.mp (List.all_eq_true.mp ahkw _ ho))
    have hT := turn_rows hpre hB hm' hwf hw ahrg ahrw
    refine ⟨hpc', Base.step hpre hb (hwr hm' hw) (rsp_fb hm' rfl ahsp) (X86.Cfg.reg_of hm' ahbp) (hm'.kept hwf)
      hm'.df (kp 0 (by decide)) (kp 32 (by decide)),
      ⟨tb.tab, tb.rlt, by have := tb.ilt; omega, (kp 8 (by decide)).trans tb.c8, (kp 24 (by decide)).trans tb.c24,
        (kp 40 (by decide)).trans tb.c40, (kp 48 (by decide)).trans tb.c48, (kp 56 (by decide)).trans tb.c56,
        (X86.Cfg.reg_of hm' ah12).trans ((eval_ptr rfl 1536).trans (f0_ptr m 1504)),
        (X86.Cfg.reg_of hm' ahbx).trans ((eval_ptr rfl 448).trans (f0_ptr m 416)),
        (X86.Cfg.reg_all hm' ahkp (by simp)).trans tb.r13, (X86.Cfg.reg_all hm' ahkp (by simp)).trans tb.r14,
        (X86.Cfg.reg_of hm' ah15).trans (h16.trans (by rw [Nat.mul_add, Nat.mul_one])),
        by rw [show 1600 * r + 8 * (i + 1) = 1600 * r + 8 * i + 8 by omega]; exact hT⟩,
      (X86.Cfg.reg_of hm' ah10).trans ((hL 56 (by decide)).trans tb.c56)⟩
  · -- the next chunk
    have hi9 := (hi1 _ hc.2.1).mp rfl
    have hne : r + 1 ≠ nch m := fun h => absurd ((hr1 _ hc.1).mpr h) (by decide)
    have hw := turn_same hpre n1 hm' hwf bhww (by decide)
    have hrg0 : w203.S1.regions[0]? = some 5664 := by rw [bhrg]; rfl
    have kp : ∀ o, 32 + o ∈ ([32, 40, 56, 64, 72, 88] : List Nat) →
        fwd m st'.data.dmem o = fwd m st.data.dmem o := fun o ho =>
      fwd_keep hm' hwf rfl m0 hrg0 (by simp at ho; omega) (beq_iff_eq.mp (List.all_eq_true.mp bhkw _ ho))
    have hT := turn_rows hpre hB hm' hwf hw bhrg bhrw
    refine ⟨hpc', Base.step hpre hb (hwr hm' hw) (rsp_fb hm' rfl bhsp) (X86.Cfg.reg_of hm' bhbp) (hm'.kept hwf)
      hm'.df (kp 0 (by decide)) (kp 32 (by decide)),
      ⟨tb.tab, by have := tb.rlt; omega, by decide, (kp 8 (by decide)).trans tb.c8,
        (kp 24 (by decide)).trans tb.c24, (kp 40 (by decide)).trans tb.c40, ?_, (kp 56 (by decide)).trans tb.c56,
        (X86.Cfg.reg_of hm' bh12).trans ((eval_ptr rfl 1536).trans (f0_ptr m 1504)),
        (X86.Cfg.reg_of hm' bhbx).trans ((eval_ptr rfl 448).trans (f0_ptr m 416)), ?_, ?_,
        (X86.Cfg.reg_of hm' bh15).trans rfl,
        by rw [show 1600 * (r + 1) + 8 * 0 = 1600 * r + 8 * i + 8 by omega]; exact hT⟩,
      (X86.Cfg.reg_of hm' bh10).trans ((hL 56 (by decide)).trans tb.c56)⟩
    · rw [fwd_walk hm' hwf rfl hrg0 (o := 48) (by decide), bh80]
      exact hadd
    · rw [X86.Cfg.reg_of hm' bh13]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 25600) (st.data.regs.get64 .r13) = _
      rw [tb.r13]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 96 + 25600 * (r + 1) = 96 + 25600 * r + 25600 by omega]
    · rw [X86.Cfg.reg_of hm' bh14]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 51200) (st.data.regs.get64 .r14) = _
      rw [tb.r14]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 102400 * pN m + 25696 + 51200 * (r + 1) = 102400 * pN m + 25696 + 51200 * r + 51200 by omega]
  · -- `Summand::pair`, then the tail
    have hi9 := (hi1 _ hc.2.2.1).mp rfl
    have hr1' := (hr1 _ hc.2.1).mp rfl
    have hgt := gt_of hc.1
    rw [hl3199, h64] at hgt
    have hr : 3200 ≤ rowsN m := by unfold rowsN; omega
    have hw := turn_same hpre n1 hm' hwf chww (by decide)
    have hw' := hwr hm' hw
    have hT := turn_rows hpre hB hm' hwf hw chrg chrw
    have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
    have hfr1 : SameOutside m.dmem st'.data.dmem (Wr m) := (hfr0.trans hw').mono fun _ h => h.elim id (wf_wr hpre)
    have hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' chsp).trans (eval_ptr rfl 24)
    have hdi : st'.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 96 :=
      (X86.Cfg.reg_of hm' chdi).trans ((eval_ptr rfl 128).trans (f0_ptr m 96))
    have hdx : st'.data.regs.get64 .rdx = rowsP m :=
      (X86.Cfg.reg_of hm' chdx).trans ((hL 0 (by decide)).trans hb.c0)
    have hsi : st'.data.regs.get64 .rsi = smP m :=
      (X86.Cfg.reg_of hm' chsi).trans ((hL 24 (by decide)).trans tb.c24)
    have hcx : st'.data.regs.get64 .rcx = rowsP m + BitVec.ofNat 64 25600 := by
      rw [X86.Cfg.reg_of hm' chcx]
      show BinOp.apply .add .W64 ((Sym.load 0 (32 + 0) 8).eval E) (BitVec.ofNat 64 25600) = _
      rw [hL 0 (by decide), hb.c0]
      simp only [BinOp.apply, low_W64, ext_W64]
    have hP := pair_pre hpre hr hk1 hfr1 (hm'.df.trans (hb.fix.df.trans hpre.df)) hsp1 hdi hsi hdx hcx
      (by
        rw [X86.Cfg.reg_of hm' ch8]
        show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550016) ((Sym.load 0 64 8).eval E)).toNat = _
        rw [h64]
        simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
        unfold rowsN at hr ⊢
        omega)
    refine call_leaf (env := E) hpc' hpr hP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hout, hf2, hsv2⟩ := hq
    have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r := hsv2.1
    have hk2 : Kept m.dmem st2.data.dmem := fun p h => hsv2.2.1 p (hk1 p h)
    obtain ⟨m02, n02⟩ := f0_map hpre hk2
    let E2 := Env.ofMachine st2.data [(F0 m, 5664)] (fun _ => 0) 0
    have hwf2 : E2.WF := Env.wf_of ⟨⟨m02, n02⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hsp3 : rspOf st2.data = FB m := by
      rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact f0_add m
    obtain ⟨hr02, hal2⟩ := match0 (R := [(F0 m, 5664)]) (ret := 0) hpre hsp3 rfl
    have hm20 : Match E2 (init [5664] [(.rsp, .ptr 0 32)]) st2.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hr02, trivial⟩ trivial trivial trivial
    have hm2 : Match E2 S244 st2.data := hm20.withAlign hal2
    ok_split w244_ok with xhsp xhbp xh14 xhmem
    refine walk_then hp w244 hwf2 (by walk_ret) hpc2 hm2
      ⟨fun st3 ⟨hm3, _, hpc3⟩ => .done _ (.inr (.inr ?_)), trivial⟩
    have hd3 : st3.data.dmem = st2.data.dmem := hm3.dmem_eq hwf2 xhmem
    have hf2w : SameOutside st'.data.dmem st2.data.dmem (Wl m) := hf2.mono fun _ h => pair_wl hpre hsp1 hdi h
    have hf3 : SameOutside st'.data.dmem st3.data.dmem (Xo m) := by
      rw [hd3]
      exact hf2w.mono fun _ h => .inr (wl_wb hpre h)
    have hF : SameOutside st.data.dmem st3.data.dmem (Wf m) := by
      rw [hd3]
      exact (hw'.trans hf2w).mono fun _ h => h.elim id .inl
    refine ⟨hpc3, ⟨rsp_fb hm3 rfl xhsp, Fix.step hpre hb.fix hF
      ((X86.Cfg.reg_of hm3 xhbp).trans ((hcs .rbp rfl).trans (X86.Cfg.reg_of hm' chbp)))
      (fun p h => hm3.kept hwf2 p (hsv2.2.1 p (hm'.kept hwf p h))) (hm3.df.trans (hsv2.2.2.trans hm'.df)),
      (hfr0.trans hF).mono fun _ h => h.elim id (wf_wr hpre)⟩,
      (X86.Cfg.reg_of hm3 xh14).trans ((hcs .r14 rfl).trans ((X86.Cfg.reg_of hm' ch14).trans
        ((hL 8 (by decide)).trans tb.c8))), fun j hj c hc => ?_,
      RowsOk_congr hpre hf3 ⟨fun _ => by rw [show 1600 * nch m = 1600 * r + 8 * i + 8 by omega]; exact hT,
        fun h => absurd tb.tab h, fun h => absurd tb.tab h, fun h => absurd tb.tab h⟩⟩
    rw [V_congr hpre hfr1 hf3, V_tab tb.tab hr]
    unfold fwd
    rw [hd3, show FB m + BitVec.ofNat 64 (96 + 16 * j + 8 * c) =
      PairModel.outP st'.data + BitVec.ofNat 64 (16 * j + 8 * c) by
        rw [show PairModel.outP st'.data = FB m + BitVec.ofNat 64 96 from hdi, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.add_assoc],
      hout j hj c hc, outV_eq, show PairModel.selfP st'.data = smP m from hsi,
      show PairModel.lowP st'.data = rowsP m from hdx, show PairModel.highP st'.data = _ from hcx]
  · -- zero values, then the tail
    have hi9 := (hi1 _ hc.2.2.1).mp rfl
    have hr1' := (hr1 _ hc.2.1).mp rfl
    have hle := le_of hc.1
    rw [hl3199, h64] at hle
    have hr : ¬3200 ≤ rowsN m := by unfold rowsN; omega
    have hw := turn_same hpre n1 hm' hwf dhww (by decide)
    have hw' := hwr hm' hw
    have hT := turn_rows hpre hB hm' hwf hw dhrg dhrw
    have hrg0 : w203.S3.regions[0]? = some 5664 := by rw [dhrg]; rfl
    refine ⟨hpc', ⟨rsp_fb hm' rfl dhsp, Fix.step hpre hb.fix hw' (X86.Cfg.reg_of hm' dhbp) (hm'.kept hwf) hm'.df,
      (hfr0.trans hw').mono fun _ h => h.elim id (wf_wr hpre)⟩,
      (X86.Cfg.reg_of hm' dh14).trans ((hL 8 (by decide)).trans tb.c8), fun j hj c hc => ?_,
      ⟨fun _ => by rw [show 1600 * nch m = 1600 * r + 8 * i + 8 by omega]; exact hT,
        fun h => absurd tb.tab h, fun h => absurd tb.tab h, fun h => absurd tb.tab h⟩⟩
    have hx := beq_iff_eq.mp (List.all_eq_true.mp dhv (2 * j + c) (List.mem_range.mpr (by omega)))
    rw [fwd_walk hm' hwf rfl hrg0 (by omega), show 32 + (96 + 16 * j + 8 * c) = 128 + 8 * (2 * j + c) by omega, hx]
    unfold V
    rw [ite_eq_left tb.tab, ite_eq_right hr]
    rfl

end

end X86.Pilot.PairValuesTurn
