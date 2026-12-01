module

public import X86.Pilot.FirstNonceSearch
public import X86.Cfg.SpecWLeaf
public import X86.Cfg.SpecWMemcpy
public import X86.Cfg.SpecWPermuteAvx2

/-!
# `first_nonce`'s search loop, every step's writes confined

The pilot's search over `wstep (InRange F 2752)`: every step of a turn, the callees' included, writes only the frame.
The walks' writes from their decided `writesWithin` facts; `memcpy`'s and `permute::<Avx2>`'s windows inside the frame.
-/

namespace X86.Pilot.FirstNonce

open X86.Sym X86.Model.Keccak X86.Code.F.Lanes_first_nonce_b25aaf49
open X86.Pilot.KeccakF (rcL tbl)
open X86.Pilot.PermuteAvx2 (m0L m1L)
open X86.Pilot.KeccakOutputs (add_ofNat ofNat_mul_ofNat permL SA saves)

@[expose] public section

section
variable [XHostV]

/-- **A test**: state `i` passes, or the next state, or past the four. -/
theorem test_turnW {k : Nat} (hp : Placed code k) {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat}
    {mask : BitVec 64} {s e f i : Nat} (st : MachineState) (hH : IHead k m F T a mask s e f i st) :
    Eventually (wstep (InRange F 2752)) (fun st' => (i + 1 < min (e - f) 4 ∧ IHead k m F T a mask s e f (i + 1) st') ∨
      Ret k m F T a mask s e st' ∨ LHead k m F T a mask s e (f + 4) st') st := by
  have hfx := hH.fix
  have hM := hfx.mem
  have f0 := hM.fNw
  unfold NoWrap at f0
  have hi := hH.ilt
  have he := hH.lt
  have he64 := hH.e64
  have hge := hH.ge
  have hwf := wf_EF hM 0
  have hm : Match (EF F st.data 0) S75 st.data := by
    have h0 : Match (EF F st.data 0) (init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, hH.r13.trans (eval_ptr rfl 1920).symm,
        trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) hM.fAl).withBound ?_
    show (st.data.regs.get64 .rdx).toNat < 4
    rw [hH.rdx, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  have hld : (Sym.loadx 0 1056 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8).eval (EF F st.data 0) = lane2 T a (f + i) := by
    show (EF F st.data 0).load 0 (1056 + (BinOp.apply .mul .W64 (st.data.regs.get64 .rdx) (BitVec.ofNat 64
      8)).toNat) 8 = _
    simp only [BinOp.apply, low_W64, ext_W64, hH.rdx]
    rw [ofNat_mul_ofNat (by omega) (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      show 1056 + i * 8 = 1056 + 8 * i by omega, load_eq (r := 0) rfl hM.fMap (by omega)]
    exact hH.lanes i (by omega)
  have hok := fI_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hr12, hrdx0⟩, hrdx1⟩, hrax1⟩, hrbx2⟩, hrdi2⟩, hrsi2⟩, ⟨⟨⟨hm0, hsp0⟩, h140, h150, hbp0⟩,
    ⟨⟨hm1, hsp1⟩, h141, h151, hbp1⟩, ⟨⟨hm2, hsp2⟩, h142, h152, hbp2⟩⟩⟩, hrbx1⟩, h121⟩, h122⟩, h131⟩ := hok
  have hb : (Sym.bin .and .W64 (.loadx 0 1056 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8) (.reg .r14)).eval
      (EF F st.data 0) = lane2 T a (f + i) &&& mask := by
    show BinOp.apply .and .W64 ((Sym.loadx 0 1056 (.bin .mul .W64 (.reg .rdx) (.lit 8)) 8).eval _)
      ((Sym.reg .r14).eval (EF F st.data 0)) = _
    rw [hld, show (Sym.reg .r14).eval (EF F st.data 0) = mask from hfx.r14]
    simp only [BinOp.apply, low_W64, ext_W64]
  have htest : testS.eval (EF F st.data 0) = decide (good T a mask (f + i)) := by
    simp only [testS, SBool.eval, CmpOp.apply, low_W64, hb, good]
    rw [show (Sym.lit 0).eval (EF F st.data 0) = 0 from rfl]
    by_cases h : lane2 T a (f + i) &&& mask = 0#64 <;> simp [h]
  have hrsp : ∀ d : MachineData, rspOf d = (Sym.ptr 0 1024).eval (EF F st.data 0) → rspOf d = rspOf st.data :=
    fun d h => h.trans ((eval_ptr rfl 1024).trans hfx.rsp.symm)
  refine walk_thenW hp fI hwf (by walk_ret) ⟨written_none hm0, written_none hm1, written_none hm2, written_none hm2,
    trivial⟩ hH.pc hm ⟨fun st1 ⟨hm1', hcc, hpc1⟩ => .done _ (.inr (.inl ?_)),
    fun st1 ⟨hm1', hcc, hpc1⟩ => .done _ (.inl ?_), fun st1 ⟨hm1', hcc, hpc1⟩ => .done _ (.inr (.inr ?_)),
    fun st1 ⟨hm1', hcc, hpc1⟩ => .done _ (.inr (.inl ?_)), trivial⟩
  · -- State `i` passes.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1' hwf hm0
    have hc : testS.eval (EF F st.data 0) = true := hcc.1
    rw [htest, decide_eq_true_eq] at hc
    refine ⟨hpc1, (hm1'.regs .rbp _ hbp0).trans hfx.rbp, hd ▸ hfx.saves, hd ▸ hfx.ret, hd ▸ hfx.mem, hd ▸ hfx.frame,
      hd ▸ hfx.kept,
      hm1'.df.trans hfx.df, .inl ⟨(hm1'.regs .r12 _ hr12).trans rfl, f + i, ?_, by omega, by omega, hc,
      fun g' h1 h2 => hH.none g' h1 h2⟩⟩
    rw [hm1'.regs .rdx _ hrdx0]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [show (EF F st.data 0).regs .rbx = _ from hH.rbx, show (EF F st.data 0).regs .rdx = _ from hH.rdx,
      ofNat_add_ofNat]
  · -- The next state.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1' hwf hm1
    have hc1 : (SBool.not (SBool.cmp .eq .W64 downS (.lit 0))).eval (EF F st.data 0) = true := hcc.1
    have hc2 : testS.eval (EF F st.data 0) = false := hcc.2.1
    rw [htest, decide_eq_false_iff_not] at hc2
    have hdown : downS.eval (EF F st.data 0) = BitVec.ofNat 64 (8 * (min (e - f) 4 - (i + 1))) := by
      simp only [downS, Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (EF F st.data 0).regs .rax = _ from hH.rax]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits]
      omega
    simp only [SBool.eval, CmpOp.apply, low_W64, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, hdown] at hc1
    have hi1 : i + 1 < min (e - f) 4 := by
      rcases Nat.lt_or_ge (i + 1) (min (e - f) 4) with h | h
      · exact h
      · exact absurd (by rw [show min (e - f) 4 - (i + 1) = 0 by omega]; rfl) hc1
    refine ⟨hi1, hpc1, hH.ge, hH.lt, hH.e64, hH.a25, hi1, (hm1'.regs .rbx _ hrbx1).trans hH.rbx,
      (hm1'.regs .r12 _ h121).trans hH.r12, (hm1'.regs .r13 _ h131).trans (eval_ptr rfl 1920), ?_,
      (hm1'.regs .rax _ hrax1).trans hdown,
      hfx.of_same hd (hm1'.regs .r15 _ h151) (hm1'.regs .r14 _ h141) (hrsp _ (hm1'.regs .rsp _ hsp1))
        (hm1'.regs .rbp _ hbp1) hm1'.df, hd ▸ hH.lanes, fun g h1 h2 => ?_⟩
    · rw [hm1'.regs .rdx _ hrdx1]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      rw [show (EF F st.data 0).regs .rdx = _ from hH.rdx, ofNat_add_ofNat]
    · rcases Nat.lt_or_ge g (f + i) with h | h
      · exact hH.none g h1 h
      · obtain rfl : g = f + i := by omega
        exact hc2
  · -- Past the four, to the loop's head.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1' hwf hm2
    have hc1 : (SBool.cmp .ult .W64 nextS (.reg .r15)).eval (EF F st.data 0) = true := hcc.1
    have hc2 : (SBool.not (SBool.cmp .eq .W64 downS (.lit 0))).eval (EF F st.data 0) = false := hcc.2.1
    have hc3 : testS.eval (EF F st.data 0) = false := hcc.2.2.1
    rw [htest, decide_eq_false_iff_not] at hc3
    have hnext := nextS_eval (E := EF F st.data 0) (by omega) hH.rbx
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq, hnext] at hc1
    rw [show (Sym.reg .r15).eval (EF F st.data 0) = _ from hfx.r15] at hc1
    simp only [BitVec.toNat_ofNat, Width.bits, Nat.mod_eq_of_lt he64] at hc1
    have h4 : f + 4 < 2 ^ 64 ∧ f + 4 < e := by
      by_cases h : f + 4 < 2 ^ 64
      · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h] at hc1; exact ⟨h, hc1⟩
      · simp only [h, ↓reduceIte] at hc1; omega
    have hdz : downS.eval (EF F st.data 0) = 0 := by
      simp only [SBool.eval, Bool.not_eq_false', beq_iff_eq, CmpOp.apply, low_W64] at hc2
      exact hc2
    have hn : i + 1 = min (e - f) 4 := by
      simp only [downS, Sym.eval, BinOp.apply, low_W64, ext_W64] at hdz
      rw [show (EF F st.data 0).regs .rax = _ from hH.rax] at hdz
      have := congrArg BitVec.toNat hdz
      rw [show (0 : BitVec 64).toNat = 0 from rfl] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at this
      omega
    refine ⟨hpc1, by omega, h4.2, hH.e64, hH.a25, ?_, (hm1'.regs .r12 _ h122).trans hH.r12,
      (hm1'.regs .rdi _ hrdi2).trans (eval_ptr rfl 1920), (hm1'.regs .rsi _ hrsi2).trans (eval_ptr rfl 1120),
      hfx.of_same hd (hm1'.regs .r15 _ h152) (hm1'.regs .r14 _ h142) (hrsp _ (hm1'.regs .rsp _ hsp2))
        (hm1'.regs .rbp _ hbp2) hm1'.df, fun g h1 h2 => ?_⟩
    · rw [hm1'.regs .rbx _ hrbx2, hnext]
      simp only [h4.1, ↓reduceIte]
    · rcases Nat.lt_or_ge g (f + i) with h | h
      · exact hH.none g h1 h
      · obtain rfl : g = f + i := by omega
        exact hc3
  · -- Past the four and the range.
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1' hwf hm2
    have hc1 : (SBool.cmp .ult .W64 nextS (.reg .r15)).eval (EF F st.data 0) = false := hcc.1
    have hc2 : (SBool.not (SBool.cmp .eq .W64 downS (.lit 0))).eval (EF F st.data 0) = false := hcc.2.1
    have hc3 : testS.eval (EF F st.data 0) = false := hcc.2.2.1
    rw [htest, decide_eq_false_iff_not] at hc3
    have hnext := nextS_eval (E := EF F st.data 0) (by omega) hH.rbx
    simp only [SBool.eval, CmpOp.apply, low_W64, BitVec.ult, decide_eq_false_iff_not, hnext] at hc1
    rw [show (Sym.reg .r15).eval (EF F st.data 0) = _ from hfx.r15] at hc1
    simp only [BitVec.toNat_ofNat, Width.bits, Nat.mod_eq_of_lt he64] at hc1
    have h4 : e ≤ f + 4 := by
      by_cases h : f + 4 < 2 ^ 64
      · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h] at hc1; omega
      · omega
    have hdz : downS.eval (EF F st.data 0) = 0 := by
      simp only [SBool.eval, Bool.not_eq_false', beq_iff_eq, CmpOp.apply, low_W64] at hc2
      exact hc2
    have hn : i + 1 = min (e - f) 4 := by
      simp only [downS, Sym.eval, BinOp.apply, low_W64, ext_W64] at hdz
      rw [show (EF F st.data 0).regs .rax = _ from hH.rax] at hdz
      have := congrArg BitVec.toNat hdz
      rw [show (0 : BitVec 64).toNat = 0 from rfl] at this
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits] at this
      omega
    refine ⟨hpc1, (hm1'.regs .rbp _ hbp2).trans hfx.rbp, hd ▸ hfx.saves, hd ▸ hfx.ret, hd ▸ hfx.mem, hd ▸ hfx.frame,
      hd ▸ hfx.kept,
      hm1'.df.trans hfx.df, .inr ⟨(hm1'.regs .r12 _ h122).trans hH.r12, fun g h1 h2 => ?_⟩⟩
    rcases Nat.lt_or_ge g (f + i) with h | h
    · exact hH.none g h1 h
    · obtain rfl : g = f + i := by omega
      exact hc3

/-- **The copy**: the splat into the work buffer, by `memcpy`. -/
theorem copy_stepW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat} {mask : BitVec 64} {s e f : Nat}
    (st : MachineState) (hH : LHead k m F T a mask s e f st) :
    Eventually (wstep (InRange F 2752)) (Copied k m F T a mask s e f) st := by
  have hfx := hH.fix
  have hM := hfx.mem
  have f0 := hM.fNw
  have fal := hM.fAl
  unfold NoWrap at f0
  have hwf := wf_EF hM (Host.addrOf (k + 44)).toBitVec
  have hm : Match (EF F st.data (Host.addrOf (k + 44)).toBitVec) S39 st.data := by
    have h0 : Match (EF F st.data (Host.addrOf (k + 44)).toBitVec)
        (init [2752] [(.rsp, .ptr 0 1024), (.rdi, .ptr 0 1920), (.rsi, .ptr 0 1120)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, hH.rdi.trans (eval_ptr rfl 1920).symm,
        hH.rsi.trans (eval_ptr rfl 1120).symm, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) hM.fAl
  have hD := fD_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hD
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hD1, hD2⟩, hD3⟩, hD4⟩, hD13⟩, hDbx⟩, hD12⟩, hD14⟩, hD15⟩, hDbp⟩ := hD
  refine walk_thenW hp fD hwf (by walk_ret) ⟨written_box (r := 0) (lo := 0) (hi := 2752) fD_ww rfl (by decide) (box_in
    hM.fNw), trivial⟩ hH.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem (Wr F) := frame_wr hM hm1 fD_ww (by decide)
  have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hD4).trans (eval_ptr rfl 1016)
  have hd1 : Memcpy.dst st1.data = F + BitVec.ofNat 64 1920 := (hm1.regs .rdi _ hD1).trans (eval_ptr rfl 1920)
  have hs1 : Memcpy.src st1.data = F + BitVec.ofNat 64 1120 := (hm1.regs .rsi _ hD2).trans (eval_ptr rfl 1120)
  have hn1 : Memcpy.len st1.data = 800 := by
    unfold Memcpy.len
    rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hD3]
    rfl
  have hz1 : Memcpy.zone st1.data = F + BitVec.ofNat 64 976 := by
    unfold Memcpy.zone
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hpre : Memcpy.Pre st1.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans hfx.df⟩ <;> try simp only [hd1, hs1, hn1, hz1]
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · range_omega
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · range_omega
    · range_omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]
      omega
  refine call_leafW hpc1 hmc hpre (fun p h => by
    simp only [Memcpy.Wt, hd1, hn1, hz1] at h
    exact h.elim (fun h => h.widen0 (by omega) hM.fNw) fun h => h.widen0 (by
      omega) hM.fNw) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hcp, -, hf2, hsv2⟩ := hQ
  rw [hd1, hn1, hz1] at hf2
  rw [hd1, hs1, hn1] at hcp
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hw2 : SameOutside st.data.dmem st2.data.dmem (Wr F) :=
    (hw1.trans hf2).mono fun q h => h.elim id fun h => h.elim (fun h => wr_of_inRange hM.fNw h (by decide) (by omega))
      fun h => wr_of_inRange hM.fNw h (by decide) (by omega)
  refine ⟨hpc2, hH.ge, hH.lt, hH.e64, hH.a25, (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hDbx).trans hH.rbx),
    (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ hD12).trans hH.r12),
    (hsv2.1 .r13 rfl).trans ((hm1.regs .r13 _ hD13).trans (eval_ptr rfl 1920)),
    hfx.of_wr hw2 hk2 ((hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ hD15))
      ((hsv2.1 .r14 rfl).trans (hm1.regs .r14 _ hD14)) (hsp2.trans (by rw [hsp1, hfx.rsp, add_ofNat]))
      ((hsv2.1 .rbp rfl).trans (hm1.regs .rbp _ hDbp)) (hsv2.2.2.trans hm1.df), fun j hj t ht => ?_, hH.none⟩
  rw [← add_ofNat, word_of_copy hcp ((hM.fMap.shift (by omega)).of_kept hk2) ((hM.fMap.shift (by omega)).of_kept hk1)
    (o := 32 * j + 8 * t) (by omega), add_ofNat, hw1.word fun i hi => by unfold Wr; range_omega]
  exact hfx.splat j hj t ht

/-- **The nonces and the permutation**: nonce `f + t` into lane `a` of state `t`, then Keccak-f[1600]. -/
theorem perm_stepW {k : Nat} (hp : Placed code k)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post) {m : MachineData} {F : BitVec 64}
    {T : KeccakState} {a : Nat} {mask : BitVec 64} {s e f : Nat} (st : MachineState)
    (hC : Copied k m F T a mask s e f st) : Eventually (wstep (InRange F 2752)) (Permuted k m F T a mask s e f) st := by
  have hfx := hC.fix
  have hM := hfx.mem
  have f0 := hM.fNw
  have fal := hM.fAl
  unfold NoWrap at f0
  have ha := hC.a25
  obtain ⟨lf, hfe, hE⟩ := fE_some ha
  simp only [fELeaf, Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
    List.mem_range] at hE
  obtain ⟨⟨⟨⟨⟨⟨⟨hstop, hreg⟩, hrdi⟩, hrsp⟩, hr13⟩, hbx, h12, h14, h15, hbp⟩, hnon⟩, hww⟩ := hE
  have hwf := wf_EF hM (Host.addrOf (k + 62)).toBitVec
  have hm : Match (EF F st.data (Host.addrOf (k + 62)).toBitVec) (S44 a) st.data := by
    have h0 : Match (EF F st.data (Host.addrOf (k + 62)).toBitVec)
        (init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, hC.r13.trans (eval_ptr rfl 1920).symm,
        trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) hM.fAl).withKnownWords fun w hw => ?_
    simp only [List.mem_singleton] at hw
    subst hw
    refine ⟨rfl, F, 2752, rfl, hM.fMap.shift (show 1040 + 8 ≤ 2752 by decide), hfx.sl16.trans ?_⟩
    rw [show (1920 + 32 * (a : Int)) = ((1920 + 32 * a : Nat) : Int) by omega]
    exact (eval_ptr rfl _).symm
  have hcov : ∀ q, Written (EF F st.data (Host.addrOf (k + 62)).toBitVec) lf.S q → InRange F 2752 q :=
    written_cov hww fun p hp' b sz hb q h1 h2 => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl <;>
      · simp only [EF, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        exact inRange_of_nat hM.fNw (by omega) (by omega)
  refine walk_thenW hp hfe hwf ⟨by simp only [hstop]; rfl, trivial⟩ ⟨hcov, trivial⟩ hC.pc hm
    ⟨fun st3 ⟨hm3, _, hpc3⟩ => ?_, trivial⟩
  rw [hstop] at hpc3
  have hr0 : lf.S.regions[0]? = some 2752 := by rw [hreg]; rfl
  have hk3 : Kept st.data.dmem st3.data.dmem := hm3.kept hwf
  have hraw := hm3.sameOutside_within hwf hww
  have hw3 : SameOutside st.data.dmem st3.data.dmem (Wr F) := hraw.mono fun q ⟨p, hp', b, sz, hbq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;>
    · simp only [EF, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      exact wr_of hM.fNw h1 h2 (by dsimp only; omega)
  have hkeep : ∀ j < 25, j ≠ a → ∀ t < 4,
      word st3.data.dmem (F + BitVec.ofNat 64 (1920 + (32 * j + 8 * t))) = (lane T j).toBitVec := by
    intro j hj hja t ht
    refine (hraw.word fun i hi h => ?_).trans (hC.buf j hj t ht)
    obtain ⟨p, hp', b, sz, hbq, h1, h2⟩ := h
    simp (disch := omega) only [← add_ofNat_add, toNat_add_ofNat] at h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl <;>
    · simp only [EF, Env.ofMachine_regions, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hbq
      obtain ⟨rfl, rfl⟩ := hbq
      dsimp only at h1 h2
      omega
  have hlane : ∀ t < 4, word st3.data.dmem (F + BitVec.ofNat 64 (1920 + (32 * a + 8 * t))) =
      BitVec.ofNat 64 (f + t) := by
    intro t ht
    rw [show 1920 + (32 * a + 8 * t) = 1920 + 32 * a + 8 * t by omega, hm3.word hwf hr0 rfl (by omega), hnon t ht]
    exact nonce_eval hC.rbx
  have hsp3 : rspOf st3.data = F + BitVec.ofNat 64 1016 := (hm3.regs .rsp _ hrsp).trans (eval_ptr rfl 1016)
  have ha3 : X86.Pilot.KeccakF.a st3.data = F + BitVec.ofNat 64 1920 :=
    (hm3.regs .rdi _ hrdi).trans (eval_ptr rfl 1920)
  have hG3 : PermuteAvx2.G st3.data = F + BitVec.ofNat 64 176 := by
    unfold PermuteAvx2.G
    rw [hsp3, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 176 + BitVec.ofNat 64 840 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  have hM3 := hM.of_frame (hw3.mono fun q h => frame_of_wr hM.fNw h) hk3
  have r0 := hM.rcNw
  have h0n := hM.m0Nw
  have h1n := hM.m1Nw
  have a4 := hM.fRc
  have a5 := hM.fM0
  have a6 := hM.fM1
  unfold NoWrap at r0 h0n h1n
  unfold Apart at a4 a5 a6
  have hpreP : PermuteAvx2.Pre st3.data := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hM3.rcAt, hM3.rcNw, hM3.m0At, hM3.m0Nw, hM3.m0Al, hM3.m1At, hM3.m1Nw, hM3.m1Al,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hM3.rcM0, hM3.rcM1, hM3.m0M1⟩ <;> try simp only [ha3, hG3]
    · exact hM3.fMap.shift (by omega)
    · exact hM3.fNw.shift (by omega) (by omega)
    · rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hsp3, toNat_add_ofNat _ _ (by omega)]
      omega
    · exact hM3.fMap.shift (by omega)
    · exact hM3.fNw.shift (by omega) (by omega)
    all_goals range_omega
  have hAt : ∀ t < 4, PermuteAvx2.At st3.data t = setLane T a (UInt64.ofBitVec (BitVec.ofNat 64 (f + t))) := by
    intro t ht
    unfold PermuteAvx2.At setLane
    refine congrArg Vector.ofFn (funext fun j => ?_)
    rw [ha3, add_ofNat]
    split
    · rename_i hj
      rw [hj, hlane t ht]
    · rename_i hj
      rw [hkeep j.val j.isLt hj t ht]
  refine call_leafW hpc3 hpm hpreP (fun p h => by
    simp only [PermuteAvx2.Wt, ha3, hG3] at h
    exact h.elim (fun h => h.widen0 (by omega) hM.fNw) fun h => h.widen0 (by
      omega) hM.fNw) fun st4 hpc4 hsp4 hQ => .done _ ?_
  obtain ⟨hout, hf4, hsv4⟩ := hQ
  rw [ha3, hG3] at hf4
  simp only [ha3] at hout
  have hw4 : SameOutside st.data.dmem st4.data.dmem (Wr F) :=
    (hw3.trans hf4).mono fun q h => h.elim id fun h => h.elim (fun h => wr_of_inRange hM.fNw h (by decide) (by omega))
      fun h => wr_of_inRange hM.fNw h (by decide) (by omega)
  refine ⟨hpc4, hC.ge, hC.lt, hC.e64, hC.a25, (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hbx).trans hC.rbx),
    (hsv4.1 .r12 rfl).trans ((hm3.regs .r12 _ h12).trans hC.r12),
    (hsv4.1 .r13 rfl).trans ((hm3.regs .r13 _ hr13).trans (eval_ptr rfl 1920)),
    hfx.of_wr hw4 (hk3.trans hsv4.2.1) ((hsv4.1 .r15 rfl).trans (hm3.regs .r15 _ h15))
      ((hsv4.1 .r14 rfl).trans (hm3.regs .r14 _ h14)) (hsp4.trans (by rw [hsp3, hfx.rsp, add_ofNat]))
      ((hsv4.1 .rbp rfl).trans (hm3.regs .rbp _ hbp)) (hsv4.2.2.trans hm3.df), fun t ht => ?_, hC.none⟩
  have := hout t ht 2 (by decide)
  rw [add_ofNat, hAt t ht, show 1920 + (32 * 2 + 8 * t) = 1984 + 8 * t by omega] at this
  exact this

/-- **The count**: the four lanes 2 into the slots, the count of states to test into RAX. -/
theorem count_stepW {k : Nat} (hp : Placed code k) {m : MachineData} {F : BitVec 64} {T : KeccakState} {a : Nat}
    {mask : BitVec 64} {s e f : Nat} (st : MachineState) (hP : Permuted k m F T a mask s e f st) :
    Eventually (wstep (InRange F 2752)) (IHead k m F T a mask s e f 0) st := by
  have hfx := hP.fix
  have hM := hfx.mem
  have f0 := hM.fNw
  unfold NoWrap at f0
  have hlt := hP.lt
  have he64 := hP.e64
  have hwf := wf_EF hM 0
  have hm : Match (EF F st.data 0) S62 st.data := by
    have h0 : Match (EF F st.data 0) (init [2752] [(.rsp, .ptr 0 1024), (.r13, .ptr 0 1920)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hfx.rsp.trans (eval_ptr rfl 1024).symm, hP.r13.trans (eval_ptr rfl 1920).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) hM.fAl
  have hF := fF_ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
    List.mem_range] at hF
  obtain ⟨⟨⟨⟨⟨hrax, hrdx⟩, hbx, h12, h14, h15, hbp⟩, hrsp⟩, hr13⟩, hsl⟩ := hF
  refine walk_thenW hp fF hwf (by walk_ret) ⟨written_box (r := 0) (lo := 0) (hi := 2752) fF_ww rfl (by decide) (box_in
    hM.fNw), trivial⟩ hP.pc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => .done _ ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem (Wr F) := frame_wr hM hm1 fF_ww (by decide)
  refine ⟨hpc1, hP.ge, hP.lt, hP.e64, hP.a25, by omega, (hm1.regs .rbx _ hbx).trans hP.rbx,
    (hm1.regs .r12 _ h12).trans hP.r12, (hm1.regs .r13 _ hr13).trans (eval_ptr rfl 1920),
    (hm1.regs .rdx _ hrdx).trans rfl, (hm1.regs .rax _ hrax).trans (cnt_eval hlt he64 hfx.r15 hP.rbx),
    hfx.of_wr hw1 hk1 (hm1.regs .r15 _ h15) (hm1.regs .r14 _ h14)
      ((hm1.regs .rsp _ hrsp).trans ((eval_ptr rfl 1024).trans hfx.rsp.symm)) (hm1.regs .rbp _ hbp) hm1.df,
    fun j hj => ?_, fun g h1 h2 => hP.none g h1 (by omega)⟩
  rw [hm1.word hwf (r := 0) (o := 1056 + 8 * j) (sz := 2752) fF_reg rfl (by omega), hsl j hj]
  show (EF F st.data 0).load 0 (1984 + 8 * j) 8 = _
  rw [load_eq (r := 0) rfl hM.fMap (by omega)]
  exact hP.out j hj

/-- **A turn of the search**: the four nonces from `f` tested; the first that passes returned, or the range's end
returned, or the loop's head with the next four. -/
theorem search_turnW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt
  Memcpy.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post) {m : MachineData} {F : BitVec 64}
    {T : KeccakState} {a : Nat} {mask : BitVec 64} {s e f : Nat} (st : MachineState)
    (hH : LHead k m F T a mask s e f st) :
    Eventually (wstep (InRange F 2752)) (fun st' => Ret k m F T a mask s e st' ∨ LHead k m F T a mask s e (f + 4)
      st') st :=
  Eventually.bindW (copy_stepW hp hmc st hH) fun st1 h1 =>
    Eventually.bindW (perm_stepW hp hpm st1 h1) fun st2 h2 =>
      Eventually.bindW (count_stepW hp st2 h2) fun st3 h3 =>
        Sym.loop (tr := wstep (InRange F 2752)) (Q := fun st' => Ret k m F T a mask s e st' ∨ LHead k m F T a mask s e
          (f + 4) st')
          (fun j st => ∃ i, j = 4 - i ∧ IHead k m F T a mask s e f i st)
          (fun _ st ⟨i, hj, hI⟩ => Eventually.monoW (test_turnW hp st hI) fun st' h =>
            h.elim (fun ⟨hi, hI'⟩ => .inr ⟨4 - (i + 1), by omega, i + 1, rfl, hI'⟩) .inl)
          ⟨0, rfl, h3⟩

/-- **The search**: from the loop's head, the first nonce of the range that passes, or none. -/
theorem searchW {k : Nat} (hp : Placed code k) (hmc : SpecW (Labels.label "memcpy") Memcpy.Pre Memcpy.Wt Memcpy.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post) {m : MachineData} {F : BitVec 64}
    {T : KeccakState} {a : Nat} {mask : BitVec 64} {s e f : Nat} (st : MachineState)
    (hH : LHead k m F T a mask s e f st) : Eventually (wstep (InRange F 2752)) (Ret k m F T a mask s e) st :=
  Sym.loop (tr := wstep (InRange F 2752)) (Q := Ret k m F T a mask s e) (fun j st => ∃ f,
    j = e - f ∧ LHead k m F T a mask s e f st)
    (fun _ st ⟨f, hj, hH⟩ => Eventually.monoW (search_turnW hp hmc hpm st hH) fun st' h =>
      h.elim .inl fun hH' => .inr ⟨e - (f + 4), by have := hH.lt; have := hH'.lt; omega, f + 4, rfl, hH'⟩)
    ⟨f, rfl, hH⟩

end

end

end X86.Pilot.FirstNonce
