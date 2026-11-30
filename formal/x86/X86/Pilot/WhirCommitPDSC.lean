module

public import X86.Pilot.WhirCommitPDSB
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `stable_pcs::whir::commit_words`: the search for `split`

`pdS3`: from `H308 j`, `x308`: `j = log_d`, or `j >= 7`, ends the search with `split = j` (`split_eq`), stored at
`G + 208` with `start` at `G + 312`: to the blocks (`L421`) when `split = start`, else to the top layers (`T328`);
otherwise the next layer (`H308 (j + 1)`). `pdExit`: the end of the search from either exit state.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDSWalks

@[expose] public section

/-- `(j & 63) < 7` at 32 bits. -/
theorem and63_ult7 : ∀ j < 64, CmpOp.apply .ult .W32 (BinOp.apply .and .W32 (BitVec.ofNat 64 j) (BitVec.ofNat 64 63))
    (BitVec.ofNat 64 7) = decide (j < 7) := by decide +kernel

section
variable [XHost] [AllocModel]

/-- **The search's end**: from an exit state with `split = s` in `sx`, the blocks or the top layers. -/
theorem pdExit {SX k : Nat} (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {j : Nat} {st st1 : MachineState}
    (hH : H308 SX k m j st) {S : SState} {sx : Sym} {s : Nat} (hs : s = (argsOf m).split)
    (hm1 : Match (Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0) S st1.data)
    (hwf : (Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0).WF)
    (hsx : sx.eval (Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0) = BitVec.ofNat 64 s)
    (hkp : ∀ r, r ∈ [Reg64.rcx, .rsi, .rbp, .r12, .r13, .r14, .r15] → st1.data.regs.get64 r = st.data.regs.get64 r)
    (rdx : S.reg .rdx = some sx) (rdi : S.reg .rdi = some (spS sx))
    (r8 : S.reg .r8 = some (.bin .shl .W64 (.reg .rcx) (spS sx))) (rsp : S.reg .rsp = some (.ptr 0 16))
    (m328 : loadSym S.mem 0 328 8 = .reg .rsi) (m224 : loadSym S.mem 0 224 8 = sx)
    (ww : writesWithin S [(0, 224, 232), (0, 328, 336)] = true) (rg : S.regions = [1168])
    (hpc : st1.pc = Host.addrOf (k + 421) ∧ s = (argsOf m).lir ∨ st1.pc = Host.addrOf (k + 328) ∧
      s ≠ (argsOf m).lir) :
    L421 SX k m st1 ∨ T328 SX k m st1 := by
  have g := geo hpre (by omega)
  have hq := hH.qf
  obtain ⟨-, hBn⟩ := frame_ok hpre (by omega) hq.fx.cf.kept
  have cn := cwN hpre
  have hld := cn.ld
  have hcb := cn.cb
  have hll := hpre.lirl
  have hsl : (argsOf m).lir ≤ s ∧ s ≤ (argsOf m).ld := by
    rw [hs]; unfold Args.split; split <;> omega
  obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hq.fx hm1 hwf ww rfl rfl rfl rfl rfl
  have hks : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  obtain ⟨hmf1, hlv1⟩ := mframeKeep hpre (by omega) hq.mf hf1 hks rfl
  have kw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 224 ∨ 232 ≤ o + 16) → (o + 24 ≤ 328 ∨ 336 ≤ o + 16) →
      fw m st1.data.dmem o = fw m st.data.dmem o := fun o h1 h2 h3 => fw_lim hBn hf1 h1 (by
        simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, Bool.or_eq_true,
          decide_eq_true_eq]; omega)
  have r15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 := hkp .r15 (by simp)
  have hbk := blkKeep hpre (by omega) hf1 rfl hq.cb.db (by have := cn.c0; have := cn.it; omega)
  have hW : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
      (loadSym S.mem 0 o 8).eval (Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0) :=
    fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg]; rfl) rfl ho
  have hspS : (spS sx).eval (Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0) =
      BitVec.ofNat 64 ((argsOf m).ld - s) := by
    show BinOp.apply .and .W32 (BinOp.apply .sub .W32 (st.data.regs.get64 .rdi) (sx.eval _)) (BitVec.ofNat 64 63) = _
    rw [hH.rdi, hsx, sub32_63 hsl.2 (by omega)]
  have hpw : (argsOf m).rw * 2 ^ ((argsOf m).ld - s) ≤ (argsOf m).cwLen := by
    rw [cn.cl]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hr8 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 ((argsOf m).rw * 2 ^ ((argsOf m).ld - s)) := by
    rw [reg_of hm1 r8]
    show BinOp.apply .shl .W64 (st.data.regs.get64 .rcx) ((spS sx).eval _) = _
    rw [hH.rcx, hspS, shl_eval _ _ (by rw [tnl (by omega)]; omega) (by rw [tnl (by omega)]; omega), tnl (by omega)]
  have hqf : QF SX m st1 := by
    refine ⟨hfx1, hmf1, ?_, ?_, ?_, ?_, ?_⟩
    · exact (reg_of hm1 rsp).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw 200 (by omega) (by omega) (by omega)]; exact hq.nl
    · rw [r15]
      refine ⟨⟨hq.cb.db.ne, hq.cb.db.nw, hq.cb.db.map.of_kept hks, hq.cb.db.rg, hq.cb.db.fresh,
        (hlv1 _).trans hq.cb.db.lv⟩, ?_, fun h0 => ?_⟩
      · rw [kw 176 (by omega) (by omega) (by omega)]; exact hq.cb.aL
      · rw [kw 112 (by omega) (by omega) (by omega)] at h0
        rw [kw 120 (by omega) (by omega) (by omega), kw 112 (by omega) (by omega) (by omega)]; exact hq.cb.aR h0
    · rw [hkp .r12 (by simp)]; exact hq.r12
    · rw [hkp .r14 (by simp)]; exact hq.r14
  have hcw : CwAt m st1 (argsOf m).cw0 := fun w hw => by
    rw [r15, ← hH.cw w hw]
    exact word_congr fun i hi => by
      rw [← add_ofNat_add]
      have := cn.it
      exact hbk (8 * w + i) (by omega)
  have n304 : fw m st1.data.dmem 304 = BitVec.ofNat 64 (argsOf m).rw := by
    rw [kw 304 (by omega) (by omega) (by omega)]; exact hH.n304
  have n208 : fw m st1.data.dmem 208 = BitVec.ofNat 64 (argsOf m).split := by
    rw [fwB, hW 224 (by omega), m224, hsx, hs]
  have r13 : st1.data.regs.get64 .r13 = fw m st1.data.dmem 176 := by
    rw [hkp .r13 (by simp), kw 176 (by omega) (by omega) (by omega)]; exact hH.r13
  have hrbp : st1.data.regs.get64 .rbp = BitVec.ofNat 64 (argsOf m).cwLen := by
    rw [hkp .rbp (by simp)]; exact hH.rbp
  have hrdi : st1.data.regs.get64 .rdi = BitVec.ofNat 64 ((argsOf m).ld - (argsOf m).split) := by
    rw [reg_of hm1 rdi, hspS, hs]
  rcases hpc with ⟨hpc, hsl'⟩ | ⟨hpc, hsl'⟩
  · left
    refine ⟨hpc, hqf.q2, n304, n208, fun w hw => ?_, hrdi, by rw [hr8, hs], hrbp, r13⟩
    rw [cwT_of (hs.symm.trans hsl')]
    exact hcw w hw
  · right
    refine ⟨hpc, hqf, n304, n208, ?_, hcw, by rw [← hs]; omega, hrdi, ?_, ?_, ?_, by rw [hr8, hs], hrbp, r13⟩
    · rw [fwB, hW 328 (by omega), m328]; exact hH.rsi
    · rw [reg_of hm1 rdx, hsx, hs]
    · rw [hkp .rsi (by simp)]; exact hH.rsi
    · rw [hkp .rcx (by simp)]; exact hH.rcx

/-- **A turn of the search for `split`**: `x308`. -/
theorem pdS3 {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m) {j : Nat}
    {st : MachineState} (hH : H308 SX k m j st) :
    Eventually stepX (fun st' => H308 SX k m (j + 1) st' ∨ L421 SX k m st' ∨ T328 SX k m st') st := by
  have g := geo hpre (by omega)
  have hq := hH.qf
  have hk := hq.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hq.rsp.trans (G_B0 m)
  have cn := cwN hpre
  have hld := cn.ld
  have hll := hpre.lirl
  have hlo := hH.lo
  have hhi := hH.hi
  have hsm := hH.sm
  have hbig := hH.big
  have hspl : (argsOf m).split = max (argsOf m).lir (min 7 (argsOf m).ld) := by
    unfold Args.split; simp only [show ¬(argsOf m).cwLen < 16384 by omega, ↓reduceIte]
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) 0
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  have eqJ : (SBool.cmp .eq .W64 (.reg .rdi) (.reg .rax)).eval E = decide ((argsOf m).ld = j) :=
    regEq_eval E hH.rdi hH.rax (by omega) (by omega)
  have eqL : (SBool.cmp .eq .W64 (.reg .rdi) (.reg .rsi)).eval E = decide ((argsOf m).ld = (argsOf m).lir) :=
    regEq_eval E hH.rdi hH.rsi (by omega) (by omega)
  have hnx : nxS.eval E = BitVec.ofNat 64 j := by
    show BinOp.apply .sub .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.add_sub_cancel]
    exact hH.rax
  have eqN : (SBool.cmp .eq .W64 nxS (.reg .rsi)).eval E = decide (j = (argsOf m).lir) := by
    simp only [SBool.eval, CmpOp.apply, low_W64, hnx]
    show (BitVec.ofNat 64 j == st.data.regs.get64 .rsi) = _
    rw [hH.rsi]
    by_cases h : j = (argsOf m).lir
    · subst h; simp
    · have : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 (argsOf m).lir := fun e => by
        have := congrArg BitVec.toNat e
        rw [tnl (show j < 2 ^ 64 by omega), tnl (show (argsOf m).lir < 2 ^ 64 by omega)] at this
        exact h this
      simp [this, h]
  have lt7 : (SBool.cmp .ult .W32 (.bin .and .W32 (.reg .rax) (.lit 63)) (.lit 7)).eval E = decide (j < 7) := by
    simp only [SBool.eval, Sym.eval]
    rw [show E.regs .rax = BitVec.ofNat 64 j from hH.rax, and63_ult7 j (by omega)]
  ok_split x308_ok with k0 rdx0 rdi0 r80 rsp0 m3280 m2240 ww0 rg0 k1 rax1 rsp1 ww1 rg1 k2 rdx2 rdi2 r82 rsp2 m3282
    m2242 ww2 rg2
  wc_open hp x308 hwf hH.pc hm [] as st1 hm1 hc1 hpc1
  · -- `j = log_d = start`: to the blocks
    have h1 : decide ((argsOf m).ld = (argsOf m).lir) = true := eqL ▸ hc1.1
    have h2 : decide ((argsOf m).ld = j) = true := eqJ ▸ hc1.2.1
    simp only [decide_eq_true_eq] at h1 h2
    exact .done _ (.inr (pdExit hSX hpre hH (s := (argsOf m).ld) (sx := .reg .rdi) (by rw [hspl]; omega) hm1 hwf
      hH.rdi (fun r hr => reg_all hm1 k0 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      rdx0 rdi0 r80 rsp0 m3280 m2240 ww0 rg0 (.inl ⟨hpc1, h1⟩)))
  · -- `j = log_d > start`: to the top layers
    have h1 : decide ((argsOf m).ld = (argsOf m).lir) = false := eqL ▸ hc1.1
    have h2 : decide ((argsOf m).ld = j) = true := eqJ ▸ hc1.2.1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    exact .done _ (.inr (pdExit hSX hpre hH (s := (argsOf m).ld) (sx := .reg .rdi) (by rw [hspl]; omega) hm1 hwf
      hH.rdi (fun r hr => reg_all hm1 k0 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      rdx0 rdi0 r80 rsp0 m3280 m2240 ww0 rg0 (.inr ⟨hpc1, h1⟩)))
  · -- the next layer
    have h1 : decide (j < 7) = true := lt7 ▸ hc1.1
    have h2 : decide ((argsOf m).ld = j) = false := eqJ ▸ hc1.2.1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2
    refine .done _ (.inl ?_)
    obtain ⟨hfx1, hf1⟩ := Fx.walk hpre (by omega) hq.fx hm1 hwf ww1 rfl rfl rfl rfl rfl
    have hks : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    obtain ⟨hmf1, hlv1⟩ := mframeKeep hpre (by omega) hq.mf hf1 hks rfl
    have kw : ∀ o, fw m st1.data.dmem o = fw m st.data.dmem o := fun o =>
      fw_keep hf1 fun _ _ ⟨_, hp', _⟩ => by simp at hp'
    have hkp : ∀ r, r ∈ [Reg64.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k1 hr
    have r15 : st1.data.regs.get64 .r15 = st.data.regs.get64 .r15 := hkp .r15 (by simp)
    refine ⟨hpc1, ⟨hfx1, hmf1, ?_, ?_, ?_, ?_, ?_⟩, ?_, fun w hw => ?_, hbig, by omega, by omega, .inr (by omega),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (reg_of hm1 rsp1).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)
    · rw [kw]; exact hq.nl
    · rw [r15]
      refine ⟨⟨hq.cb.db.ne, hq.cb.db.nw, hq.cb.db.map.of_kept hks, hq.cb.db.rg, hq.cb.db.fresh,
        (hlv1 _).trans hq.cb.db.lv⟩, ?_, fun h0 => ?_⟩
      · rw [kw]; exact hq.cb.aL
      · rw [kw] at h0; rw [kw, kw]; exact hq.cb.aR h0
    · rw [hkp .r12 (by simp)]; exact hq.r12
    · rw [hkp .r14 (by simp)]; exact hq.r14
    · rw [kw]; exact hH.n304
    · rw [r15, ← hH.cw w hw]
      exact word_congr fun i _ => hf1 _ fun ⟨_, hp', _⟩ => by simp at hp'
    · rw [reg_of hm1 rax1]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [hH.rax, BitVec.ofNat_add]
    · rw [hkp .rdi (by simp)]; exact hH.rdi
    · rw [hkp .rsi (by simp)]; exact hH.rsi
    · rw [hkp .rcx (by simp)]; exact hH.rcx
    · rw [hkp .rbp (by simp)]; exact hH.rbp
    · rw [hkp .r13 (by simp), kw]; exact hH.r13
  · -- `j >= 7`, `j = start`: to the blocks
    have h1 : decide (j = (argsOf m).lir) = true := eqN ▸ hc1.1
    have h2 : decide (j < 7) = false := lt7 ▸ hc1.2.1
    have h3 : decide ((argsOf m).ld = j) = false := eqJ ▸ hc1.2.2.1
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at h1 h2 h3
    exact .done _ (.inr (pdExit hSX hpre hH (s := j) (sx := nxS) (by rw [hspl]; omega) hm1 hwf hnx
      (fun r hr => reg_all hm1 k2 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      rdx2 rdi2 r82 rsp2 m3282 m2242 ww2 rg2 (.inl ⟨hpc1, h1⟩)))
  · -- `j >= 7`, `j > start`: to the top layers
    have h1 : decide (j = (argsOf m).lir) = false := eqN ▸ hc1.1
    have h2 : decide (j < 7) = false := lt7 ▸ hc1.2.1
    have h3 : decide ((argsOf m).ld = j) = false := eqJ ▸ hc1.2.2.1
    simp only [decide_eq_false_iff_not] at h1 h2 h3
    exact .done _ (.inr (pdExit hSX hpre hH (s := j) (sx := nxS) (by rw [hspl]; omega) hm1 hwf hnx
      (fun r hr => reg_all hm1 k2 (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))
      rdx2 rdi2 r82 rsp2 m3282 m2242 ww2 rg2 (.inr ⟨hpc1, h1⟩)))

end

end

end X86.Pilot.WhirCommit
