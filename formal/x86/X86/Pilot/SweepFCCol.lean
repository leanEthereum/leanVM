module

public import X86.Pilot.SweepFCTab
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: a table's column

`colTurn`: from column `baseT t + i` (`At56`), `w56`: a KECCAK output lane is skipped (to the next column or the
table's end); else the bound `taus[t] ≤ chi.len` (a trap the precondition excludes) and
`push_claim(claims, l, col, &chi[..taus[t]])`, to `At69`; `colNext`: `w69` to the next column or the table's end.
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from column `baseT t + i`'s push. -/
structure At69 (k : Nat) (m0 : MachineData) (t i : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 69)
  rsp : rspOf st.data = B m0 + BitVec.ofNat 64 8
  rbx : reg st.data .rbx = BitVec.ofNat 64 (baseT t + i)
  rbp : reg st.data .rbp = BitVec.ofNat 64 (widthT t - i)
  r12 : reg st.data .r12 = lOf m0
  r13 : reg st.data .r13 = BitVec.ofNat 64 t
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  lt : t < 6
  li : i < widthT t
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) (wsT m0)
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 t ++ rowL m0 t (i + 1) ∧
    Mem m0 ps st.data.dmem

/-- **The next column or the table's end**, from a point past the column's increment: `rbx` and `rbp` one step on. -/
theorem nextCol {k : Nat} {m0 : MachineData} {t i : Nat} {st : MachineState} (ht : t < 6)
    (hrsp : rspOf st.data = B m0 + BitVec.ofNat 64 8)
    (hbx : reg st.data .rbx = BitVec.ofNat 64 (baseT t + (i + 1)))
    (hbp : reg st.data .rbp = BitVec.ofNat 64 (widthT t - (i + 1))) (h12 : reg st.data .r12 = lOf m0)
    (h13 : reg st.data .r13 = BitVec.ofNat 64 t) (h14 : reg st.data .r14 = plOf m0) (h15 : reg st.data .r15 = plW m0)
    (hcf : CallFrame m0 (B m0) (wsC m0) st.data) (hwt : WordsAt st.data.dmem (B m0) (wsT m0))
    (hmem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 t ++ rowL m0 t (i + 1) ∧
      Mem m0 ps st.data.dmem) :
    (i + 1 < widthT t → st.pc = Host.addrOf (k + 56) → At56 k m0 t (i + 1) st) ∧
      (i + 1 = widthT t → st.pc = Host.addrOf (k + 73) → At73 k m0 t st) := by
  refine ⟨fun hlt hpc => ⟨hpc, hrsp, hbx, hbp, h12, h13, h14, h15, ht, hlt, hcf, hwt, hmem⟩, fun he hpc => ⟨hpc, hrsp,
    h12, h13, h14, h15, ht, hcf, hwt, ?_⟩⟩
  obtain ⟨ps, hps, hM⟩ := hmem
  exact ⟨ps, by rw [hps, tabL_succ, he, List.append_assoc], hM⟩

omit [AllocModel] [XHostV] in
/-- The column's increment: `rbx + 1`, `rbp - 1`. -/
theorem incCol {E : Env} [Labels] {t i : Nat} (hi : i < widthT t)
    (hbx : E.regs .rbx = BitVec.ofNat 64 (baseT t + i)) (hbp : E.regs .rbp = BitVec.ofNat 64 (widthT t - i)) :
    (Sym.bin .add .W64 (.reg .rbx) (.lit 1)).eval E = BitVec.ofNat 64 (baseT t + (i + 1)) ∧
      (Sym.bin .sub .W64 (.reg .rbp) (.lit 1)).eval E = BitVec.ofNat 64 (widthT t - (i + 1)) := by
  constructor
  · show BinOp.apply .add .W64 (E.regs .rbx) (BitVec.ofNat 64 1) = _
    rw [hbx, addN, Nat.add_assoc]
  · show BinOp.apply .sub .W64 (E.regs .rbp) (BitVec.ofNat 64 1) = _
    rw [hbp, subN (by omega), Nat.sub_sub]

/-- A column's environment: the frame, `l.taus` from `t`. -/
abbrev E56 (k : Nat) (m0 : MachineData) (t : Nat) (d : MachineData) : Env :=
  Env.ofMachine d [(B m0, 192), (lOf m0 + BitVec.ofNat 64 (8 * t), 120)] (fun _ => 0) (Host.addrOf (k + 69)).toBitVec

/-- **A column**: skipped, or pushed. -/
theorem colTurn {k : Nat} (hp : Placed code k) (hspec : Spec (Labels.label pcL) PushClaim.Pre PostQ)
    {m0 : MachineData} (hpre : Pre m0) {t i : Nat} {st : MachineState} (hA : At56 k m0 t i st) :
    Eventually (stepX) (fun st' => At56 k m0 t (i + 1) st' ∨ At73 k m0 t st' ∨ At69 k m0 t i st') st := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  obtain ⟨ps, hps, hM⟩ := hA.mem
  have hk := hA.cf.kept
  have ht := hA.lt
  have hi := hA.li
  obtain ⟨tw, tb158, tb5⟩ := tab_facts ht
  have lN := hpre.lN
  have lW := hpre.lW
  unfold NoWrap at lN
  unfold Apart at lW
  have e1 : (lOf m0 + BitVec.ofNat 64 (8 * t)).toNat = (lOf m0).toNat + 8 * t := toNat_add_ofNat _ _ (by omega)
  have m1 : Mapped st.data.dmem (lOf m0 + BitVec.ofNat 64 (8 * t)) 120 := (hpre.lM.of_kept hk).shift (by omega)
  have n1 : NoWrap (lOf m0 + BitVec.ofNat 64 (8 * t)) 120 := by unfold NoWrap; omega
  have hwf : (E56 k m0 t st.data).WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨m1, n1⟩] [e1, lW, lN, hW, hB, h0, w0, ht]
  have hrsp := hA.rsp
  have hr12 : st.data.regs.get64 .r12 = lOf m0 := hA.r12
  have hr13 : st.data.regs.get64 .r13 = BitVec.ofNat 64 t := hA.r13
  have hm : Match (E56 k m0 t st.data) S56 st.data := by
    match_with using [S56] [hrsp] [e1, lN, ht]
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BinOp.apply .mul .W64 (st.data.regs.get64 .r13)
      (BitVec.ofNat 64 8)) = _
    rw [hr12, hr13, mulN, Env.base_eq (show (E56 k m0 t st.data).regions[1]? =
      some (lOf m0 + BitVec.ofNat 64 (8 * t), 120) from rfl), show BitVec.ofInt 64 0 = 0 from rfl, Nat.mul_comm]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.add_zero _).symm
  have hcol : baseT t + i < 158 := by omega
  have hrbx : (E56 k m0 t st.data).regs .rbx = BitVec.ofNat 64 (baseT t + i) := hA.rbx
  have hrbp : (E56 k m0 t st.data).regs .rbp = BitVec.ofNat 64 (widthT t - i) := hA.rbp
  have hsk := skipTest hrbx (by omega)
  have hdn := downTest hrbp (by omega) (by omega)
  obtain ⟨hinc1, hinc2⟩ := incCol hi hrbx hrbp
  have htau : (E56 k m0 t st.data).load 1 112 8 = tauW m0 t := by
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_assoc, ← BitVec.ofNat_add,
      in_word hpre hM hpre.lM hpre.lN hpre.lW hpre.lG (by omega), Nat.add_comm]
    rfl
  have hl16 : (E56 k m0 t st.data).load 0 16 8 = reg m0 .r8 := by
    rw [load_eq (r := 0) rfl (fM.of_kept hk) (by decide)]
    exact hA.wt (16, reg m0 .r8) (by simp [wsT])
  have hl88 : (E56 k m0 t st.data).load 0 88 8 = chiOf m0 := by
    rw [load_eq (r := 0) rfl (fM.of_kept hk) (by decide)]
    exact hA.wt (88, reg m0 .rcx) (by simp [wsT])
  have hta := hpre.tau t ht
  have h16 := hpre.h16
  have hw92 : widthT t ≤ 92 := by
    unfold widthT tableWidths
    rcases t with _ | _ | _ | _ | _ | _ | t <;> first | decide | omega
  have hlen : ps.length ≤ 2 ^ 41 := len_ok (t := t) (i := i) (j := 0) hpre.bn (by omega) (by omega) (by decide)
    (by rw [hps]; simp [piL])
  ok_split w56_ok with a1 a2 a3 a4 a5 a6 a7 a8
  refine walk_then hp w56 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · -- skipped, the next column
    have hs : skipC (baseT t + i) = true := by
      have h : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551485))
        (.lit 18446744073709551591))).eval (E56 k m0 t st.data) = true := hc1.2.1
      rwa [hsk] at h
    have hlt : i + 1 < widthT t := by
      have h : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbp) (.lit 1)) (.lit 0))).eval
        (E56 k m0 t st.data) = true := hc1.1
      rw [hdn] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    refine .done _ (.inl ((nextCol ht ((hm1.regs .rsp _ a3).trans (eval_ptr rfl 8))
      ((hm1.regs .rbx _ a1).trans hinc1) ((hm1.regs .rbp _ a2).trans hinc2)
      ((reg_all hm1 a4 (q := .r12) (by simp)).trans hA.r12) ((reg_all hm1 a4 (q := .r13) (by simp)).trans hA.r13)
      ((reg_all hm1 a4 (q := .r14) (by simp)).trans hA.r14) ((reg_all hm1 a4 (q := .r15) (by simp)).trans hA.r15)
      ⟨by rw [hd]; exact hA.cf.words, hm1.df.trans hA.cf.df, by rw [hd]; exact hk⟩ (by rw [hd]; exact hA.wt)
      ⟨ps, by rw [hps, rowL_succ, hs]; simp, by rw [hd]; exact hM⟩).1 hlt hpc1))
  · -- skipped, the table's end
    have hs : skipC (baseT t + i) = true := by
      have h : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551485))
        (.lit 18446744073709551591))).eval (E56 k m0 t st.data) = true := hc1.2.1
      rwa [hsk] at h
    have he : i + 1 = widthT t := by
      have h : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbp) (.lit 1)) (.lit 0))).eval
        (E56 k m0 t st.data) = false := hc1.1
      rw [hdn] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    refine .done _ (.inr (.inl ((nextCol ht ((hm1.regs .rsp _ a3).trans (eval_ptr rfl 8))
      ((hm1.regs .rbx _ a1).trans hinc1) ((hm1.regs .rbp _ a2).trans hinc2)
      ((reg_all hm1 a4 (q := .r12) (by simp)).trans hA.r12) ((reg_all hm1 a4 (q := .r13) (by simp)).trans hA.r13)
      ((reg_all hm1 a4 (q := .r14) (by simp)).trans hA.r14) ((reg_all hm1 a4 (q := .r15) (by simp)).trans hA.r15)
      ⟨by rw [hd]; exact hA.cf.words, hm1.df.trans hA.cf.df, by rw [hd]; exact hk⟩ (by rw [hd]; exact hA.wt)
      ⟨ps, by rw [hps, rowL_succ, hs]; simp, by rw [hd]; exact hM⟩).2 he hpc1)))
  · -- the bound holds
    exfalso
    have h : (SBool.and (SBool.not (SBool.cmp .ult .W64 (.load 1 112 8) (.load 0 16 8)))
      (SBool.not (SBool.cmp .eq .W64 (.load 1 112 8) (.load 0 16 8)))).eval (E56 k m0 t st.data) = true := hc1.1
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [show (E56 k m0 t st.data).load 1 112 8 = _ from htau, show (E56 k m0 t st.data).load 0 16 8 = _ from hl16] at h
    obtain ⟨h1, h2⟩ := h
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt, beq_eq_false_iff_ne, ne_eq] at h1 h2
    have : (tauW m0 t).toNat ≤ (reg m0 .r8).toNat := hta
    exact h2 (BitVec.eq_of_toNat_eq (by omega))
  · -- the push
    have hs : skipC (baseT t + i) = false := by
      have h : (SBool.not (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rbx) (.lit 18446744073709551485))
        (.lit 18446744073709551591))).eval (E56 k m0 t st.data) = false := hc1.2.1
      rwa [hsk] at h
    simp only [callOk, Bool.and_eq_true, beq_iff_eq] at a6
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := a6
    obtain ⟨hcf1, hM1, hwt1⟩ := callWalk hpre (rfl : [(B m0, 192), (lOf m0 + BitVec.ofNat 64 (8 * t), 120)][0]? = _)
      hm1 hwf c9 hA.cf hM hA.wt (by simp [wordsAvoid, wsT])
    have hdi : reg st1.data .rdi = hv m0 := (hm1.regs .rdi _ c1).trans (eval_ptr rfl 24)
    have hsi : reg st1.data .rsi = plOf m0 := (hm1.regs .rsi _ c2).trans hA.r14
    have hdx : reg st1.data .rdx = plW m0 := (hm1.regs .rdx _ c3).trans hA.r15
    have hcx : reg st1.data .rcx = BitVec.ofNat 64 (baseT t + i) := (hm1.regs .rcx _ c4).trans hA.rbx
    have h8 : reg st1.data .r8 = chiOf m0 := (hm1.regs .r8 _ c5).trans hl88
    have h9 : reg st1.data .r9 = tauW m0 t := (hm1.regs .r9 _ c6).trans htau
    have hsp : rspOf st1.data = B m0 := (hm1.regs .rsp _ c7).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _))
    have hn : (reg st1.data .r9).toNat = tauOf m0 t := by rw [h9]; rfl
    have hplen := hpre.plen
    have hM' := hpre.hM
    refine pushStep hspec hpre hcf1 hM1 hpc1 hsp hdi hsi hdx hlen
      (fun _ => by rw [hcx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
      (by rw [h8, hn]; exact (hM'.of_kept hcf1.kept).mono (by omega))
      (by rw [h8, hn]; exact hpre.hN.mono (by omega))
      (by rw [h8, hn]; exact hpre.hW.mono (by omega) (Nat.le_refl _))
      (by rw [h8, hn]; exact hpre.hG.mono (by omega) (Nat.le_refl _))
      (by rw [hn]; omega)
      fun st2 q hpc2 hsp2 hcf2 hM2 hcs hZ _ _ _ => ?_
    have hcs' : ∀ r, calleeSaved r = true → reg st2.data r = reg st.data r := fun r hr =>
      (hcs r hr).trans (reg_cs hm1 a7 hr)
    have hce : ceOf m0 st1.data = tabC m0 t (baseT t + i) := by
      unfold ceOf tabC
      rw [hcx, h9, h8, show (tauW m0 t).toNat = tauOf m0 t from rfl,
        in_bytes hpre hM1 hpre.hM hpre.hN hpre.hW hpre.hG (by omega)]
    rw [hce] at hM2
    exact .done _ (.inr (.inr ⟨hpc2, hsp2, (hcs' .rbx rfl).trans hA.rbx, (hcs' .rbp rfl).trans hA.rbp,
      (hcs' .r12 rfl).trans hA.r12, (hcs' .r13 rfl).trans hA.r13, (hcs' .r14 rfl).trans hA.r14,
      (hcs' .r15 rfl).trans hA.r15, ht, hi, hcf2, words_push hpre hcf1.kept hM1 hZ hwt1 (by simp [wsT]),
      ⟨_, by rw [List.map_append, hps, rowL_succ, hs]; simp, hM2⟩⟩))

end

end X86.Pilot.SweepFC
