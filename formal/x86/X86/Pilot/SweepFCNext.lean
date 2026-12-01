module

public import X86.Pilot.SweepFCCol
public meta import X86.Code.F.Cpu_finish_claims_232c408a
public meta import X86.Sym

/-!
# `cpu::finish_claims`: after a column, after a table

`colNext`: `w69` from a column's push to the next column or the table's end. `tabNext`: `w73` from a table's end to the
next table's head, or after the last, the call of `vec![F128::ZERO; placements[MEMORY_0].n_vars]` (`AtFE`; the bound
`placements.len() > 0` a trap the precondition excludes).
-/

namespace X86.Pilot.SweepFC

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ColKappa
  X86.Pilot.SweepFCWalks X86.Code.F.Cpu_finish_claims_232c408a

@[expose] public section

variable [AllocModel] [XHostV]

/-- **After a column's push**: the next column or the table's end. -/
theorem colNext {k : Nat} (hp : Placed code k) {m0 : MachineData} (hpre : Pre m0) {t i : Nat} {st : MachineState}
    (hA : At69 k m0 t i st) : Eventually (stepX) (fun st' => At56 k m0 t (i + 1) st' ∨ At73 k m0 t st') st := by
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  have hk := hA.cf.kept
  have ht := hA.lt
  have hi := hA.li
  obtain ⟨tw, tb158, tb5⟩ := tab_facts ht
  have hwf : (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0).WF := by
    env_with [⟨fM.of_kept hk, fN⟩] []
  have hrsp := hA.rsp
  have hm : Match (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) S69 st.data := by
    match_with using [S69] [hrsp] []
  have hrbx : (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0).regs .rbx = BitVec.ofNat 64 (baseT t + i) :=
    hA.rbx
  have hrbp : (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0).regs .rbp = BitVec.ofNat 64 (widthT t - i) :=
    hA.rbp
  have hdn := downTest hrbp (by omega) (by omega)
  obtain ⟨hinc1, hinc2⟩ := incCol hi hrbx hrbp
  ok_split w69_ok with a1 a2 a3 a4 a5
  have hd : ∀ st1 : MachineState, Match (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) w69.S0 st1.data →
      st1.data.dmem = st.data.dmem := fun st1 hm1 => hm1.dmem_eq hwf a5
  have hnx := fun (st1 : MachineState) (hm1 : Match (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) w69.S0
      st1.data) => nextCol (k := k) ht ((hm1.regs .rsp _ a3).trans (eval_ptr rfl 8))
    ((hm1.regs .rbx _ a1).trans hinc1) ((hm1.regs .rbp _ a2).trans hinc2)
    ((reg_all hm1 a4 (q := .r12) (by simp)).trans hA.r12) ((reg_all hm1 a4 (q := .r13) (by simp)).trans hA.r13)
    ((reg_all hm1 a4 (q := .r14) (by simp)).trans hA.r14) ((reg_all hm1 a4 (q := .r15) (by simp)).trans hA.r15)
    ⟨by rw [hd st1 hm1]; exact hA.cf.words, hm1.df.trans hA.cf.df, by rw [hd st1 hm1]; exact hk⟩
    (by rw [hd st1 hm1]; exact hA.wt) (by rw [hd st1 hm1]; exact hA.mem)
  refine walk_then hp w69 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    trivial⟩
  · have hlt : i + 1 < widthT t := by
      have h : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbp) (.lit 1)) (.lit 0))).eval
        (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) = true := hc1.1
      rw [hdn] at h
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    exact .done _ (.inl ((hnx st1 hm1).1 hlt hpc1))
  · have he : i + 1 = widthT t := by
      have h : (SBool.not (SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .rbp) (.lit 1)) (.lit 0))).eval
        (Env.ofMachine st.data [(B m0, 192)] (fun _ => 0) 0) = false := hc1.1
      rw [hdn] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      omega
    exact .done _ (.inr ((hnx st1 hm1).2 he hpc1))

/-- `from_elem`'s label. -/
def feL : Label := X86.Code.F.From_elem_7ea7f35c.sym

/-- At the call of `from_elem` after the last table. -/
structure AtFE (k : Nat) (m0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Labels.label feL
  ret : retOf st.data = Host.addrOf (k + 83)
  rsp : rspOf st.data = B m0
  rdi : reg st.data .rdi = B m0 + BitVec.ofNat 64 96
  rbx : reg st.data .rbx = B m0 + BitVec.ofNat 64 96
  rsi : reg st.data .rsi = nvW m0
  r12 : reg st.data .r12 = lOf m0
  r14 : reg st.data .r14 = plOf m0
  r15 : reg st.data .r15 = plW m0
  cf : CallFrame m0 (B m0) (wsC m0) st.data
  wt : WordsAt st.data.dmem (B m0) (wsT m0)
  mem : ∃ ps : List (CE × BitVec 64), ps.map Prod.fst = busL m0 (bnOf m0) ++ tabL m0 6 ∧ Mem m0 ps st.data.dmem

omit [AllocModel] [XHostV] in
/-- The tables' loop test `t + 1 ≠ 6`. -/
theorem tabTest [Labels] {E : Env} {t : Nat} (h : E.regs .r13 = BitVec.ofNat 64 t) (ht : t < 6) :
    (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.lit 6))).eval E = !decide (t + 1 = 6) := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, h]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  simp only [Width.bits]
  omega

/-- **A table's end**: the next table's head, or the call of `from_elem`. -/
theorem tabNext {k : Nat} (hp : Placed code k) {m0 : MachineData} (hpre : Pre m0) {t : Nat} {st : MachineState}
    (hA : At73 k m0 t st) : Eventually (stepX) (fun st' => At50 k m0 (t + 1) st' ∨ AtFE k m0 st') st := by
  obtain ⟨hW, hB, h0, w0, wG, b0⟩ := geo hpre
  obtain ⟨fM, fN, fG⟩ := frame_ok hpre
  obtain ⟨ps, hps, hM⟩ := hA.mem
  have hk := hA.cf.kept
  have ht := hA.lt
  have qN := hpre.qN
  have qW := hpre.qW
  have plen := hpre.plen
  unfold NoWrap at qN
  unfold Apart at qW
  have m1 : Mapped st.data.dmem (plOf m0) 8 := (hpre.qM.of_kept hk).mono (by omega)
  have n1 : NoWrap (plOf m0) 8 := hpre.qN.mono (by omega)
  have hwf : (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec).WF := by
    env_with [⟨fM.of_kept hk, fN⟩, ⟨m1, n1⟩] [qW, qN, hW, hB, h0, w0, plen]
  have hrsp := hA.rsp
  have hr14 : st.data.regs.get64 .r14 = plOf m0 := hA.r14
  have hm : Match (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec)
      S73 st.data := by
    match_with using [S73] [hrsp, hr14] []
  have hr13 : (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec).regs
      .r13 = BitVec.ofNat 64 t := hA.r13
  have htt := tabTest hr13 ht
  have hr15 : (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec).regs
      .r15 = plW m0 := hA.r15
  have hnv : (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec).load
      1 0 8 = nvW m0 := by
    rw [load_eq (r := 1) rfl m1 (by decide), BitVec.add_zero]
    have := in_word hpre hM hpre.qM hpre.qN hpre.qW hpre.qG (o := 0) (by omega)
    rw [BitVec.add_zero] at this
    exact this
  ok_split w73_ok with a1 a2 a3 a4 a5 c1 c2 c3 c4 c5 c6 c7 c8 c9
  refine walk_then hp w73 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hne : t + 1 ≠ 6 := by
      have h := hc1.1
      have h' : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.lit 6))).eval
        (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec) = true := h
      rw [htt] at h'
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h'
      exact h'
    have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq hwf a5
    have hr13' : reg st1.data .r13 = BitVec.ofNat 64 (t + 1) := by
      rw [show reg st1.data .r13 = _ from hm1.regs .r13 _ a1]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
      rw [show st.data.regs.get64 .r13 = _ from hA.r13, addN]
    refine .done _ (.inl ⟨hpc1, (hm1.regs .rsp _ a2).trans (eval_ptr rfl 8),
      (reg_all hm1 a3 (q := .r12) (by simp)).trans hA.r12, hr13', (hm1.regs .r14 _ a4).trans (ptr0 rfl),
      (reg_all hm1 a3 (q := .r15) (by simp)).trans hA.r15, by omega,
      ⟨by rw [hd]; exact hA.cf.words, hm1.df.trans hA.cf.df, by rw [hd]; exact hk⟩, by rw [hd]; exact hA.wt,
      ⟨ps, hps, by rw [hd]; exact hM⟩⟩)
  · exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r15) (.reg .r15)) (.lit 0)).eval
      (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec) = true := hc1.1
    have h0 := (tz h).mp rfl
    rw [show (Sym.reg .r15).eval (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0)
      (Host.addrOf (k + 83)).toBitVec) = _ from hr15] at h0
    have := congrArg BitVec.toNat h0
    unfold plenOf at plen
    rw [this] at plen
    exact absurd plen (by decide)
  · have he : t + 1 = 6 := by
      have h' : (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1)) (.lit 6))).eval
        (Env.ofMachine st.data [(B m0, 192), (plOf m0, 8)] (fun _ => 0) (Host.addrOf (k + 83)).toBitVec) = false :=
        hc1.2.1
      rw [htt] at h'
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h'
      exact h'
    obtain ⟨hcf1, hM1, hwt1⟩ := callWalk hpre (rfl : [(B m0, 192), (plOf m0, 8)][0]? = _) hm1 hwf c8 hA.cf hM hA.wt
      (by simp [wordsAvoid, wsT])
    refine .done _ (.inr ⟨hpc1.1, hpc1.2, (hm1.regs .rsp _ c4).trans ((eval_ptr rfl 0).trans (BitVec.add_zero _)),
      (hm1.regs .rdi _ c2).trans (eval_ptr rfl 96), (hm1.regs .rbx _ c1).trans (eval_ptr rfl 96),
      (hm1.regs .rsi _ c3).trans hnv, (reg_all hm1 c5 (q := .r12) (by simp)).trans hA.r12,
      (hm1.regs .r14 _ c6).trans (ptr0 rfl), (reg_all hm1 c5 (q := .r15) (by simp)).trans hA.r15, hcf1, hwt1,
      ⟨ps, by rw [hps, show t + 1 = 6 from he], hM1⟩⟩)

end

end X86.Pilot.SweepFC
