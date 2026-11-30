module

public import X86.Cfg.SpecWCells2

/-!
# `layout::build`'s memory columns' pool task, every step's writes confined: a column's words, the task
-/

namespace X86.Pilot.CellsTask

open X86.Sym X86.Code.F.New_call_16

@[expose] public section

section
variable [XHost]

/-- **The cell**: the column's three words; the next column, or the chunk's end. -/
theorem col2W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c j : Nat} (st : MachineState)
    (hA : At101 k m i c j st) :
    Eventually (wstep (Wt m)) (fun st' => J k m i c (j + 1) st' ∨ E115 k m i c st') st := by
  have hH := hA.hJ
  have hv := vldJ hH
  have hF := ff hpre
  have hkd := hH.fix.kept
  have hrd := hpre.rd i c j hv
  have nB := hF.kB.2
  have hq : ∀ {a b : Nat} (hab : a < b) (hb : b < 14),
      Ap ((fixL m ++ rdL m (idxOf (BitVec.ofNat 64 c) j))[a]'(by simp [fixL, rdL]; omega))
        ((fixL m ++ rdL m (idxOf (BitVec.ofNat 64 c) j))[b]'(by simp [fixL, rdL]; omega)) :=
    fun hab hb => pwg hrd.rd hab (by simp [fixL, rdL]; omega)
  have mC : MN m.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j), 24) := mem_of_allOf hrd.rdM (by simp [rdL])
  have mG : MN m.dmem (gElemA m (idxOf (BitVec.ofNat 64 c) j), 8) := mem_of_allOf hrd.rdM (by simp [rdL])
  have e0 := eF hpre hv (k := 0) (by decide)
  have e1 := eF hpre hv (k := 1) (by decide)
  have e2 := eF hpre hv (k := 2) (by decide)
  have cB : Apart (B m) 192 (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 := hq (a := 0) (b := 12) (by decide) (by decide)
  have gB : Apart (B m) 192 (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 := hq (a := 0) (b := 13) (by decide) (by decide)
  have cb0 : Apart (baseK m 0) (8 * (lenK m 0).toNat) (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 := hq (a := 9) (b :=
    12) (by decide) (by decide)
  have cb1 : Apart (baseK m 1) (8 * (lenK m 1).toNat) (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 := hq (a := 10) (b :=
    12) (by decide) (by decide)
  have cb2 : Apart (baseK m 2) (8 * (lenK m 2).toNat) (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 := hq (a := 11) (b :=
    12) (by decide) (by decide)
  have gb0 : Apart (baseK m 0) (8 * (lenK m 0).toNat) (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 := hq (a := 9) (b :=
    13) (by decide) (by decide)
  have gb1 : Apart (baseK m 1) (8 * (lenK m 1).toNat) (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 := hq (a := 10) (b :=
    13) (by decide) (by decide)
  have gb2 : Apart (baseK m 2) (8 * (lenK m 2).toNat) (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 := hq (a := 11) (b :=
    13) (by decide) (by decide)
  have cP : Apart (gpOf m) 24 (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 := hq (a := 8) (b := 12) (by decide) (by
    decide)
  have gP : Apart (gpOf m) 24 (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 := hq (a := 8) (b := 13) (by decide) (by
    decide)
  have cG : Apart (cellA m (idxOf (BitVec.ofNat 64 c) j)) 24 (gElemA m (idxOf (BitVec.ofNat 64 c) j)) 8 := hq (a :=
    12) (b := 13) (by decide) (by decide)
  have pb0 : Apart (gpOf m) 24 (baseK m 0) (8 * (lenK m 0).toNat) := fixAp hpre (i := 8) (j := 9) (by decide) (by
    decide)
  have pb1 : Apart (gpOf m) 24 (baseK m 1) (8 * (lenK m 1).toNat) := fixAp hpre (i := 8) (j := 10) (by decide) (by
    decide)
  have pb2 : Apart (gpOf m) 24 (baseK m 2) (8 * (lenK m 2).toNat) := fixAp hpre (i := 8) (j := 11) (by decide) (by
    decide)
  let E := Env.ofMachine st.data [(cellA m (idxOf (BitVec.ofNat 64 c) j), 24), (gpOf m, 24),
    (gElemA m (idxOf (BitVec.ofNat 64 c) j), 8), ((cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)),
      8), ((cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8), ((cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat
        64 (8 * j)), 8)]
    (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨mC.1.of_kept hkd, mC.2⟩, ⟨hF.kGp.1.of_kept hkd, hF.kGp.2⟩, ⟨mG.1.of_kept hkd, mG.2⟩,
      ⟨e0.1.of_kept hkd, e0.2⟩, ⟨e1.1.of_kept hkd, e1.2⟩, ⟨e2.1.of_kept hkd, e2.2⟩, trivial⟩ ?_
    refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (List.pairwise_singleton _ _)))))
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    · exact ⟨cP.symm, cG, eAp hpre hv (by decide) cb0.symm mC.2 (by decide),
        eAp hpre hv (by decide) cb1.symm mC.2 (by decide), eAp hpre hv (by decide) cb2.symm mC.2 (by decide)⟩
    · exact ⟨gP, eAp hpre hv (by decide) pb0 hF.kGp.2 (by decide), eAp hpre hv (by decide) pb1 hF.kGp.2 (by decide),
        eAp hpre hv (by decide) pb2 hF.kGp.2 (by decide)⟩
    · exact ⟨eAp hpre hv (by decide) gb0.symm mG.2 (by decide), eAp hpre hv (by decide) gb1.symm mG.2 (by decide),
        eAp hpre hv (by decide) gb2.symm mG.2 (by decide)⟩
    · exact ⟨eAp2 hpre hv (by decide) (by decide) (by decide), eAp2 hpre hv (by decide) (by decide) (by decide)⟩
    · exact eAp2 hpre hv (by decide) (by decide) (by decide)
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a => BitVec.add_zero a
  have kC : ∀ o, o + 8 ≤ 24 → word st.data.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 o) =
      word m.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 o) := fun o ho =>
    keepW hpre hH.fix.fr cB cb0 cb1 cb2 mC.2 ho
  have hlP8 : E.load 1 8 8 = gpPtr m := by
    have h := keepI hpre hH.fix (i := 8) (by decide) (by decide) (o := 8) (by decide : 8 + 8 ≤ 24)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 1) rfl (hF.kGp.1.of_kept hkd) (by decide)).trans h
  have hlP16 : E.load 1 16 8 = gpLen m := by
    have h := keepI hpre hH.fix (i := 8) (by decide) (by decide) (o := 16) (by decide : 16 + 8 ≤ 24)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 1) rfl (hF.kGp.1.of_kept hkd) (by decide)).trans h
  have hlC16 : E.load 0 16 4 = cntOf m (idxOf (BitVec.ofNat 64 c) j) :=
    (load_eqN (r := 0) (n := 24) rfl (mC.1.of_kept hkd) (by decide)).trans
      (hH.fix.fr.wordN fun t ht => frmMiss hpre cB cb0 cb1 cb2 mC.2 (by decide : 16 + 4 ≤ 24) ht)
  have hlC0 : E.load 0 0 8 = word m.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j)) := by
    rw [load_eq (r := 0) (n := 24) rfl (mC.1.of_kept hkd) (by decide), kC 0 (by decide), z0]
  have hlC8 : E.load 0 8 8 = word m.dmem (cellA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 8) := by
    rw [load_eq (r := 0) (n := 24) rfl (mC.1.of_kept hkd) (by decide), kC 8 (by decide)]
  have hlG0 : E.load 2 0 8 = word m.dmem (gElemA m (idxOf (BitVec.ofNat 64 c) j)) := by
    rw [load_eq (r := 2) (n := 8) rfl (mG.1.of_kept hkd) (by decide),
      keepW hpre hH.fix.fr gB gb0 gb1 gb2 mG.2 (o := 0) (by decide), z0]
  have hm : Match E SJ2 st.data := by
    have h0 : Match E (init [24, 24, 8, 8, 8, 8] []) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine (((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .r13 = _
      rw [hA.r13, Env.base_eq (b := cellA m (idxOf (BitVec.ofNat 64 c) j)) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
    · show st.data.regs.get64 .r15 = _
      rw [hH.jr.r15, Env.base_eq (b := gpOf m) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .mul .W64 (E.load 0 16 4) (BitVec.ofNat 64 8)) = _
      rw [hlP8, hlC16, Env.base_eq (b := gElemA m (idxOf (BitVec.ofNat 64 c) j)) (n := 8) rfl]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      simp only [BinOp.apply, low_W64, ext_W64]
      rfl
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r9) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 8)) = _
      rw [hH.jr.r9, hH.jr.r12, Env.base_eq (b := (cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j))) (n := 8) rfl]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [j8]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r10) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 8)) = _
      rw [hH.jr.r10, hH.jr.r12,
        Env.base_eq (b := (cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j))) (n := 8) rfl]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [j8]
    · show BinOp.apply .add .W64 (st.data.regs.get64 .r11) (BinOp.apply .mul .W64 (st.data.regs.get64 .r12)
        (BitVec.ofNat 64 8)) = _
      rw [hH.jr.r11, hH.jr.r12,
        Env.base_eq (b := (cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j))) (n := 8) rfl]
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [j8]
  have h12v : (Sym.bin .add .W64 (.reg .r12) (.lit 1)).eval E = BitVec.ofNat 64 (j + 1) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1) = _
    rw [hH.jr.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  have hok := wJ2_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hk2, h12⟩, h3⟩, h4⟩, h5⟩, hww⟩, hreg⟩ := hok
  have hml := (mlen m (BitVec.ofNat 64 c)).isLt
  have hjl := hH.jlt
  -- what both exits share: the writes, the kept registers and frame
  have post : ∀ st' : MachineState, Match E wJ2.S1 st'.data →
      W m st'.data.dmem c j ∧ SameOutside st.data.dmem st'.data.dmem (C3 m c j) ∧
        (∀ r ∈ colR, st'.data.regs.get64 r = st.data.regs.get64 r) ∧
        st'.data.regs.get64 .r12 = BitVec.ofNat 64 (j + 1) := by
    intro st' hm'
    have hw : ∀ r b, E.regions[r]? = some (b, 8) → 3 ≤ r → r < 6 →
        word st'.data.dmem b = (loadSym wJ2.S1.mem r 0 8).eval E := fun r b hb h3 h6 => by
      have h := hm'.word hwf (r := r) (o := 0) (sz := 8) (by
        rw [hreg]; rcases (show r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl <;> rfl) hb (by decide)
      rwa [z0] at h
    refine ⟨fun kk hkk => ?_, (hm'.sameOutside_within hwf hww).mono fun q ⟨p, hp, b, sz, hb, hb1, hb2⟩ => ?_,
      keepRegs hm' hk2, (hm'.regs .r12 _ h12).trans h12v⟩
    · rcases (show kk = 0 ∨ kk = 1 ∨ kk = 2 by omega) with rfl | rfl | rfl
      · rw [hw 3 _ rfl (by decide) (by decide), h3]
        exact hlC0.trans (by simp [val])
      · rw [hw 4 _ rfl (by decide) (by decide), h4]
        exact hlC8.trans (by simp [val])
      · rw [hw 5 _ rfl (by decide) (by decide), h5]
        exact hlG0.trans (by simp [val])
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · rw [show E.regions[3]? = some ((cptr m 0 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8) from rfl,
        Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inl ((inRange_iff e0.2).mpr ⟨by omega, by omega⟩)
      · rw [show E.regions[4]? = some ((cptr m 1 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8) from rfl,
        Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inl ((inRange_iff e1.2).mpr ⟨by omega, by omega⟩))
      · rw [show E.regions[5]? = some ((cptr m 2 (BitVec.ofNat 64 c) + BitVec.ofNat 64 (8 * j)), 8) from rfl,
        Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        exact .inr (.inr ((inRange_iff e2.2).mpr ⟨by omega, by omega⟩))
  refine walk_thenW hp wJ2 hwf (by walk_ret) (allWithin_cov wJ2 wJ2_w (covJ2 hpre hv rfl rfl rfl)) hA.pc hm ⟨fun _ ⟨_,
    hc, _⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_), trivial⟩
  · exfalso
    have h : (SBool.or (SBool.cmp .ult .W64 (.load 1 16 8) (.load 0 16 4))
      (SBool.cmp .eq .W64 (.load 1 16 8) (.load 0 16 4))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64] at h
    rw [show (Sym.load 1 16 8).eval E = E.load 1 16 8 from rfl, show (Sym.load 0 16 4).eval E = E.load 0 16 4 from rfl,
      hlP16, hlC16, ult_eq] at h
    have hc' := hrd.cnt
    rw [BitVec.lt_def] at hc'
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | h
    · rw [BitVec.lt_def] at h
      omega
    · rw [h] at hc'
      omega
  · obtain ⟨hW, hf, hkr, h12'⟩ := post st' hm'
    have hne : mlen m (BitVec.ofNat 64 c) ≠ BitVec.ofNat 64 (j + 1) := by
      have h : (SBool.not (SBool.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.reg .r12) (.lit 1)))).eval E = true := hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64] at h
      rw [show (Sym.reg .r8).eval E = mlen m (BitVec.ofNat 64 c) from hH.jr.r8, h12v] at h
      simpa using h
    have hlt1 : j + 1 < (mlen m (BitVec.ofNat 64 c)).toNat := by
      have : (mlen m (BitVec.ofNat 64 c)).toNat ≠ j + 1 := fun h => hne (BitVec.eq_of_toNat_eq (by
        rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]))
      omega
    exact ⟨hpc', hH.ge, hH.lt, hH.lo, hH.hi, hlt1, crMove hH.regs hkr fun o ho => hf.word (c3B hpre hv ho),
      jrMove hH.jr hkr h12', fix_col hpre hv hH.fix hf (hm'.kept hwf) hm'.df, done_col hpre hv hf hW hH.done⟩
  · obtain ⟨hW, hf, hkr, -⟩ := post st' hm'
    have heq : (mlen m (BitVec.ofNat 64 c)).toNat = j + 1 := by
      have h : (SBool.not (SBool.cmp .eq .W64 (.reg .r8) (.bin .add .W64 (.reg .r12) (.lit 1)))).eval E = false :=
        hc.1
      simp only [SBool.eval, CmpOp.apply, low_W64] at h
      rw [show (Sym.reg .r8).eval E = mlen m (BitVec.ofNat 64 c) from hH.jr.r8, h12v] at h
      have h' : mlen m (BitVec.ofNat 64 c) = BitVec.ofNat 64 (j + 1) := by simpa using h
      rw [h', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨hpc', hH.ge, hH.lt, hH.lo, hH.hi, crMove hH.regs hkr fun o ho => hf.word (c3B hpre hv ho),
      fix_col hpre hv hH.fix hf (hm'.kept hwf) hm'.df, done_end (by rw [heq]; exact done_col hpre hv hf hW hH.done)⟩

/-! ## The task -/

/-- **The task**: every column of the range written. -/
theorem specW {k : Nat} (hp : Placed code k) (hblk : SpecW (Labels.label blkL) Block.Pre Block.Wt Block.Post) :
    SpecW (Host.addrOf k) Pre Wt Post := by
  intro m hpre
  refine Eventually.bindW (entryW hp hpre) fun st h => ?_
  rcases h with hR | hT
  · exact .done _ hR
  have hX : ∀ i, i < eOf m → (eOf m - i) * 2 ^ 140 = (eOf m - (i + 1)) * 2 ^ 140 + 2 ^ 140 := fun i hi => by
    rw [show eOf m - i = (eOf m - (i + 1)) + 1 by omega, Nat.succ_mul]
  have hY : ∀ h c : Nat, c < h → (h - c) * 2 ^ 66 = (h - (c + 1)) * 2 ^ 66 + 2 ^ 66 := fun h c hc => by
    rw [show h - c = (h - (c + 1)) + 1 by omega, Nat.succ_mul]
  have hB : ∀ h c : Nat, h < 2 ^ 64 → (h - c) * 2 ^ 66 + 2 ^ 66 ≤ 2 ^ 130 := fun h c hh => by
    rw [← Nat.succ_mul, show (2 : Nat) ^ 130 = 2 ^ 64 * 2 ^ 66 by rw [← Nat.pow_add]]
    exact Nat.mul_le_mul_right _ (by omega)
  have p64 : 0 < (2 : Nat) ^ 64 := Nat.two_pow_pos 64
  have p65 : (2 : Nat) ^ 65 = 2 * 2 ^ 64 := by rw [Nat.pow_succ, Nat.mul_comm]
  have p66 : (2 : Nat) ^ 66 = 2 * 2 ^ 65 := by rw [Nat.pow_succ, Nat.mul_comm]
  have p139 : (2 : Nat) ^ 130 < 2 ^ 139 := Nat.pow_lt_pow_right (by decide) (by decide)
  have p140 : (2 : Nat) ^ 140 = 2 * 2 ^ 139 := by rw [Nat.pow_succ, Nat.mul_comm]
  refine Sym.loop (tr := wstep (Wt m)) (Q := Ret m)
    (fun n st => (∃ i, n = (eOf m - i) * 2 ^ 140 + 2 ^ 139 ∧ T k m i st) ∨
      (∃ i c, n = (eOf m - i) * 2 ^ 140 + ((hiOf m i).toNat - c) * 2 ^ 66 + 2 ^ 65 + 1 ∧ C k m i c st) ∨
      (∃ i c j, n = (eOf m - i) * 2 ^ 140 + ((hiOf m i).toNat - c) * 2 ^ 66 + 2 ^ 65 - j ∧ J k m i c j st) ∨
      (∃ i c, n = (eOf m - i) * 2 ^ 140 + ((hiOf m i).toNat - c) * 2 ^ 66 + 1 ∧ E115 k m i c st) ∨
      (∃ i, n = (eOf m - i) * 2 ^ 140 ∧ E120 k m i st)) (fun n st hI => ?_) (.inl ⟨sOf m, rfl, hT⟩)
  rcases hI with ⟨i, rfl, hT⟩ | ⟨i, c, rfl, hC⟩ | ⟨i, c, j, rfl, hJ⟩ | ⟨i, c, rfl, hE⟩ | ⟨i, rfl, hE⟩
  · have hh := hB (hiOf m i).toNat (loOf m i).toNat (hiOf m i).isLt
    exact Eventually.bindW (toBlkW hp hpre st hT) fun st2 hA =>
      call_leafW (env := Env.ofMachine st2.data [] (fun _ => 0) 0) (k := k) (i := 26) ⟨hA.pc, hA.ret⟩ hblk
        (blkPre hpre hA) (fun _ h => h.elim) fun st3 hpc3 hsp3 hQ =>
        Eventually.monoW (postBlkW hp hpre st3 (a26_of hA hpc3 hsp3 hQ)) fun st4 h4 => by
          rcases h4 with hC | hE
          · exact .inr ⟨_, by omega, .inr (.inl ⟨i, _, rfl, hC⟩)⟩
          · exact .inr ⟨_, by omega, .inr (.inr (.inr (.inr ⟨i, rfl, hE⟩)))⟩
  · exact Eventually.monoW (chunkW hp hpre st hC) fun st2 h2 => by
      rcases h2 with hJ | hE
      · exact .inr ⟨_, by omega, .inr (.inr (.inl ⟨i, c, 0, rfl, hJ⟩))⟩
      · exact .inr ⟨_, by omega, .inr (.inr (.inr (.inl ⟨i, c, rfl, hE⟩)))⟩
  · have hj := hJ.jlt
    have hml := (mlen m (BitVec.ofNat 64 c)).isLt
    have key : ∀ st2, (At92 k m i c j st2 ∨ At101 k m i c j st2) →
        Eventually (wstep (Wt m)) (fun st' => J k m i c (j + 1) st' ∨ E115 k m i c st') st2 := fun st2 h2 => by
      rcases h2 with h92 | h101
      · exact Eventually.bindW (col1W hp hpre st2 h92) fun st3 h3 => col2W hp hpre st3 h3
      · exact col2W hp hpre st2 h101
    exact Eventually.monoW (Eventually.bindW (col0W hp hpre st hJ) key) fun st2 h2 => by
      rcases h2 with hJ' | hE
      · exact .inr ⟨_, by omega, .inr (.inr (.inl ⟨i, c, j + 1, rfl, hJ'⟩))⟩
      · exact .inr ⟨_, by omega, .inr (.inr (.inr (.inl ⟨i, c, rfl, hE⟩)))⟩
  · have hy := hY (hiOf m i).toNat c hE.hi
    exact Eventually.monoW (chunkEndW hp st hE) fun st2 h2 => by
      rcases h2 with hC | hE'
      · exact .inr ⟨_, by omega, .inr (.inl ⟨i, c + 1, rfl, hC⟩)⟩
      · exact .inr ⟨_, by omega, .inr (.inr (.inr (.inr ⟨i, rfl, hE'⟩)))⟩
  · have hx := hX i hE.lt
    exact Eventually.monoW (taskEndW hp hpre st hE) fun st2 h2 => by
      rcases h2 with hT' | hR
      · exact .inr ⟨_, by omega, .inl ⟨i + 1, rfl, hT'⟩⟩
      · exact .inl hR

end

end

end X86.Pilot.CellsTask
