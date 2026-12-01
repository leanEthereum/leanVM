module

public import X86.Cfg.SpecWCells

/-!
# `layout::build`'s memory columns' pool task, every step's writes confined: the chunk head, a column's page
-/

namespace X86.Pilot.CellsTask

open X86.Sym X86.Code.F.New_call_f0940e8a

@[expose] public section

section
variable [XHostV]

/-- **The chunk head**: the chunks' views; the column head at its first column, or the chunk's end. -/
theorem chunkW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c : Nat} (st : MachineState)
    (hH : C k m i c st) : Eventually (wstep (Wt m)) (fun st' => J k m i c 0 st' ∨ E115 k m i c st') st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have k0 := hF.kB.2
  have hal := hpre.al
  have hkLo := hpre.kLo
  let E := Env.ofMachine st.data [(B m, 192), (dBOf m, 96), (capOf m, 16)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kB.1.of_kept hkd, hF.kB.2⟩, ⟨hF.kD.1.of_kept hkd, hF.kD.2⟩,
    ⟨hF.kCap.1.of_kept hkd, hF.kCap.2⟩, trivial⟩ (by simp [E, hF.bD, hF.bCap, hF.dCap])
  have hl0 : ∀ o, o + 8 ≤ 192 → E.load 0 o 8 = word st.data.dmem (B m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl (hF.kB.1.of_kept hkd) ho
  have hl1 : ∀ o, o + 8 ≤ 96 → E.load 1 o 8 = word m.dmem (dBOf m + BitVec.ofNat 64 o) := fun o ho => by
    have h := keepI hpre hH.fix (i := 5) (by decide) (by decide) (o := o) ho
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 1) rfl (hF.kD.1.of_kept hkd) ho).trans h
  have hl2 : ∀ o, o + 8 ≤ 16 → E.load 2 o 8 = word m.dmem (capOf m + BitVec.ofNat 64 o) := fun o ho => by
    have h := keepI hpre hH.fix (i := 6) (by decide) (by decide) (o := o) ho
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 2) rfl (hF.kCap.1.of_kept hkd) ho).trans h
  have hdA : ∀ k' o, dA m k' + BitVec.ofNat 64 o = dBOf m + BitVec.ofNat 64 (32 * k' + o) := fun k' o => by
    unfold dA
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hDV : DV m E := ⟨fun k' hk' => (hl1 _ (by omega)).trans rfl,
    fun k' hk' => (hl1 _ (by omega)).trans (by rw [← hdA]; rfl), fun k' hk' => (hl1 _ (by omega)).trans
      (by rw [← hdA]; rfl), fun k' hk' => (hl1 _ (by omega)).trans (by rw [← hdA]; rfl)⟩
  have hax : E.regs .rax = BitVec.ofNat 64 c := hH.regs.rax
  have hm : Match E SC st.data := by
    have h0 : Match E (init [192, 96, 16] [(.rsp, .ptr 0 16)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hH.regs.rsp.trans (eval_ptr rfl 16).symm, trivial⟩ trivial trivial
        trivial
    have hdS : dS.eval E = dBOf m := (hl0 56 (by decide)).trans hH.regs.s56
    refine ((((h0.withAlias ?_).withAlias ?_).withAlias ?_).withAlias ?_).withAlign ?_
    · rw [hdS, Env.base_eq (b := dBOf m) (n := 96) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (dS.eval E) = _
      rw [hdS, Env.base_eq (b := dBOf m) (n := 96) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [BitVec.add_comm]
      rfl
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 32) (BinOp.apply .add .W64 (BitVec.ofNat 64 32) (dS.eval E)) = _
      rw [hdS, Env.base_eq (b := dBOf m) (n := 96) rfl]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.add_assoc, BitVec.add_comm]
      rfl
    · show st.data.regs.get64 .rsi = _
      rw [hH.regs.rsi, Env.base_eq (b := capOf m) (n := 16) rfl]
      exact (BitVec.add_zero _).symm
    · rw [Env.base_eq (b := B m) (n := 192) rfl]
      have := b_nat hkLo
      show (B m).toNat % 16 = 0
      omega
  have hok := c_ok
  unfold cOk at hok
  split at hok
  next lv hlv =>
    have hall := List.all_eq_true.mp hok
    have hstop : ∀ lf ∈ lv, lf.stop = .at 85 ∨ lf.stop = .at 115 := fun lf hlf => by
      have h := hall lf hlf
      simp only [cLeafOk, Bool.and_eq_true, List.any_eq_true] at h
      obtain ⟨-, b, -, hB⟩ := h
      simp only [cLeafB, Bool.and_eq_true] at hB
      obtain ⟨-, hB⟩ := hB
      by_cases h85 : (lf.stop == .at 85) = true
      · exact .inl (beq_iff_eq.mp h85)
      · simp only [h85, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hB
        exact .inr hB.1
    refine walk_casesW hp hlv hwf (fun lf hlf => ?_) (fun lf hlf => written_cov (cww (hall lf hlf)) (covB hpre rfl (by
      decide))) hH.pc hm fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
    · rcases hstop lf hlf with h | h <;> rw [h] <;> trivial
    have h := hall lf hlf
    simp only [cLeafOk, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hk4, hsp⟩, hww⟩, hr⟩, hany⟩ := h
    simp only [keepR, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk4
    obtain ⟨hka, hkd', hks, hki⟩ := hk4
    rw [beq_iff_eq] at hsp
    obtain ⟨b, -, hB⟩ := List.any_eq_true.mp hany
    simp only [cLeafB, Bool.and_eq_true, List.contains_iff_mem] at hB
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hd0, hd1⟩, hd2⟩, sp0⟩, sl0⟩, sp1⟩, sl1⟩, sp2⟩, sl2⟩, hrest⟩ := hB
    have hb : ∀ k' < 3, ∀ bk : Bool, (descC k', !bk) ∈ lf.conds → bk = decide (BitVec.ofNat 64 c < cntK m k') :=
      fun k' hk' bk hm => by
        have h1 := CondsOk.of_mem hc hm
        rw [desc_eval hDV hax hk'] at h1
        exact Bool.not_inj h1.symm
    have hb0 := hb 0 (by decide) _ hd0
    have hb1 := hb 1 (by decide) _ hd1
    have hb2 := hb 2 (by decide) _ hd2
    have hf : SameOutside st.data.dmem st'.data.dmem (SW m) :=
      (hm'.sameOutside_within hwf hww).mono (inSW (by decide) rfl k0)
    have hf64 := hm'.sameOutside_range hwf hww (r := 0) (sz := 192) (lo := 64) (hi := 136) rfl (k0.mono (by decide))
      (by decide)
    have k1 := k0
    unfold NoWrap at k1
    have hcr : CR m i c st'.data := ⟨(hm'.regs .rax _ hka).trans hH.regs.rax, (hm'.regs .rdx _ hkd').trans hH.regs.rdx,
      (hm'.regs .rdi _ hki).trans hH.regs.rdi, (hm'.regs .rsi _ hks).trans hH.regs.rsi,
      (hm'.regs .rsp _ hsp).trans (eval_ptr rfl 16), by rw [hf64.word fun j hj => by range_omega]; exact hH.regs.s48,
      by rw [hf64.word fun j hj => by range_omega]; exact hH.regs.s56⟩
    have hfix := fix_sw hpre hH.fix hf (hm'.kept hwf) hm'.df
    by_cases h85 : (lf.stop == .at 85) = true
    · simp only [h85, ↓reduceIte] at hrest
      rw [beq_iff_eq.mp h85] at hpc'
      refine .done _ (.inl ?_)
      simp only [Bool.and_eq_true, regsAre, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq,
        List.contains_iff_mem] at hrest
      obtain ⟨htc, h8, h9, h10, h11, h12, hbp, h15⟩ := hrest
      have ht := CondsOk.of_mem hc htc
      rw [testC_eval hDV hax hb0 hb1 hb2] at ht
      have hne : mlen m (BitVec.ofNat 64 c) ≠ 0 := by simpa using ht
      refine ⟨hpc', hH.ge, hH.lt, hH.lo, hH.hi, ?_, hcr, ⟨(hm'.regs .r8 _ h8).trans (mlenT_eval hDV hax hb0 hb1 hb2),
        (hm'.regs .r9 _ h9).trans (ptrT_eval hDV hax (by decide) hb0),
        (hm'.regs .r10 _ h10).trans (ptrT_eval hDV hax (by decide) hb1),
        (hm'.regs .r11 _ h11).trans (ptrT_eval hDV hax (by decide) hb2), (hm'.regs .r12 _ h12).trans rfl,
        (hm'.regs .rbp _ hbp).trans ((hl2 0 (by decide)).trans (by rw [BitVec.add_zero]; rfl)),
        (hm'.regs .r15 _ h15).trans (hl2 8 (by decide))⟩, hfix, done_sw hpre hf hH.done⟩
      rcases Nat.eq_zero_or_pos (mlen m (BitVec.ofNat 64 c)).toNat with h | h
      · exact absurd (BitVec.eq_of_toNat_eq h) hne
      · exact h
    · refine .done _ (.inr ?_)
      simp only [h85, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        List.contains_iff_mem] at hrest
      obtain ⟨h115, hz⟩ := hrest
      rw [h115] at hpc'
      have h0 : (mlen m (BitVec.ofNat 64 c)).toNat = 0 := by
        rcases hz with htc | hl
        · have ht := CondsOk.of_mem hc htc
          rw [testC_eval hDV hax hb0 hb1 hb2] at ht
          rw [of_decide_eq_true ht]
          rfl
        · have := mlenT_eval hDV hax hb0 hb1 hb2
          rw [hl] at this
          rw [← this]
          rfl
      exact ⟨hpc', hH.ge, hH.lt, hH.lo, hH.hi, hcr, hfix, done_sw hpre hf (done_mlen0 hH.done h0)⟩
  next => exact absurd hok Bool.false_ne_true

/-! ## A column -/

/-- **The page test**: the page branch, or the cell at the unwritten static. -/
theorem col0W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c j : Nat} (st : MachineState)
    (hH : J k m i c j st) :
    Eventually (wstep (Wt m)) (fun st' => At92 k m i c j st' ∨ At101 k m i c j st') st := by
  have hF := ff hpre
  have hkd := hH.fix.kept
  have hrd := hpre.rd i c j (vldJ hH)
  let E := Env.ofMachine st.data [(memOf m, 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kMem.1.of_kept hkd, hF.kMem.2⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SJ0 st.data := by
    have h0 : Match E (init [24] []) st.data := match_ofMachine ⟨rfl, trivial⟩ trivial trivial trivial trivial
    refine h0.withAlias ?_
    show st.data.regs.get64 .rbp = _
    rw [hH.jr.rbp, Env.base_eq (b := memOf m) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  have hnp : E.load 0 16 8 = npOf m := by
    have h := keepI hpre hH.fix (i := 7) (by decide) (by decide) (o := 16) (by decide : 16 + 8 ≤ 24)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 0) rfl (hF.kMem.1.of_kept hkd) (by decide)).trans h
  have hx : xS.eval E = idxOf (BitVec.ofNat 64 c) j := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (st.data.regs.get64 .r12) = _
    rw [hH.regs.rdi, hH.jr.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  have hps : pS.eval E = idxOf (BitVec.ofNat 64 c) j >>> 16 := by
    show BinOp.apply .shr .W64 (xS.eval E) (BitVec.ofNat 64 16) = _
    rw [hx, shr16]
  have hok := wJ0_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hk0, hrg⟩, hm0⟩ := hok
  simp only [regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hrg
  rw [beq_iff_eq] at hm0
  obtain ⟨h13, h14, hbx⟩ := hrg
  have hcond : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 pS (.load 0 16 8))).eval E = b →
      (b = true ↔ ¬idxOf (BitVec.ofNat 64 c) j >>> 16 < npOf m) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64] at hb
    rw [← hb, hps, show (Sym.load 0 16 8).eval E = E.load 0 16 8 from rfl, hnp, ult_eq]
    simp
  refine walk_thenW hp wJ0 hwf (by walk_ret) (allWithin_cov wJ0 wJ0_w nofun) hH.pc hm ⟨fun st' ⟨hm', hc,
    hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · have hno := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    refine ⟨hpc', jMove hH hd hm'.df (keepRegs hm' hk0), ?_⟩
    rw [hm'.regs .r13 _ h13]
    show UnOp.apply .trunc .W32 zA = _
    have hz := hrd.z32 hno
    unfold cellA
    simp only [hno, ↓reduceIte]
    apply BitVec.eq_of_toNat_eq
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega
  · have hin : idxOf (BitVec.ofNat 64 c) j >>> 16 < npOf m := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff, Decidable.not_not] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm0
    exact ⟨hpc', jMove hH hd hm'.df (keepRegs hm' hk0), (hm'.regs .r14 _ h14).trans hx,
      (hm'.regs .rbx _ hbx).trans hps, hin⟩

/-- **The page**: its cells' bound (the trap refuted), the cell's address. -/
theorem col1W {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i c j : Nat} (st : MachineState)
    (hA : At92 k m i c j st) : Eventually (wstep (Wt m)) (At101 k m i c j) st := by
  have hH := hA.hJ
  have hF := ff hpre
  have hkd := hH.fix.kept
  have hrd := hpre.rd i c j (vldJ hH)
  obtain ⟨hpw, hpm, hoff⟩ := hrd.pg hA.plt
  have hpa : ∀ {a b : Nat} (hab : a < b) (hb : b < 13),
      Ap ((fixL m ++ [(pageA m (idxOf (BitVec.ofNat 64 c) j), 24)])[a]'(by simp [fixL]; omega))
        ((fixL m ++ [(pageA m (idxOf (BitVec.ofNat 64 c) j), 24)])[b]'(by simp [fixL]; omega)) :=
    fun hab hb => pwg hpw hab (by simp [fixL]; omega)
  have hmp : Apart (memOf m) 24 (pageA m (idxOf (BitVec.ofNat 64 c) j)) 24 := hpa (a := 7) (b := 12) (by decide) (by
    decide)
  have hpW : ∀ o, o + 8 ≤ 24 → word st.data.dmem (pageA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 o) =
      word m.dmem (pageA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 o) := fun o ho =>
    keepW hpre hH.fix.fr (hpa (a := 0) (b := 12) (by decide) (by decide)) (hpa (a := 9) (b := 12) (by decide) (by
      decide))
      (hpa (a := 10) (b := 12) (by decide) (by decide)) (hpa (a := 11) (b := 12) (by decide) (by decide)) hpm.2 ho
  let E := Env.ofMachine st.data [(memOf m, 24), (pageA m (idxOf (BitVec.ofNat 64 c) j), 24)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hF.kMem.1.of_kept hkd, hF.kMem.2⟩, ⟨hpm.1.of_kept hkd, hpm.2⟩, trivial⟩
    (by simp [E, hmp])
  have hl8 : E.load 0 8 8 = pagesOf m := by
    have h := keepI hpre hH.fix (i := 7) (by decide) (by decide) (o := 8) (by decide : 8 + 8 ≤ 24)
    simp only [fixL, List.getElem_cons_succ, List.getElem_cons_zero] at h
    exact (load_eq (r := 0) rfl (hF.kMem.1.of_kept hkd) (by decide)).trans h
  have hm : Match E SJ1 st.data := by
    have h0 : Match E (init [24, 24] []) st.data := match_ofMachine ⟨rfl, rfl, trivial⟩ trivial trivial trivial trivial
    refine (h0.withAlias ?_).withAlias ?_
    · show st.data.regs.get64 .rbp = _
      rw [hH.jr.rbp, Env.base_eq (b := memOf m) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
    · show BinOp.apply .add .W64 (E.load 0 8 8) (BinOp.apply .shl .W64 (BinOp.apply .add .W64
        (st.data.regs.get64 .rbx) (BinOp.apply .mul .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 2)))
        (BitVec.ofNat 64 3)) = _
      rw [pg_eq, hl8, hA.rbx, Env.base_eq (b := pageA m (idxOf (BitVec.ofNat 64 c) j)) (n := 24) rfl]
      exact (BitVec.add_zero _).symm
  have hzx : zxS.eval E = offOf (idxOf (BitVec.ofNat 64 c) j) := by
    show UnOp.apply (.zext .W16) .W32 (st.data.regs.get64 .r14) = _
    rw [hA.r14, zx_off]
  have hl16 : E.load 1 16 8 = word m.dmem (pageA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 16) :=
    (load_eq (r := 1) (n := 24) rfl (hpm.1.of_kept hkd) (by decide)).trans (hpW 16 (by decide))
  have hl8' : E.load 1 8 8 = word m.dmem (pageA m (idxOf (BitVec.ofNat 64 c) j) + BitVec.ofNat 64 8) :=
    (load_eq (r := 1) (n := 24) rfl (hpm.1.of_kept hkd) (by decide)).trans (hpW 8 (by decide))
  have hok := wJ1_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨hk1, h13⟩, hm1⟩ := hok
  refine walk_thenW hp wJ1 hwf (by walk_ret) (allWithin_cov wJ1 wJ1_w nofun) hA.pc hm ⟨fun _ ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  · exfalso
    have h : (SBool.not (SBool.cmp .ult .W64 zxS (.load 1 16 8))).eval E = true := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64] at h
    rw [hzx, show (Sym.load 1 16 8).eval E = E.load 1 16 8 from rfl, hl16, ult_eq] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    exact h hoff
  · have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hm1
    refine ⟨hpc', jMove hH hd hm'.df (keepRegs hm' hk1), ?_⟩
    rw [hm'.regs .r13 _ h13]
    show BinOp.apply .add .W64 (E.load 1 8 8) (BinOp.apply .shl .W32 (BinOp.apply .add .W64 (zxS.eval E)
      (BinOp.apply .mul .W64 (zxS.eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) = _
    rw [hzx, cell_eq _ _ (off_lt _), hl8']
    unfold cellA
    simp only [hA.plt, ↓reduceIte]

/-! ## The cell: the column written -/

end

end

end X86.Pilot.CellsTask
