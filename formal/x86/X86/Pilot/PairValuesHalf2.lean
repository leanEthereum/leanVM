module

public import X86.Pilot.PairValuesHalf

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): past a round's halves, and `s135`

`half_end`: back from the second half's `map_sums`, through the cut at 139, the next round (67) or past the last
`Summand::pair` over the rows' halves and the tail. `s135`: the walk after a `map_sums`, the half's flag picking the
second `map_sums` or 139; the slice checks' traps refuted from `rows.len >= 2 BITS`.
-/

namespace X86.Pilot.PairValuesHalf2

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore X86.Pilot.PairValuesTurn
open X86.Pilot.PairValuesRoundKit X86.Pilot.PairValuesEntryDefs X86.Pilot.PairValuesChunk X86.Pilot.PairValuesHalf

@[expose] public section

variable [XHost]

theorem half_end {k : Nat} (hp : Placed code k)
    (hpr : Spec (Labels.label pairL) (fun d => PairModel.Pre d ∧ PairSteps.Apt d) PairModel.Post)
    {m : MachineData} (hpre : Pre m) {jj : Nat} {st : MachineState} (hB : B135 k m jj 1 st) {st' : MachineState}
    (hm' : Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) w135.S3
      st'.data)
    (hwf : (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec).WF)
    (hpc' : st'.pc = Host.addrOf (k + 139)) :
    Eventually (stepX) (fun st3 => C67 k m (jj + 1) st3 ∨ C261 k m st3) st' := by
  ok_split w135_ok with hsp hkp hbx hdi hsi hdx hcx h8 h9 h15 hww hrg s3sp s3bx s3kp s3mem
  have hb := hB.base
  have wr := hB.wr
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  have hw := wr.ww.ww
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  have hj := wr.lt
  have hd1 : st'.data.dmem = st.data.dmem := hm'.dmem_eq hwf s3mem
  have r13' : st'.data.regs.get64 .r13 = m.regs.get64 .r9 := (X86.Cfg.reg_all hm' s3kp (by simp)).trans hB.r13
  have r14' : st'.data.regs.get64 .r14 = BitVec.ofNat 64 (64 * jj + 64) :=
    (X86.Cfg.reg_all hm' s3kp (by simp)).trans hB.r14
  have rbp' : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp := X86.Cfg.reg_all hm' s3kp (by simp)
  have hrsp' : rspOf st'.data = FB m := rsp_fb hm' rfl s3sp
  have hbx' : st'.data.regs.get64 .rbx = FB m + BitVec.ofNat 64 448 :=
    (X86.Cfg.reg_of hm' s3bx).trans ((eval_ptr rfl 480).trans (f0_ptr m 448))
  have hfw : ∀ o, fwd m st'.data.dmem o = fwd m st.data.dmem o := fun o => by unfold fwd; rw [hd1]
  have hk1 : Kept m.dmem st'.data.dmem := by rw [hd1]; exact hk
  obtain ⟨m1, n1⟩ := f0_map hpre hk1
  have hwf2 : (Env.ofMachine st'.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec).WF :=
    Env.wf_of ⟨⟨m1, n1⟩, trivial⟩ (List.pairwise_singleton _ _)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664)]) (ret := (Host.addrOf (k + 244)).toBitVec) hpre hrsp' rfl
  have hm0 : Match (Env.ofMachine st'.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec)
      (init [5664] [(.rbx, .ptr 0 480), (.rsp, .ptr 0 32)]) st'.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hbx'.trans ((f0_ptr m 448).symm.trans (eval_ptr rfl 480).symm), hr0, trivial⟩
      trivial trivial trivial
  have hm2 : Match (Env.ofMachine st'.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) S139
    st'.data := hm0.withAlign hal
  have hL : ∀ o, 32 + o + 8 ≤ 5664 → (Sym.load 0 (32 + o) 8).eval
      (Env.ofMachine st'.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) = fwd m st.data.dmem o :=
    fun o ho => (ld0 rfl m1 ho).trans (hfw o)
  have h96 : (Sym.load 0 96 8).eval
      (Env.ofMachine st'.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) =
      BitVec.ofNat 64 (24 - jj) := (hL 64 (by decide)).trans hB.c64
  ok_split w139_ok with a0sp a0bp a0bx a012 a0mem a1sp a1bp a1di a1si a1dx a1cx a18 a114 a1ww a1rg
  refine walk_then hp w139 hwf2 (by walk_ret) hpc' hm2 ⟨fun st3 ⟨hm3, hc, hpc3⟩ => .done _ (.inl ?_),
    fun st3 ⟨hm3, hc, hpc3⟩ => ?_, fun st3 ⟨_, hc, _⟩ => ?_, trivial⟩
  · -- the next round
    have hne : jj < 24 := by
      have h := hc.1
      dsimp only at h
      rw [neq_eval, h96] at h
      refine Nat.lt_of_le_of_ne (by omega) fun he => ?_
      subst he
      change (!decide (BitVec.ofNat 64 (24 - 24) = BitVec.ofNat 64 0)) = true at h
      simp at h
    have hd3 : st3.data.dmem = st'.data.dmem := hm3.dmem_eq hwf2 a0mem
    have fw3 : ∀ o, fwd m st3.data.dmem o = fwd m st.data.dmem o := fun o => by unfold fwd; rw [hd3, hd1]
    refine ⟨hpc3, Base.step hpre hb (SameOutside.of_eq (hd3.trans hd1) _) (rsp_fb hm3 rfl a0sp)
      ((X86.Cfg.reg_of hm3 a0bp).trans rbp') (fun p h => by rw [hd3, hd1]; exact h) (hm3.df.trans hm'.df) (fw3 0)
      (fw3 32), ⟨⟨hw, (fw3 8).trans wr.ww.c8, (fw3 16).trans wr.ww.c16, (fw3 24).trans wr.ww.c24⟩, by omega,
        (X86.Cfg.reg_of hm3 a0bx).trans ((eval_ptr rfl 480).trans (f0_ptr m 448)),
        (X86.Cfg.reg_of hm3 a012).trans (r14'.trans (congrArg (BitVec.ofNat 64) (by omega))),
        (fw3 128).trans wr.c128⟩, (fw3 64).trans (hB.c64.trans (congrArg (BitVec.ofNat 64) (by omega))),
      fun half hh x hx b hb' => ?_⟩
    rw [hd3, hd1]
    exact hB.rows half hh x (by
      simp only [Nat.not_lt_zero, ↓reduceIte, Nat.add_zero, show half < 1 + 1 by omega] at hx ⊢
      omega) b hb'
  · -- `Summand::pair`, then the tail
    have hj24 : jj = 24 := by
      have h := hc.2.1
      dsimp only at h
      rw [neq_eval, h96] at h
      simp only [Bool.not_eq_false', decide_eq_true_eq] at h
      have := ofNat_inj (a := 24 - jj) (b := 0) (by omega) (by decide) h
      omega
    subst hj24
    have hw3 := f0_same hpre hm3 hwf2 rfl a1ww (by decide)
    have hk' : Kept st.data.dmem st'.data.dmem := by rw [hd1]; exact fun _ h => h
    have hF : SameOutside st.data.dmem st3.data.dmem (Wf m) := by
      rw [← hd1]
      exact hw3.mono fun _ h => .inl h
    have hfix : Fix m st3 := Fix.step hpre hb.fix hF ((X86.Cfg.reg_of hm3 a1bp).trans rbp')
      (fun p h => hm3.kept hwf2 p (hk' p h)) (hm3.df.trans hm'.df)
    have hfr3 : SameOutside m.dmem st3.data.dmem (Wr m) := (hfr0.trans hF).mono fun _ h => h.elim id (wf_wr hpre)
    have hV : ∀ d j c, V m d j c = pairV d (smP m) (rowsP m) (rowsP m + BitVec.ofNat 64 25600) j c := by
      intro d j c
      unfold V
      rw [ite_eq_right hw.1, ite_eq_right (show ¬segs m ≤ seg m by have := hw.2.1; omega), ite_eq_left hw.2.2]
    refine Eventually.mono (pair_tail hp hpr hpre hR hV hpc3 hfix hfr3
      ((X86.Cfg.reg_of hm3 a1sp).trans (eval_ptr rfl 24))
      ((X86.Cfg.reg_of hm3 a1di).trans ((eval_ptr rfl 128).trans (f0_ptr m 96)))
      ((X86.Cfg.reg_of hm3 a1si).trans ((hL 24 (by decide)).trans wr.ww.c24))
      ((X86.Cfg.reg_of hm3 a1dx).trans ((hL 0 (by decide)).trans hb.c0)) ?_ ?_
      ((X86.Cfg.reg_of hm3 a114).trans ((hL 8 (by decide)).trans wr.ww.c8)) ?_) fun _ h => .inr h
    · rw [X86.Cfg.reg_of hm3 a1cx]
      show BinOp.apply .add .W64 ((Sym.load 0 (32 + 0) 8).eval _) (BitVec.ofNat 64 25600) = _
      rw [hL 0 (by decide), hb.c0]
      simp only [BinOp.apply, low_W64, ext_W64]
    · rw [X86.Cfg.reg_of hm3 a18]
      show (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709550016) (st'.data.regs.get64 .r13)).toNat = _
      rw [r13']
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      have hr9 : (m.regs.get64 .r9).toNat < 2 ^ 64 := (m.regs.get64 .r9).isLt
      unfold rowsN at hR ⊢
      omega
    · refine ⟨fun ht => absurd ht hw.1, fun _ hs => absurd hs (by have := hw.2.1; omega),
        fun _ _ _ i hi b hb' => ?_, fun _ _ hg => absurd hg (by have := hw.2.2; omega)⟩
      have e := hB.rows (i / 1600) (by omega) (i % 1600) (by
        simp only [show i / 1600 < 1 + 1 by omega, ↓reduceIte]
        omega) b hb'
      rw [show 1600 * (i / 1600) + i % 1600 = i by omega] at e
      rw [MapSums.memByte_same hw3 (rows_notWl hpre (by omega)), hd1]
      exact e
  · -- `rows.len < 2 BITS` traps
    exfalso
    have h := le_of (by have h := hc.1; dsimp only at h; exact h)
    have hr13 : (Sym.reg .r13).eval
        (Env.ofMachine st'.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec) =
        m.regs.get64 .r9 := r13'
    have hl : ((Sym.lit 1599).eval
        (Env.ofMachine st'.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 244)).toBitVec)).toNat = 1599 := by
      show (BitVec.ofNat 64 1599).toNat = 1599
      rw [BitVec.toNat_ofNat]
    rw [hr13, hl] at h
    unfold rowsN at hR
    omega

theorem s135 {k : Nat} (hp : Placed code k) (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post)
    (hpr : Spec (Labels.label pairL) (fun d => PairModel.Pre d ∧ PairSteps.Apt d) PairModel.Post) : S135 k := by
  intro m hpre jj h st hB
  have hb := hB.base
  have wr := hB.wr
  have hk := hb.fix.kept
  have hw := wr.ww.ww
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  have hj := wr.lt
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  have hwf : (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec).WF :=
    Env.wf_of ⟨⟨m0, n0⟩, trivial⟩ (List.pairwise_singleton _ _)
  obtain ⟨hr0, hal⟩ := match0 (R := [(F0 m, 5664)]) (ret := (Host.addrOf (k + 135)).toBitVec) hpre hb.rsp rfl
  have hm0 : Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec)
      (init [5664] [(.rbx, .ptr 0 480), (.rsp, .ptr 0 32)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨wr.rbx.trans ((f0_ptr m 448).symm.trans (eval_ptr rfl 480).symm), hr0, trivial⟩
      trivial trivial trivial
  have hm : Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) S135
    st.data := hm0.withAlign hal
  have hr13 : (Sym.reg .r13).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) = m.regs.get64 .r9 :=
    hB.r13
  have hr12a : (Sym.bin .add .W64 (.reg .r12) (.lit 1600)).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) =
      BitVec.ofNat 64 (64 * jj + 1600) := by
    show BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1600) = _
    rw [wr.r12]
    simp only [BinOp.apply, low_W64, ext_W64]
    exact (BitVec.ofNat_add _ _).symm
  have hra : (BitVec.ofNat 64 (64 * jj + 1600)).toNat = 64 * jj + 1600 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 64 * jj + 1600 < 2 ^ 64 by omega)]
  unfold rowsN at hR
  have trap0 : (SBool.cmp .ult .W64 (.reg .r13) (.bin .add .W64 (.reg .r12) (.lit 1600))).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) = true → False := by
    intro h
    rw [ult_eval, hr13, hr12a, hra] at h
    simp only [decide_eq_true_eq] at h
    omega
  have trap1 : (SBool.or (.cmp .ult .W64 (.bin .sub .W64 (.reg .r13) (.bin .add .W64 (.reg .r12) (.lit 1600)))
      (.lit 63)) (.cmp .eq .W64 (.bin .sub .W64 (.reg .r13) (.bin .add .W64 (.reg .r12) (.lit 1600))) (.lit 63))).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) = true →
      (SBool.cmp .ult .W64 (.reg .r13) (.bin .add .W64 (.reg .r12) (.lit 1600))).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) = false → False := by
    intro h1 h2
    have h1' := le63_of h1
    rw [ult_eval, hr13, hr12a, hra] at h2
    simp only [decide_eq_false_iff_not, Nat.not_lt] at h2
    rw [sub_eval, hr13, hr12a, BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hra]; exact h2)), hra] at h1'
    omega
  have hfl := flag_eval (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec)
  have hflag := hB.flag
  have hlt := hB.hlt
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · refine walk_then hp w135 hwf (by walk_ret) hB.pc hm
      ⟨fun st' ⟨_, hc, _⟩ => (trap0 (by have h := hc.1; dsimp only at h; exact h)).elim,
        fun st' ⟨_, hc, _⟩ => (trap1 (by have h := hc.1; dsimp only at h; exact h)
          (by have h := hc.2.1; dsimp only at h; exact h)).elim,
        fun st' ⟨hm', _, hpc'⟩ => Eventually.mono (half_ms hms hpre hB hm' hwf hpc') fun _ h => .inl ⟨rfl, h⟩,
        fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
    exfalso
    have h := hc.1
    dsimp only at h
    rw [hfl] at h
    simp only [↓reduceIte] at hflag
    simp only [decide_eq_false_iff_not] at h
    exact h hflag
  · refine walk_then hp w135 hwf (by walk_ret) hB.pc hm
      ⟨fun st' ⟨_, hc, _⟩ => (trap0 (by have h := hc.1; dsimp only at h; exact h)).elim,
        fun st' ⟨_, hc, _⟩ => (trap1 (by have h := hc.1; dsimp only at h; exact h)
          (by have h := hc.2.1; dsimp only at h; exact h)).elim,
        fun st' ⟨_, hc, _⟩ => ?_,
        fun st' ⟨hm', _, hpc'⟩ => Eventually.mono (half_end hp hpr hpre hB hm' hwf hpc') fun _ h =>
          h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr h), trivial⟩
    exfalso
    have h := hc.2.2.1
    dsimp only at h
    rw [hfl] at h
    simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hflag
    simp only [decide_eq_true_eq] at h
    have h' : (st.data.regs.get64 .r15).toNat % 2 = 1 := h
    omega

end

end X86.Pilot.PairValuesHalf2
