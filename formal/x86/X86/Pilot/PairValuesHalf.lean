module

public import X86.Pilot.PairValuesChunk2

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the second half's `map_sums` (135 to 135)

`half_ms`: back from the first half's `map_sums`, the second half's (the rows from `1600 + 64 jj`, `bytes[32..]`);
`flag_eval`: the halves' flag test reads bit 0 of R15.
-/

namespace X86.Pilot.PairValuesHalf

open X86.Sym X86.Code.F.Table_pair_values X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs
open X86.Pilot.PairValuesWalks X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore X86.Pilot.PairValuesCallKit
open X86.Pilot.PairValuesRoundKit X86.Pilot.PairValuesEntryDefs X86.Pilot.PairValuesChunk X86.Pilot.PairValuesChunk2

@[expose] public section

theorem flag_eval [Labels] (E : Env) : (SBool.not (.cmp .eq .W8 (.bin .and .W8 (.reg .r15) (.lit 1)) (.lit 0))).eval E =
    decide ((E.regs .r15).toNat % 2 = 1) := by
  show (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (E.regs .r15) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0))) = _
  simp [CmpOp.apply, BinOp.apply, low, ext, Width.bits]
  have h : (BitVec.setWidth 8 (E.regs Reg64.r15) &&& 1#8).toNat = (E.regs Reg64.r15).toNat % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.and_one_is_mod]
    omega
  by_cases hb : (E.regs Reg64.r15).toNat % 2 = 1
  · simp only [hb, decide_true, Bool.not_true, beq_eq_false_iff_ne, ne_eq]
    intro h0
    have := congrArg BitVec.toNat h0
    rw [h] at this
    simp at this
    omega
  · simp only [hb, decide_false, Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [h]
    simp
    omega

variable [XHost]

/-- A frame byte is not the return address slot below `FB`. -/
theorem ret_notin {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o ≤ 5632) :
    ¬InRange (F0 m + BitVec.ofNat 64 24) (32 - 24) (FB m + BitVec.ofNat 64 o) := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have := hpre.sp
  rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega), fb_nat hpre ho]
  omega

theorem half_ms {k : Nat} (hms : Spec (Labels.label msL) MapSums.Pre MapSums.Post)
    {m : MachineData} (hpre : Pre m) {jj : Nat} {st : MachineState} (hB : B135 k m jj 0 st) {st' : MachineState}
    (hm' : Match (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) w135.S2
      st'.data)
    (hwf : (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec).WF)
    (hpc' : Stop.Ok (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) k st'
      (.call msL 135)) : Eventually (stepX) (B135 k m jj 1) st' := by
  ok_split w135_ok with hsp hkp hbx hdi hsi hdx hcx h8 h9 h15 hww hrg s3sp s3bx s3kp s3mem
  have hb := hB.base
  have wr := hB.wr
  have hk := hb.fix.kept
  have hfr0 := hb.frame
  have hw := wr.ww.ww
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  have rn := hpre.rNw
  unfold NoWrap at rn
  have hj := wr.lt
  obtain ⟨g1, g2, -, g4, -⟩ := geo hpre
  have hsp' := hpre.sp
  obtain ⟨m0, n0⟩ := f0_map hpre hk
  have hL : ∀ o, 32 + o + 8 ≤ 5664 → (Sym.load 0 (32 + o) 8).eval
      (Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) = fwd m st.data.dmem o :=
    fun o ho => ld0 rfl m0 ho
  have hw1 := f0_same hpre hm' hwf rfl hww (by decide)
  have hw24 := hm'.sameOutside_range hwf hww (r := 0) (lo := 24) (hi := 32) rfl (n0.mono (by decide)) (by decide)
  have hk1 : Kept m.dmem st'.data.dmem := fun p h => hm'.kept hwf p (hk p h)
  have hfr1 : SameOutside m.dmem st'.data.dmem (Wr m) :=
    (hfr0.trans hw1).mono fun _ h => h.elim id fun h => wf_wr hpre (.inl h)
  have hsp1 : rspOf st'.data = F0 m + BitVec.ofNat 64 24 := (X86.Cfg.reg_of hm' hsp).trans (eval_ptr rfl 24)
  have hdi' : st'.data.regs.get64 .rdi = foldP m := (X86.Cfg.reg_of hm' hdi).trans ((hL 16 (by decide)).trans wr.ww.c16)
  have hsi' : (st'.data.regs.get64 .rsi).toNat = 32 := by rw [X86.Cfg.reg_of hm' hsi]; rfl
  have hdx' : st'.data.regs.get64 .rdx = FB m + BitVec.ofNat 64 (1504 + 2048 * 1) :=
    (X86.Cfg.reg_of hm' hdx).trans ((eval_ptr rfl 3584).trans (f0_ptr m 3552))
  have hcx' : (st'.data.regs.get64 .rcx).toNat = 512 - 256 * 1 := by rw [X86.Cfg.reg_of hm' hcx]; rfl
  have h8' : (st'.data.regs.get64 .r8).toNat = 8 := by rw [X86.Cfg.reg_of hm' h8]; rfl
  have h9' : st'.data.regs.get64 .r9 = rowsP m + BitVec.ofNat 64 (16 * (1600 * 1 + 64 * jj)) := by
    rw [X86.Cfg.reg_of hm' h9]
    show BinOp.apply .add .W64 ((Sym.load 0 (32 + 0) 8).eval _) (BinOp.apply .shl .W64
      (BinOp.apply .add .W64 (st.data.regs.get64 .r12) (BitVec.ofNat 64 1600)) (BitVec.ofNat 64 4)) = _
    rw [hL 0 (by decide), hb.c0, wr.r12]
    simp only [BinOp.apply, low_W64, ext_W64, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
    have e : BitVec.ofNat 64 (64 * jj + 1600) <<< 4 = BitVec.ofNat 64 (16 * (1600 * 1 + 64 * jj)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (show 64 * jj + 1600 < 2 ^ 64 by omega),
        show (64 * jj + 1600) * 2 ^ 4 = 16 * (1600 * 1 + 64 * jj) by omega]
    rw [← BitVec.ofNat_add, e]
  have bytes : BytesF m st'.data.dmem jj 64 := fun t ht B hB' =>
    (MapSums.memByte_same hw24 (ret_notin hpre (by omega))).trans (hB.bytes t ht B hB')
  have hP := ms_pre hpre hw wr.lt (h := 1) (by decide) hk1 hfr1 (hm'.df.trans (hb.fix.df.trans hpre.df)) hsp1 hdi'
    hsi' hdx' hcx' h8' h9'
  refine call_leaf (env := Env.ofMachine st.data [(F0 m, 5664)] (fun _ => 0) (Host.addrOf (k + 135)).toBitVec) hpc'
    hms hP fun st2 hpc2 hsp2 hq => .done _ ?_
  have hdone := wdone_ms hpre hw wr.lt (h := 1) (by decide) hfr1 hsp1 hdi' hsi' hdx' h8' h9' bytes hw1 hB.rows hq
  obtain ⟨-, hf2, hsv2⟩ := hq
  have hcs : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st'.data.regs.get64 r := hsv2.1
  have hF : SameOutside st.data.dmem st2.data.dmem (Wf m) :=
    (hw1.trans (hf2.mono fun _ h => ms_wf hpre hw wr.lt (by decide) hsp1 h9' h)).mono fun _ h => h.elim .inl id
  have hP1 : (rowsP m + BitVec.ofNat 64 (16 * (1600 * 1 + 64 * jj))).toNat + 1024 ≤ 2 ^ 64 := by
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hPf : Apart (rowsP m + BitVec.ofNat 64 (16 * (1600 * 1 + 64 * jj))) 1024 (F0 m) 5664 := by
    have rk := hpre.rK
    unfold Apart at rk ⊢
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have kp2 : ∀ o, o + 8 ≤ 5632 → fwd m st2.data.dmem o = fwd m st.data.dmem o := fun o ho =>
    (hf2.word fun j hj => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ms_notin hpre hsp1 h9' hP1 hPf (by omega)).trans (ret_keep hpre hw24 ho)
  have hsp3 : rspOf st2.data = FB m := by
    rw [hsp2, hsp1, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f0_add m
  refine ⟨hpc2, Base.step hpre hb hF hsp3 ((hcs .rbp rfl).trans (X86.Cfg.reg_all hm' hkp (by simp)))
    (fun p h => hsv2.2.1 p (hm'.kept hwf p h)) (hsv2.2.2.trans hm'.df) (kp2 0 (by decide)) (kp2 32 (by decide)),
    ⟨⟨hw, (kp2 8 (by decide)).trans wr.ww.c8, (kp2 16 (by decide)).trans wr.ww.c16,
      (kp2 24 (by decide)).trans wr.ww.c24⟩, wr.lt,
      (hcs .rbx rfl).trans ((X86.Cfg.reg_of hm' hbx).trans ((eval_ptr rfl 480).trans (f0_ptr m 448))),
      (hcs .r12 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans wr.r12), (kp2 128 (by decide)).trans wr.c128⟩,
    by decide, (hcs .r13 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans hB.r13),
    (hcs .r14 rfl).trans ((X86.Cfg.reg_all hm' hkp (by simp)).trans hB.r14),
    by rw [hcs .r15 rfl, X86.Cfg.reg_of hm' h15]; rfl, (kp2 64 (by decide)).trans hB.c64,
    fun t ht B hB' => (MapSums.memByte_same hf2 (ms_notin hpre hsp1 h9' hP1 hPf (by omega))).trans
      (bytes t ht B hB'), hdone⟩

end

end X86.Pilot.PairValuesHalf
