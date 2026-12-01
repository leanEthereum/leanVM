module

public import X86.Cfg.SpecWKeccakOutputsKit
public meta import X86.Code.F.New_call_b9e235f4
public meta import X86.Sym
public meta import X86.Pilot.KeccakOutputs

/-!
# `keccak_outputs`' pool task, every step's writes confined: the group loop

The pilot's `group_step`, `group_turn`, `groups` over `wstep W`, `W` holding the groups and the frame (`hW`): the walks'
writes by `covPair`, `memset`'s and `permute::<Avx2>`'s windows in the frame.
-/

namespace X86.Pilot.KeccakOutputs

open X86.Sym X86.Model.Keccak X86.Code.F.New_call_b9e235f4
open X86.Pilot.KeccakF (rcL rcBytes rcBytes_length tbl lanesAt)
open X86.Pilot.PermuteAvx2 (m0L m1L maskBytes)

@[expose] public section

sym_walk gAL := run code jumps cutsG 53 SG
sym_walk gBL := run code jumps cutsG 59 SG
sym_walk gCL := run code jumps cutsG 83 SG
theorem gAL_ok : gAL.S0.reg .rdi == some (.ptr 1 1248) && gAL.S0.reg .rsi == some (.lit 0) &&
    gAL.S0.reg .rdx == some (.lit 800) && gAL.S0.reg .rsp == some (.ptr 1 1016) &&
    gAL.S0.reg .r12 == some (.ptr 0 0) && gAL.S0.reg .r14 == some (.ptr 0 200) &&
    gAL.S0.reg .rbx == some (.ptr 1 1184) && gAL.S0.reg .r13 == some (.ptr 1 1160) &&
    gAL.S0.reg .rbp == some (.reg .rbp) && gAL.S0.reg .r15 == some (.reg .r15) &&
    writesBelow gAL.S0 [(1, 2080)] = true := by decide +kernel
theorem gBL_loads : ((List.range 25).all fun j => (List.range 4).all fun s =>
      loadSym gBL.S0.mem 1 (1248 + (32 * j + 8 * s)) 8 == .load 0 (200 * s + 8 * j) 8) = true := by decide +kernel
theorem gBL_ok : gBL.S0.reg .rdi == some (.ptr 1 1248) && gBL.S0.reg .rsp == some (.ptr 1 1016) &&
    gBL.S0.reg .r12 == some (.ptr 0 0) && gBL.S0.reg .r14 == some (.ptr 0 200) &&
    gBL.S0.reg .rbx == some (.ptr 1 1184) && gBL.S0.reg .r13 == some (.ptr 1 1160) &&
    gBL.S0.reg .rbp == some (.reg .rbp) && gBL.S0.reg .r15 == some (.reg .r15) &&
    writesBelow gBL.S0 [(1, 2080)] = true := by decide +kernel
theorem gCL_loads : ((List.range 25).all fun j => (List.range 4).all fun s =>
      loadSym gCL.S0.mem 0 (200 * s + 8 * j) 8 == .load 1 (1248 + (32 * j + 8 * s)) 8) = true := by decide +kernel
theorem gCL_ok : (gCL.S0.reg .r12 == some (.ptr 0 800) && gCL.S0.reg .r14 == some (.ptr 0 1000) &&
    gCL.S0.reg .rsp == some (.ptr 1 1024) && gCL.S0.reg .rbx == some (.ptr 1 1184) &&
    gCL.S0.reg .r13 == some (.ptr 1 1160) && gCL.S0.reg .rbp == some (.reg .rbp) &&
    gCL.S0.reg .r15 == some (.bin .add .W64 (.lit 18446744073709551612) (.reg .r15))) = true := by decide +kernel
theorem gCL_wb : writesBelow gCL.S0 [(0, 800), (1, 2080)] = true := by decide +kernel
theorem gAL_ww : writesWithin gAL.S0 [(1, 1016, 1024)] = true := by decide +kernel
theorem gBL_ww : writesWithin gBL.S0 [(1, 1016, 1024), (1, 1120, 2080)] = true := by decide +kernel
theorem gCL_ww : writesWithin gCL.S0 [(0, 0, 800), (1, 1120, 2080)] = true := by decide +kernel
theorem gBL_wb : writesBelow gBL.S0 [(1, 2080)] = true := by decide +kernel

section
variable [XHostV]

/-- **A group step**: from the group loop's head, the four states 200 bytes apart from R12 become Keccak-f[1600] of
themselves; R12 and R14 move to the next group, R15 four down; only the group and the frame change. -/
theorem group_stepW {k : Nat} (hp : Placed code k)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {F gp : BitVec 64} (st : MachineState) (hpc : st.pc = Host.addrOf (k + 53))
    (hM : Mem F gp st.data.dmem) (hR : Regs F gp st.data) {W : BitVec 64 → Prop}
    (hW : ∀ p, InRange gp 800 p ∨ InRange F 2080 p → W p) :
    Eventually (wstep (W)) (fun st' => ((st'.pc = Host.addrOf (k + 53) ∧ st'.data.regs.get64 .r15 ≠ 0) ∨
      (st'.pc = Host.addrOf (k + 114) ∧ st'.data.regs.get64 .r15 = 0)) ∧
      (∀ s < 4, ∀ j < 25, word st'.data.dmem (gp + BitVec.ofNat 64 (200 * s + 8 * j)) =
        (lane (keccakF1600 (lanesAt st.data.dmem (gp + BitVec.ofNat 64 (200 * s)))) j).toBitVec) ∧
      Regs F (gp + BitVec.ofNat 64 800) st'.data ∧
      st'.data.regs.get64 .r15 = BitVec.ofNat 64 18446744073709551612 + st.data.regs.get64 .r15 ∧
      st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp ∧
      SameOutside st.data.dmem st'.data.dmem (fun p => InRange gp 800 p ∨ Lo F p) ∧
      Kept st.data.dmem st'.data.dmem) st := by
  have g0 := hM.gNw
  have f0 := hM.fNw
  have gF := hM.gF
  have fal := hM.fAl
  unfold NoWrap at g0 f0
  unfold Apart at gF
  -- To `memset`'s call.
  have hwfA := wf_EG hM (Host.addrOf (k + 59)).toBitVec
  have hA := gAL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hA
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩, hA6⟩, hA7⟩, hA8⟩, hA9⟩, hA15⟩, hA10⟩ := hA
  refine walk_thenW hp gAL hwfA (by walk_ret)
    (allWithin_cov gAL gA_w (covPair hM.gNw hM.fNw hW rfl rfl)) hpc (match_SG hM hR _) ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_,
        trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwfA
  have hf1 : SameOutside st.data.dmem st1.data.dmem (Lo F) := frame_lo hM hm1 gAL_ww (by decide)
  have hsp1 : rspOf st1.data = F + BitVec.ofNat 64 1016 := (hm1.regs .rsp _ hA4).trans (eval_ptr rfl 1016)
  have hpreS : Memset.Pre st1.data := by
    have hd : Memset.dst st1.data = F + BitVec.ofNat 64 1248 := (hm1.regs .rdi _ hA1).trans (eval_ptr rfl 1248)
    have hn : Memset.len st1.data = 800 := by
      unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hA3]; rfl
    have hz : Memset.zone st1.data = F + BitVec.ofNat 64 976 := by
      unfold Memset.zone
      rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
        BitVec.add_sub_cancel]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hm1.df.trans hR.df⟩ <;> try simp only [hd, hn, hz]
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · exact (hM.fMap.shift (by omega)).of_kept hk1
    · exact hM.fNw.shift (by omega) (by omega)
    · range_omega
    · rw [hsp1, toNat_add_ofNat _ _ (by omega)]; omega
  have hWs : ∀ p, Memset.Wt st1.data p → W p := by
    have hd : Memset.dst st1.data = F + BitVec.ofNat 64 1248 := (hm1.regs .rdi _ hA1).trans (eval_ptr rfl 1248)
    have hn : Memset.len st1.data = 800 := by
      unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hA3]; rfl
    have hz : Memset.zone st1.data = F + BitVec.ofNat 64 976 := by
      unfold Memset.zone
      rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
        BitVec.add_sub_cancel]
    rintro p (h | h)
    · rw [hd, hn] at h
      exact hW p (.inr (h.widen (by decide) hM.fNw (by decide)))
    · rw [hz] at h
      exact hW p (.inr (h.widen (by decide) hM.fNw (by decide)))
  refine call_leafW hpc1 hms hpreS hWs fun st2 hpc2 hsp2 hQ => ?_
  obtain ⟨-, -, hf2, hsv2⟩ := hQ
  have hd1 : Memset.dst st1.data = F + BitVec.ofNat 64 1248 := (hm1.regs .rdi _ hA1).trans (eval_ptr rfl 1248)
  have hn1 : Memset.len st1.data = 800 := by
    unfold Memset.len; rw [show reg st1.data .rdx = _ from hm1.regs .rdx _ hA3]; rfl
  have hz1 : Memset.zone st1.data = F + BitVec.ofNat 64 976 := by
    unfold Memset.zone
    rw [hsp1, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 976 + BitVec.ofNat 64 40 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
  rw [hd1, hn1, hz1] at hf2
  have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv2.2.1
  have hfA : SameOutside st.data.dmem st2.data.dmem (Lo F) :=
    (hf1.trans hf2).mono fun q h => h.elim id fun h => h.elim
      (fun h => lo_of_inRange hM.fNw h (by decide) (by omega)) (fun h => lo_of_inRange hM.fNw h (by decide) (by omega))
  have hM2 := mem_of_sameOutside hM (hfA.mono fun q h => .inr (frame_of_lo hM.fNw h)) hk2
  have hR2 : Regs F gp st2.data :=
    ⟨hsp2.trans (by rw [hsp1, add_ofNat]), (hsv2.1 .r12 rfl).trans ((hm1.regs .r12 _ hA5).trans (eval_ptr rfl 0)
        |>.trans
      (BitVec.add_zero _)), (hsv2.1 .r14 rfl).trans ((hm1.regs .r14 _ hA6).trans (eval_ptr rfl 200)),
      (hsv2.1 .rbx rfl).trans ((hm1.regs .rbx _ hA7).trans (eval_ptr rfl 1184)),
      (hsv2.1 .r13 rfl).trans ((hm1.regs .r13 _ hA8).trans (eval_ptr rfl 1160)), hsv2.2.2.trans (hm1.df.trans hR.df)⟩
  have h15_2 : st2.data.regs.get64 .r15 = st.data.regs.get64 .r15 := (hsv2.1 .r15 rfl).trans (hm1.regs .r15 _ hA15)
  have hbp2 : st2.data.regs.get64 .rbp = st.data.regs.get64 .rbp := (hsv2.1 .rbp rfl).trans (hm1.regs .rbp _ hA9)
  -- To `permute`'s call.
  have hwfB := wf_EG hM2 (Host.addrOf (k + 83)).toBitVec
  have hB := gBL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hB1, hB2⟩, hB3⟩, hB4⟩, hB5⟩, hB6⟩, hB7⟩, hB15⟩, hB8⟩ := hB
  have hBl := gBL_loads
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hBl
  refine walk_thenW hp gBL hwfB (by walk_ret)
    (allWithin_cov gBL gB_w (covPair hM.gNw hM.fNw hW rfl rfl)) hpc2 (match_SG hM2 hR2 _) ⟨fun st3 ⟨hm3, _, hpc3⟩ =>
        ?_, trivial⟩
  have hk3 : Kept st.data.dmem st3.data.dmem := hk2.trans (hm3.kept hwfB)
  have hf3 : SameOutside st2.data.dmem st3.data.dmem (Lo F) := frame_lo hM2 hm3 gBL_ww (by decide)
  have hM3 := mem_of_sameOutside hM2 (hf3.mono fun q h => .inr (frame_of_lo hM.fNw h)) (hm3.kept hwfB)
  have hsp3 : rspOf st3.data = F + BitVec.ofNat 64 1016 := (hm3.regs .rsp _ hB2).trans (eval_ptr rfl 1016)
  have ha3 : X86.Pilot.KeccakF.a st3.data = F + BitVec.ofNat 64 1248 := (hm3.regs .rdi _ hB1).trans (eval_ptr rfl 1248)
  have hG3 : PermuteAvx2.G st3.data = F + BitVec.ofNat 64 176 := by
    unfold PermuteAvx2.G
    rw [hsp3, show BitVec.ofNat 64 1016 = BitVec.ofNat 64 176 + BitVec.ofNat 64 840 by decide, ← BitVec.add_assoc,
      BitVec.add_sub_cancel]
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
    · rw [toNat_add_ofNat _ _ (by omega)]; omega
    · rw [hsp3, toNat_add_ofNat _ _ (by omega)]; omega
    · exact hM3.fMap.shift (by omega)
    · exact hM3.fNw.shift (by omega) (by omega)
    all_goals range_omega
  have hWp : ∀ p, PermuteAvx2.Wt st3.data p → W p := by
    rintro p (h | h)
    · rw [ha3] at h
      exact hW p (.inr (h.widen (by decide) hM.fNw (by decide)))
    · rw [hG3] at h
      exact hW p (.inr (h.widen (by decide) hM.fNw (by decide)))
  refine call_leafW hpc3 hpm hpreP hWp fun st4 hpc4 hsp4 hQ => ?_
  obtain ⟨hout, hf4, hsv4⟩ := hQ
  rw [ha3, hG3] at hf4
  simp only [ha3] at hout
  have hAt : ∀ s < 4, PermuteAvx2.At st3.data s = lanesAt st.data.dmem (gp + BitVec.ofNat 64 (200 * s)) := by
    intro s hs
    unfold PermuteAvx2.At lanesAt
    congr 1
    funext j
    congr 1
    rw [ha3, add_ofNat, add_ofNat, hm3.word hwfB (r := 1) rfl rfl (by have := j.isLt; omega),
      hBl j.val j.isLt s hs, show (Sym.load 0 (200 * s + 8 * j.val) 8).eval (EG F gp st2.data _) =
        (EG F gp st2.data (Host.addrOf (k + 83)).toBitVec).load 0 (200 * s + 8 * j.val) 8 from rfl,
      load_eq (r := 0) rfl hM2.gMap (by have := j.isLt; omega)]
    exact hfA.word fun t ht h => absurd (frame_of_lo hM.fNw h) (by have := j.isLt; range_omega)
  have hk4 : Kept st.data.dmem st4.data.dmem := hk3.trans hsv4.2.1
  have hf34 : SameOutside st3.data.dmem st4.data.dmem (Lo F) :=
    hf4.mono fun q h => h.elim (fun h => lo_of_inRange hM.fNw h (by decide) (by omega))
      (fun h => lo_of_inRange hM.fNw h (by decide) (by omega))
  have hM4 := mem_of_sameOutside hM3 (hf34.mono fun q h => .inr (frame_of_lo hM.fNw h)) hsv4.2.1
  have hR4 : Regs F gp st4.data :=
    ⟨hsp4.trans (by rw [hsp3, add_ofNat]), (hsv4.1 .r12 rfl).trans ((hm3.regs .r12 _ hB3).trans (eval_ptr rfl 0)
        |>.trans
      (BitVec.add_zero _)), (hsv4.1 .r14 rfl).trans ((hm3.regs .r14 _ hB4).trans (eval_ptr rfl 200)),
      (hsv4.1 .rbx rfl).trans ((hm3.regs .rbx _ hB5).trans (eval_ptr rfl 1184)),
      (hsv4.1 .r13 rfl).trans ((hm3.regs .r13 _ hB6).trans (eval_ptr rfl 1160)), hsv4.2.2.trans (hm3.df.trans hR2.df)⟩
  have h15_4 : st4.data.regs.get64 .r15 = st.data.regs.get64 .r15 :=
    (hsv4.1 .r15 rfl).trans ((hm3.regs .r15 _ hB15).trans h15_2)
  have hbp4 : st4.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (hsv4.1 .rbp rfl).trans ((hm3.regs .rbp _ hB7).trans hbp2)
  -- Back to the head or past the groups.
  have hwfC := wf_EG hM4 0
  have hC := gCL_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at hC
  obtain ⟨⟨⟨⟨⟨⟨hC1, hC2⟩, hC3⟩, hC4⟩, hC5⟩, hC6⟩, hC7⟩ := hC
  have hCl := gCL_loads
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hCl
  have fin : ∀ st5 : MachineState, Match (EG F gp st4.data 0) gCL.S0 st5.data →
      ((st5.pc = Host.addrOf (k + 53) ∧ BitVec.ofNat 64 18446744073709551612 + st4.data.regs.get64 .r15 ≠ 0) ∨
        (st5.pc = Host.addrOf (k + 114) ∧ BitVec.ofNat 64 18446744073709551612 + st4.data.regs.get64 .r15 = 0)) →
      ((st5.pc = Host.addrOf (k + 53) ∧ st5.data.regs.get64 .r15 ≠ 0) ∨
        (st5.pc = Host.addrOf (k + 114) ∧ st5.data.regs.get64 .r15 = 0)) ∧
      (∀ s < 4, ∀ j < 25, word st5.data.dmem (gp + BitVec.ofNat 64 (200 * s + 8 * j)) =
        (lane (keccakF1600 (lanesAt st.data.dmem (gp + BitVec.ofNat 64 (200 * s)))) j).toBitVec) ∧
      Regs F (gp + BitVec.ofNat 64 800) st5.data ∧
      st5.data.regs.get64 .r15 = BitVec.ofNat 64 18446744073709551612 + st.data.regs.get64 .r15 ∧
      st5.data.regs.get64 .rbp = st.data.regs.get64 .rbp ∧
      SameOutside st.data.dmem st5.data.dmem (fun p => InRange gp 800 p ∨ Lo F p) ∧
      Kept st.data.dmem st5.data.dmem := by
    intro st5 hm5 hpc5
    have hf5 := frame_out hM4 hm5 gCL_ww (by decide)
    have h15 : st5.data.regs.get64 .r15 = BitVec.ofNat 64 18446744073709551612 + st4.data.regs.get64 .r15 := by
      rw [hm5.regs .r15 _ hC7]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, EG, Env.ofMachine]
    refine ⟨by rw [h15]; exact hpc5, fun s hs j hj => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, hk4.trans (hm5.kept
        hwfC)⟩
    · rw [hm5.word hwfC (r := 0) rfl rfl (by omega), hCl j hj s hs,
        show (Sym.load 1 (1248 + (32 * j + 8 * s)) 8).eval (EG F gp st4.data 0) =
          (EG F gp st4.data 0).load 1 (1248 + (32 * j + 8 * s)) 8 from rfl,
        load_eq (r := 1) rfl hM4.fMap (by omega), ← add_ofNat, hout s hs j hj, hAt s hs]
    · exact (hm5.regs .rsp _ hC3).trans (eval_ptr rfl 1024)
    · exact (hm5.regs .r12 _ hC1).trans (eval_ptr rfl 800)
    · exact (hm5.regs .r14 _ hC2).trans ((eval_ptr rfl 1000).trans (by rw [add_ofNat]))
    · exact (hm5.regs .rbx _ hC4).trans (eval_ptr rfl 1184)
    · exact (hm5.regs .r13 _ hC5).trans (eval_ptr rfl 1160)
    · exact hm5.df.trans hR4.df
    · rw [h15, h15_4]
    · exact (hm5.regs .rbp _ hC6).trans hbp4
    · have h4 : SameOutside st.data.dmem st4.data.dmem (Lo F) :=
        ((hfA.trans hf3).trans hf34).mono fun q h => h.elim (fun h => h.elim id id) id
      exact (h4.trans hf5).mono fun q h => h.elim .inr id
  refine walk_thenW hp gCL hwfC (by walk_ret)
    (allWithin_cov gCL gC_w (covPair hM.gNw hM.fNw hW rfl rfl)) hpc4 (match_SG hM4 hR4 0)
    ⟨fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (fin st5 hm5 (.inl ⟨hpc5, by walk_conds at hc5; exact hc5⟩)),
      fun st5 ⟨hm5, hc5, hpc5⟩ => .done _ (fin st5 hm5 (.inr ⟨hpc5, by walk_conds at hc5; exact hc5⟩)), trivial⟩

/-- **One turn of the group loop.** -/
theorem group_turnW {k : Nat} (hp : Placed code k)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {m : MachineData} {F gp : BitVec 64} {n : Nat} (hn : 4 * n < 2 ^ 64) (hM : MemN F gp n m.dmem) {g : Nat}
    (st : MachineState) (hH : GHead k m F gp n g st) {W : BitVec 64 → Prop}
    (hW : ∀ p, InRange gp (800 * n) p ∨ InRange F 2080 p → W p) :
    Eventually (wstep (W)) (fun st' => (g + 1 < n ∧ GHead k m F gp n (g + 1) st') ∨
      (g + 1 = n ∧ GDone k m F gp n st')) st := by
  have hlt := hH.lt
  have g0 := hM.gNw
  have f0 := hM.fNw
  have aF := hM.gF
  unfold NoWrap at g0 f0
  unfold Apart at aF
  have hMs : MemN F gp n st.data.dmem :=
    hM.of_sameOutside (hH.frame.mono fun q h => h.elim .inl fun h => .inr (frame_of_lo hM.fNw h)) hH.kept
  refine Eventually.monoW (group_stepW hp hms hpm st hH.pc (hMs.group hlt) hH.regs
    fun p h => hW p (h.elim (fun h => .inl (h.widen (by omega) hM.gNw (by omega))) .inr))
    fun st' ⟨hbr, hw, hR', h15, hbp, hf, hk⟩ => ?_
  have hr15 : st'.data.regs.get64 .r15 = BitVec.ofNat 64 (4 * (n - (g + 1))) := by
    rw [h15, hH.r15]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hlanes : ∀ s < 4, lanesAt st.data.dmem (gp + BitVec.ofNat 64 (800 * g) + BitVec.ofNat 64 (200 * s)) =
      lanesAt m.dmem (gp + BitVec.ofNat 64 (200 * (4 * g + s))) := by
    intro s hs
    unfold lanesAt
    congr 1
    funext j
    congr 1
    rw [add_ofNat, add_ofNat, add_ofNat, show 800 * g + (200 * s + 8 * j.val) = 200 * (4 * g + s) + 8 * j.val by omega]
    exact hH.rest _ (by omega) (by omega) j.val j.isLt
  have hdone : ∀ t < 4 * (g + 1), ∀ j < 25, word st'.data.dmem (gp + BitVec.ofNat 64 (200 * t + 8 * j)) =
      (lane (keccakF1600 (lanesAt m.dmem (gp + BitVec.ofNat 64 (200 * t)))) j).toBitVec := by
    intro t ht j hj
    by_cases hold : t < 4 * g
    · rw [hf.word fun i hi => by unfold Lo; range_omega]
      exact hH.done t hold j hj
    · have hw' := hw (t - 4 * g) (by omega) j hj
      rw [add_ofNat, show 800 * g + (200 * (t - 4 * g) + 8 * j) = 200 * t + 8 * j by omega, hlanes _ (by omega),
        show 4 * g + (t - 4 * g) = t by omega] at hw'
      exact hw'
  have hframe : SameOutside m.dmem st'.data.dmem fun p => InRange gp (800 * n) p ∨ Lo F p :=
    (hH.frame.trans hf).mono fun q h => h.elim id fun h => h.elim
      (fun h => .inl (h.widen (by omega) hM.gNw (by omega))) .inr
  rcases hbr with ⟨hpc', hne⟩ | ⟨hpc', heq⟩
  · have hg1 : g + 1 < n := by
      rcases Nat.lt_or_ge (g + 1) n with h | h
      · exact h
      · exact absurd (by rw [hr15, show n - (g + 1) = 0 by omega]; rfl) hne
    refine .inl ⟨hg1, ⟨hpc', hg1, by rw [show 800 * (g + 1) = 800 * g + 800 by omega, ← add_ofNat]; exact hR',
      hr15, hbp.trans hH.rbp, hdone, fun t ht1 ht2 j hj => ?_, hframe, hH.kept.trans hk⟩⟩
    rw [hf.word fun i hi => by unfold Lo; range_omega]
    exact hH.rest t (by omega) ht2 j hj
  · have hg1 : g + 1 = n := by
      rw [hr15] at heq
      have := congrArg BitVec.toNat heq
      have h4 : 4 * (n - (g + 1)) < 2 ^ 64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4, show (0 : BitVec 64).toNat = 0 from rfl] at this
      omega
    refine .inr ⟨hg1, hpc', by rw [← hg1, show 800 * (g + 1) = 800 * g + 800 by omega, ← add_ofNat]; exact hR',
      hbp.trans hH.rbp, hg1 ▸ hdone, hframe, hH.kept.trans hk⟩

/-- **The group loop**: from its head with no group done, the `n` groups' states are Keccak-f[1600] of themselves. -/
theorem groupsW {k : Nat} (hp : Placed code k)
    (hms : SpecW (Labels.label "memset") Memset.Pre Memset.Wt Memset.Post)
    (hpm : SpecW (Labels.label permL) PermuteAvx2.Pre PermuteAvx2.Wt PermuteAvx2.Post)
    {m : MachineData} {F gp : BitVec 64} {n : Nat} (hn : 4 * n < 2 ^ 64) (hM : MemN F gp n m.dmem)
    (st : MachineState) (h0 : GHead k m F gp n 0 st) {W : BitVec 64 → Prop}
    (hW : ∀ p, InRange gp (800 * n) p ∨ InRange F 2080 p → W p) : Eventually (wstep (W)) (GDone k m F gp n) st :=
  Sym.loop (tr := wstep (W)) (Q := GDone k m F gp n) (fun j st => ∃ g, j = n - g ∧ GHead k m F gp n g st)
    (fun _ st ⟨g, hj, hH⟩ => Eventually.monoW (group_turnW hp hms hpm hn hM st hH hW) fun st' h =>
      h.elim (fun ⟨hg, hH'⟩ => .inr ⟨n - (g + 1), by omega, g + 1, rfl, hH'⟩) fun ⟨_, hD⟩ => .inl hD)
    ⟨0, rfl, h0⟩

/-! ## The remainder: one to three states, one `keccak_f` call each -/

end

end

end X86.Pilot.KeccakOutputs
