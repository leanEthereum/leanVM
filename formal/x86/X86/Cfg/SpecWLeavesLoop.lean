module

public import X86.Cfg.SpecWLeavesA
public import X86.Pilot.LeavesLoop
public meta import X86.Code.F.Leaves_4f5325c5
public meta import X86.Sym
public meta import X86.Pilot.LeavesWalks

/-!
# `leaf::leaves`, every step's writes confined: back from `mul_base_unreduced`

The pilot's `mStep` over `wstep (Wt m)`; its walk re-run here (`wML`): another module's walk states do not
unfold.
-/

namespace X86.Pilot.LeavesLoop

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls

@[expose] public section

sym_walk wML := run code jumps [41] 235 SM

theorem wML_w : allWithin (run code jumps [41] 235 SM) [(0, 0, 1024)] = true := by decide +kernel

theorem wML_ok :
  ((wML.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && wML.S0.reg .rsp == some (.ptr 0 128) &&
    keeps wML.S0 [.rbx, .r14, .rbp] && wML.S0.mem == [] &&
    (List.range 8).all (fun r => wML.S0.vreg (ymms.getD r .mm0) == some (accM r))) &&
    (wML.S1.reg .rsi == some (.ptr 0 256) && wML.S1.reg .rdi == some (.ptr 0 544) && wML.S1.reg .rsp == some
      (.ptr 0 120)
        &&
    wML.S1.reg .rbx == some (.ptr 0 544) && wML.S1.reg .r14 == some (.load 0 216 8) &&
    wML.S1.reg .r15 == some (.load 0 208 8) && keeps wML.S1 [.rbp] &&
    (List.range 32).all (fun w => loadSym wML.S1.mem 0 (256 + 8 * w) 8 ==
      .bin .xor .W64 (.load 0 (736 + 8 * w) 8) (.load 0 (256 + 8 * w) 8)) &&
    writesWithin wML.S1 [(0, 120, 128), (0, 256, 512)])) = true := by decide +kernel

end

@[expose] public section

section
variable [XHostV]

/-- **Back from `mul_base_unreduced`**: the next term's head, or `reduce` after the last. -/
theorem mStepW {k : Nat} (hp : Placed code k)
  (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hM : AM k m t st) :
    Eventually (wstep (Wt m)) (fun st' => LH k m (t + 1) st' ∨ AR k m st') st := by
  have hC := hM.ctx
  have hB := hC.base
  have htl := hC.tl
  have hTl := termsN_lt m
  obtain ⟨hmF, hnF⟩ := mapFB hpre hB.cf.kept
  let E := Env.ofMachine st.data [(FB m, 1024)] (fun _ => 0) (Host.addrOf (k + 291)).toBitVec
  have hwf : E.WF := envF hpre hB _
  have hl0 : ∀ o, o + 8 ≤ 1024 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o :=
    fun o ho => loadF rfl hmF ho
  have h0 : Match E (init [1024] [(.rsp, .ptr 0 128)]) st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 128).symm, trivial⟩ trivial trivial trivial
  have hm : Match E SM st.data := h0.withAlign (alignF hpre rfl)
  have hx : ∀ w < 32, (Sym.bin .xor .W64 (.load 0 (736 + 8 * w) 8) (.load 0 (256 + 8 * w) 8)).eval E =
      accW m (t + 1) w := fun w hw => by
    show BinOp.apply .xor .W64 ((Sym.load 0 (736 + 8 * w) 8).eval E) ((Sym.load 0 (256 + 8 * w) 8).eval E) = _
    rw [hl0 _ (by omega), hl0 _ (by omega), hC.spill w hw, hM.out w hw, accW_succ]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hcnd : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.bin .add .W64 (.reg .r13) (.lit 1))
      (.reg .r14))).eval E = b →
      b = !decide (t + 1 = termsN m) := by
    intro b h
    rw [← h]
    show (!CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1))
      (st.data.regs.get64 .r14)) = _
    rw [hC.r13, hM.r14, add1 t]
    simp only [CmpOp.apply, low_W64]
    rw [bv_beq_ofNat (by omega), lt64 hTl]
  ok_split andL wML_ok with a_13 a_sp a_kp a_mem a_acc
  ok_split andR wML_ok with b_si b_di b_sp b_bx b_14 b_15 b_kp b_out b_ww
  refine walk_thenW hp wML hwf (by walk_ret)
    (allWithin_box wML wML_w (r := 0) (lo := 0) (hi := 1024) rfl (by decide) (covF hpre)) hM.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.monoW ?_ fun _ h => .inr h, trivial⟩
  · -- The next term.
    have hne : t + 1 ≠ termsN m := fun h' => by have := hcnd _ hc.1; simp [h'] at this
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf a_mem
    have hB' : Base m st' := base_walk hpre hB hm' hwf rfl (lim := []) (by simp [writesWithin, a_mem]) rfl rfl
      (keeps_reg hm' a_kp (by simp))
    refine ⟨hpc', hC.zr, by omega, (hm'.regs .rsp _ a_sp).trans (eval_ptr (env := E) rfl 128),
      (keeps_reg hm' a_kp (by simp)).trans hM.rbx, ?_, (keeps_reg hm' a_kp (by simp)).trans hM.r14, fun r hr => ?_, hB'⟩
    · rw [hm'.regs .r13 _ a_13]
      show BinOp.apply .add .W64 (st.data.regs.get64 .r13) (BitVec.ofNat 64 1) = _
      rw [hC.r13, add1 t]
    · rw [hm'.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp a_acc r (List.mem_range.mpr hr)))]
      exact accLanes fun l hl => by
        rw [hx _ (by omega)]
        show _ = accV m (t + 1) (4 * r + l)
        unfold accV
        rw [show (4 * r + l) / 4 = r by omega, show (4 * r + l) % 4 = l by omega]
  · -- `reduce`.
    have heq : t + 1 = termsN m := by have := hcnd _ hc.1; simpa using this
    refine redCallW hred hpre hpc1 ⟨hC.zr, (hm1.regs .rsp _ b_sp).trans (eval_ptr rfl 120),
      (hm1.regs .rdi _ b_di).trans (eval_ptr rfl 544), (hm1.regs .rsi _ b_si).trans (eval_ptr rfl 256),
      (hm1.regs .rbx _ b_bx).trans (eval_ptr rfl 544), ?_, ?_, fun w hw => ?_,
      (base_walk hpre hB hm1 hwf rfl b_ww (by decide) (by rw [wordsAvoid_cws]; decide)
        (keeps_reg hm1 b_kp (by simp))).to0⟩
    · rw [hm1.regs .r14 _ b_14, hl0 216 (by decide)]
      exact cst_at hB (by simp [cws])
    · rw [hm1.regs .r15 _ b_15, hl0 208 (by decide)]
      exact cst_at hB (by simp [cws])
    · have hr := Match.read hm1 hwf (r := 0) (o := 256 + 8 * w) (n := 8) rfl (by omega) (by decide)
      rw [beq_iff_eq.mp (List.all_eq_true.mp b_out w (List.mem_range.mpr hw)), hx w hw, heq] at hr
      exact word_of_li (by rw [← hr]; rfl)

end

end

end X86.Pilot.LeavesLoop
