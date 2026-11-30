module

public import X86.Pilot.MlFoldInner

/-!
# `multilinear::fold`: the inner turn's three exits
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **A turn of the inner loop**. -/
theorem inner {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {p j : Nat}
    {st : MachineState} (hH : IH k m blk p j st) :
    Eventually (stepX) (fun st' => IH k m blk p (j + 1) st' ∨ OH k m blk (p + 1) st' ∨ AtR k m blk st') st := by
  have hs := hpre.stk
  have hw1 := hpre.w1
  have hwl := hpre.wLt
  have hnl := hpre.nLt
  have hj := hH.jlt
  have hpl := hH.lp.lt
  obtain ⟨b1, b2⟩ := bounds m hpl
  obtain ⟨e1, e2, e3⟩ := mulX (wOf m) p
  have hwf := wf_I hpre hH
  have hm := match_I hH
  let E := EI m st.data blk p j
  have hwx : (Sym.reg .rcx).eval E = BitVec.ofNat 64 (wOf m) := hH.lp.rcx.trans (ofNat_toNat64 _)
  have hcJ : ∀ b : Bool, (SBool.not (SBool.cmp .eq .W64 (.reg .rbx) (.bin .sub .W64 (.reg .rdi) (.lit 1)))).eval E =
      b → (b = true ↔ j + 1 ≠ wOf m) := by
    intro b hb
    simp only [SBool.eval, Sym.eval] at hb
    rw [show E.regs .rbx = -BitVec.ofNat 64 (wOf m) from
        hH.lp.rbx.trans (congrArg (fun x => -x) (ofNat_toNat64 _)),
      show E.regs .rdi = 0 - BitVec.ofNat 64 j from hH.rdi, cj_nat _ _ (by omega) (by omega)] at hb
    rw [← hb]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  -- the rows left after this one
  obtain ⟨K, hK⟩ : ∃ K, pairsOf m - p = K + 1 := ⟨pairsOf m - p - 1, by omega⟩
  have hKb : (K + 1) * (2 * wOf m) ≤ pairsOf m * (2 * wOf m) := Nat.mul_le_mul_right _ (by omega)
  have hPn : pairsOf m * (2 * wOf m) ≤ nOf m := Nat.div_mul_le_self _ _
  have hKs : (K + 1) * (2 * wOf m) = K * (2 * wOf m) + 2 * wOf m := Nat.succ_mul _ _
  have hr15 : (Sym.bin .sub .W64 (.reg .r15) (.reg .rbp)).eval E = BitVec.ofNat 64 (K * (2 * wOf m)) := by
    show BinOp.apply .sub .W64 (reg st.data .r15) (reg st.data .rbp) = _
    rw [sub_eval, hH.r15, hH.rbp, hK, sub_nat _ _ (by omega) (by omega)]
    congr 1
    omega
  have hcR : ∀ b : Bool,
      (SBool.and (SBool.not (SBool.cmp .ult .W64 (.reg .rbp) (.bin .sub .W64 (.reg .r15) (.reg .rbp))))
      (SBool.not (SBool.cmp .eq .W64 (.reg .rbp) (.bin .sub .W64 (.reg .r15) (.reg .rbp))))).eval E = b →
      (b = true ↔ K = 0) := by
    intro b hb
    simp only [SBool.eval] at hb
    rw [show (Sym.reg .rbp).eval E = BitVec.ofNat 64 (2 * wOf m) from hH.rbp, hr15, ult_nat _ _ (by omega) (by omega),
      eq_nat _ _ (by omega) (by omega)] at hb
    rw [← hb]
    have := cond_iff K (2 * wOf m) (by omega)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  ok_split wI_ok with hs0 hww0 hr0 hdx0 hdi0 hsp0 hk0 hv50 hv60 hv70 hs1 hww1 hr1 hax1 hcx1 hsi1 hsp1 h81 h121 h131 h141
    h151 hk1 hv51 hv61 hv71 hw241
  have hlen : (lenS.eval E) = BitVec.ofNat 64 (p * wOf m + (j + 1)) := by
    show BinOp.apply .sub .W64 (reg st.data .rsi) (BinOp.apply .sub .W64 (reg st.data .rdi) (BitVec.ofNat 64 1)) = _
    rw [sub_eval, sub_eval, hH.lp.rsi, hH.rdi, lenS_val]
  have hl0 : ∀ o, o + 8 ≤ 152 → (Sym.load 0 o 8).eval E = word st.data.dmem (B m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl (hwf.mapped 0 _ _ rfl) ho
  have hap : ∀ q ∈ ([(0, 24, 32), (3, 0, 16)] : List (Nat × Nat × Nat)), q.1 ≠ 0 → ∀ b sz',
      ([(B m, 152), (loA m p j, 16), (hiA m p j, 16), (outA m blk p j, 16)] : List (BitVec 64 × Nat))[q.1]? =
        some (b, sz') → Apart b q.2.2 (B m) 152 := by
    intro q hq hne b sz' hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact absurd rfl hne
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      exact hwf.disjoint 3 0 _ _ _ _ (by decide) rfl rfl
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    trivial⟩
  · -- The next element.
    have hj1 : j + 1 ≠ wOf m := (hcJ _ hc.1).mp rfl
    simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk0
    obtain ⟨hax0, hbx0, hcx0, hsi0, hbp0, h110, h120, h130, h140, h150⟩ := hk0
    have hf := turn_frame hpre hH hm' hww0 (by simp)
    have hk' := hm'.kept hwf
    obtain ⟨hbody, hdone, hv8, hv16, hw48⟩ := turn_keep hpre hH hf hk'
    obtain ⟨hst0, hst8⟩ := stored hpre hH hm' hs0 hr0
    refine ⟨hpc', ⟨hpl, (hm'.regs .r12 _ h120).trans hH.lp.r12, (hm'.regs .r13 _ h130).trans hH.lp.r13,
      (hm'.regs .r11 _ h110).trans hH.lp.r11, (hm'.regs .rcx _ hcx0).trans hH.lp.rcx,
      (hm'.regs .rsi _ hsi0).trans hH.lp.rsi, (hm'.regs .rbx _ hbx0).trans hH.lp.rbx,
      (hm'.vregs .mm5 _ hv50).trans (cV_eval m E rfl rfl), (hm'.vregs .mm6 _ hv60).trans (c2V_eval m E rfl rfl),
      (hm'.vregs .mm7 _ hv70).trans (LayerMulAdd.tV_val E), (hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 8), hw48⟩,
      by omega, (hm'.regs .rax _ hax0).trans hH.rax, ?_, ?_, (hm'.regs .rbp _ hbp0).trans hH.rbp,
      (hm'.regs .r14 _ h140).trans hH.r14, (hm'.regs .r15 _ h150).trans hH.r15,
      hH.cf.walk hm' hwf hww0 (r := 0) (sz := 152) rfl (avoid_ws m (by decide)) (fun q hq hne b sz' hb =>
        hap q (by simp only [List.mem_cons] at hq ⊢; exact .inr hq) hne b sz' hb), ?_, ?_, hbody⟩
    · refine (hm'.regs .rdx _ hdx0).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (reg st.data .rdx) = _
      rw [add_eval, hH.rdx, add_nat]
      congr 1
      omega
    · refine (hm'.regs .rdi _ hdi0).trans ?_
      show BinOp.apply .sub .W64 (reg st.data .rdi) (BitVec.ofNat 64 1) = _
      rw [sub_eval, hH.rdi, BitVec.sub_sub, add_nat]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hv8
      · exact hv16
      · refine (hm'.word hwf (r := 0) (o := 24) (sz := 152) (by rw [hr0]; rfl) rfl (by decide)).trans ?_
        rw [wI_l24, hl0 24 (by decide)]
        exact hH.vec (24, _) (by simp)
    · intro q hq
      rcases Nat.lt_or_ge q (p * wOf m + j) with h | h
      · exact hdone q h
      · obtain rfl : q = p * wOf m + j := by omega
        exact ⟨hst0, by rw [← hst8]; unfold outA; rw [BitVec.add_assoc, add_nat]⟩
  · -- The last pair's row done: the return.
    have hj1 : j + 1 = wOf m := by
      have := hcJ _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hK0 : K = 0 := (hcR _ hc.1).mp rfl
    have hsucc : (p + 1) * wOf m = p * wOf m + wOf m := Nat.succ_mul _ _
    have hlen' : lenOf m = p * wOf m + (j + 1) := by
      unfold lenOf
      rw [show pairsOf m = p + 1 by omega, hsucc, hj1]
    have hf := turn_frame hpre hH hm' hww1 (by simp)
    have hk' := hm'.kept hwf
    obtain ⟨hbody, hdone, hv8, hv16, -⟩ := turn_keep hpre hH hf hk'
    obtain ⟨hst0, hst8⟩ := stored hpre hH hm' hs1 hr1
    refine ⟨hpc', (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 8),
      hH.cf.walk hm' hwf hww1 (r := 0) (sz := 152) rfl (avoid_ws m (by decide)) hap, ?_, ?_, hbody⟩
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hv8
      · exact hv16
      · refine (hm'.word hwf (r := 0) (o := 24) (sz := 152) (by rw [hr1]; rfl) rfl (by decide)).trans ?_
        rw [hw241, hlen, hlen']
    · rw [hlen']
      intro q hq
      rcases Nat.lt_or_ge q (p * wOf m + j) with h | h
      · exact hdone q h
      · obtain rfl : q = p * wOf m + j := by omega
        exact ⟨hst0, by rw [← hst8]; unfold outA; rw [BitVec.add_assoc, add_nat]⟩
  · -- The row done, pairs left: the outer head.
    have hj1 : j + 1 = wOf m := by
      have := hcJ _ hc.2.1
      simp only [Bool.false_eq_true, false_iff, ne_eq, Decidable.not_not] at this
      exact this
    have hK0 : K ≠ 0 := fun h => by have := (hcR _ hc.1).mpr h; simp at this
    have hsucc : (p + 1) * wOf m = p * wOf m + (j + 1) := by rw [Nat.succ_mul, hj1]
    simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk1
    obtain ⟨hbx1, h111⟩ := hk1
    have hf := turn_frame hpre hH hm' hww1 (by simp)
    have hk' := hm'.kept hwf
    obtain ⟨hbody, hdone, hv8, hv16, hw48⟩ := turn_keep hpre hH hf hk'
    obtain ⟨hst0, hst8⟩ := stored hpre hH hm' hs1 hr1
    have h48 : (Sym.load 0 48 8).eval E = BitVec.ofNat 64 (32 * wOf m) := (hl0 48 (by decide)).trans hH.lp.w48
    refine ⟨hpc', ⟨by omega, ?_, ?_, (hm'.regs .r11 _ h111).trans hH.lp.r11, ?_, ?_,
      (hm'.regs .rbx _ hbx1).trans hH.lp.rbx, (hm'.vregs .mm5 _ hv51).trans (cV_eval m E rfl rfl),
      (hm'.vregs .mm6 _ hv61).trans (c2V_eval m E rfl rfl), (hm'.vregs .mm7 _ hv71).trans (LayerMulAdd.tV_val E),
      (hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 8), hw48⟩, (hm'.regs .r8 _ h81).trans hH.r14,
      (hm'.regs .r14 _ h141).trans hH.rbp, (hm'.regs .r15 _ h151).trans (hr15.trans (by congr 2; omega)),
      hH.cf.walk hm' hwf hww1 (r := 0) (sz := 152) rfl (avoid_ws m (by decide)) hap, ?_, ?_, hbody⟩
    · refine (hm'.regs .r12 _ h121).trans ?_
      show BinOp.apply .add .W64 ((Sym.load 0 48 8).eval E) (reg st.data .r12) = _
      rw [add_eval, h48, hH.lp.r12, BitVec.add_comm, BitVec.add_assoc, add_nat, Nat.mul_succ]
    · refine (hm'.regs .r13 _ h131).trans ?_
      show BinOp.apply .add .W64 ((Sym.load 0 48 8).eval E) (reg st.data .r13) = _
      rw [add_eval, h48, hH.lp.r13, BitVec.add_comm, BitVec.add_assoc, add_nat, Nat.mul_succ]
      congr 2
      omega
    · refine (hm'.regs .rcx _ hcx1).trans ?_
      rw [hl0 32 (by decide)]
      exact hH.cf.words (32, reg m .rcx) (by simp [ws])
    · rw [show reg st'.data .rsi = _ from hm'.regs .rsi _ hsi1, hlen, hsucc]
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact hv8
      · exact hv16
      · refine (hm'.word hwf (r := 0) (o := 24) (sz := 152) (by rw [hr1]; rfl) rfl (by decide)).trans ?_
        rw [hw241, hlen, hsucc]
    · rw [hsucc]
      intro q hq
      rcases Nat.lt_or_ge q (p * wOf m + j) with h | h
      · exact hdone q h
      · obtain rfl : q = p * wOf m + j := by omega
        exact ⟨hst0, by rw [← hst8]; unfold outA; rw [BitVec.add_assoc, add_nat]⟩

end

end

end X86.Pilot.MlFold
