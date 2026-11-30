module

public import X86.Pilot.MlFoldDiv

/-!
# `multilinear::fold`: from 48 to the loop or the return

`n - n % (2 width)` against `2 width`: no pair goes to the return (52), else the challenge into XMM5 and XMM6,
`G_SPILL` into XMM7 (the constant pool's aligned load) and the outer loop's head with no pair done.
-/

namespace X86.Pilot.MlFold

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Multilinear_fold
open X86.Pilot.LayerMulAdd (tV ev4)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- `G_SPILL`'s words as at the entry. -/
theorem tbl_keep {m d : MachineData} {blk : BitVec 64} (hpre : Pre m) (hb : Body m blk d) :
    word d.dmem T = BitVec.ofNat 64 VecLanes.G0 ∧
      word d.dmem (T + BitVec.ofNat 64 8) = BitVec.ofNat 64 VecLanes.G1 := by
  have hwn := hpre.stk.wNw
  have bnw := base_nw (self := ‹AllocModel›)
  have hT := tbl_map hpre
  have hg : ∀ o, o + 8 ≤ 16 → word d.dmem (T + BitVec.ofNat 64 o) = word m.dmem (T + BitVec.ofNat 64 o) :=
    fun o ho => hb.frame.word fun j hj hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · by_cases hc : capOf m = 0
        · rw [hc] at hx; exact inR_empty hx
        · obtain ⟨-, -, hF, -⟩ := hb.heap.h1 hc
          exact RustAlloc.not_fresh hF (hT _ (by omega)) hx
      · exact not_inRange_of_apart hpre.gG hpre.gNw bnw (by omega) hx
      · exact not_inRange_of_apart (hpre.gW.mono (Nat.le_refl _) (by omega)) hpre.gNw (hwn.mono (by omega))
          (by omega) hx
  have h0 := hg 0 (by decide)
  rw [BitVec.add_zero] at h0
  rw [h0, hg 8 (by decide)]
  exact tbl_words hpre

/-- The environment at 48: the frame, `G_SPILL`. -/
abbrev E48 (m d : MachineData) : Env := Env.ofMachine d [(B m, 152), (T, 16)] (fun _ => 0) 0

omit [AllocModel] [XHost] in
theorem neg_eval (x : BitVec 64) : UnOp.apply .neg .W64 x = -x := by
  simp only [UnOp.apply, low_W64, ext_W64]

/-- **From 48**: the return with no pair, or the outer head with none done. -/
theorem mid48 {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {blk : BitVec 64} {st : MachineState}
    (hA : At48 k m blk st) : Eventually (stepX) (fun st' => AtR k m blk st' ∨ OH k m blk 0 st') st := by
  have hs := hpre.stk
  have hw1 := hpre.w1
  have hwl := hpre.wLt
  have hnl := hpre.nLt
  have hk := hA.cf.kept
  obtain ⟨hRm, hRn⟩ := hs.frame
  have hT := tbl_map hpre
  have gW := hpre.gW
  have gN := hpre.gNw
  have w0 := hs.wNw
  have hR := congrArg BitVec.toNat (r_eq 144 m)
  have hW := hs.nat
  unfold Apart at gW
  unfold NoWrap at gN w0 hRn
  rw [toNat_add_ofNat _ _ (by omega)] at hR
  let E := E48 m st.data
  have hBT : Apart (B m) 152 T 16 := by
    unfold Apart B
    omega
  have hwf : E.WF := Env.wf_of ⟨⟨hRm.of_kept hk, hs.frame.2⟩, ⟨hT.of_kept hk, hpre.gNw⟩, trivial⟩
    (List.Pairwise.cons (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hBT)
      (List.pairwise_singleton _ _))
  obtain ⟨hg0, hg1⟩ := tbl_keep hpre hA.body
  have hm : Match E S48 st.data := by
    have h0 : Match E (init [152, 16] [(.rsp, .ptr 0 8)] [(tL, 1)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 8).symm, trivial⟩ ⟨rfl, trivial⟩
        trivial
        trivial
    refine (h0.withAlign ?_).withKnownWords ?_
    · rw [Env.base_eq (b := T) (n := 16) rfl]; exact hpre.gAl
    · intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact ⟨rfl, T, 16, rfl, (hT.of_kept hk).shift (by decide), by rw [BitVec.add_zero]; exact hg0⟩
      · exact ⟨rfl, T, 16, rfl, (hT.of_kept hk).shift (by decide), hg1⟩
  have hnl' : nOf m < 2 ^ 64 := by omega
  have hrem : (Sym.bin .sub .W64 (.reg .r15) (.reg .rdx)).eval E =
      BitVec.ofNat 64 (pairsOf m * (2 * wOf m)) := by
    show BinOp.apply .sub .W64 (reg st.data .r15) (reg st.data .rdx) = _
    rw [sub_eval, hA.r15, hA.rdx, ofNat_toNat64 (reg m .rdx)]
    exact sub_mod _ _ hnl'
  have h14 : (Sym.reg .r14).eval E = BitVec.ofNat 64 (2 * wOf m) := hA.r14
  have hPw : pairsOf m * (2 * wOf m) ≤ nOf m := Nat.div_mul_le_self _ _
  have hcond : ∀ b : Bool, (SBool.or (SBool.cmp .ult .W64 (.reg .r14) (.bin .sub .W64 (.reg .r15) (.reg .rdx)))
      (SBool.cmp .eq .W64 (.reg .r14) (.bin .sub .W64 (.reg .r15) (.reg .rdx)))).eval E = b →
      (b = true ↔ 1 ≤ pairsOf m) := by
    intro b hb
    simp only [SBool.eval] at hb
    rw [h14, hrem, ult_nat _ _ (by omega) (by omega), eq_nat _ _ (by omega) (by omega)] at hb
    rw [← hb, ← cond_iff (pairsOf m) (2 * wOf m) (by omega)]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
  ok_split wL_ok with hax1 hbx1 hsi1 hsp1 h131 h151 hk1 hv51 hv61 hv71 hw481 hww1 hr1 hsp2 hmem2 hr2
  simp only [keeps, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hk1
  obtain ⟨hcx1, h81, h111, h121, h141⟩ := hk1
  refine walk_then hp wL hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inr ?_), fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ (.inl ?_), trivial⟩
  · -- `width` at least `2 ^ 63`: excluded.
    exfalso
    have h : (BinOp.apply .and .W64 (reg st.data .rcx) (reg st.data .rcx)).msb = true := by
      have := hc.1
      simp only [SBool.eval, low_W64] at this
      exact this
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self, hA.rcx, BitVec.msb_eq_decide,
      decide_eq_true_eq] at h
    unfold wOf at hwl
    omega
  · -- A pair at least: the outer head.
    have hp1 := (hcond _ hc1.2.1).mp rfl
    have hwf1 : writesWithin wL.S1 [(0, 48, 56)] = true := hww1
    have hf : SameOutside st.data.dmem st1.data.dmem (InRange (B m + BitVec.ofNat 64 48) 8) := by
      have h := hm1.sameOutside_range hwf hwf1 (r := 0) (b := B m) (sz := 152) (lo := 48) (hi := 56) rfl
        (hs.frame.2.mono (by omega)) (by decide)
      exact h
    have hbody := Body.step hs hA.body hf (fun q h => .inl (h.widen0 (by decide) (hs.frame.2.mono (by omega))))
      (hm1.kept hwf)
    refine ⟨hpc1, ⟨by omega, ?_, ?_, (hm1.regs .r11 _ h111).trans hA.r11, (hm1.regs .rcx _ hcx1).trans hA.rcx,
      (hm1.regs .rsi _ hsi1).trans (by rw [Nat.zero_mul]; rfl), ?_, ?_, ?_, ?_,
      (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 8), ?_⟩, (hm1.regs .r8 _ h81).trans hA.r8,
      (hm1.regs .r14 _ h141).trans hA.r14, (hm1.regs .r15 _ h151).trans (hrem.trans (by rw [Nat.sub_zero])),
      hA.cf.walk hm1 hwf hwf1 (r := 0) (sz := 152) rfl (avoid_ws m (by decide)) (by
        intro q hq hne
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        exact absurd rfl hne), ?_, fun q hq => absurd hq (by rw [Nat.zero_mul]; omega), hbody⟩
    · refine (hm1.regs .r12 _ h121).trans ?_
      rw [Nat.mul_zero, BitVec.add_zero]
      exact hA.r12
    · refine (hm1.regs .r13 _ h131).trans ?_
      show BinOp.apply .add .W64 (reg st.data .r12) (BinOp.apply .shl .W64 (reg st.data .rcx) (BitVec.ofNat 64 4)) = _
      rw [add_eval, shl_eval _ 4 rfl, hA.r12, hA.rcx, Nat.mul_zero, Nat.zero_add,
        show (reg m .rcx).toNat * 2 ^ 4 = 16 * wOf m by unfold wOf; omega]
      rfl
    · refine (hm1.regs .rbx _ hbx1).trans ?_
      show UnOp.apply .neg .W64 (reg st.data .rcx) = _
      rw [neg_eval, hA.rcx]
    · refine (hm1.vregs .mm5 _ hv51).trans ?_
      show VBin.apply (.unpack 64 false) .W128 ((VSym.lanes4 (.reg .r13) (.lit 0) (.lit 0) (.lit 0)).eval E)
        ((VSym.lanes4 (.reg .rbp) (.lit 0) (.lit 0) (.lit 0)).eval E) = _
      rw [ev4, ev4]
      show VBin.apply _ _
        (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ reg st.data .r13)).zeroExtend 512)
        (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ reg st.data .rbp)).zeroExtend 512) = _
      rw [hA.r13, hA.rbp]
      rfl
    · refine (hm1.vregs .mm6 _ hv61).trans ?_
      show VBin.apply .xor .W128 (c5V.eval E) ((VSym.lanes4 (.reg .rbp) (.lit 0) (.lit 0) (.lit 0)).eval E) = _
      rw [ev4]
      show VBin.apply _ _ (VBin.apply (.unpack 64 false) .W128
        ((VSym.lanes4 (.reg .r13) (.lit 0) (.lit 0) (.lit 0)).eval E)
        ((VSym.lanes4 (.reg .rbp) (.lit 0) (.lit 0) (.lit 0)).eval E))
        (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ reg st.data .rbp)).zeroExtend 512) = _
      rw [ev4, ev4]
      show VBin.apply _ _ (VBin.apply _ _
        (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ reg st.data .r13)).zeroExtend 512)
        (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ reg st.data .rbp)).zeroExtend 512))
        (((BitVec.ofNat 64 0 ++ BitVec.ofNat 64 0) ++ (BitVec.ofNat 64 0 ++ reg st.data .rbp)).zeroExtend 512) = _
      rw [hA.r13, hA.rbp]
      rfl
    · exact (hm1.vregs .mm7 _ hv71).trans (LayerMulAdd.tV_val _)
    · refine (hm1.word hwf (r := 0) (sz := 152) (by rw [hr1]; rfl) rfl (by decide)).trans ?_
      rw [hw481]
      show BinOp.apply .shl .W64 (reg st.data .rcx) (BitVec.ofNat 64 5) = _
      rw [shl_eval _ 5 rfl, hA.rcx]
      congr 1
      unfold wOf
      omega
    · rw [Nat.zero_mul]
      refine hA.vec.keep hf fun p hp i hi hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      have hn : (B m).toNat + 152 ≤ 2 ^ 64 := hs.frame.2
      rcases hp with rfl | rfl | rfl <;> revert hx <;> rw [BitVec.add_assoc, ← BitVec.ofNat_add] <;> range_omega
  · -- No pair: the return.
    have hp0 : pairsOf m = 0 := by
      have := hcond _ hc1.1
      simp only [Bool.false_eq_true, false_iff] at this
      omega
    have hl0 : lenOf m = 0 := by unfold lenOf; rw [hp0, Nat.zero_mul]
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem2
    refine ⟨hpc1, (hm1.regs .rsp _ hsp2).trans (eval_ptr rfl 8),
      ⟨hd ▸ hA.cf.words, hm1.df.trans hA.cf.df, hd ▸ hA.cf.kept⟩, ?_, ?_, ?_⟩
    · rw [hl0]; exact hA.vec.congr hd
    · rw [hl0]; intro q hq; omega
    · exact hA.body.congr hd

end

end

end X86.Pilot.MlFold
