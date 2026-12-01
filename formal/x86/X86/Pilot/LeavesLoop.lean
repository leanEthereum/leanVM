module

public import X86.Pilot.LeavesCalls
import all X86.Pilot.LeavesWalks

/-!
# `leaf::Formula::leaves`: back from `mul_base_unreduced`

The accumulators the spill XOR the products; the next term's head (`LH` at `t + 1`) or, after the last, `reduce`
(`mStep`).
-/

namespace X86.Pilot.LeavesLoop

open X86.Sym X86.Code.F.Leaves_4f5325c5 X86.Pilot.LeavesWalks X86.Pilot.LeavesModel X86.Pilot.LeavesInv
  X86.Pilot.LeavesGeo X86.Pilot.LeavesCalls

@[expose] public section

/-- The registers a leaf leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

theorem keeps_reg [Labels] {env : Env} {S : SState} {d : MachineData} (hm : Match env S d) {qs : List Reg64}
    (h : keeps S qs = true) {q : Reg64} (hq : q ∈ qs) : d.regs.get64 q = env.regs q :=
  hm.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp h q hq))

/-- Accumulator `r` (YMM `r`) back in the loop: its spill XOR `mul_base_unreduced`'s output. -/
def accM (r : Nat) : VSym :=
  .lanes4 (.bin .xor .W64 (.load 0 (736 + 32 * (7 - r)) 8) (.load 0 (256 + 32 * (7 - r)) 8))
    (.bin .xor .W64 (.load 0 (744 + 32 * (7 - r)) 8) (.load 0 (264 + 32 * (7 - r)) 8))
    (.bin .xor .W64 (.load 0 (752 + 32 * (7 - r)) 8) (.load 0 (272 + 32 * (7 - r)) 8))
    (.bin .xor .W64 (.load 0 (760 + 32 * (7 - r)) 8) (.load 0 (280 + 32 * (7 - r)) 8))

theorem wM_ok : ((wM.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) && wM.S0.reg .rsp == some (.ptr 0 128) &&
    keeps wM.S0 [.rbx, .r14, .rbp] && wM.S0.mem == [] &&
    (List.range 8).all (fun r => wM.S0.vreg (ymms.getD r .mm0) == some (accM r))) &&
    (wM.S1.reg .rsi == some (.ptr 0 256) && wM.S1.reg .rdi == some (.ptr 0 544) && wM.S1.reg .rsp == some (.ptr 0 120)
        &&
    wM.S1.reg .rbx == some (.ptr 0 544) && wM.S1.reg .r14 == some (.load 0 216 8) &&
    wM.S1.reg .r15 == some (.load 0 208 8) && keeps wM.S1 [.rbp] &&
    (List.range 32).all (fun w => loadSym wM.S1.mem 0 (256 + 8 * w) 8 ==
      .bin .xor .W64 (.load 0 (736 + 8 * w) 8) (.load 0 (256 + 8 * w) 8)) &&
    writesWithin wM.S1 [(0, 120, 128), (0, 256, 512)])) = true := by decide +kernel

/-- An accumulator back in the loop, lane by lane. -/
theorem accLanes [Labels] {E1 E2 : Env} {r : Nat}
    (hl : ∀ l < 4, (Sym.bin .xor .W64 (.load 0 (736 + 8 * (4 * (7 - r) + l)) 8)
      (.load 0 (256 + 8 * (4 * (7 - r) + l)) 8)).eval E1 = E2.vars (4 * r + l)) :
    (accM r).eval E1 = (vz r).eval E2 := by
  have e0 := hl 0 (by decide)
  have e1 := hl 1 (by decide)
  have e2 := hl 2 (by decide)
  have e3 := hl 3 (by decide)
  rw [show 736 + 8 * (4 * (7 - r) + 0) = 736 + 32 * (7 - r) by omega,
    show 256 + 8 * (4 * (7 - r) + 0) = 256 + 32 * (7 - r) by omega, Nat.add_zero] at e0
  rw [show 736 + 8 * (4 * (7 - r) + 1) = 744 + 32 * (7 - r) by omega,
    show 256 + 8 * (4 * (7 - r) + 1) = 264 + 32 * (7 - r) by omega] at e1
  rw [show 736 + 8 * (4 * (7 - r) + 2) = 752 + 32 * (7 - r) by omega,
    show 256 + 8 * (4 * (7 - r) + 2) = 272 + 32 * (7 - r) by omega] at e2
  rw [show 736 + 8 * (4 * (7 - r) + 3) = 760 + 32 * (7 - r) by omega,
    show 256 + 8 * (4 * (7 - r) + 3) = 280 + 32 * (7 - r) by omega] at e3
  unfold accM vz
  simp only [VSym.eval]
  rw [e0, e1, e2, e3]
  rfl

theorem toN (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lt64 {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem andL {a b : Bool} (h : (a && b) = true) : a = true := by simp_all
theorem andR {a b : Bool} (h : (a && b) = true) : b = true := by simp_all

theorem add1 (t : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (t + 1) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [← BitVec.ofNat_add]

variable [XHostV]

omit [XHostV] in
theorem termsN_lt (m : MachineData) : termsN m < 2 ^ 64 := (sw m 16).isLt

/-- The frame alone, with `ret` the call's return address. -/
theorem envF {m : MachineData} (hpre : Pre m) {st : MachineState} (hB : Base m st) (ret : BitVec 64) :
    (Env.ofMachine st.data [(FB m, 1024)] (fun _ => 0) ret).WF := by
  obtain ⟨hmF, hnF⟩ := mapFB hpre hB.cf.kept
  exact Env.wf_of ⟨⟨hmF, hnF⟩, trivial⟩ (List.pairwise_singleton _ _)

theorem alignF {m : MachineData} (hpre : Pre m) {d : MachineData} {R : List (BitVec 64 × Nat)} {vars : Nat → BitVec 64}
    {ret : BitVec 64} {sz : Nat} (hr : R[0]? = some (FB m, sz)) :
    ((Env.ofMachine d R vars ret).base 0).toNat % 2 ^ 5 = 0 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  rw [Env.base_eq (b := FB m) (n := sz) hr]
  omega

/-- **Back from `mul_base_unreduced`**: the next term's head, or `reduce` after the last. -/
theorem mStep {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {t : Nat} (st : MachineState) (hM : AM k m t st) :
    Eventually (stepX) (fun st' => LH k m (t + 1) st' ∨ AR k m st') st := by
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
  ok_split andL wM_ok with a_13 a_sp a_kp a_mem a_acc
  ok_split andR wM_ok with b_si b_di b_sp b_bx b_14 b_15 b_kp b_out b_ww
  refine walk_then hp wM hwf (by walk_ret) hM.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st1 ⟨hm1, hc, hpc1⟩ => Eventually.mono ?_ fun _ h => .inr h, trivial⟩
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
    refine redCall hred hpre hpc1 ⟨hC.zr, (hm1.regs .rsp _ b_sp).trans (eval_ptr rfl 120),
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

end X86.Pilot.LeavesLoop
