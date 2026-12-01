module

public import X86.Cfg.SpecWNC4BodyS12
public import X86.Cfg.SpecWNC4WTAll
public import X86.Pilot.NC4BodySteps15

/-!
# `skip::sums`' fold body, every step's writes confined: the sums' loops
-/

namespace X86.Pilot.NC4BodySteps12

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel2 X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyStage2
open X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2 X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5

@[expose] public section

section
variable [XHostV]

/-- **From the end of `block_sums`' loops to turn 0's head.** -/
theorem s367W {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb1 : BP1 m) (hb5 : BP5 m)
    {i j : Nat} (st : MachineState) (hH : H367 k c m i j (rowAcc m j 40) st) :
    Eventually (X86.wstep (Wt m)) (H381 k c m i j 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.kz
  have hI := hK.bk.it
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmC : Mapped st.data.dmem (fcP m) 40 := hb1.fMap.of_kept hk
  have hmA : Mapped st.data.dmem (atP m) 48 := hb5.aMap.of_kept hk
  have hwA : word st.data.dmem (fcP m + BitVec.ofNat 64 16) = atP m :=
    rdW hpre hle hI.dn.frame hb1.fNw hb1.fK hb1.fO (by omega)
  have fN := hb1.fNw
  have aN := hb5.aNw
  have fK := hb1.fK
  have aK := hb5.aK
  have af := hb5.af
  rw [NoWrap] at hnF hnS fN aN
  unfold Apart at fK aK af
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (fcP m, 40), (atP m, 48)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E S367 st.data := by
    have h0 : Match E (fr [40, 48]) st.data := by match_auto using [fr] [hI.rsp, hI.fx.rbp]
    exact (h0.withAlias (alias_ld (r0 := 0) (r := 2) rfl hmF (by decide) rfl hI.fx.c32)).withAlias
      (alias_ld (r0 := 2) (r := 3) rfl hmC (by decide) rfl hwA)
  ok_split w367_ok with f0 rax0 rcx0 rdx0 rsi0 rdi0 r80 r130 kp0 ww0 rg0
  unfold frOk at f0
  ok_split f0 with hsp hbp
  unfold kp at kp0
  have hlC : ∀ o, o + 8 ≤ 40 → E.load 2 o 8 = word m.dmem (fcP m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq rfl hmC ho).trans (rdW hpre hle hI.dn.frame hb1.fNw hb1.fK hb1.fO ho)
  have hlA : ∀ o, o + 8 ≤ 48 → E.load 3 o 8 = word m.dmem (atP m + BitVec.ofNat 64 o) := fun o ho =>
    (load_eq rfl hmA ho).trans (rdW hpre hle hI.dn.frame hb5.aNw hb5.aK hb5.aO ho)
  have hl72 : E.load 0 72 8 = BitVec.ofNat 64 j := (load_eq rfl hmF (by decide)).trans hK.w72
  walk_leavesW hp w367 hwf (allWithin_box (r := 0) (lo := 0) (hi := 92032) w367 w367_w rfl (by decide) (covF hpre))
    hH.pc hm []
  have hf1 := frW hm' hwf ww0 rfl (by decide)
  have hX : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => absurd hq List.not_mem_nil
  have hK0 : K8 c m i j st := ⟨hI, hK.bk.ge, hK.bk.lt, hK.bk.w40, hK.bk.w48, hK.bk.w56, hK.w64, hK.w72, hK.rows⟩
  refine .done _ ⟨hpc', k8_keep hpre hK0 hf1 (fun p hp => absurd hp (hX p)) (by reg_auto [hI.rsp])
    (by reg_auto [hI.r12]) (by reg_auto [hI.fx.rbp]) hm'.df (hm'.kept hwf), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, by decide,
    by rw [reg_of hm' r80]; rfl, fun w hw => ?_⟩
  · rw [reg_of hm' rax0]
    exact hlC 32 (by omega)
  · rw [reg_of hm' rcx0]
    exact hlA 32 (by omega)
  · rw [reg_of hm' rdx0]
    exact hlA 40 (by omega)
  · rw [reg_of hm' rsi0]
    show (if (SBool.cmp .ult .W64 (.load 3 40 8) (.lit 24)).eval E then E.load 3 40 8 else BitVec.ofNat 64 24) = _
    rw [hlA 40 (by omega)]
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    rw [hlA 40 (by omega)]
    exact min24 (tbL m)
  · rw [reg_of hm' rdi0]
    show BinOp.apply .add .W64 (E.load 2 24 8) (BinOp.apply .shl .W64 (E.load 0 72 8) (BitVec.ofNat 64 4)) = _
    rw [hlC 24 (by omega), hl72]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show shiftCount Width.W64 4#64 = 4 from rfl, shl4]
    rfl
  · rw [reg_of hm' r130]
    exact hl72
  · rw [fw_keep hpre hf1 (by omega) fun p hp => absurd hp (hX p), hK.bk.acc w hw]
    exact BitVec.xor_zero.symm

end

end

end X86.Pilot.NC4BodySteps12

namespace X86.Pilot.NC4BodySteps13

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyModel5 X86.Pilot.NC4BodyStage2
open X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2 X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5
open X86.Pilot.NC4BodyWalks4 X86.Pilot.NC4BodySteps11 X86.Pilot.NC4BodySteps12 X86.Pilot.NC4BodyEval2

@[expose] public section

section
variable [XHostV]

/-- **A turn's sums**: on to the byte loop, or with no tables to the product. -/
theorem tstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb4 : BP4 m) {i j t : Nat}
    (ht5 : TP5 m j) (st : MachineState) (hH : H381 k c m i j t st) :
    Eventually (X86.wstep (Wt m)) (fun st' => H442 k c m i j t 0 st' ∨ H460 k c m i j t st') st := by
  have hG := hH.g8
  obtain ⟨hwf, hm⟩ := t_match hpre hb4 hH
  obtain ⟨lv, hlv, hall⟩ := wT_some hH.lt
  refine walk_casesW hp hlv hwf (fun lf hlf => noCall_ret (Bool.and_eq_true_iff.mp (hall lf hlf)).1 _ k)
    (fun lf hlf => mem_of_allOf
      (allWithin_box (r := 0) (lo := 0) (hi := 92032) hlv (wT_w hH.lt) rfl (by decide) (covF hpre)) hlf) hH.pc hm
    fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
  obtain ⟨-, hL⟩ := Bool.and_eq_true_iff.mp (hall lf hlf)
  rcases Bool.or_eq_true_iff.mp hL with hL | hL
  · exact (trap_false hc (Bool.and_eq_true_iff.mp hL).2 (cU_true _ hG.r13 hG.rax ht5.jlt)).elim
  obtain ⟨hmem, hst⟩ := Bool.and_eq_true_iff.mp hL
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ := tpost hpre hH rfl hwf hm' hmem
  have hz := zC_eval (Env.ofMachine st.data (RT m) (fun _ => 0) 0) hG.rdx
  rcases Bool.or_eq_true_iff.mp hst with h4 | h6
  · ok_split h4 with hs hbx h14 hcz
    rw [hs] at hpc'
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hcz
    have hzf : zC.eval (Env.ofMachine st.data (RT m) (fun _ => 0) 0) = false := by
      rcases Bool.or_eq_true_iff.mp hq' with h | h <;> rw [beq_iff_eq.mp h] at hq
      · exact hc.of_mem hq
      · have := hc.of_mem hq
        simp only [SBool.eval, Bool.not_eq_true'] at this
        exact this
    rw [hz] at hzf
    have hn : 0 < nbN m := by
      have : tbL m ≠ 0 := by simpa using hzf
      have : (tbL m).toNat ≠ 0 := fun h => this (BitVec.eq_of_toNat_eq h)
      unfold nbN
      omega
    refine .done _ (.inl ⟨hpc', p1, p2, hH.lt, hn, p3, p4, ?_, ?_, p5, p6, p7, p8⟩)
    · rw [reg_of hm' hbx, Nat.mul_zero, BitVec.add_zero]
      exact hG.rcx
    · rw [reg_of hm' h14]
      rfl
  · ok_split h6 with hs hcz
    rw [hs] at hpc'
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hcz
    rw [beq_iff_eq.mp hq'] at hq
    have hzt := hc.of_mem hq
    rw [hz] at hzt
    have hn : nbN m = 0 := by
      have : tbL m = 0 := by simpa using hzt
      unfold nbN
      rw [this]
      rfl
    refine .done _ (.inr ⟨hpc', p1, p2, hH.lt, p3, p4, ?_, ?_, p8⟩)
    · rw [p5]
      unfold ev
      rw [hn]
      rfl
    · rw [p6]
      unfold ev
      rw [hn]
      rfl

end

end

end X86.Pilot.NC4BodySteps13

namespace X86.Pilot.NC4BodySteps14

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyStage2 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2
open X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5 X86.Pilot.NC4BodySteps12 X86.Pilot.NC4BodySteps13

@[expose] public section

section
variable [XHostV]

/-- **A byte of the byte loop**: its table's entry XORed in, on to the next byte or the product. -/
theorem bstepW {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb5 : BP5 m)
    {i j t b : Nat} (ht5 : TP5 m j) (st : MachineState) (hH : H442 k c m i j t b st) :
    Eventually (X86.wstep (Wt m)) (fun st' => H442 k c m i j t (b + 1) st' ∨ H460 k c m i j t st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.k8
  have hI := hK.it
  have hG := hH.g8
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  have hb := hH.lb
  have hn24 : nbN m ≤ 24 := Nat.min_le_right _ _
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have tN := hb5.tNw
  have tK := hb5.tK
  rw [NoWrap] at tN
  unfold Apart at tK
  have hrow : (tbP m + BitVec.ofNat 64 (4096 * b)).toNat = (tbP m).toNat + 4096 * b :=
    toNat_add_ofNat _ _ (by omega)
  have hmR : Mapped st.data.dmem (tbP m + BitVec.ofNat 64 (4096 * b)) 4096 :=
    mapped_sub (hb5.tMap.of_kept hk) hb5.tNw (by omega) (by omega)
  rw [NoWrap] at hnF hnS
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (tbP m + BitVec.ofNat 64 (4096 * b), 4096)]
    (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  -- the byte
  have hby : (E.load 0 (6752 + b) 1).toNat = evB (rowAcc m j 40) t b := by
    rw [load_eqN rfl hmF (by omega), wordN1 (mapped_sub hmF (by rw [NoWrap]; omega)
      (by rw [f_add hpre (by omega)]; omega) (by rw [f_add hpre (by omega)]; omega))]
    have hq : b / 8 < 3 := by omega
    have hw := hH.wds (b / 8) hq
    have hm8 : Mapped st.data.dmem (F m + BitVec.ofNat 64 (6752 + 8 * (b / 8))) 8 :=
      mapped_sub hmF (by rw [NoWrap]; omega) (by rw [f_add hpre (by omega)]; omega)
        (by rw [f_add hpre (by omega)]; omega)
    have := byteOf_word hm8 hw (i := b % 8) (Nat.mod_lt _ (by decide))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 6752 + 8 * (b / 8) + b % 8 = 6752 + b by omega] at this
    rw [this, UInt8.toNat_ofNat']
    rfl
  have hbyl : (E.load 0 (6752 + b) 1).toNat < 256 := by
    rw [hby]
    exact Nat.mod_lt _ (by decide)
  have hix := idx_eval E b hbyl
  have hm : Match E (SB b) st.data := by
    have h0 : Match E (init [92032, 56, 4096] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r14, .lit b),
        (.rbx, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
        hI.fx.rbp.trans (eval_ptr rfl 40).symm, hH.r14,
        hH.rbx.trans ((eval_ptr (r := 2) rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)).withBound ?_
    rw [hix, BitVec.toNat_ofNat, hby]
    have : evB (rowAcc m j 40) t b < 256 := Nat.mod_lt _ (by decide)
    omega
  -- an entry's limb
  have hent : ∀ h < 2, (Sym.loadx 2 (8 * h) (idxS b) 8).eval E =
      word m.dmem (tbP m + BitVec.ofNat 64 (4096 * b + 16 * evB (rowAcc m j 40) t b + 8 * h)) := by
    intro h hh
    have he : evB (rowAcc m j 40) t b < 256 := Nat.mod_lt _ (by decide)
    show E.load 2 (8 * h + ((idxS b).eval E).toNat) 8 = _
    rw [hix, hby, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), load_eq rfl hmR (by omega),
      BitVec.add_assoc, ← BitVec.ofNat_add,
      show 4096 * b + (8 * h + 16 * evB (rowAcc m j 40) t b) = 4096 * b + 16 * evB (rowAcc m j 40) t b + 8 * h
        by omega]
    exact rdW hpre hle hI.dn.frame hb5.tNw hb5.tK hb5.tO (by omega)
  have hsi : E.regs .rsi = BitVec.ofNat 64 (nbN m) := hG.rsi
  obtain ⟨lv, hlv, hall⟩ : ∃ lv, wB b = some lv ∧ ∀ lf ∈ lv, bLeaf b lf = true := by
    have h := bOk_all b (by omega)
    unfold bOk at h
    split at h
    next lv hlv => exact ⟨lv, hlv, fun lf hlf => List.all_eq_true.mp h lf hlf⟩
    next => exact absurd h Bool.false_ne_true
  refine walk_casesW hp hlv hwf (fun lf hlf => noCall_ret (Bool.and_eq_true_iff.mp (hall lf hlf)).1 _ k)
    (fun lf hlf => mem_of_allOf
      (allWithin_box (r := 0) (lo := 0) (hi := 92032) hlv (wB_w b (by omega)) rfl (by decide) (covF hpre)) hlf) hH.pc hm
    fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
  obtain ⟨-, hL⟩ := Bool.and_eq_true_iff.mp (hall lf hlf)
  rcases Bool.or_eq_true_iff.mp hL with hL | hL
  · exact (trap_false hc (Bool.and_eq_true_iff.mp hL).2 (cU_true _ hG.r13 hG.rax ht5.jlt)).elim
  obtain ⟨hmem, hst⟩ := Bool.and_eq_true_iff.mp hL
  unfold bMem at hmem
  ok_split hmem with hreg hfr hkp hww h10 h11
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  unfold kp at hkp
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hkp
  obtain ⟨hax, hcx, hdx, hsi', hdi, h8, h9, h12, h13⟩ := hkp
  have hf1 := frW hm' hwf hww (m := m) (sz := 92032) rfl (by decide)
  have hX : ∀ p, ¬limF m [] p := fun p ⟨q, hq, _⟩ => absurd hq List.not_mem_nil
  have hK' := k8_keep hpre hK hf1 (fun p hp => absurd hp (hX p))
    (by rw [← rsp_fold, reg_of hm' hsp]; exact eval_ptr rfl 32) (by rw [reg_of hm' h12]; exact hI.r12)
    (by rw [reg_of hm' hbp, hI.fx.rbp]; exact eval_ptr rfl 40) hm'.df (hm'.kept hwf)
  have hG' : G8 m j st' := ⟨by rw [reg_of hm' hax]; exact hG.rax, by rw [reg_of hm' hcx]; exact hG.rcx,
    by rw [reg_of hm' hdx]; exact hG.rdx, by rw [reg_of hm' hsi']; exact hG.rsi, by rw [reg_of hm' hdi]; exact hG.rdi,
    by rw [reg_of hm' h13]; exact hG.r13⟩
  have hA' := accT_keep hpre hH.acc hf1 fun p hp => absurd hp (hX p)
  have hr10 : st'.data.regs.get64 .r10 = foldN m (rowAcc m j 40) t 1 (b + 1) := by
    rw [reg_of hm' h10]
    show BinOp.apply .xor .W64 (E.regs .r10) ((Sym.loadx 2 8 (idxS b) 8).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 8 = 8 * 1 from rfl, hent 1 (by decide)]
    exact congrArg (· ^^^ _) hH.r10
  have hr11 : st'.data.regs.get64 .r11 = foldN m (rowAcc m j 40) t 0 (b + 1) := by
    rw [reg_of hm' h11]
    show BinOp.apply .xor .W64 (E.regs .r11) ((Sym.loadx 2 0 (idxS b) 8).eval E) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [show 0 = 8 * 0 from rfl, hent 0 (by decide)]
    exact congrArg (· ^^^ _) hH.r11
  have heq : (eqS b).eval E = decide (nbN m = b + 1) := by
    simp only [eqS, SBool.eval, Sym.eval, CmpOp.apply, low_W64, hsi]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
      exact this
    · intro h
      rw [h]
  rcases Bool.or_eq_true_iff.mp hst with h4 | h6
  · ok_split h4 with hs hbx h14 hcz
    rw [hs] at hpc'
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hcz
    rw [beq_iff_eq.mp hq'] at hq
    have h1 := hc.of_mem hq
    simp only [SBool.eval, heq, Bool.not_eq_true', decide_eq_false_iff_not] at h1
    refine .done _ (.inl ⟨hpc', hK', hG', hH.lt, by omega, by rw [reg_of hm' h8]; exact hH.r8,
      by rw [reg_of hm' h9]; exact hH.r9, ?_, by rw [reg_of hm' h14]; rfl, hr10, hr11,
      fun q hq => (fw_keep hpre hf1 (by omega) fun p hp => absurd hp (hX p)).trans (hH.wds q hq), hA'⟩)
    rw [reg_of hm' hbx]
    refine (eval_ptr (r := 2) rfl 4096).trans ?_
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 4096 * b + 4096 = 4096 * (b + 1) by omega]
  · ok_split h6 with hs hcz
    rw [hs] at hpc'
    obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hcz
    rw [beq_iff_eq.mp hq'] at hq
    have h1 := hc.of_mem hq
    simp only [SBool.eval, heq, Bool.not_eq_false', decide_eq_true_eq] at h1
    refine .done _ (.inr ⟨hpc', hK', hG', hH.lt, by rw [reg_of hm' h8]; exact hH.r8,
      by rw [reg_of hm' h9]; exact hH.r9, ?_, ?_, hA'⟩)
    · rw [hr10]
      unfold ev
      rw [h1]
    · rw [hr11]
      unfold ev
      rw [h1]

end

end

end X86.Pilot.NC4BodySteps14

namespace X86.Pilot.NC4BodySteps15

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyStage2 X86.Pilot.NC4BodySteps1
open X86.Pilot.NC4BodySteps2 X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5 X86.Pilot.NC4BodySteps12
open X86.Pilot.NC4BodySteps13 X86.Pilot.NC4BodyEval3

@[expose] public section

section
variable [XHostV]

omit [XHostV] in
/-- A turn's writes: its slot, in the frame. -/
theorem xMem_cov {m : MachineData} (hpre : Pre m) {t : Nat} (ht : t < 130) {env : Env}
    (h0 : env.regions[0]? = some (F m, 92032)) {S : SState} (h : xMem t S = true) :
    ∀ a, Written env S a → Wt m a := by
  obtain ⟨tp1, tp2, tp3, tp4, tp5, tp6⟩ := X86.Pilot.NC4BodyEval.tFacts ht
  unfold xMem at h
  ok_split h with hreg hfr hkp hdi hww hwd
  refine written_box (r := 0) (lo := 0) (hi := 92032) hww h0 (show limIn _ 0 92032 = true from ?_) (covF hpre)
  simp only [limIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_self_eq_true,
    decide_eq_true_eq, true_and, slO]
  omega

/-- **A turn's product.** -/
theorem xstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j t : Nat} (ht5 : TP5 m j)
    (st : MachineState) (hH : H460 k cF m i j t st) :
    Eventually (X86.wstep (Wt m)) (fun st' => (t < 129 ∧ H381 k cF m i j (t + 1) st') ∨
      (t = 129 ∧ (T48 k cF m i (j + 1) st' ∨ A495 k cF m i st'))) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := gp hpre
  have hK := hH.k8
  have hI := hK.it
  have hG := hH.g8
  have hle := Nat.le_of_lt hI.lt
  have hk := hI.fx.cf.kept
  have ht := hH.lt
  obtain ⟨-, -, hp162, -, -, -⟩ := NC4BodyEval.tFacts ht
  obtain ⟨hmF, hnF⟩ := mapF hpre hk
  obtain ⟨hmS, hnS⟩ := mapSA hpre hk
  have hmE : Mapped st.data.dmem (tkP m + BitVec.ofNat 64 (16 * j)) 16 := ht5.eMap.of_kept hk
  have eN := ht5.eNw
  have eK := ht5.eK
  rw [NoWrap] at hnF hnS eN
  unfold Apart at eK
  pre_facts hpre
  let E := Env.ofMachine st.data [(F m, 92032), (SA m, 56), (tkP m + BitVec.ofNat 64 (16 * j), 16)] (fun _ => 0) 0
  have hwf : E.WF := by env_auto
  have hm : Match E (SX t) st.data := by
    have h0 : Match E (init [92032, 56, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 1 40), (.r8, .lit t),
        (.r9, .lit (mpP t)), (.rdi, .ptr 2 0)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hI.rsp.trans (eval_ptr rfl 32).symm,
        hI.fx.rbp.trans (eval_ptr rfl 40).symm, hH.r8, hH.r9,
        hG.rdi.trans ((eval_ptr (r := 2) rfl 0).trans (BitVec.add_zero _)).symm, trivial⟩
        trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by apply align_nat rfl; omega)
  have htk : ∀ h < 2, E.load 2 (8 * h) 8 = tk m j h := fun h hh => by
    rw [load_eq rfl hmE (by omega), rdW hpre hle hI.dn.frame ht5.eNw ht5.eK ht5.eO (by omega), BitVec.add_assoc,
      ← BitVec.ofNat_add]
    rfl
  have hb0 : E.load 2 0 8 = tk m j 0 := htk 0 (by decide)
  have hb1 : E.load 2 8 8 = tk m j 1 := htk 1 (by decide)
  have hL : ∀ o, o + 8 ≤ 92032 → E.load 0 o 8 = fw m st.data.dmem o := fun o ho => load_eq rfl hmF ho
  obtain ⟨lv, hlv, hall⟩ := wX_some ht
  refine walk_casesW hp hlv hwf (fun lf hlf => noCall_ret (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (hall lf hlf)).1).1 _ k)
    (fun lf hlf => xMem_cov hpre ht rfl (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall lf hlf)).1).2)
    hH.pc hm fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
  obtain ⟨⟨-, hmem⟩, hst⟩ := (Bool.and_eq_true_iff.mp (hall lf hlf)).imp_left Bool.and_eq_true_iff.mp
  unfold xMem at hmem
  ok_split hmem with hreg hfr hkp hdi hww hwd
  unfold frOk at hfr
  ok_split hfr with hsp hbp
  have h12 : lf.S.reg .r12 = some (.reg .r12) := by
    unfold kp at hkp
    split at hkp <;> simp at hkp <;> simp [hkp]
  have hl : limIn [(0, slO t, slO t + 32)] 0 92032 = true := by
    simp only [limIn, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_self_eq_true,
      decide_eq_true_eq, true_and, slO]
    omega
  have hf1 := frW hm' hwf hww (m := m) (sz := 92032) rfl hl
  have hX : ∀ p, limF m [(0, slO t, slO t + 32)] p →
      (F m).toNat + slO t ≤ p.toNat ∧ p.toNat < (F m).toNat + slO t + 32 := by
    rintro p ⟨q, hq, a, b⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    exact ⟨a, b⟩
  have hK' := k8_keep hpre hK hf1 (fun p hp => by have := hX p hp; unfold W8 Lo Cs slO at *; omega)
    (by rw [← rsp_fold, reg_of hm' hsp]; exact eval_ptr rfl 32) (by rw [reg_of hm' h12]; exact hI.r12)
    (by rw [reg_of hm' hbp, hI.fx.rbp]; exact eval_ptr rfl 40) hm'.df (hm'.kept hwf)
  have hW : ∀ o, o + 8 ≤ 92032 → fw m st'.data.dmem o = (loadSym lf.S.mem 0 o 8).eval E :=
    fun o ho => hm'.word hwf (r := 0) (sz := 92032) (by rw [hreg]; rfl) rfl ho
  have hA' : AccT cF m i j (t + 1) st'.data.dmem := by
    intro w hw
    by_cases hs : mpP t = w / 4
    · have he := Nat.mod_lt w (show 0 < 4 by decide)
      rw [show 1568 + 8 * w = slO t + 8 * (w % 4) by unfold slO; omega, hW _ (by unfold slO; omega),
        beq_iff_eq.mp (List.all_eq_true.mp hwd (w % 4) (List.mem_range.mpr he)), pr_eval E _ he,
        hL _ (by unfold slO; omega), show slO t + 8 * (w % 4) = 1568 + 8 * w by unfold slO; omega, hH.acc w hw,
        show E.regs .r11 = ev m j t 0 from hH.r11, show E.regs .r10 = ev m j t 1 from hH.r10, hb0, hb1]
      show _ = _ ^^^ (cAcc m j t w ^^^ if mpP t = w / 4 then pw m j t (w % 4) else 0)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs), BitVec.xor_assoc]
      rfl
    · rw [fw_keep hpre hf1 (by omega) fun p hp => by have := hX p hp; unfold slO at this; omega, hH.acc w hw]
      show _ = _ ^^^ (cAcc m j t w ^^^ if mpP t = w / 4 then pw m j t (w % 4) else 0)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      exact (congrArg _ BitVec.xor_zero).symm
  by_cases h9 : t < 129
  · simp only [h9, ↓reduceIte] at hst hkp
    ok_split hst with hs h8
    rw [hs] at hpc'
    unfold kp at hkp
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hkp
    obtain ⟨hax, hcx, hdx, hsi, -, h13⟩ := hkp
    refine .done _ (.inl ⟨h9, hpc', hK', ⟨by rw [reg_of hm' hax]; exact hG.rax,
      by rw [reg_of hm' hcx]; exact hG.rcx,
      by rw [reg_of hm' hdx]; exact hG.rdx, by rw [reg_of hm' hsi]; exact hG.rsi, ?_,
      by rw [reg_of hm' h13]; exact hG.r13⟩, by omega, by rw [reg_of hm' h8]; rfl, hA'⟩)
    rw [reg_of hm' hdi]
    exact (eval_ptr (r := 2) rfl 0).trans (BitVec.add_zero _)
  · have ht9 : t = 129 := by omega
    subst ht9
    simp only [show ¬(129 : Nat) < 129 by decide, ↓reduceIte] at hst
    have hcE : cE.eval E = (BitVec.ofNat 64 (j + 1) == hiV m i) := by
      simp only [cE, SBool.eval, Sym.eval, CmpOp.apply, low_W64]
      rw [hL 64 (by decide), hL 40 (by decide), hK.w64, hK.w40]
    have hlt := hK.lt
    have hA130 : AccT cF m i j 130 st'.data.dmem := hA'
    refine .done _ (.inr ⟨rfl, ?_⟩)
    rcases Bool.or_eq_true_iff.mp hst with h4 | h5
    · ok_split h4 with hs h8 hcz
      rw [hs] at hpc'
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hcz
      rw [beq_iff_eq.mp hq'] at hq
      have h1 := hc.of_mem hq
      simp only [SBool.eval, hcE, Bool.not_eq_true', beq_eq_false_iff_ne] at h1
      have hne := ofNat_ne h1
      refine .inl ⟨hpc', hK'.it, by have := hK.ge; omega, by unfold hiN at hlt ⊢; omega, ?_, hK'.w40, hK'.w48,
        hK'.w56, acc_next hK.ge hA130⟩
      rw [reg_of hm' h8]
      exact (hL 64 (by decide)).trans hK.w64
    · ok_split h5 with hs hbx h14 hcz
      rw [hs] at hpc'
      obtain ⟨q, hq, hq'⟩ := List.any_eq_true.mp hcz
      rw [beq_iff_eq.mp hq'] at hq
      have h1 := hc.of_mem hq
      simp only [SBool.eval, hcE, Bool.not_eq_false', beq_iff_eq] at h1
      have heq := ofNat_eq h1 (by unfold hiN at hlt; omega)
      refine .inr ⟨hpc', hK'.it, ?_, ?_, ?_⟩
      · rw [reg_of hm' hbx]
        exact (hL 56 (by decide)).trans hK.w56
      · rw [reg_of hm' h14]
        exact (hL 48 (by decide)).trans hK.w48
      · have := acc_next hK.ge hA130
        rwa [show j + 1 = hiN m i from heq] at this

end

end

end X86.Pilot.NC4BodySteps15
