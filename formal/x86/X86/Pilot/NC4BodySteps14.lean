module

public import X86.Pilot.NC4BodySteps13

/-!
# `skip::sums`' fold body (`New_call_4`), stage 5: the byte loop

Byte `b` of `AtS::eval`'s words (frame `6752 + b`) picks table `b`'s entry (`tbP + 4096 b + 16 byte`), whose two limbs
the loop XORs into R11 and R10 (`foldN`): on to byte `b + 1` or, after the last, to the product (`bstep`).
-/

namespace X86.Pilot.NC4BodySteps14

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyStage2 X86.Pilot.NC4BodySteps1 X86.Pilot.NC4BodySteps2
open X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5 X86.Pilot.NC4BodySteps12 X86.Pilot.NC4BodySteps13

@[expose] public section

/-- A byte's one-byte load is the byte. -/
theorem wordN1 {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) :
    (wordN d a 1).toNat = ((d.get? a).getD 0).toNat := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
  rw [BitVec.add_zero] at hb
  have h := loadInt_of_get? d a 1 (fun _ => b) fun i hi => by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero, hb]
  unfold wordN
  rw [h, hb]
  simp only [List.range_one, List.map_cons, List.map_nil, Int.ofBytes, List.foldr_cons, List.foldr_nil, Int.zero_mul,
    Int.zero_add, Option.getD_some, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
  have := b.toNat_lt
  omega

/-- The entry offset of a byte `x`. -/
theorem idx_eval [Labels] (E : Env) (b : Nat) (hx : (E.load 0 (6752 + b) 1).toNat < 256) :
    (idxS b).eval E = BitVec.ofNat 64 (16 * (E.load 0 (6752 + b) 1).toNat) := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (E.load 0 (6752 + b) 1)) (BitVec.ofNat 64 4) = _
  generalize E.load 0 (6752 + b) 1 = x at hx ⊢
  simp only [BinOp.apply, UnOp.apply]
  rw [show shiftCount Width.W32 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [ low, ext, Width.bits, BitVec.toNat_setWidth,
    BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]
  omega

section
variable [XHostV]

/-- **A byte of the byte loop**: its table's entry XORed in, on to the next byte or the product. -/
theorem bstep {k : Nat} (hp : Placed code k) {c : Cf} {m : MachineData} (hpre : Pre m) (hb5 : BP5 m)
    {i j t b : Nat} (ht5 : TP5 m j) (st : MachineState) (hH : H442 k c m i j t b st) :
    Eventually (stepX) (fun st' => H442 k c m i j t (b + 1) st' ∨ H460 k c m i j t st') st := by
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
  refine walk_cases hp hlv hwf (fun lf hlf => noCall_ret (Bool.and_eq_true_iff.mp (hall lf hlf)).1 _ k) hH.pc hm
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
