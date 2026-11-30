module

public import X86.Pilot.WhirCommitPDTKit7
public import X86.Pilot.WhirCommitPDTB2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the slabs' fill loop

`tE`: from `F657 b sb i`, `z657` (region 1 slab `i`'s `ChunksMut`): slab `i` stored, then the next slab
(`F657 b sb (i + 1)`) or, the `2^g` slabs stored, the block's frame words and run 0 (`N678 b sb 0`); `n_runs = 0`
refuted.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

/-- The fill loop's test: another slab fits. -/
theorem turn_iff {sl g i : Nat} (hsl : 0 < sl) (hi : i < 2 ^ g) :
    sl ≤ sl * 2 ^ g - (i + 1) * sl ↔ i + 1 < 2 ^ g := by
  rw [Nat.mul_comm (i + 1), ← Nat.mul_sub]
  constructor
  · intro h
    refine Classical.byContradiction fun hc => ?_
    rw [show 2 ^ g - (i + 1) = 0 by omega, Nat.mul_zero] at h
    omega
  · intro h
    exact Nat.le_mul_of_pos_right _ (by omega)

section
variable [XHost] [AllocModel]

omit [XHost] [AllocModel] in
/-- Slab `i` stored after slabs `< i`. -/
theorem slots_step {a : Args} {p sb : BitVec 64} {b i : Nat} {d d' : DataMem} (h : Slots a p sb b i (fun _ => 0) d)
    (hkeep : ∀ s < i, ∀ o, o + 8 ≤ 24 → word d' (sb + BitVec.ofNat 64 (24 * s + o)) =
      word d (sb + BitVec.ofNat 64 (24 * s + o)))
    (h0 : word d' (sb + BitVec.ofNat 64 (24 * i)) = p + BitVec.ofNat 64 (8 * (b * a.blk + i * a.slab)))
    (h8 : word d' (sb + BitVec.ofNat 64 (24 * i + 8)) = BitVec.ofNat 64 a.slab)
    (h16 : word d' (sb + BitVec.ofNat 64 (24 * i + 16)) = BitVec.ofNat 64 a.run) :
    Slots a p sb b (i + 1) (fun _ => 0) d' := by
  intro s hs
  have tk0 : a.tk 0 = 0 := by unfold Args.tk; simp
  rw [tk0, Nat.add_zero, Nat.sub_zero]
  rcases Nat.lt_or_ge s i with hsi | hsi
  · obtain ⟨e0, e8, e16⟩ := h s hsi
    simp only [tk0, Nat.add_zero, Nat.sub_zero] at e0 e8
    refine ⟨?_, ?_, ?_⟩
    · have := hkeep s hsi 0 (by omega)
      rw [Nat.add_zero] at this
      rw [this, e0]
    · rw [hkeep s hsi 8 (by omega), e8]
    · rw [hkeep s hsi 16 (by omega), e16]
  · obtain rfl : s = i := by omega
    exact ⟨h0, h8, h16⟩

/-- **A turn of the fill loop**: `z657`. -/
theorem tE {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) {m : MachineData} (hpre : Pre SX m)
    {p q : BitVec 64} {b : Nat} {sb : BitVec 64} {i : Nat} {st : MachineState} (hF : F657 SX k m p q b sb i st) :
    Eventually stepX (fun st' => F657 SX k m p q b sb (i + 1) st' ∨ N678 SX k m p q b sb 0 st') st := by
  have g := geo hpre (by omega)
  have hl := hF.lb
  have hb := hl.tb
  have hs := hF.sk
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hl.rsp.trans (G_B0 m)
  have tn := tnum hpre hb.sl
  obtain ⟨hsl57, hbl57, hcw57⟩ := slab_lt hpre hb.sl
  have hsl0 := tn.sl0
  have hbk := tn.blk
  have hi := hF.lt
  have hg7 := tn.g7
  have hpg : 2 ^ (argsOf m).tg ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) hg7
  have hlen := tn.lenB hl.lt tn.nr1 (Nat.zero_le _)
  rw [Nat.add_zero, Nat.add_zero] at hlen
  have hsn := hs.bk.nw
  unfold NoWrap at hsn
  have hsf := blk_out hpre hs.bk (by omega)
  have hi1 : (i + 1) * (argsOf m).slab ≤ (argsOf m).blk := by
    rw [← hbk, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hi
  have e1 : (sb + BitVec.ofNat 64 (24 * i)).toNat = sb.toNat + 24 * i := toNat_add_ofNat _ _ (by omega)
  have map1 := part_ok hs.bk.map hs.bk.nw (Kept.refl _) (b := sb + BitVec.ofNat 64 (24 * i)) (n := 24)
    (by rw [e1]; omega) (by rw [e1]; omega)
  let E := Env.ofMachine st.data [(B0 m, 1168), (sb + BitVec.ofNat 64 (24 * i), 24)] (fun _ => 0)
    (Host.addrOf (k + 730)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩, map1] [hBn', e1, hsn, hsf, g.hB, g.hW, g.sp, hSX, hi, hpg]
  have hm : Match E U657 st.data := by
    match_with using [U657] [hrsp] [hz0]
    · show st.data.regs.get64 .r10 = E.base 1 + BitVec.ofInt 64 16
      rw [hF.r10, Env.base_eq (r := 1) rfl, show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
  have rsiE : E.regs .rsi = BitVec.ofNat 64 (argsOf m).slab := hF.rsi
  have rdxE : E.regs .rdx = BitVec.ofNat 64 ((argsOf m).blk - i * (argsOf m).slab) := hF.rdx
  have hsub : BinOp.apply .sub .W64 (E.regs .rdx) (E.regs .rsi) =
      BitVec.ofNat 64 ((argsOf m).blk - (i + 1) * (argsOf m).slab) := by
    rw [rdxE, rsiE]
    apply BitVec.eq_of_toNat_eq
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_sub, BitVec.toNat_ofNat]
    rw [Nat.succ_mul] at hi1 ⊢
    omega
  have hcond : (SBool.or (.cmp .ult .W64 (.reg .rsi) (.bin .sub .W64 (.reg .rdx) (.reg .rsi)))
      (.cmp .eq .W64 (.reg .rsi) (.bin .sub .W64 (.reg .rdx) (.reg .rsi)))).eval E =
        decide (i + 1 < 2 ^ (argsOf m).tg) := by
    simp only [SBool.eval, Sym.eval]
    rw [hsub, rsiE, ule_or (by omega) (by omega), ← hbk]
    exact decide_eq_decide.mpr (turn_iff hsl0 hi)
  have l88 : E.load 0 88 8 = BitVec.ofNat 64 (argsOf m).nr := tbl_load rfl hBm hb.tt (by simp [tT, tT0]) (by omega)
  have hnr : (SBool.cmp .eq .W64 (.load 0 88 8) (.lit 0)).eval E = false := by
    simp only [SBool.eval, Sym.eval, l88, CmpOp.apply, low_W64, beq_eq_false_iff_ne, ne_eq]
    intro h
    have := congrArg BitVec.toNat h
    rw [tnl (by have := tn.nrS; omega), tnl (by decide)] at this
    have := tn.nr1
    omega
  ok_split z657_ok with cs0 k0 rcx0 rdx0 rsp0 r90 r100 n16 n8 n0 ww0 rg0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13
    w14 w15 w16 w17 w18 w19 w20 w21 w22 w23 w24 w25 w26 w27 w28 w29 w30 w31 w32 w33 w34 w35 w36 w37 w38 w39 w40 w41
    w42 w43 w44 w45 w46 w47 w48 w49 w50 w51 w52 w53 w54 w55 w56 w57 w58 k4 rbx4 rcx4 rdx4 rsi4 rsp4 r94 r104 m104 m56
    m112 m80 o16 o8 o0 ww4 rg4
  wc_open hp z657 hwf hF.pc hm [] as st1 hm1 hc1 hpc1
  · -- the next slab
    have hc : (SBool.or (.cmp .ult .W64 (.reg .rsi) (.bin .sub .W64 (.reg .rdx) (.reg .rsi)))
      (.cmp .eq .W64 (.reg .rsi) (.bin .sub .W64 (.reg .rdx) (.reg .rsi)))).eval E = true := hc1.1
    rw [hcond] at hc
    have hi' : i + 1 < 2 ^ (argsOf m).tg := of_decide_eq_true hc
    obtain ⟨hl1, hf1, hlv1⟩ := LB.walk2 hpre (by omega) hl hs (a := sb + BitVec.ofNat 64 (24 * i)) (n := 24)
      (by rw [e1]; omega) hm1 hwf ww0 rfl rfl rfl
      ((reg_of hm1 rsp0).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)) hlen
    have hk1 := hm1.kept hwf
    have hX : ∀ x, ((∃ r ∈ ([(1, 0, 24)] : List (Nat × Nat × Nat)).filter (fun p => p.1 == 0),
        (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) ∨
        InRange (sb + BitVec.ofNat 64 (24 * i)) 24 x) → InRange (sb + BitVec.ofNat 64 (24 * i)) 24 x := by
      rintro x (⟨r, hr, -⟩ | hx)
      · simp at hr
      · exact hx
    have hW1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (sb + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) =
        (loadSym z657.S0.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [rg0]; rfl) rfl ho
    have nf : ∀ o, o + 8 ≤ 1152 → fw m st1.data.dmem o = fw m st.data.dmem o := fun o ho =>
      fw_keep hf1 fun j hj hx => by
        have h' := hX _ hx
        rw [inRange_iff (by rw [e1]; omega), e1, frame_word_nat hBn ho hj] at h'
        omega_only [h', hsf, g.hB, g.hW, g.sp, hSX, hi, ho, hj]
    have hcs : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_cs hm1 cs0 hr
    have hkp : ∀ r, r ∈ [Reg64.rax, .rsi, .rdi, .r8, .r11] → st1.data.regs.get64 r = st.data.regs.get64 r :=
      fun r hr => reg_all hm1 k0 hr
    refine .done _ (.inl ⟨hpc1, hl1, ⟨?_, ?_, ?_⟩, hs.keep hpre (by omega) hf1 hk1 (fun x _ => hlv1 x)
      (fun x hx => (notTQ_blk hpre (by omega) hb.mf (l := tqW) (by decide) hs.bk hs.sL hs.sR (by
        have h' := hX x hx
        rw [inRange_iff (by rw [e1]; omega), e1] at h'
        rw [inRange_iff hsn]; omega)).2), hi', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hcs .r15 rfl]; exact hF.rk.r15
    · rw [hcs .r12 rfl]; exact hF.rk.r12
    · rw [hcs .rbp rfl]; exact hF.rk.rbp
    · rw [nf 224 (by omega)]; exact hF.w224
    · refine slots_step hF.sl (fun s hs' o ho => hf1.word fun j hj hx => ?_) ?_ ?_ ?_
      · have h' := hX _ hx
        rw [inRange_iff (by rw [e1]; omega), e1, ← add_ofNat_add, toNat_add_ofNat _ _ (by omega)] at h'
        omega
      · have := hW1 0 (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, n0] at this
        rw [this]; exact hF.rcx
      · rw [add_ofNat_add, hW1 8 (by omega), n8]; exact rsiE
      · rw [add_ofNat_add, hW1 16 (by omega), n16]; exact hF.r13
    · rw [hkp .rax (by simp)]; exact hF.rax
    · rw [hkp .r8 (by simp)]; exact hF.r8
    · rw [hcs .r13 rfl]; exact hF.r13
    · rw [hcs .r14 rfl]; exact hF.r14
    · rw [reg_of hm1 rdx0]; exact hsub
    · rw [reg_of hm1 r100]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (E.regs .r10) = _
      rw [show E.regs .r10 = _ from hF.r10]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show 24 * (i + 1) + 16 = 24 * i + 16 + 24 by omega, add_ofNat_add _ (24 * i + 16) 24]
      exact BitVec.add_comm _ _
    · rw [reg_of hm1 rcx0]
      show BinOp.apply .add .W64 (E.regs .rdi) (E.regs .rcx) = _
      rw [show E.regs .rdi = _ from hF.rdi, show E.regs .rcx = _ from hF.rcx]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [show 8 * (b * (argsOf m).blk + (i + 1) * (argsOf m).slab) =
        8 * (b * (argsOf m).blk + i * (argsOf m).slab) + 8 * (argsOf m).slab by rw [Nat.add_mul, Nat.one_mul]; omega,
        add_ofNat_add _ (8 * (b * (argsOf m).blk + i * (argsOf m).slab))]
      exact BitVec.add_comm _ _
    · rw [reg_of hm1 r90]
      show BinOp.apply .add .W64 (E.regs .r9) (BitVec.ofNat 64 1) = _
      rw [show E.regs .r9 = _ from hF.r9]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add]
    · rw [hkp .rsi (by simp)]; exact hF.rsi
    · rw [hkp .rdi (by simp)]; exact hF.rdi
  · exfalso
    have h : (SBool.cmp .eq .W64 (.load 0 88 8) (.lit 0)).eval E = true := hc1.2.2.1
    rw [hnr] at h; exact absurd h (by decide)
  · exfalso
    have h : (SBool.cmp .eq .W64 (.load 0 88 8) (.lit 0)).eval E = true := hc1.2.2.1
    rw [hnr] at h; exact absurd h (by decide)
  · exfalso
    have h : (SBool.cmp .eq .W64 (.load 0 88 8) (.lit 0)).eval E = true := hc1.2.1
    rw [hnr] at h; exact absurd h (by decide)
  · -- the slabs stored: run 0
    have hc : (SBool.or (.cmp .ult .W64 (.reg .rsi) (.bin .sub .W64 (.reg .rdx) (.reg .rsi)))
      (.cmp .eq .W64 (.reg .rsi) (.bin .sub .W64 (.reg .rdx) (.reg .rsi)))).eval E = false := hc1.2.1
    rw [hcond] at hc
    have hi' : i + 1 = 2 ^ (argsOf m).tg := by
      have := of_decide_eq_false hc
      omega
    obtain ⟨hl1, hf1, hlv1⟩ := LB.walk2 hpre (by omega) hl hs (a := sb + BitVec.ofNat 64 (24 * i)) (n := 24)
      (by rw [e1]; omega) hm1 hwf ww4 rfl rfl (by decide)
      ((reg_of hm1 rsp4).trans ((eval_ptr (sz := 1168) rfl 16).trans (G_B0 m).symm)) hlen
    have hk1 := hm1.kept hwf
    have hW0 : ∀ o, o + 8 ≤ 1168 → word st1.data.dmem (B0 m + BitVec.ofNat 64 o) =
        (loadSym z657.S4.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (sz := 1168) (by rw [rg4]; rfl) rfl ho
    have hW1 : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (sb + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 o) =
        (loadSym z657.S4.mem 1 o 8).eval E := fun o ho => hm1.word hwf (r := 1) (sz := 24) (by rw [rg4]; rfl) rfl ho
    have hXs : ∀ x, ((∃ r ∈ ([(0, 56, 64), (0, 80, 88), (0, 104, 120), (1, 0, 24)] : List (Nat × Nat × Nat)).filter
        (fun p => p.1 == 0), (B0 m).toNat + r.2.1 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + r.2.2) ∨
        InRange (sb + BitVec.ofNat 64 (24 * i)) 24 x) → ¬InRange sb (24 * 2 ^ (argsOf m).tg) x →
        (B0 m).toNat + 56 ≤ x.toNat ∧ x.toNat < (B0 m).toNat + 120 := by
      rintro x (⟨r, hr, h1, h2⟩ | hx) hn
      · simp only [List.filter, beq_self_eq_true, Nat.reduceBEq, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> (dsimp only at h1 h2; omega)
      · rw [inRange_iff (by rw [e1]; omega), e1] at hx
        exact absurd ((inRange_iff hsn).mpr (by omega)) hn
    have kfw : ∀ o, o + 8 ≤ 1152 → (o + 24 ≤ 56 ∨ 120 ≤ o + 16) → fw m st1.data.dmem o = fw m st.data.dmem o :=
      fun o ho ho' => fw_keep hf1 fun j hj hx => by
        have hfr := frame_word_nat hBn ho hj
        have := hXs _ hx (by rw [inRange_iff hsn, hfr]; omega_only [hsf, g.hB, g.hW, g.sp, hSX, ho, hj])
        omega
    have hkp : ∀ r, r ∈ [Reg64.rax, .rdi, .rbp, .r8, .r11, .r12, .r13, .r14, .r15] →
        st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr => reg_all hm1 k4 hr
    have r9E : (Sym.bin .add .W64 (.reg .r9) (.lit 1)).eval E = BitVec.ofNat 64 (2 ^ (argsOf m).tg) := by
      show BinOp.apply .add .W64 (E.regs .r9) (BitVec.ofNat 64 1) = _
      rw [show E.regs .r9 = _ from hF.r9]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, hi']
    have hsk1 := hs.keep hpre (by omega) hf1 hk1 (fun x _ => hlv1 x) fun x hx => hx.elim
      (fun h' => (notTQ_lim hpre (by omega) hb.mf (l := tqW) (by decide) h').2)
      (fun h' => (notTQ_blk hpre (by omega) hb.mf (l := tqW) (by decide) hs.bk hs.sL hs.sR (by
        rw [inRange_iff (by rw [e1]; omega), e1] at h'
        rw [inRange_iff hsn]; omega)).2)
    have htn : WordsAt st1.data.dmem (B0 m) (tN m p) := by
      intro e he
      simp only [tN, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl
      · show word st1.data.dmem (B0 m + BitVec.ofNat 64 (224 + 16)) = _
        rw [← fwB, kfw 224 (by omega) (by omega)]; exact hF.w224
      · show word st1.data.dmem (B0 m + BitVec.ofNat 64 80) = _
        rw [hW0 80 (by omega), m80]; exact r9E
      · show word st1.data.dmem (B0 m + BitVec.ofNat 64 112) = _
        rw [hW0 112 (by omega), m112]; exact hF.rk.r12
      · show word st1.data.dmem (B0 m + BitVec.ofNat 64 56) = _
        rw [hW0 56 (by omega), m56]; exact hF.rk.r15
      · show word st1.data.dmem (B0 m + BitVec.ofNat 64 104) = _
        rw [hW0 104 (by omega), m104]; exact hF.rk.rbp
    have hsl1 : Slots (argsOf m) p sb b (i + 1) (fun _ => 0) st1.data.dmem := by
      refine slots_step hF.sl (fun s' hs' o ho => hf1.word fun j hj hx => ?_) ?_ ?_ ?_
      · have hxa : (sb + BitVec.ofNat 64 (24 * s' + o) + BitVec.ofNat 64 j).toNat = sb.toNat + (24 * s' + o + j) := by
          rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega)]
        rcases hx with ⟨r, hr, h1, h2⟩ | hx
        · simp only [List.filter, beq_self_eq_true, Nat.reduceBEq, List.mem_cons, List.not_mem_nil,
            or_false] at hr
          rw [hxa] at h1 h2
          rcases hr with rfl | rfl | rfl <;>
            (dsimp only at h1 h2; omega_only [h1, h2, hsf, g.hB, g.hW, g.sp, hSX, hs', hi, ho, hj])
        · rw [inRange_iff (by rw [e1]; omega), e1, hxa] at hx
          omega
      · have := hW1 0 (by omega)
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, o0] at this
        rw [this]; exact hF.rcx
      · rw [add_ofNat_add, hW1 8 (by omega), o8]; exact rsiE
      · rw [add_ofNat_add, hW1 16 (by omega), o16]; exact hF.r13
    refine .done _ (.inr ⟨hpc1, ⟨hl1, hsk1, htn⟩, tn.nr1, by rw [← hi']; exact hsl1, ?_, ?_, ?_, ?_, ?_, ?_⟩)
    · rw [hkp .rax (by simp)]; exact hF.rax
    · rw [reg_of hm1 rcx4]; exact r9E
    · rw [reg_of hm1 rbx4]
      show BinOp.apply .add .W64 (BinOp.apply .mul .W64 ((Sym.bin .add .W64 (.reg .r9) (.lit 1)).eval E)
        (BitVec.ofNat 64 8)) (BinOp.apply .mul .W64 (BinOp.apply .mul .W64
          ((Sym.bin .add .W64 (.reg .r9) (.lit 1)).eval E) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = _
      rw [r9E]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
      congr 1; omega
    · rw [reg_of hm1 rsi4]; rfl
    · rw [hkp .r8 (by simp)]; exact hF.r8
    · rw [hkp .r14 (by simp)]; exact hF.r14

/-- **`TopE`**: `tE`. -/
theorem topE {SX k : Nat} (hp : Placed code k) (hSX : 296 ≤ SX) : TopE SX k :=
  fun _ _ _ _ _ _ hpre _ hF => tE hp hSX hpre hF

end

end

end X86.Pilot.WhirCommit
