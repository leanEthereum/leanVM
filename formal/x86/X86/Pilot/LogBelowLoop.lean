module

public import X86.Pilot.LogBelowDlog
public import X86.Pilot.LogBelowLook

/-!
# `GPow::log_below`: the resolve loop's calls

The binary's values (`odd_test`, `divS_eval`, `nbS_eval`, `inc_eq`); `dlogCall`: the call to `dlog` from the loop's
last turn, to `At59`; `step30`: from the loop's head, `w30` and `coarse.get(y)`, to `At35`.
-/

namespace X86.Pilot.LogBelow

open X86.Sym X86.Alloc X86.AllocModel X86.Pilot.GPowX X86.Pilot.ExtKit X86.Cfg X86.Code.F.Log_below_bcb8c248
  X86.Pilot.LogBelowWalks

@[expose] public section

/-- `TEST $1` on the low byte of `y`. -/
theorem odd_test (y : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 y) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) =
      decide (y &&& 1 = 0) := by
  have h1 : (y &&& 1 = 0) ↔ y.toNat % 2 = 0 := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at this
    · intro h
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
      exact h
  rw [decide_eq_decide.mpr h1]
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow,
    Nat.and_one_is_mod]
  omega

/-- `div_by_g` as the binary computes it, over values. -/
theorem divS_val (y : BitVec 64) :
    (if (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 y) (BitVec.ofNat 64 1))
      (BitVec.ofNat 64 0)) = true then BinOp.apply .xor .W64 (BinOp.apply .shr .W64 y (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0x800000000000000D) else BinOp.apply .shr .W64 y (BitVec.ofNat 64 1)) = divByG y := by
  rw [odd_test]
  have hs : BinOp.apply .shr .W64 y (BitVec.ofNat 64 1) = y >>> 1 := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  unfold divByG
  by_cases h : y &&& 1 = 0
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hs]
  · simp only [h, decide_false, Bool.not_false, ↓reduceIte, hs]
    simp only [BinOp.apply, low_W64, ext_W64]

/-- `div_by_g` as the binary computes it, RBX the constant. -/
theorem divS_eval [Labels] (E : Env) (hb : (Sym.reg .rbx).eval E = BitVec.ofNat 64 0x800000000000000D) :
    divS.eval E = divByG ((Sym.reg .r12).eval E) := by
  simp only [divS, Sym.eval, SBool.eval]
  rw [show E.regs .rbx = _ from hb]
  exact divS_val _

/-- `log2_ceil(bound)` as the binary computes it, over values. -/
theorem nbS_val (B : BitVec 64) :
    (Dlog.trunc32 (if CmpOp.apply .ult .W64 B (BitVec.ofNat 64 2) = true then BitVec.ofNat 64 0 else
      BinOp.apply .sub .W32 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64
        (BinOp.apply .add .W64 B (BitVec.ofNat 64 18446744073709551615))))).toNat = nbM B := by
  have hc : CmpOp.apply .ult .W64 B (BitVec.ofNat 64 2) = decide (B.toNat < 2) := by
    simp only [CmpOp.apply, low_W64, BitVec.ult]
    rfl
  have ha : BinOp.apply .add .W64 B (BitVec.ofNat 64 18446744073709551615) = B - 1 := by
    simp only [BinOp.apply, low_W64, ext_W64, BitVec.sub_eq_add_neg]
    rfl
  unfold nbM
  rw [hc, ha]
  by_cases h : B.toNat < 2
  · simp only [h, decide_true, ↓reduceIte]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- `log2_ceil(bound)` as the binary computes it. -/
theorem nbS_eval [Labels] (E : Env) (b : Sym) : (Dlog.trunc32 ((nbS b).eval E)).toNat = nbM (b.eval E) :=
  nbS_val _

/-- The loop's exit test `j + 1 == 64`. -/
theorem inc_eq {j : Nat} (hj : j < 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 64) =
      decide (j + 1 = 64) := by
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, ← BitVec.ofNat_add]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

section
variable [AllocModel] [XHostV]

/-- **The call to `dlog`**, from a frame holding `bound` and `x`, to `At59`. -/
theorem dlogCall {k : Nat} (hdlog : Spec (Labels.label dlogL) Dlog.Pre Dlog.Post) {m : MachineData} (hpre : Pre m)
    {env : Env} {st : MachineState} (hpc : Stop.Ok env k st (.call dlogL 59))
    (hcf : CallFrame m (FL m) (wsB m) st.data) (hsp : rspOf st.data = FL m)
    (hdi : reg st.data .rdi = FL m + BitVec.ofNat 64 24) (hsi : reg st.data .rsi = selfOf m)
    (hdx : reg st.data .rdx = xL m) (hnb : Dlog.nbOf st.data = nbM (bndL m)) (hbx : reg st.data .rbx = bndL m)
    (hbp : reg st.data .rbp = 0) (hr14 : reg st.data .r14 = selfOf m)
    (hr15 : reg st.data .r15 = FL m + BitVec.ofNat 64 24)
    (hfW : SameOutside m.dmem st.data.dmem (InRange (WL m) (stack + 424)))
    (hmiss : getS (siOf m) (xL m) = none) (hrm : resAt (scOf m) 64 0 (xL m) = none) :
    Eventually (stepX) (At59 k m) st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨hWD, hR⟩ := dlogGeo hpre hsp hdi
  have hS : Dlog.selfOf st.data = selfOf m := hsi
  have rN : NoWrap (Dlog.retP st.data) 32 := by unfold NoWrap; omega_only [hR, glo, gtop]
  have dN : NoWrap (Dlog.WD st.data) (stack + 288) := by unfold NoWrap; omega_only [hWD, glo, gtop]
  have sW := hpre.sW
  have wG := hpre.wG
  unfold Apart at sW wG
  have sn := hpre.sNw
  unfold NoWrap at sn
  have e88 : (selfOf m + BitVec.ofNat 64 88).toNat = (selfOf m).toNat + 88 :=
    toNat_add_ofNat _ _ (by omega_only [sn])
  have fM := (hpre.frame hcf.kept).1
  have hPre := dlogPre hpre hsp hdi hsi hfW hcf.kept hcf.df
  have hX : ∀ p ∈ wsB m, ∀ j < 8, ¬Dlog.Chg st.data (FL m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j) := by
    intro p hp j hj hx
    have ho : (8 ≤ p.1 ∧ p.1 + 8 ≤ 24) ∨ (64 ≤ p.1 ∧ p.1 + 8 ≤ 120) := by
      simp only [wsB, wsL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp
    have e : FL m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j = FL m + BitVec.ofNat 64 (p.1 + j) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have et : (FL m + BitVec.ofNat 64 (p.1 + j)).toNat = (FL m).toNat + (p.1 + j) :=
      toNat_add_ofNat _ _ (by omega_only [gf, glo, gtop, ho, hj])
    rw [e] at hx
    rcases hx with hx | hx | hx | hx | hx
    · rw [inRange_iff rN, hR, et] at hx
      omega_only [hx, gf, glo, ho, hj]
    · rw [hS, inRange_iff (n88 hpre), e88, et] at hx
      omega_only [hx, sW, gf, gw, glo, gtop, ho, hj]
    · rw [inRange_iff dN, hWD, et] at hx
      omega_only [hx, gf, glo, ho, hj]
    · rw [inRange_iff base_nw, et] at hx
      omega_only [hx, wG, gf, gw, glo, gtop, ho, hj]
    · have := fM (p.1 + j) (by omega_only [ho, hj])
      rw [hx] at this
      cases this
  refine CallFrame.step hcf hpc hdlog hPre (X := Dlog.Chg st.data)
    (fun d' hq => ⟨hq.2.2.2.2.2.1.so, hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.1.kp, hq.2.2.2.2.2.2.2⟩) hX
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  have hres := hq.1
  rw [show Dlog.retP st.data = _ from hdi, show Dlog.xOf st.data = _ from hdx, hnb] at hres
  refine ⟨hpc2, by rw [hsp2, hsp], (hcs2 .rbx rfl).trans hbx, (hcs2 .rbp rfl).trans hbp,
    (hcs2 .r14 rfl).trans hr14, (hcs2 .r15 rfl).trans hr15, hmiss, hrm, hres,
    ⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩,
    dlogMid hpre hsp hdi hsi hfW hcf.kept hq⟩

/-- **The loop's call**: from the head at turn `j`, `w30`, then `coarse.get(y)`. -/
theorem step30 {k : Nat} (hp : Placed code k) (hget : Spec (Labels.label getL) WordMapGet.Pre WordMapGet.Post)
    {m : MachineData} (hpre : Pre m) {j : Nat} {y : BitVec 64} {st : MachineState} (hA : At30 k m j y st) :
    Eventually (stepX) (At35 k m j y) st := by
  have g := hpre.geo
  have gf := g.f
  have gw := g.w
  have glo := g.lo
  have gtop := g.top
  obtain ⟨fM, fN⟩ := hpre.frame hA.cf.kept
  have fN' := fN
  unfold NoWrap at fN'
  let E := Env.ofMachine st.data [(FL m, 120)] (fun _ => 0) (Host.addrOf (k + 35)).toBitVec
  have hwf : E.WF := by env_auto
  have hm : Match E S30 st.data := by match_auto using [S30] [hA.rsp]
  ok_split w30_ok with a1 a2 a3 a4 a5 a6 a7 a8
  walk_leaves hp w30 hwf hA.pc hm []
  have hk1 : Kept m.dmem st'.data.dmem := hA.cf.kept.trans (hm'.kept hwf)
  have hf1 : SameOutside st.data.dmem st'.data.dmem (InRange (FL m) 8) := by
    have h := hm'.sameOutside_range hwf a7 (r := 0) (lo := 0) (hi := 8) rfl (fN.mono (by decide)) (by decide)
    rw [BitVec.add_zero] at h
    exact h
  have wn : NoWrap (WL m) (stack + 424) := hpre.wNw.mono (Nat.add_le_add_left (by decide) stack)
  have fn8 : NoWrap (FL m) 8 := fN.mono (by decide)
  have hfW : SameOutside m.dmem st'.data.dmem (InRange (WL m) (stack + 424)) := (hA.fr.trans hf1).mono
    fun q hq => by
      rcases hq with hq | hq
      · exact hq
      · rw [inRange_iff fn8] at hq
        rw [inRange_iff wn]
        omega_only [hq, gf, gw, glo]
  have hcf1 : CallFrame m (FL m) (wsB m) st'.data := by cf_walk hA.cf hm' hwf a7
  have hsp1 : rspOf st'.data = FL m := by rauto []
  have hcs1 := Match.calleeSaved hm' a5
  have hsl : WordMapSlot.slotsOf st'.data = mP m.dmem (selfOf m + BitVec.ofNat 64 56) := by
    unfold WordMapSlot.slotsOf
    rw [reg_of hm' a1]
    exact hA.r13
  have hln : WordMapSlot.lenOf st'.data = mN m.dmem (selfOf m + BitVec.ofNat 64 56) := by
    unfold WordMapSlot.lenOf
    rw [reg_of hm' a2]
    show (st.data.regs.get64 .rbp).toNat = _
    rw [show st.data.regs.get64 .rbp = _ from hA.rbp, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (word _ _).isLt
  have hky : WordMapSlot.keyOf st'.data = y := by
    unfold WordMapSlot.keyOf
    rw [reg_of hm' a3]
    exact hA.r12
  obtain ⟨hPre, hPost⟩ := getStep hpre (.inr rfl) hsp1 hfW hk1 hsl hln
  have hFk : (WordMapGet.F st'.data).toNat = (rspOf m).toNat - 144 := by
    unfold WordMapGet.F
    rw [hsp1, toNat_below (by omega_only [gf, glo]), gf]
    omega_only [glo]
  have hX : ∀ p ∈ wsB m, ∀ i < 8,
      ¬InRange (WordMapGet.F st'.data) 32 (FL m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := by
    intro p hp i hi hx
    have ho : 8 ≤ p.1 ∧ p.1 + 8 ≤ 120 := by
      simp only [wsB, wsL, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;> simp
    rw [inRange_iff (by omega_only [hFk, glo, gtop]), BitVec.add_assoc, ← BitVec.ofNat_add,
      toNat_add_ofNat _ _ (by omega_only [gf, glo, gtop, ho, hi]), hFk] at hx
    omega_only [hx, gf, glo, ho]
  refine CallFrame.step (env := E) hcf1 hpc' hget hPre (X := InRange (WordMapGet.F st'.data) 32)
    (fun d' hq => ⟨hq.2.2.1, hq.2.2.2⟩) hX fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hax, hdx⟩ := hPost _ hq
  rw [hky] at hax hdx
  have hf2 : SameOutside m.dmem st2.data.dmem (InRange (WL m) (stack + 424)) :=
    (hfW.trans hq.2.2.1).mono fun q hq' => by
      rcases hq' with hq' | hq'
      · exact hq'
      · rw [inRange_iff (by omega_only [hFk, glo, gtop]), hFk] at hq'
        rw [inRange_iff wn]
        omega_only [hq', gw, glo]
  have hkeep : ∀ q : Reg64, calleeSaved q = true → st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
    (hcs2 q hq).trans (hcs1 q hq)
  exact ⟨hpc2, by rw [hsp2, hsp1], (hkeep .rbx rfl).trans hA.rbx, (hkeep .rbp rfl).trans hA.rbp,
    (hkeep .r12 rfl).trans hA.r12, (hkeep .r13 rfl).trans hA.r13, (hkeep .r14 rfl).trans hA.r14,
    (hkeep .r15 rfl).trans hA.r15, hA.lt, hA.md, hA.miss, hax, hdx, hcf2, hf2⟩

end

end

end X86.Pilot.LogBelow
