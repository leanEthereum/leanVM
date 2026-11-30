module

public import X86.Pilot.ExecScalarsSetupKit
public meta import X86.Code.F.Execute_execute_scalars
public meta import X86.Sym

/-!
# `cpu::execute::execute_scalars`: the prologue (`ProOk`)

`wE` from the entry, region 0 the frame from `F8` (the frame, the pushes, the return address), region 1 the
`Program`'s first 100 bytes: `main_frame ≥ MAX_CELLS` (1272) refuted by `EP.mf`; fewer than two streams to 50, else
the check's first `i` (22). `pro_of`: a prologue leaf gives `Pro`.
-/

namespace X86.Pilot.ExecScalarsSetup

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsKeep
open X86.Pilot.ExecScalarsCongr X86.Pilot.ExecScalarsMemAt X86.Code.F.Execute_execute_scalars

@[expose] public section

variable [AllocModel]

/-- The frame from `F8`: mapped, not wrapping, inside the window. -/
theorem f8_ok {m : MachineData} (hs : Stk (1736 + cStk) m) :
    Mapped m.dmem (F8 m) 1752 ∧ NoWrap (F8 m) 1752 := by
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hw := hs.wNw
  unfold NoWrap at hw
  change (Wn m).toNat + _ ≤ _ at hw
  have e : Wn m + BitVec.ofNat 64 (stack + cStk - 8) = F8 m := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  refine ⟨?_, by unfold NoWrap; omega⟩
  rw [← e]
  exact hs.wMap.shift (by omega)

variable [XHost]

omit [AllocModel] in
/-- `main_frame > 2^28 - 1`, as a test of a number below `2^28`. -/
theorem cMF {E : Env} {v : Nat} (hL : E.load 1 96 4 = BitVec.ofNat 64 v) (hv : v < 2 ^ 28) :
    (SBool.and (.not (.cmp .ult .W64 (.load 1 96 4) (.lit 268435455)))
      (.not (.cmp .eq .W64 (.load 1 96 4) (.lit 268435455)))).eval E = false := by
  have e : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (by omega)
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hL, BitVec.ult, BitVec.toNat_ofNat, e]
  by_cases h : v < 268435455
  · simp [h]
  · have hv' : v = 268435455 := by omega
    subst hv'
    decide

omit [AllocModel] in
/-- Fewer than two streams. -/
theorem c2 {E : Env} {n : Nat} (hr : (E.regs .rcx).toNat = n) :
    (SBool.cmp .ult .W64 (.reg .rcx) (.lit 2)).eval E = decide (n < 2) := by
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, BitVec.toNat_ofNat, hr]
  rfl

/-- **A prologue leaf** gives `Pro`. -/
theorem pro_of {m : MachineData} (he : EP m) {st : MachineState} (hwf : (Env.ofMachine m [(F8 m, 1752),
    (progP m, 100)] (fun _ => 0) 0).WF) {S : SState} (hm : Match (Env.ofMachine m [(F8 m, 1752), (progP m, 100)]
    (fun _ => 0) 0) S st.data) (hf : proS S = true) : Pro m st := by
  have hs := he.stk
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have e1 := f8_nat hs
  have hsp := hs.sp
  have efr := fr_nat hs
  have hc : cStk = 4096 := rfl
  simp only [proS, Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩, g12⟩, g13⟩, g14⟩, g15⟩, g16⟩ :=
    hf
  have hW : ∀ o, o + 8 ≤ 1752 →
      word st.data.dmem (F8 m + BitVec.ofNat 64 o) = (loadSym S.mem 0 o 8).eval
        (Env.ofMachine m [(F8 m, 1752), (progP m, 100)] (fun _ => 0) 0) :=
    fun o ho => hm.word hwf (r := 0) (sz := 1752) (by rw [g1]; rfl) rfl ho
  have hL1 : ∀ o, o + 8 ≤ 100 → (Env.ofMachine m [(F8 m, 1752), (progP m, 100)] (fun _ => 0) 0).load 1 o 8 =
      word m.dmem (progP m + BitVec.ofNat 64 o) := fun o ho => load_eq (r := 1) rfl he.pMap ho
  have hfr : SameOutside m.dmem st.data.dmem fun q => InRange (Fr m) 1736 q := by
    refine (frR hm hwf g2 (r := 0) rfl (by decide)).mono fun q hq => ?_
    obtain ⟨p, hp, h1, h2⟩ := hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp
    simp only at h1 h2
    have hle : (Fr m).toNat ≤ q.toNat := by omega
    unfold InRange
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]
    omega
  have hW' : ∀ o, o + 8 ≤ 1744 → word st.data.dmem (Fr m + BitVec.ofNat 64 o) = (loadSym S.mem 0 (8 + o) 8).eval
      (Env.ofMachine m [(F8 m, 1752), (progP m, 100)] (fun _ => 0) 0) := fun o ho => by
    show word st.data.dmem (at' (Fr m) o) = _
    rw [← f8_at hs o]
    exact hW (8 + o) (by omega)
  refine ⟨?_, ⟨fun p hp => ?_, hm.df, hm.kept hwf⟩, hfr, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (reg_of hm g0).trans ((eval_ptr rfl 8).trans (f8_add hs))
  · simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hW' 1688 (by decide)).trans (by rw [show 8 + 1688 = 1696 from rfl, g3]; rfl)
    · exact (hW' 1696 (by decide)).trans (by rw [show 8 + 1696 = 1704 from rfl, g4]; rfl)
    · exact (hW' 1704 (by decide)).trans (by rw [show 8 + 1704 = 1712 from rfl, g5]; rfl)
    · exact (hW' 1712 (by decide)).trans (by rw [show 8 + 1712 = 1720 from rfl, g6]; rfl)
    · exact (hW' 1720 (by decide)).trans (by rw [show 8 + 1720 = 1728 from rfl, g7]; rfl)
    · exact (hW' 1728 (by decide)).trans (by rw [show 8 + 1728 = 1736 from rfl, g8]; rfl)
    · refine (hW' 1736 (by decide)).trans ?_
      rw [show 8 + 1736 = 1744 from rfl, g9]
      show (Env.ofMachine m [(F8 m, 1752), (progP m, 100)] (fun _ => 0) 0).load 0 1744 8 = _
      rw [load_eq (r := 0) rfl hmF (by decide)]
      exact congrArg _ (r_add 1744 m)
  · exact (hW' 24 (by decide)).trans (by rw [show 8 + 24 = 32 from rfl, g10]; rfl)
  · exact (hW' 32 (by decide)).trans (by rw [show 8 + 32 = 40 from rfl, g11]; rfl)
  · exact (hW' 40 (by decide)).trans (by rw [show 8 + 40 = 48 from rfl, g12]; exact hL1 16 (by decide))
  · rw [reg, reg_of hm g13]
    show (Env.ofMachine m [(F8 m, 1752), (progP m, 100)] (fun _ => 0) 0).load 1 96 4 = _
    rw [load_eqN (r := 1) rfl he.pMap (by decide)]
    simp only [ctx, ctxOf, u32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · rw [reg, reg_of hm g14]
    rfl
  · rw [reg, reg_of hm g15]
    rfl
  · rw [reg, reg_of hm g16]
    rfl

/-- **The prologue** (`ProOk`). -/
theorem proOk {k : Nat} (hp : Placed code k) : ProOk k := by
  intro m he
  have hs := he.stk
  obtain ⟨hmF, hnF⟩ := f8_ok hs
  have e1 := f8_nat hs
  have e2 := wn_nat hs
  have hsp := hs.sp
  have hc : cStk = 4096 := rfl
  have hpW := he.pW
  unfold Apart nWn at hpW
  have hpN := he.pNw
  unfold NoWrap at hpN hnF
  let E := Env.ofMachine m [(F8 m, 1752), (progP m, 100)] (fun _ => 0) 0
  have hwf : E.WF := by
    refine Env.wf_of ⟨⟨hmF, by unfold NoWrap; omega⟩, ⟨he.pMap, he.pNw⟩, trivial⟩ ?_
    refine List.pairwise_pair.mpr ?_
    show Apart (F8 m) 1752 (progP m) 100
    unfold Apart
    change (Wn m).toNat = _ at e2
    omega
  have hm : Match E SE m := by
    match_with using [SE] [] []
    · exact ((eval_ptr rfl 1744).trans (r_add 1744 m)).symm
    rw [Env.base_eq (r := 1) rfl]
    show m.regs.get64 .rsi = progP m + BitVec.ofInt 64 0
    simp only [ofInt_natLit, add_ofNat_zero]
    rfl
  have hmf : (ctx m).mainFrame < 2 ^ 28 := he.mf
  have hL : E.load 1 96 4 = BitVec.ofNat 64 (ctx m).mainFrame := by
    rw [load_eqN (r := 1) rfl he.pMap (by decide)]
    simp only [ctx, ctxOf, u32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have cM := cMF hL hmf
  have cN := c2 (E := E) (n := nStreams m) rfl
  have hn : nStreams m + 1 < 2 ^ 64 := by
    have := he.wit.nw
    omega
  have f := wE_f
  simp only [Bool.and_eq_true, beq_iff_eq] at f
  obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := f
  walk_open hp wE hwf rfl hm [] [] as st1 hm1 hc1 hpc1
  · exfalso
    have h := hc1.1
    simp only [cM, Bool.false_eq_true] at h
  · have h1 := hc1.1
    simp only [cN, decide_eq_true_eq] at h1
    exact .done _ (.inr ⟨h1, hpc1, pro_of he hwf hm1 f1⟩)
  · have h1 := hc1.1
    simp only [cN, decide_eq_false_iff_not] at h1
    refine .done _ (.inl ⟨by omega, hpc1, pro_of he hwf hm1 f2, ⟨Nat.le_refl 1, by omega⟩, ?_, ?_⟩)
    · rw [reg, reg_of hm1 f3]
      rfl
    · rw [reg, reg_of hm1 f4]
      show BinOp.apply .add .W64 (m.regs.get64 .rcx) (BitVec.ofNat 64 1) = _
      apply BitVec.eq_of_toNat_eq
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_add, BitVec.toNat_ofNat]
      show ((m.regs.get64 .rcx).toNat + 1 % 2 ^ 64) % 2 ^ 64 = (nStreams m + 1) % 2 ^ 64
      rfl

end

end X86.Pilot.ExecScalarsSetup
