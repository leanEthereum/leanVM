module

public import X86.Pilot.NC4BodySteps14
public import X86.Pilot.NC4BodyEval3
public import X86.Pilot.NC4BodyTurnsX

/-!
# `skip::sums`' fold body (`New_call_4`), stage 5: a turn's product

`at.eval` (R11, R10) times `tasks[j]` (region 2), unreduced, XORed into the slot of the turn's point (`xstep`): on to
the next turn, or after the last to the next task's head (48) or the fold's end (495), the accumulator holding the
task's contribution `cF`.
-/

namespace X86.Pilot.NC4BodySteps15

open X86.Sym X86.Cfg X86.Code.F.New_call_abe710e4 X86.Pilot.NC4Walks X86.Pilot.NC4Model X86.Pilot.NC4Steps1
open X86.Pilot.NC4BodyModel X86.Pilot.NC4BodyModel4 X86.Pilot.NC4BodyStage2 X86.Pilot.NC4BodySteps1
open X86.Pilot.NC4BodySteps2 X86.Pilot.NC4BodyModel6 X86.Pilot.NC4BodyWalks5 X86.Pilot.NC4BodySteps12
open X86.Pilot.NC4BodySteps13 X86.Pilot.NC4BodyEval3

@[expose] public section

theorem ofNat_ne {j : Nat} {v : BitVec 64} (h : BitVec.ofNat 64 j ≠ v) : j ≠ v.toNat := by
  intro he
  apply h
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := v.isLt; omega), he]

theorem ofNat_eq {j : Nat} {v : BitVec 64} (h : BitVec.ofNat 64 j = v) (hj : j ≤ v.toNat) : j = v.toNat := by
  rw [← h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := v.isLt; omega)]

/-- The accumulator after a task, from its 130 products. -/
theorem acc_next {m : MachineData} {i j : Nat} {d : DataMem} (hge : loN m i ≤ j) (hA : AccT cF m i j 130 d) :
    Acc cF m i (j + 1 - loN m i) d := by
  intro w hw
  rw [hA w hw, show j + 1 - loN m i = (j - loN m i) + 1 by omega]
  show _ = accV cF m i (j - loN m i) w ^^^ cF m (loN m i + (j - loN m i)) w
  rw [show loN m i + (j - loN m i) = j by omega]
  rfl

section
variable [XHostV]

/-- **A turn's product.** -/
theorem xstep {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j t : Nat} (ht5 : TP5 m j)
    (st : MachineState) (hH : H460 k cF m i j t st) :
    Eventually (stepX) (fun st' => (t < 129 ∧ H381 k cF m i j (t + 1) st') ∨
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
  refine walk_cases hp hlv hwf (fun lf hlf => noCall_ret (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (hall lf hlf)).1).1 _ k) hH.pc hm fun lf hlf st' ⟨hm', hc, hpc'⟩ => ?_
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
