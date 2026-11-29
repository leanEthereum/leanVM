module

public import X86.Pilot.PairSteps9

/-!
# `keccak_gkr::table::Summand::pair`: the walk back, decided

`back`: the walk back from the second product for each `k`, its leaves refuted by the flag (odd at the first
accumulator), the turns left (`7 - t % 8`) and the next lane (`t / 8 + 1`), or continued by `PairSteps9`'s leaves.
-/

namespace X86.Pilot.PairSteps10

open X86.Sym X86.Code.F.Pair X86.Pilot.PairWalks X86.Pilot.PairWalksB X86.Pilot.PairModel X86.Pilot.PairInv
open X86.Pilot.PairSteps X86.Pilot.PairSteps2 X86.Pilot.PairSteps6 X86.Pilot.PairSteps8 X86.Pilot.PairSteps9

@[expose] public section

section
variable [Host]

theorem back_of {kk : Nat} (hp : Placed code kk) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t k : Nat} (st : MachineState) (hA : ATb kk m t k st) {S0 S1 S2 S3 : SState}
    (hw : run code jumps [154, 60, 41] 191 (SQb k) = some (backL S0 S1 S2 S3)) (hok : tOk S0 S1 S2 S3 k = true)
    (h8 : [S0, S1].all (fun S => S.reg .r8 == some (.ptr 0 1632)) = true) (hm : Match (EB m st kk) (SQb k) st.data) :
    Eventually (step1 Host.exe) (BackQ kk m t k) st := by
  have hM := hA.mid
  have hl := hM.lt
  have hk2 := hM.k2
  obtain ⟨hwf, -⟩ := envO hpre hM.fix.kept (Host.addrOf (kk + 238)).toBitVec
  have hF := fC_eval hpre hM.fix.kept kk
  have hZ := zC_eval hpre hM.fix.kept kk
  have hL := lC_eval hpre hM.fix.kept kk
  have hfl := hM.flag
  have e176 : (word st.data.dmem (G m + BitVec.ofNat 64 176)).toNat = 7 - t % 8 := by
    rw [hM.blocks.nl, lt64 (by omega)]
  have e88 : (word st.data.dmem (G m + BitVec.ofNat 64 88)).toNat = t / 8 + 1 := by rw [hM.lane, lt64 (by omega)]
  have k1 : flagB m st.data.dmem % 2 = 0 → k = 1 := fun h => by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp only [↓reduceIte] at hfl; omega
    · rfl
  have k0 : ¬flagB m st.data.dmem % 2 = 0 → k = 0 := fun h => by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · rfl
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hfl; omega
  refine walk_then hp hw hwf (by unfold backL; walk_ret) hA.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc,
      hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st1 ⟨hm', hc, hpc1⟩ => ?_, trivial⟩
  · have h : SBool.eval (EB m st kk) fC = true := hc.1
    rw [hF] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain rfl := k0 h
    exact .done _ (.inl ⟨rfl, leafK hpre hA hok h8 hwf hm' hpc'⟩)
  · have hz : SBool.eval (EB m st kk) zC = true := hc.1
    have hf : SBool.eval (EB m st kk) fC = false := hc.2.1
    rw [hZ, e176] at hz
    rw [hF] at hf
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hz
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hf
    obtain rfl := k1 hf
    exact .done _ (.inr ⟨rfl, .inl (leafM hpre hA hok h8 hwf hm' hpc' (by omega))⟩)
  · have hl' : SBool.eval (EB m st kk) lC = true := hc.1
    have hz : SBool.eval (EB m st kk) zC = false := hc.2.1
    have hf : SBool.eval (EB m st kk) fC = false := hc.2.2.1
    rw [hL, e88] at hl'
    rw [hZ, e176] at hz
    rw [hF] at hf
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hl'
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hz hf
    obtain rfl := k1 hf
    exact .done _ (.inr ⟨rfl, .inr (.inl ⟨by omega, leafO hpre hA hok hwf hm' hpc' (by omega) hl'⟩)⟩)
  · have hl' : SBool.eval (EB m st kk) lC = false := hc.1
    have hz : SBool.eval (EB m st kk) zC = false := hc.2.1
    have hf : SBool.eval (EB m st kk) fC = false := hc.2.2.1
    rw [hL, e88] at hl'
    rw [hZ, e176] at hz
    rw [hF] at hf
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hl' hz hf
    obtain rfl := k1 hf
    exact Eventually.mono (leafC hmc hpre hA hok hwf hm' hpc1 (by omega)) fun _ h => .inr ⟨rfl, .inr (.inr h)⟩

/-- **Back from the second product**: the next accumulator, turn or lane, or the accumulators copied. -/
theorem back {kk : Nat} (hp : Placed code kk) (hmc : Spec (Labels.label "memcpy") Memcpy.Pre Memcpy.Post)
    {m : MachineData} (hpre : Pre m) {t k : Nat} (st : MachineState) (hA : ATb kk m t k st) :
    Eventually (step1 Host.exe) (BackQ kk m t k) st := by
  have hM := hA.mid
  obtain ⟨hga, -, -, -, -⟩ := gp hpre
  have hk2 := hM.k2
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · refine back_of hp hmc hpre st hA wTb0 ((Bool.and_eq_true _ _).mp wTb0_ok).1 ((Bool.and_eq_true _ _).mp wTb0_ok).2
      ?_
    have h0 : Match (EB m st kk) (init [2304] [(.rsp, .ptr 0 64), (.r13, .ptr 0 (992 + 256 * 0))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 64).symm, hM.r13.trans (eval_ptr rfl 992).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega)
  · refine back_of hp hmc hpre st hA wTb1 ((Bool.and_eq_true _ _).mp wTb1_ok).1 ((Bool.and_eq_true _ _).mp wTb1_ok).2
      ?_
    have h0 : Match (EB m st kk) (init [2304] [(.rsp, .ptr 0 64), (.r13, .ptr 0 (992 + 256 * 1))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 64).symm, hM.r13.trans (eval_ptr rfl 1248).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega)

end

end

end X86.Pilot.PairSteps10
