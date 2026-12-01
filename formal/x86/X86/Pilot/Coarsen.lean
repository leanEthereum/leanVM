module

public import X86.Pilot.CoarsenRet

/-!
# Pilot: `stable_lean_vm_core::gkr::coarsen`

`entry`: the empty vector's return, or `__rust_alloc` and the loop's head (`H 0`). A turn (`turn`): the walk to the
first division, `div_ok`, the walk to the second, `div_ok`, the walk to the next head or the return, a push or none
(`noPushHead`, `pushHead`, `retNo`, `retPush`); `grow_one`'s leaf refuted (the length below the capacity `n`).
`spec`: the turns by `Sym.loop`, the ranges left as measure.
-/

namespace X86.Pilot.Coarsen

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.PushKit
  X86.Pilot.PushLoopKit
open X86.Pilot.CoarsenWalks X86.Code.F.Gkr_coarsen_2f593fe4

@[expose] public section

variable [AllocModel] [XHostV]

/-- **A turn**: from the head after `j` ranges, the head after `j + 1` or the return. -/
theorem turn {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {j : Nat} {st : MachineState}
    (hH : H k m j st) : Eventually stepX (fun st' => Ret m st' ∨ H k m (j + 1) st') st := by
  obtain ⟨hwf, hm⟩ := EH_ok hpre hH
  have hb := (vals hpre hH).2.2
  ok_split wH_ok with h0ax h0dx h0si h0sp h0kp h0mem h0gdx
  ok_split wD1_ok with d1bp d1ax d1dx d1sp d1kp d1mem d1gdx
  refine walk_then hp wH hwf (by walk_ret) hH.pc hm ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨S1, hS1⟩ := Option.isSome_iff_exists.mp wH_d
  have hdp : (divD .W64 .r14 :: code.drop 34).IsInfixAt Host.prog (k + 33) :=
    List.IsInfixAt.trans (show (divD .W64 .r14 :: code.drop 34).IsInfixAt code 33 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  have h14 : d1.regs.get64 .r14 = reg st.data .r14 := reg_all hm1 h0kp (q := .r14) (by simp)
  refine Eventually.bind (div_ok rfl hdp hwf hm1 hS1 ?_ ?_) fun ⟨d2, pc2⟩ ⟨hm2, hpc2⟩ => ?_
  · rw [hm1.getR h0gdx]; rfl
  · rw [get_low64, h14]; exact fun h => hpre.b0 (hb.symm.trans h)
  have hst1 : SD1 = S1 := by unfold SD1; rw [lH, hS1]; rfl
  simp only at hpc2
  subst hpc2
  refine walk_then hp wD1 hwf (by walk_ret) rfl (by rw [hst1]; exact hm2) ⟨fun ⟨d3, pc3⟩ ⟨hm3, _, hpc3⟩ => ?_,
    trivial⟩
  simp only [Stop.Ok] at hpc3
  subst hpc3
  obtain ⟨S2, hS2⟩ := Option.isSome_iff_exists.mp wD1_d
  have hdp2 : (divD .W64 .r14 :: code.drop 40).IsInfixAt Host.prog (k + 39) :=
    List.IsInfixAt.trans (show (divD .W64 .r14 :: code.drop 40).IsInfixAt code 39 from ⟨[], by rfl⟩) hp.1
      (List.cons_ne_nil _ _)
  have h14' : d3.regs.get64 .r14 = reg st.data .r14 := reg_all hm3 d1kp (q := .r14) (by simp)
  refine Eventually.bind (div_ok rfl hdp2 hwf hm3 hS2 ?_ ?_) fun ⟨d4, pc4⟩ ⟨hm4, hpc4⟩ => ?_
  · rw [hm3.getR d1gdx]; rfl
  · rw [get_low64, h14']; exact fun h => hpre.b0 (hb.symm.trans h)
  have hst2 : SD2 = S2 := by unfold SD2; rw [lD1, hS2]; rfl
  simp only at hpc4
  subst hpc4
  have e1 := c1_eval hpre hH
  have e2 := c2_eval hpre hH
  have e3 := c3_eval hpre hH
  refine walk_then hp wD2 hwf (by walk_ret) rfl (by rw [hst2]; exact hm4) ⟨fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_, fun st' ⟨hm', hc, hpc'⟩ => ?_,
    fun st' ⟨_, hc, _⟩ => ?_, trivial⟩
  · have c1 : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .r15)) (.reg .r12))).eval
      (EH k m st.data j) = true := hc.1
    have c2 : (SBool.not (.cmp .ult .W64 cS eS)).eval (EH k m st.data j) = true := hc.2.1
    rw [e1] at c1
    rw [e2] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1 c2
    exact .done _ (.inr (noPushHead hpre hH hm' hpc' c1 (by rw [crs_j]; simp only [c2, ↓reduceIte])))
  · have c1 : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .r15)) (.reg .r12))).eval
      (EH k m st.data j) = false := hc.1
    have c2 : (SBool.not (.cmp .ult .W64 cS eS)).eval (EH k m st.data j) = true := hc.2.1
    rw [e1] at c1
    rw [e2] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c2
    exact .done _ (.inl (retNo hpre hH hm' hpc' c1 (by rw [crs_j]; simp only [c2, ↓reduceIte])))
  · have c1 : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .r15)) (.reg .r12))).eval
      (EH k m st.data j) = true := hc.1
    have c2 : (SBool.not (.cmp .ult .W64 cS eS)).eval (EH k m st.data j) = false := hc.2.2.1
    rw [e1] at c1
    rw [e2] at c2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c2
    exact .done _ (.inr (pushHead hpre hH hm' hpc' c1 c2))
  · have c1 : (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .r15)) (.reg .r12))).eval
      (EH k m st.data j) = false := hc.1
    have c2 : (SBool.not (.cmp .ult .W64 cS eS)).eval (EH k m st.data j) = false := hc.2.2.1
    rw [e1] at c1
    rw [e2] at c2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1 c2
    exact .done _ (.inl (retPush hpre hH hm' hpc' c1 c2))
  · exfalso
    have c3 : (SBool.not (.cmp .eq .W64 (.reg .r13) (.load 0 16 8))).eval (EH k m st.data j) = false := hc.1
    rw [e3] at c3
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c3
    have := hH.mem.len_le
    have := hH.lt
    omega

/-- **The contract**: placed anywhere, given `__rust_alloc`'s with a nonnull result, `coarsen` returns the vector of
the ranges' coarse ranges, of capacity `n`. -/
theorem spec {k : Nat} (hp : Placed code k)
    (hra : Spec (Labels.label allocL) RustAlloc.Pre (NonNull RustAlloc.Post)) : Spec (Host.addrOf k) Pre Post := by
  intro m hpre
  refine Eventually.bind (entry hp hra hpre) fun st h => ?_
  rcases h with hr | hH
  · exact .done _ hr
  · exact Sym.loop (Q := Ret m)
      (fun n st => ∃ j, n = nOf m - j ∧ H k m j st)
      (fun _ st ⟨j, hn, hH⟩ => Eventually.mono (turn hp hpre hH) fun _ h => h.elim .inl
        fun hH' => .inr ⟨nOf m - (j + 1), by have := hH.lt; omega, j + 1, rfl, hH'⟩)
      ⟨0, rfl, hH⟩

end

end X86.Pilot.Coarsen
