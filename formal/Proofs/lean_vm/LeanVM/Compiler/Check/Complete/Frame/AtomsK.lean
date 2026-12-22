/-
  LeanVM.Compiler.Check.Complete.Frame.AtomsK

  The checks of `keccak`, `assertNe` and `assertInK` are right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Step

/-!
# `assertInK`, `assertNe` and `keccak` meet `AtomSpec`
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-- **`assert_in_k`.** -/
theorem ckAssertInK_ok (a b : V) : AtomSpec (ckAssertInK a b) (.assertInK a b) := by
  intro e I st st1 Φ ps ps1 hO h hes _ _ hc
  have hE := hO.toEnvOK
  obtain ⟨rd, hrd⟩ := hO.rd
  have hN : IsInK (I.σ a) ∧ IsInK (I.σ b) := hO.hRd rd hrd _ hes
  unfold ckAssertInK at hc
  split at hc
  · next hh z x y ps2 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next ht =>
      cases hc
      simp only [Bool.and_eq_true] at ht
      obtain ⟨hz, ha, hb⟩ := ht
      refine ⟨[.op hh (.jump z x y)], Φ, rfl, Le.refl _, h, Ops.cons (fun Ψ hΨ => ?_) (Ops.nil _ _), ?_⟩
      · show Complete.fw I Ψ z = 0 ∧ IsInK (Complete.fw I Ψ x) ∧ IsInK (Complete.fw I Ψ y)
        rw [h.fw (isConst_ok h hz) hΨ, h.fw (atCell_ok hE h ha).2 hΨ, h.fw (atCell_ok hE h hb).2 hΨ]
        exact ⟨word_zero, hN⟩
      · simpa [atomUses] using ⟨(atCell_ok hE h ha).1, (atCell_ok hE h hb).1⟩
    · cases hc
  · cases hc

theorem setsOne_ok {I : Inst} (hO : ∀ x y z, I.kw (.const x y z) = Core.word x y z) {C : ℕ} {o : LOp}
    (hs : setsOne C o = true) {Ψ : ℕ → E} (hC : Complete.fw I Ψ C = 1) : OpW I Ψ o := by
  unfold setsOne at hs
  split at hs
  · simp only [Bool.and_eq_true, Nat.beq_eq] at hs
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    show Complete.fw I Ψ _ = I.kw _
    rw [hC, hO, word_one]
  · cases hs

/-- **`assert a != b`.** -/
theorem ckAssertNe_ok (x inv p : V) : AtomSpec (ckAssertNe x inv p) (.assertNe x inv p) := by
  intro e I st st1 Φ ps ps1 hO h hes _ _ hc
  have hE := hO.toEnvOK
  obtain ⟨rd, hrd⟩ := hO.rd
  obtain ⟨hp, hp1⟩ : I.σ p = I.σ x * I.σ inv ∧ I.σ p = 1 := hO.hRd rd hrd _ hes
  unfold ckAssertNe at hc
  split at hc
  · next C hC =>
    have hl := cellV_loc hE hC
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next ht =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at ht
      obtain ⟨hcn, hx, hn, ht⟩ := ht
      -- the cell of `p` holds its word
      have hw : Φ C = some (I.σ p) := by
        rcases ht with ht | ht
        · exact (known_good h ht).held hl
        · obtain ⟨d, hd, ht⟩ := hitAt_ok h ht
          split at ht
          · obtain ⟨wa, wb, h1, h2, h3⟩ := hd
            rw [h3, hp]
            rcases (pair_ok hE h ht).2.2 with ⟨g1, g2⟩ | ⟨g1, g2⟩
            · rw [g1] at h1; rw [g2] at h2; cases h1; cases h2; rfl
            · rw [g1] at h1; rw [g2] at h2; cases h1; cases h2; rw [mul_comm]
          · simp only [Bool.and_eq_true, Nat.beq_eq] at ht
            obtain ⟨rfl, rfl, rfl⟩ := ht
            have hd1 : Φ C = some (Core.word 1 0 0) := hd
            rw [hd1, hp1, word_one]
          · cases ht
      have hg : Good I Φ p := .of_cell hl hw
      have hk := h.know hcn hg
      have hv : ∀ v ∈ atomUses (.assertNe x inv p), Good I Φ v := by
        simpa [atomUses] using ⟨known_good h hx, known_good h hn, hg⟩
      have hs : ∀ o, setsOne C o = true → ∀ Ψ, Ext Φ Ψ → OpW I Ψ o := fun o ho Ψ hΨ =>
        setsOne_ok hO.kconst ho ((h.fw hw hΨ).trans hp1)
      split at hc
      · next h1 a b c h2 o ps2 =>
        rw [Bool.cond_eq_ite] at hc
        split at hc
        · next hq =>
          cases hc
          simp only [Bool.and_eq_true, Nat.beq_eq] at hq
          obtain ⟨rfl, hab, ho⟩ := hq
          refine ⟨[.op h1 (.mul a b c), .op h2 o], Φ, rfl, Le.refl _, hk,
            Ops.cons (fun Ψ hΨ => ?_) (Ops.cons (hs o ho) (Ops.nil _ _)), hv⟩
          show Complete.fw I Ψ c = _
          rw [h.fw hw hΨ, hp]
          rcases (pair_ok hE h hab).2.2 with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · rw [h.fw g1 hΨ, h.fw g2 hΨ]
          · rw [h.fw g1 hΨ, h.fw g2 hΨ, mul_comm]
        · cases hc
      · next h2 o ps2 _ =>
        rw [Bool.cond_eq_ite] at hc
        split at hc
        · next ho =>
          cases hc
          exact ⟨[.op h2 o], Φ, rfl, Le.refl _, hk, Ops.cons (hs o ho) (Ops.nil _ _), hv⟩
        · cases hc
      · cases hc
    · cases hc
  · cases hc

/-! ## `KECCAK` -/

/-- The cells `cs` hold the words of `vs`. -/
theorem atCells_words {e : Env} {I : Inst} {st : CSt} {Φ : PF} (hE : EnvOK e I) (h : Inv I st Φ) :
    ∀ (vs : List V) (cs : List ℕ), atCells e st vs cs = true →
      cs.map Φ = vs.map (fun v => some (I.σ v)) ∧ ∀ v ∈ vs, Good I Φ v
  | [], [], _ => ⟨rfl, fun _ h => nomatch h⟩
  | v :: vs, c :: cs, hc => by
    unfold atCells at hc
    rw [Bool.and_eq_true] at hc
    obtain ⟨h1, h2⟩ := atCells_words hE h vs cs hc.2
    refine ⟨by rw [List.map_cons, List.map_cons, h1, (atCell_ok hE h hc.1).2], fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hw
    · exact (atCell_ok hE h hc.1).1
    · exact h2 w hw
  | [], _ :: _, hc => by cases hc
  | _ :: _, [], hc => by cases hc

/-- Cells whose fixed words are known have them on the frame. -/
theorem Inv.fws {I : Inst} {st : CSt} {Φ : PF} (h : Inv I st Φ) {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) :
    ∀ (cs : List ℕ) (ws : List E), cs.map Φ = ws.map some → cs.map (Complete.fw I Ψ) = ws
  | [], [], _ => rfl
  | c :: cs, w :: ws, hc => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at hc
    rw [List.map_cons, h.fw hc.1 hΨ, h.fws hΨ cs ws hc.2]
  | [], _ :: _, hc => by cases hc
  | _ :: _, [], hc => by cases hc

theorem outRun_ge {e : Env} {K : ℕ} : ∀ (vs : List V) (c M N : ℕ), outRun e K vs c = some (M, N) →
    c + vs.length ≤ e.size ∧ ∀ i, i < c → M.testBit i = false
  | [], c, M, N, hr => by
    unfold outRun at hr
    rw [Bool.cond_eq_ite] at hr
    split at hr
    · next hs => cases hr; exact ⟨by simpa using Nat.le_of_ble_eq_true hs, fun _ _ => Nat.zero_testBit _⟩
    · cases hr
  | v :: vs, c, M, N, hr => by
    unfold outRun at hr
    split at hr
    · rw [Bool.cond_eq_ite] at hr
      split at hr
      · split at hr
        · next M1 N1 h1 =>
          obtain ⟨a1, a2⟩ := outRun_ge vs _ M1 N1 h1
          refine ⟨by rw [List.length_cons]; omega, fun i hi => ?_⟩
          rw [Bool.cond_eq_ite] at hr
          split at hr
          · cases hr; exact a2 i (by omega)
          · cases hr
            rw [testBit_set, a2 i (by omega), decide_eq_false (by omega : c ≠ i)]; rfl
        · cases hr
      · cases hr
    · cases hr

/-- **A run of cells gets its words**, those already known kept. -/
theorem outRun_ok {e : Env} {I : Inst} {st : CSt} {Φ : PF} (hE : EnvOK e I) (h : Inv I st Φ) :
    ∀ (vs : List V) (c M N : ℕ), outRun e st.K vs c = some (M, N) → st.W &&& M = 0 →
      ∃ Φ1, Le Φ Φ1 ∧ Inv I (st.run M N) Φ1 ∧
        ((List.range vs.length).map (c + ·)).map Φ1 = vs.map (fun v => some (I.σ v)) ∧ ∀ v ∈ vs, Good I Φ1 v
  | [], c, M, N, hr, _ => by
    unfold outRun at hr
    rw [Bool.cond_eq_ite] at hr
    split at hr
    · cases hr
      exact ⟨Φ, Le.refl _, by simpa [CSt.run] using h, rfl, fun _ h => nomatch h⟩
    · cases hr
  | v :: vs, c, M, N, hr, hd => by
    have hge := (outRun_ge _ _ _ _ hr).1
    unfold outRun at hr
    split at hr
    · next n hn =>
      rw [Bool.cond_eq_ite] at hr
      split at hr
      · next hc =>
        rw [Bool.and_eq_true, Nat.beq_eq] at hc
        obtain ⟨rfl, hcn⟩ := hc
        split at hr
        · next M1 N1 h1 =>
          have hlt := (outRun_ge _ _ _ _ h1).2
          -- the run from its second cell on
          have hrun : ∀ Φ2 : PF, (List.map Φ2 ((List.range vs.length).map (n + 1 + ·)) =
              vs.map fun v => some (I.σ v)) → Φ2 n = some (I.σ v) →
              List.map Φ2 ((List.range (v :: vs).length).map (n + ·)) = (v :: vs).map fun v => some (I.σ v) := by
            intro Φ2 h2 h3
            rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_cons, List.map_cons, ← h2]
            simp only [Nat.add_zero, h3, List.map_map]
            congr 1
            refine List.map_congr_left fun k _ => ?_
            show Φ2 (n + (k + 1)) = Φ2 (n + 1 + k)
            congr 1; omega
          rw [Bool.cond_eq_ite] at hr
          split at hr
          · next hk =>
            cases hr
            obtain ⟨Φ1, a1, a2, a3, a4⟩ := outRun_ok hE h vs _ M N h1 hd
            have hkc : kc e st v = some n := by simp [kc, CSt.known, hcn, hk, hn]
            refine ⟨Φ1, a1, a2, hrun Φ1 a3 (a1 _ _ (kc_loc hE h hkc).2), fun w hw => ?_⟩
            rcases List.mem_cons.mp hw with rfl | hw
            · exact (kc_good hE h hkc).mono a1
            · exact a4 w hw
          · cases hr
            have hb : ∀ i, (st.W.testBit i && (M1 ||| 1 <<< n).testBit i) = false := fun i => by
              rw [← Nat.testBit_and, hd, Nat.zero_testBit]
            have hd1 : st.W &&& M1 = 0 := by
              refine Nat.eq_of_testBit_eq fun i => ?_
              have := hb i
              rw [testBit_set] at this
              rw [Nat.testBit_and, Nat.zero_testBit]
              cases hw : st.W.testBit i <;> simp_all
            obtain ⟨Φ1, a1, a2, a3, a4⟩ := outRun_ok hE h vs _ M1 N1 h1 hd1
            have hf : fr e (st.run M1 N1) n = true := by
              refine fr_iff.mpr ⟨?_, by rw [List.length_cons] at hge; omega⟩
              have := hb n
              rw [testBit_set] at this
              show (st.W ||| M1).testBit n = false
              rw [Nat.testBit_or, hlt n (Nat.lt_succ_self n)]
              simpa using this
            obtain ⟨Φ2, b1, b2, b3⟩ := a2.wr hE hf (I.σ v)
            have hg : Good I Φ2 v := .of_cell (cellV_loc hE hn) b3
            have b4 := b2.know hcn hg
            refine ⟨Φ2, a1.trans b1, ?_, hrun Φ2 ?_ b3, fun w hw => ?_⟩
            · simpa only [CSt.run, CSt.wr, CSt.know, Nat.or_assoc] using b4
            · rw [← a3]
              refine List.map_congr_left fun k hk => ?_
              obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
              have hj1 := List.mem_range.mp hj
              have := congrArg (·[j]?) a3
              simp only [List.getElem?_map, List.getElem?_range hj1, Option.map_some,
                List.getElem?_eq_getElem hj1] at this
              have h5 := Option.some.inj this
              rw [h5]; exact b1 _ _ h5
            · rcases List.mem_cons.mp hw with rfl | hw
              · exact hg
              · exact (a4 w hw).mono b1
        · cases hr
      · cases hr
    · cases hr

/-- **`KECCAK`.** -/
theorem ckKeccak_ok (ins outs : List V) (f : KeccakFlags) : AtomSpec (ckKeccak ins outs f) (.keccak ins outs f) := by
  intro e I st st1 Φ ps ps1 hO h hes _ _ hc
  have hE := hO.toEnvOK
  obtain ⟨rd, hrd⟩ := hO.rd
  obtain ⟨-, hol, hN⟩ : ins.length = 17 ∧ outs.length = keccakOutCount f ∧
    KeccakHolds f (ins.map I.σ) (outs.map I.σ) := hO.hRd rd hrd _ hes
  unfold ckKeccak at hc
  split at hc
  · next hh m0 m1 m2 m3 t b8 cap out x0 x1 fl ps2 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next ht =>
      rw [Bool.and_eq_true] at ht
      obtain ⟨hfl, hin⟩ := ht
      obtain rfl := CheckS.sameFlags_eq hfl
      split at hc
      · next M N hr =>
        rw [Bool.cond_eq_ite] at hc
        split at hc
        · next hd =>
          cases hc
          obtain ⟨i1, i2⟩ := atCells_words hE h _ _ hin
          obtain ⟨Φ1, a1, a2, a3, a4⟩ := outRun_ok hE h outs out M N hr (Nat.eq_of_beq_eq_true hd)
          refine ⟨[.op hh (.keccak m0 m1 m2 m3 t b8 cap out x0 x1 fl)], Φ1, rfl, a1, a2,
            Ops.cons (fun Ψ hΨ => ?_) (Ops.nil _ _), fun v hv => ?_⟩
          · show KeccakHolds fl _ _
            have e1 := h.fws (hΨ.mono a1) _ (ins.map I.σ) (by rw [i1, List.map_map]; rfl)
            have e2 := a2.fws hΨ _ (outs.map I.σ) (by rw [a3, List.map_map]; rfl)
            rw [hol, List.map_map] at e2
            rw [← e1, ← e2] at hN
            exact hN
          · rcases List.mem_append.mp hv with hv | hv
            · exact (i2 v hv).mono a1
            · exact a4 v hv
        · cases hc
      · cases hc
    · cases hc
  · cases hc

end
end LeanVM.Compiler.CheckC
