/-
  LeanVM.Compiler.Check.Complete.Frame.Atoms

  The checks of the atoms are right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.AtomsK

/-!
# The atoms of `checkC`

An accepted atom has its instructions, true on every frame extending the words fixed by then, and leaves every value
it names in a place that has its word (`atomC_ok`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

section

variable {e : Env} {I : Inst} {st st1 : CSt} {Φ : PF} {ps ps1 : List PStmt}

theorem hint_uses (h : Hint) : ∀ v ∈ hintUses h, v ∈ hintIn h ∨ v ∈ hintOut h := by
  intro v hv
  have hd : ∀ (d : Dest), ∀ v ∈ destUses d, v ∈ hintIn.heapIn d ∨ v ∈ hintOut.stackOut d := fun d v hv => by
    cases d <;> simp_all [destUses, hintIn.heapIn, hintOut.stackOut]
  cases h <;> simp only [hintUses, hintIn, hintOut, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    List.cons_append] at hv ⊢ <;> first | tauto | (have := hd ‹Dest› v; tauto)

/-- A temporary's load. -/
theorem tl_of (hE : EnvOK e I) {a : Atom} (hes : Ev.atom a ∈ I.es) {t p : V} (ht : t ∈ atomTmps a)
    (htm : t ∈ I.tmps) (hp : p ∉ I.tmps)
    (hld : ∀ (rd : Reader) (σ : Val), a.Holds rd σ → LoadHolds rd (σ p) 0 (σ t)) {T : ℕ} (hT : cellV e t = some T)
    (hK : IsInK (I.σ p)) {A : ℕ} (hA : Φ A = some (I.σ p)) (h : Inv I st Φ) :
    ∀ Ψ, Ext Φ Ψ → OpW I Ψ (.deref A 0 T .cell) := by
  intro Ψ hΨ
  have hc : cellP I.locs t = some T := by unfold cellP; rw [cellV_loc hE hT]
  refine ⟨by rw [h.fw hA hΨ]; exact hK, fun _ => ⟨t, List.mem_flatMap.mpr ⟨_, hes, ht⟩, hc, rfl, ?_, ?_⟩,
    fun hn => absurd ⟨t, htm, hc⟩ hn⟩
  · rw [h.fw hA hΨ]; exact hK
  · intro σ1 rd hS hev
    have := (hld rd σ1 (hev _ hes)).2
    rw [hS p hp] at this
    rw [h.fw hA hΨ]; exact this

/-- **An accepted atom.** -/
theorem atomC_ok (hO : InstOK e I) (h : Inv I st Φ) {a : Atom} (hes : Ev.atom a ∈ I.es)
    (hu : ∀ v ∈ atomUses a, v ∉ I.tmps) (htm : ∀ t ∈ atomTmps a, t ∈ I.tmps)
    (ha : atomC e st ps a = some (st1, ps1)) : Step I Φ ps st1 ps1 (atomUses a) := by
  have hE := hO.toEnvOK
  obtain ⟨rd, hrd⟩ := hO.rd
  have hN : evNT rd I.σ (.atom a) := hO.hRd rd hrd _ hes
  cases a with
  | const d c =>
    have hN1 : I.σ d = c := hN
    refine byDef_ok hE h (fun n x hx ht => ?_) (fun n o hn ht Ψ hΨ => ?_) ha
    · cases x with
      | const x y z =>
        have := of_decide_eq_true ht
        have hx1 : Φ n = some (Core.word x y z) := hx
        rw [hx1, hN1, ← word_limbsOf c, ← this]
      | _ => cases ht
    · split at ht
      · next z x y w =>
        rw [Bool.and_eq_true, Nat.beq_eq] at ht
        obtain ⟨rfl, ht⟩ := ht
        show Complete.fw I Ψ z = _
        rw [h.fw hn hΨ, hO.kconst, hN1, ← word_limbsOf c, ← of_decide_eq_true ht]
      · cases ht
  | add d a b =>
    have hN1 : I.σ d = I.σ a + I.σ b := hN
    simp only [atomC, Bool.cond_eq_ite] at ha
    split at ha
    · next hk =>
      rw [Bool.and_eq_true] at hk
      refine (byDef_ok hE h (fun n x hx ht => ?_) (fun c o hc ht Ψ hΨ => ?_) ha).vals fun Φ1 hl hv => ?_
      · cases x with
        | xor x y =>
          obtain ⟨wa, wb, h1, h2, h3⟩ := hx
          rw [h3, hN1]
          rcases (pair_ok hE h ht).2.2 with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · rw [g1] at h1; rw [g2] at h2; cases h1; cases h2; rfl
          · rw [g1] at h1; rw [g2] at h2; cases h1; cases h2; rw [add_comm]
        | _ => cases ht
      · cases o with
        | xor x y z =>
          simp only [Bool.and_eq_true, Nat.beq_eq] at ht
          obtain ⟨rfl, hxy⟩ := ht
          show Complete.fw I Ψ z = _
          rw [h.fw hc hΨ, hN1]
          rcases (pair_ok hE h hxy).2.2 with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · rw [h.fw g1 hΨ, h.fw g2 hΨ]
          · rw [h.fw g1 hΨ, h.fw g2 hΨ, add_comm]
        | _ => cases ht
      · simp only [atomUses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv ⊢
        exact ⟨hv, (known_good h hk.1).mono hl, (known_good h hk.2).mono hl⟩
    · cases ha
  | mul d a b =>
    have hN1 : I.σ d = I.σ a * I.σ b := hN
    simp only [atomC, Bool.cond_eq_ite] at ha
    split at ha
    · next hka =>
      split at ha
      · next hkb =>
        have ga := known_good h hka
        have gb := known_good h hkb
        split at ha
        · next o s hd =>
          split at ha
          · next hc =>
            cases ha
            rw [Bool.and_eq_true] at hc
            obtain ⟨x, hx, ht⟩ := hitAt_ok h hc.2
            have hg : Good I Φ d := by
              cases x with
              | mul x y =>
                obtain ⟨wa, wb, h1, h2, h3⟩ := hx
                obtain ⟨wx, wy, g1, g2, g3⟩ := prodIs_ok hE h ht
                rw [g1] at h1; rw [g2] at h2; cases h1; cases h2
                exact ⟨_, hE.P _ _ hd, _, h3, hN1.trans g3⟩
              | _ => cases ht
            exact ⟨[], Φ, rfl, Le.refl _, h.know hc.1 hg, Ops.nil _ _, by simpa [atomUses] using ⟨hg, ga, gb⟩⟩
          · cases ha
        · refine (byDef_ok hE h (fun n x hx ht => ?_) (fun c o hc ht Ψ hΨ => ?_) ha).vals fun Φ1 hl hv => ?_
          · cases x with
            | mul x y =>
              obtain ⟨wa, wb, h1, h2, h3⟩ := hx
              obtain ⟨wx, wy, g1, g2, g3⟩ := prodIs_ok hE h ht
              rw [g1] at h1; rw [g2] at h2; cases h1; cases h2
              rw [h3, hN1, g3, ← mul_gpow_zero]
            | _ => cases ht
          · cases o with
            | mul x y z =>
              simp only [Bool.and_eq_true, Nat.beq_eq] at ht
              obtain ⟨rfl, hxy⟩ := ht
              show Complete.fw I Ψ z = _
              rw [h.fw hc hΨ, hN1]
              rcases (pair_ok hE h hxy).2.2 with ⟨g1, g2⟩ | ⟨g1, g2⟩
              · rw [h.fw g1 hΨ, h.fw g2 hΨ]
              · rw [h.fw g1 hΨ, h.fw g2 hΨ, mul_comm]
            | _ => cases ht
          · simp only [atomUses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv ⊢
            exact ⟨hv, ga.mono hl, gb.mono hl⟩
      · exact divA_ok hE h hN1 ha
    · refine (divA_ok hE h (hN1.trans (mul_comm _ _)) ha).vals fun Φ1 _ hv => ?_
      simp only [atomUses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv ⊢
      exact ⟨hv.1, hv.2.2, hv.2.1⟩
  | copy d s =>
    have hN1 : I.σ d = I.σ s := hN
    simp only [atomC, Bool.cond_eq_ite] at ha
    split at ha
    · next C hC =>
      split at ha
      · next hc =>
        cases ha
        rw [Bool.and_eq_true] at hc
        obtain ⟨gs, hs⟩ := atCell_ok hE h hc.2
        have hg : Good I Φ d := .of_cell (cellV_loc hE hC) (by rw [hN1]; exact hs)
        exact ⟨[], Φ, rfl, Le.refl _, h.know hc.1 hg, Ops.nil _ _, by simpa [atomUses] using ⟨hg, gs⟩⟩
      · split at ha
        · next hk =>
          refine (byDef_ok hE h (fun n x hx ht => ?_) (fun c o hc ht Ψ hΨ => ?_) ha).vals fun Φ1 hl hv => ?_
          · cases x with
            | mul x y =>
              obtain ⟨wa, wb, h1, h2, h3⟩ := hx
              rw [h3, hN1]
              simp only [Bool.and_eq_true, Bool.or_eq_true] at ht
              rcases ht with ⟨g, ho⟩ | ⟨g, ho⟩
              · rw [(atCell_ok hE h g).2] at h1; rw [isOne_ok h ho] at h2; cases h1; cases h2; rw [mul_one]
              · rw [(atCell_ok hE h g).2] at h2; rw [isOne_ok h ho] at h1; cases h1; cases h2; rw [one_mul]
            | _ => cases ht
          · cases o with
            | mul x y z =>
              simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at ht
              obtain ⟨rfl, ht⟩ := ht
              show Complete.fw I Ψ z = _
              rw [h.fw hc hΨ, hN1]
              rcases ht with ⟨g, ho⟩ | ⟨g, ho⟩
              · rw [h.fw (atCell_ok hE h g).2 hΨ, h.fw (isOne_ok h ho) hΨ, mul_one]
              · rw [h.fw (atCell_ok hE h g).2 hΨ, h.fw (isOne_ok h ho) hΨ, one_mul]
            | _ => cases ht
          · simp only [atomUses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hv ⊢
            exact ⟨hv, (known_good h hk).mono hl⟩
        · cases ha
    · cases ha
  | assertEq a b =>
    have hN1 : I.σ a = I.σ b := by
      have h0 : I.σ a + I.σ b = 0 := hN
      rwa [add_eq_zero_iff_eq_neg, CharTwo.neg_eq] at h0
    simp only [atomC, Bool.cond_eq_ite] at ha
    split at ha
    · next hc =>
      cases ha
      refine ⟨[], Φ, rfl, Le.refl _, h, Ops.nil _ _, ?_⟩
      unfold sameCell at hc
      split at hc
      · rw [Bool.and_eq_true] at hc
        simpa [atomUses] using ⟨(atCell_ok hE h hc.2).1, known_good h hc.1⟩
      · split at hc
        · rw [Bool.and_eq_true] at hc
          simpa [atomUses] using ⟨known_good h hc.1, (atCell_ok hE h hc.2).1⟩
        · cases hc
    · split at ha
      · next hh x y z ps2 =>
        split at ha
        · next hc =>
          cases ha
          rw [Bool.and_eq_true] at hc
          obtain ⟨ho, hxz⟩ := hc
          obtain ⟨ga, gb, hxz⟩ := pair_ok hE h hxz
          refine ⟨[.op hh (.mul x y z)], Φ, rfl, Le.refl _, h, Ops.cons (fun Ψ hΨ => ?_) (Ops.nil _ _),
            by simpa [atomUses] using ⟨ga, gb⟩⟩
          show Complete.fw I Ψ z = _
          rw [h.fw (isOne_ok h ho) hΨ, mul_one]
          rcases hxz with ⟨g1, g2⟩ | ⟨g1, g2⟩
          · rw [h.fw g1 hΨ, h.fw g2 hΨ, hN1]
          · rw [h.fw g1 hΨ, h.fw g2 hΨ, hN1]
        · cases ha
      · cases ha
  | load d p off =>
    simp only [atomC, Bool.cond_eq_ite] at ha
    split at ha
    · next A o hA =>
      obtain ⟨gp, wp, s, ga, hs, rfl⟩ := ptr_ok hE h hA
      -- the load through the cell `A`
      have hN1 : ∀ rd, I.Rd rd → LoadHolds rd wp (s + off) (I.σ d) := fun rd hr => by
        have h1 : LoadHolds rd (I.σ p) off (I.σ d) := hO.hRd rd hr _ hes
        rw [hs] at h1
        exact load_shift h1
      -- the `DEREF` into a cell with the word of `d`
      have hop : ∀ (Φ1 : PF) (st2 : CSt) (C : ℕ), Inv I st2 Φ1 → Φ1 A = some wp → Φ1 C = some (I.σ d) →
          ∀ Ψ, Ext Φ1 Ψ → OpW I Ψ (.deref A (s + off) C .cell) := fun Φ1 st2 C h1 e1 e2 Ψ hΨ =>
        ⟨by rw [h1.fw e1 hΨ]; exact (hN1 rd hrd).1, fun ht => absurd ht (h1.dom _ _ e2).2.2.2, fun _ rd _ hr => by
          rw [h1.fw e1 hΨ, h1.fw e2 hΨ]; exact (hN1 rd hr).2⟩
      split at ha
      · next hc =>
        cases ha
        rw [Bool.and_eq_true] at hc
        obtain ⟨hcn, hc⟩ := hc
        unfold loadedAt at hc
        split at hc
        · next C hC =>
          obtain ⟨wp1, w, h1, h2, h3⟩ := loaded_ok h hc
          rw [ga] at h1; cases h1
          have hw : w = I.σ d := Option.some.inj ((h3 rd hrd).2.symm.trans (hN1 rd hrd).2)
          have hg : Good I Φ d := .of_cell (cellV_loc hE hC) (by rw [h2, hw])
          exact ⟨[], Φ, rfl, Le.refl _, h.know hcn hg, Ops.nil _ _, by simpa [atomUses] using ⟨hg, gp⟩⟩
        · cases hc
      · split at ha
        · next hh x o1 z ps2 =>
          split at ha
          · next hc =>
            simp only [Bool.and_eq_true, Nat.beq_eq] at hc
            obtain ⟨rfl, rfl⟩ := hc
            split at ha
            · next hk =>
              cases ha
              obtain ⟨hg, e2⟩ := atCell_ok hE h hk
              exact ⟨[.op hh _], Φ, rfl, Le.refl _, h.ld ⟨_, _, ga, e2, hN1⟩, Ops.cons (hop Φ _ z h ga e2)
                (Ops.nil _ _),
                by simpa [atomUses] using ⟨hg, gp⟩⟩
            · split at ha
              · next C hC =>
                split at ha
                · next hf =>
                  cases ha
                  simp only [Bool.and_eq_true, Nat.beq_eq] at hf
                  obtain ⟨rfl, hcn, hf⟩ := hf
                  obtain ⟨Φ1, h1, h2, h3⟩ := h.wr hE hf (I.σ d)
                  have hg : Good I Φ1 d := .of_cell (cellV_loc hE hC) h3
                  have h4 := (h2.know hcn hg).ld (n := C) (p := x) (off := s + off) ⟨_, _, h1 _ _ ga, h3, hN1⟩
                  exact ⟨[.op hh _], Φ1, rfl, h1, h4, Ops.cons (hop Φ1 _ C h4 (h1 _ _ ga) h3) (Ops.nil _ _), by
                    simpa [atomUses] using ⟨hg, gp.mono h1⟩⟩
                · cases ha
              · cases ha
          · cases ha
        · cases ha
    · cases ha
  | rangeCheck x y t1 t2 k =>
    obtain ⟨hKx, hk, hKy⟩ : IsInK (I.σ x) ∧ I.σ k = I.σ x * I.σ y ∧ IsInK (I.σ y) := hN
    simp only [atomC, Bool.cond_eq_ite] at ha
    split at ha
    · next Y T1 T2 h1 x1 d1 h2 x2 y2 z2 h3 x3 d3 ps2 hY hT1 hT2 =>
      split at ha
      · next hc =>
        simp only [Bool.and_eq_true, Nat.beq_eq, same2_iff] at hc
        obtain ⟨hX, hZ, rfl, hxy, rfl, rfl⟩ := hc
        split at ha
        · next st2 hn =>
          cases ha
          obtain ⟨Φ1, g1, g2, gy⟩ := needV_ok hE h hn
          have g4 : Φ1 x3 = some (I.σ y) := gy.held (cellV_loc hE hY)
          have gx := atCell_ok hE h hX
          have gz := atCell_ok hE h hZ
          have hxt := hu x (by simp [atomUses])
          have hyt := hu y (by simp [atomUses])
          refine ⟨[.op h1 _, .op h2 _, .op h3 _], Φ1, rfl, g1, g2, Ops.cons ?_ (Ops.cons (fun Ψ hΨ => ?_)
            (Ops.cons ?_ (Ops.nil _ _))), ?_⟩
          · exact tl_of hE hes (t := t1) (p := x) (by simp [atomTmps]) (htm t1 (by simp [atomTmps])) hxt
              (fun _ _ h => h.1) hT1 hKx (g1 _ _ gx.2) g2
          · show Complete.fw I Ψ z2 = _
            rw [g2.fw (g1 _ _ gz.2) hΨ, hk]
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [g2.fw (g1 _ _ gx.2) hΨ, g2.fw g4 hΨ]
            · rw [g2.fw (g1 _ _ gx.2) hΨ, g2.fw g4 hΨ, mul_comm]
          · exact tl_of hE hes (t := t2) (p := y) (by simp [atomTmps]) (htm t2 (by simp [atomTmps])) hyt
              (fun _ _ h => h.2.2) hT2 hKy g4 g2
          · simp only [atomUses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
            exact ⟨gx.1.mono g1, gy, gz.1.mono g1⟩
        · cases ha
      · cases ha
    · cases ha
  | touch t p =>
    have hK : IsInK (I.σ p) := hN
    simp only [atomC, Bool.cond_eq_ite] at ha
    split at ha
    · next T hh x d ps2 hT =>
      split at ha
      · next hc =>
        cases ha
        simp only [Bool.and_eq_true, Nat.beq_eq] at hc
        obtain ⟨hA, rfl⟩ := hc
        have gp := atCell_ok hE h hA
        exact ⟨[.op hh _], Φ, rfl, Le.refl _, h, Ops.cons (tl_of hE hes (t := t) (p := p) (by simp [atomTmps])
          (htm t (by simp [atomTmps])) (hu p (by simp [atomUses])) (fun _ _ h => h) hT hK gp.2 h)
          (Ops.nil _ _), by simpa [atomUses] using gp.1⟩
      · cases ha
    · cases ha
  | hint hi =>
    simp only [atomC] at ha
    rw [Bool.cond_eq_ite] at ha
    split at ha
    · next hin =>
      split at ha
      · next st2 hn =>
        cases ha
        obtain ⟨Φ1, h1, h2, h3⟩ := needVs_ok hE _ _ _ h hn
        exact ⟨[], Φ1, rfl, h1, h2, Ops.nil _ _, fun v hv => (hint_uses hi v hv).elim
          (fun h4 => (allKnown_ok h _ hin v h4).mono h1) (h3 v)⟩
      · cases ha
    · cases ha
  | assertNe x inv p => exact ckAssertNe_ok x inv p hO h hes hu htm ha
  | assertInK a b => exact ckAssertInK_ok a b hO h hes hu htm ha
  | keccak ins outs f => exact ckKeccak_ok ins outs f hO h hes hu htm ha
  | frameAddr p run =>
    simp only [atomC, Bool.cond_eq_ite] at ha
    split at ha
    · next r rs =>
      split at ha
      · next base st2 hb hn =>
        split at ha
        · next hc =>
          cases ha
          rw [Bool.and_eq_true] at hc
          obtain ⟨hcn, hc⟩ := hc
          obtain ⟨Φ1, h1, h2, h3⟩ := needVs_ok hE _ _ _ h hn
          have hσ : I.σ p = I.fpw * ofK (addressOfIndex base) := by
            have := hO.haddr (p, r) (List.mem_filterMap.mpr ⟨_, hes, rfl⟩)
            rw [Inst.fpw, ofK_gpow_add, this]
            simp [cellP, cellV_loc hE hb]
          have hg : Good I Φ p := by
            unfold isAddr at hc
            split at hc
            · next n s hp =>
              rw [Bool.and_eq_true, Nat.beq_eq] at hc
              obtain ⟨hf, rfl⟩ := hc
              exact ⟨_, hE.P _ _ hp, _, isFp_ok hE h hf, hσ⟩
            · next x hp =>
              obtain ⟨y, g1, g2⟩ := mat_ok h (fun x hx => isFp_ok hE h hx) _ _ _ hc
              rw [ofBits_one, mul_one] at g2
              exact .of_cell (hE.P _ _ hp) (by rw [hσ, ← g2]; exact g1)
            · cases hc
          refine ⟨[], Φ1, rfl, h1, h2.know hcn (hg.mono h1), Ops.nil _ _, fun v hv => ?_⟩
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hg.mono h1
          · exact h3 v hv
        · cases ha
      · cases ha
    · cases ha

end

end
end LeanVM.Compiler.CheckC
