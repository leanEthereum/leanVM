/-
  LeanVM.Guest.CoreMode.HeapLocFact

  The lean heap walk's facts (kind 11) hold where they are established: a termination fact, a residual on the path,
  an arm of the path.
-/

module

public import LeanVM.Guest.CoreMode.HeapLocRows

/-!
# Facts

A fact row `F[r] = (a, b)` (`factOf`: `a`'s exponent below `b`'s, or `a`'s exponent, under a guard) is established
at a site by its item (kind 11, `dFact`, `factJ`), from the `E` rows live there (`GoodE`) and the branch conditions
of the root and of the frames around it (`pathG_ok`, where the site runs) with its guard's value nonzero
(`pathY_ok`): `fact_ok` (`lt_ok`, `ex_ok`), `rows_ok`'s `hfact`. A zero arm's equation (kind 9, `lv = 1`) likewise,
from the `E` rows before it and the `A` rows live at its site: `eq_ok`, `rows_ok`'s `heq`; a selector's word (kind 10,
`lv = 1`) from the path's arm: `sel_ok`, `rows_ok`'s `hsel`.
-/

namespace LeanVM.Guest.CoreMode.HLoc

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.CoreMode
open LeanVM.Guest.Local
open LeanVM.Guest.Exec (natSeq_eq)

@[expose] public noncomputable section

/-! ## The path's conditions -/

theorem mem_pathOf : ∀ {fs : List Fr} {cd : CCond}, cd ∈ pathOf fs → ∃ f ∈ fs, ∃ x, f.x = some x ∧
    cd = cond f.ite (cond (Nat.beq f.j 0) (.zero x) (.nonzero x)) (.arm x f.j)
  | [], _, h => by cases h
  | f :: fs, cd, h => by
    have e : pathOf (f :: fs) = match f.x with
      | some x => (cond f.ite (cond (Nat.beq f.j 0) (.zero x) (.nonzero x)) (.arm x f.j)) :: pathOf fs
      | none => pathOf fs := rfl
    rw [e] at h
    cases hx : f.x with
    | none =>
      rw [hx] at h
      obtain ⟨f', hf', h'⟩ := mem_pathOf h
      exact ⟨f', List.mem_cons_of_mem _ hf', h'⟩
    | some x =>
      rw [hx] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨f, List.mem_cons_self .., x, hx, rfl⟩
      · obtain ⟨f', hf', h'⟩ := mem_pathOf h
        exact ⟨f', List.mem_cons_of_mem _ hf', h'⟩

/-- **The branch conditions around a run position hold.** -/
theorem pathOf_ok {σ : Val} {ss : List Stmt} {q : ℕ} {fs : List Fr} (hin : InOk ss q fs) (hr : RunsL σ 0 ss q) :
    ∀ cd ∈ pathOf fs, cd.Holds σ := by
  intro cd hcd
  obtain ⟨f, hf, x, hx, rfl⟩ := mem_pathOf hcd
  obtain ⟨br, ct, b, hat, hbr, hgx, hite, hb, h1, h2⟩ := hin.arm hf
  rw [hx] at hgx
  cases br with
  | ite v z n =>
    obtain rfl := vnum_eq hgx.symm
    rw [hite]
    have hj2 : f.j < 2 := by
      by_contra hc
      rw [List.getElem?_eq_none (by simp only [armsOf, List.length_cons, List.length_nil]; omega)] at hb
      cases hb
    rcases (by omega : f.j = 0 ∨ f.j = 1) with hj | hj <;> rw [hj] at hb h1 h2 ⊢ <;> cases hb
    · simp only [armSt, armsOf, List.take_zero, sizeA, Nat.add_zero] at h1 h2
      exact runs_zero hat (by omega) (by omega) hr
    · simp only [armSt, armsOf, List.take_succ_cons, List.take_zero, sizeA, Nat.add_zero] at h1 h2
      exact runs_nonzero hat (by omega) (by omega) hr
  | match_ v arms =>
    obtain rfl := vnum_eq hgx.symm
    rw [hite]
    have hb' : arms[f.j]? = some b := hb
    have h2' : q < f.t + 1 + sizeA (arms.take f.j) + sizeL b := h2
    exact runs_sel hat f.j h1 (by rw [sizeA_take_succ hb']; omega) hr
  | _ => exact (show False from hbr).elim

/-- **The branch conditions at a run position hold**: the root's, given, and the frames'. -/
theorem pathG_ok {g : G} {σ : Val} {ss : List Stmt} {q : ℕ} {fs : List Fr} (hroot : ∀ cd ∈ g.root, cd.Holds σ)
    (hin : InOk ss q fs) (hr : RunsL σ 0 ss q) : ∀ cd ∈ pathG g fs, cd.Holds σ := fun cd hcd ↦
  (List.mem_append.mp hcd).elim (hroot cd) (pathOf_ok hin hr cd)

/-- **The path under an item's guard holds** (`pathY`): `pathG`'s, with the guard's value nonzero. -/
theorem pathY_ok {g : G} {S : Sem} {fs : List Fr} {x : ℕ} (hp : ∀ cd ∈ pathG g fs, cd.Holds S.σ)
    (hg : Gd S (fld x 305 18446744073709551616)) : ∀ cd ∈ pathY g fs x, cd.Holds S.σ := by
  unfold pathY
  cases hY : Nat.beq (fld x 305 18446744073709551616) 0
  · intro cd hcd
    rcases List.mem_cons.mp hcd with rfl | hcd
    · exact hg _ (by rw [Nat.sub_eq]; have := beq_f hY; omega)
    · exact hp cd hcd
  · exact hp

/-- **The branch conditions at a site hold**, a statement's where it runs; at the exit, the root's alone. -/
theorem Site.path_ok {g : G} {S : Sem} {F : ℕ → WS} {q : ℕ} {so : Option Stmt} {c : Ctx} {pp fs : List Fr}
    (hroot : ∀ cd ∈ g.root, cd.Holds S.σ) (hsite : Site S.ss F q so c pp fs) (hrun : so.isSome → S.Runs q) :
    ∀ cd ∈ pathG g fs, cd.Holds S.σ := by
  rcases hsite with ⟨s, rfl, -, -, -, hin⟩ | ⟨-, -, -, -, -, rfl⟩
  · exact pathG_ok hroot hin (hrun rfl)
  · intro cd hcd
    exact hroot cd (by simpa [pathG, pathOf] using hcd)

/-! ## The facts' sides -/

variable {T : Tabs} {S : Sem} {q : ℕ}

/-- A side of a fact against the index it is checked to be (`idxOk`). -/
theorem side_idx (h0 : B0 T) (hE : GoodE T S q) {r v f : ℕ} {i : CIdx} (hs : sideR T q r v f = true)
    (hi : idxOk T r v f i = true) : (idxC i).valW (vw S.σ) = (dec T f).valW (vw S.σ) := by
  unfold sideR at hs
  cases i with
  | num n =>
    simp only [idxOk, Bool.and_eq_true] at hi
    rw [beq_t hi.1, show Nat.beq 1048575 1048574 = false from rfl, Bool.false_or] at hs
    rcases side_valW h0 hE hs with ⟨-, -, hd⟩ | ⟨hr, -⟩
    · rw [hd, ← beq_t hi.2]; rfl
    · exact absurd rfl hr
  | val w =>
    simp only [idxOk, Bool.and_eq_true, Bool.not_eq_true'] at hi
    rw [hi.1.2, Bool.false_or] at hs
    rcases side_valW h0 hE hs with ⟨hr, -⟩ | ⟨-, hd⟩
    · rw [hr] at hi; cases hi.1.1
    · rw [hd, ← beq_t hi.2, idxC, valW_baseC]
  | mono cc =>
    simp only [idxOk, Bool.and_eq_true] at hi
    exact (valW_cellV hi.2 S.σ).symm

theorem mem_expFacts {M : CCell} {e : ℕ} (he : e + 1 < 4294967296) :
    (0 < e → (⟨[], e - 1⟩, M) ∈ expFacts M e) ∧ (M, ⟨[], e + 1⟩) ∈ expFacts M e := by
  have h1 : Nat.blt (e + 1) capE = true := Nat.blt_eq.mpr (by unfold capE; omega)
  unfold expFacts
  rw [h1, Bool.cond_true]
  refine ⟨fun hp ↦ ?_, List.mem_append_right _ (List.mem_singleton_self _)⟩
  have h2 : Nat.beq e 0 = false := by cases e <;> first | omega | rfl
  rw [h2, Bool.cond_false]
  exact List.mem_append_left _ (List.mem_singleton_self _)

/-- A cell of a single base to the first power, and that base. -/
theorem dec_single {m : ℕ} (hb : lane T.B (m / 4294967296) % 256 = 1)
    (he : lane T.BE (lane T.B (m / 4294967296) / 256) % 2048 = 1) :
    dec T m = ⟨[(lane T.BE (lane T.B (m / 4294967296) / 256) / 2048, 1)], m % 4294967296⟩ ∧
      dec T (m / 4294967296 * 4294967296) = baseC (lane T.BE (lane T.B (m / 4294967296) / 256) / 2048) := by
  have hbs : basesL T (lane T.B (m / 4294967296)) = [(lane T.BE (lane T.B (m / 4294967296) / 256) / 2048, 1)] := by
    simp [basesL, hb, entB, he]
  refine ⟨by simp only [dec, hbs], ?_⟩
  simp only [dec, baseC]
  rw [show m / 4294967296 * 4294967296 / 4294967296 = m / 4294967296 by omega,
    show m / 4294967296 * 4294967296 % 4294967296 = 0 by omega, hbs]

/-- **A path fact** (`pathFact`): an `E` row of the selector, and the fact among those of its arm. -/
theorem pathFact_mem (h0 : B0 T) {p r v j hv a b : ℕ} (h : pathFact T p r v j hv a b = true) :
    isE T r p v = true ∧ (dec T a, dec T b) ∈ expFacts (dec T (lane T.E (3 * r + 1))) j ++
      baseFacts (dec T (lane T.E (3 * r + 1))) j := by
  unfold pathFact at h
  simp only [natSeq_eq, Bool.and_eq_true, nmod, ndiv, nmul] at h
  obtain ⟨⟨hE, hj⟩, h⟩ := h
  refine ⟨hE, ?_⟩
  have hj := blt_t hj
  rcases cond_t h with ⟨-, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h
    rw [beq_t h.1.2, beq_t h.2, dec_const h0 (c := j - 1) (by omega)]
    exact List.mem_append_left _ ((mem_expFacts hj).1 (blt_t h.1.1))
  rcases cond_t h with ⟨-, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h
    rw [beq_t h.1, beq_t h.2, dec_const h0 (c := j + 1) hj]
    exact List.mem_append_left _ (mem_expFacts hj).2
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨ht, hb⟩, hbe⟩, h⟩ := h
  have ht := ble_t ht
  obtain ⟨hm, hbc⟩ := dec_single (beq_t hb) (beq_t hbe)
  refine List.mem_append_right _ ?_
  have hbf : baseFacts (dec T (lane T.E (3 * r + 1))) j = expFacts (baseC (lane T.BE (lane T.B
      (lane T.E (3 * r + 1) / 4294967296) / 256) / 2048)) (j - lane T.E (3 * r + 1) % 4294967296) := by
    rw [hm]; unfold baseFacts; simp only [Nat.ble_eq_true_of_le ht, Bool.cond_true]
  rw [hbf]
  rcases cond_t h with ⟨-, h⟩ | ⟨-, h⟩
  · simp only [Bool.and_eq_true] at h
    rw [beq_t h.1.2, beq_t h.2, hbc, dec_const h0 (c := j - lane T.E (3 * r + 1) % 4294967296 - 1) (by omega)]
    have := (mem_expFacts (M := baseC (lane T.BE (lane T.B (lane T.E (3 * r + 1) / 4294967296) / 256) / 2048))
      (e := j - lane T.E (3 * r + 1) % 4294967296) (by omega)).1 (by have := blt_t h.1.1; omega)
    rwa [show j - lane T.E (3 * r + 1) % 4294967296 - 1 = j - lane T.E (3 * r + 1) % 4294967296 - 1 from rfl] at this
  · simp only [Bool.and_eq_true] at h
    rw [beq_t h.1.2, beq_t h.2, hbc, dec_const h0 (c := j - lane T.E (3 * r + 1) % 4294967296 + 1) (by omega)]
    exact (mem_expFacts (by omega)).2

/-- **An order fact's sides** (`lv` 0, 1, 2), where the path's conditions hold. -/
theorem lt_ok {g : G} (h0 : B0 g.T) (hterm : ∀ p ∈ g.term, LtF (vw S.σ) (idxC p.1) (idxC p.2))
    (hres : ∀ r ∈ g.res, r.Holds S.σ) {P : List CCond} (hP : ∀ cd ∈ P, cd.Holds S.σ) (hE : GoodE g.T S q) {x : ℕ}
    (hq : fld x 5 1048576 = q) (hJ : factJ g P x = true) (h4 : fld x 297 16 ≠ 4)
    (h : cond (Nat.beq (fld x 297 16) 2) (pathFact g.T (fld x 5 1048576) (fld x 129 1048576)
      (fld x 25 18446744073709551616) (fld x 169 18446744073709551616) (fld x 301 16)
      (lane g.T.F (4 * fld x 89 1048576)) (lane g.T.F (4 * fld x 89 1048576 + 1)))
      (sideR g.T (fld x 5 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
        (lane g.T.F (4 * fld x 89 1048576)) &&
        (Nat.beq (fld x 297 16) 4 || sideR g.T (fld x 5 1048576) (fld x 149 1048576)
          (fld x 169 18446744073709551616) (lane g.T.F (4 * fld x 89 1048576 + 1)))) = true) :
    LtF (vw S.σ) (dec g.T (lane g.T.F (4 * fld x 89 1048576))) (dec g.T (lane g.T.F (4 * fld x 89 1048576 + 1))) := by
  subst hq
  rw [beq_ne h4, Bool.false_or] at h
  unfold factJ at hJ
  rcases cond_t hJ with ⟨hl, hJ⟩ | ⟨hl, hJ⟩
  · rw [beq_t hl] at h
    simp only [show Nat.beq 0 2 = false from rfl, Bool.cond_false, Bool.and_eq_true] at h
    split at hJ
    · rename_i a' b' hab
      simp only [sidesOk, natSeq_eq, Bool.and_eq_true] at hJ
      exact (ltF_congr (side_idx h0 hE h.1 hJ.1) (side_idx h0 hE h.2 hJ.2)).mp
        (hterm (a', b') (List.mem_of_getElem? (by rw [← nth_eq]; exact hab)))
    · cases hJ
  rcases cond_t hJ with ⟨hl', hJ⟩ | ⟨hl', hJ⟩
  · rw [beq_t hl'] at h
    simp only [show Nat.beq 1 2 = false from rfl, Bool.cond_false, Bool.and_eq_true] at h
    split at hJ
    · rename_i r0 hr0
      split at hJ
      · rename_i a' b' hu
        simp only [sidesOk, natSeq_eq, Bool.and_eq_true] at hJ
        have := unU_ok hP hu (hres r0 (List.mem_of_getElem? (by rw [← nth_eq]; exact hr0)))
        exact (ltF_congr (side_idx h0 hE h.1 hJ.1) (side_idx h0 hE h.2 hJ.2)).mp this
      · cases hJ
    · cases hJ
  rcases cond_t hJ with ⟨h2, hJ⟩ | ⟨h2, hJ⟩
  · rw [h2, Bool.cond_true] at h
    obtain ⟨hisE, hmem⟩ := pathFact_mem h0 h
    obtain ⟨cd, hcd, hcb⟩ := List.any_eq_true.mp hJ
    obtain rfl := CCond.beq_eq hcb
    obtain ⟨h1, h2, h3⟩ := isE_spec hisE
    have hm : (dec g.T (lane g.T.E (3 * fld x 129 1048576 + 1))).valW (vw S.σ) =
        ofK (addressOfIndex (fld x 169 18446744073709551616)) := by
      have := HFact.env_valW (hE _ h1 h3)
      rw [h2] at this
      exact this.symm.trans (hP _ hcd)
    rcases List.mem_append.mp hmem with hp | hp
    · have := expFacts_ok hm _ hp; exact this
    · have := baseFacts_ok hm _ hp; exact this
  · simp only [Bool.and_eq_true] at hJ
    exact absurd (beq_t hJ.1) h4

/-- **An exponent fact's side** (`lv = 4`): a side of a termination fact or of a residual's order, where the path's
conditions hold. -/
theorem ex_ok {g : G} (h0 : B0 g.T) (hterm : ∀ p ∈ g.term, LtF (vw S.σ) (idxC p.1) (idxC p.2))
    (hres : ∀ r ∈ g.res, r.Holds S.σ) {P : List CCond} (hP : ∀ cd ∈ P, cd.Holds S.σ) (hE : GoodE g.T S q) {x : ℕ}
    (hq : fld x 5 1048576 = q) (hJ : factJ g P x = true) (h4 : fld x 297 16 = 4)
    (h : sideR g.T (fld x 5 1048576) (fld x 129 1048576) (fld x 25 18446744073709551616)
      (lane g.T.F (4 * fld x 89 1048576)) = true) :
    ∃ y, rep ((dec g.T (lane g.T.F (4 * fld x 89 1048576))).valW (vw S.σ)) = some y := by
  subst hq
  have hl : ∀ {a b : CIdx}, LtF (vw S.σ) (idxC a) (idxC b) → ∀ i ∈ [a, b],
      idxOk g.T (fld x 129 1048576) (fld x 25 18446744073709551616) (lane g.T.F (4 * fld x 89 1048576)) i = true →
      ∃ y, rep ((dec g.T (lane g.T.F (4 * fld x 89 1048576))).valW (vw S.σ)) = some y := by
    intro a b hab i hi hidx
    obtain ⟨ya, yb, ha, hb, -⟩ := hab
    rw [← side_idx h0 hE h hidx]
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨ya, ha⟩
    · rw [List.mem_singleton.mp hi]; exact ⟨yb, hb⟩
  have hc : ∀ {a b : CIdx} (u : Bool), cond u a b ∈ [a, b] := fun u ↦ by cases u <;> simp
  unfold factJ at hJ
  simp only [h4, show Nat.beq 4 0 = false from rfl, show Nat.beq 4 1 = false from rfl,
    show Nat.beq 4 2 = false from rfl, show Nat.beq 4 4 = true from rfl, Bool.cond_false, Bool.true_and,
    natSeq_eq] at hJ
  rcases cond_t hJ with ⟨-, hJ⟩ | ⟨-, hJ⟩
  · split at hJ
    · rename_i a b hab
      exact hl (hterm (a, b) (List.mem_of_getElem? (by rw [← nth_eq]; exact hab))) _ (hc _) hJ
    · cases hJ
  · split at hJ
    · rename_i r0 hr0
      split at hJ
      · rename_i a b hu
        exact hl (unU_ok hP hu (hres r0 (List.mem_of_getElem? (by rw [← nth_eq]; exact hr0)))) _ (hc _) hJ
      · cases hJ
    · cases hJ

/-- **A fact holds where it is established**: from the termination facts, the residuals, the `E` rows live at its
site and the path's conditions there, under its guard. -/
theorem fact_ok {g : G} (W : Wk g S.ss) (h0 : B0 g.T)
    (hterm : ∀ p ∈ g.term, LtF (vw S.σ) (idxC p.1) (idxC p.2)) (hres : ∀ r ∈ g.res, r.Holds S.σ)
    (hroot : ∀ cd ∈ g.root, cd.Holds S.σ) {r : ℕ} {so : Option Stmt} {c : Ctx} {pp fs : List Fr} {x : ℕ}
    (hf : FactAt W r q so c pp fs x) (hE : GoodE g.T S q) (hrun : so.isSome → S.Runs q) : S.Hd (factOf g.T r) q := by
  obtain ⟨hsite, hx, hk, hxq, h25, hJ⟩ := hf
  have hpath := hsite.path_ok hroot hrun
  subst h25
  have h := def_fact (item_k (W.hI x hx) hk (by omega))
  simp only [dFact, natSeq_eq, Bool.and_eq_true] at h
  obtain ⟨⟨-, ht⟩, h⟩ := h
  have hP : Gd S (fld x 305 18446744073709551616) → ∀ cd ∈ pathY g fs x, cd.Holds S.σ := pathY_ok hpath
  unfold factOf
  by_cases h4 : fld x 297 16 = 4
  · rw [beq_t ht, h4, show Nat.beq 4 4 = true from rfl, Bool.cond_true,
      show (1 + 2 * fld x 305 18446744073709551616) / 2 = fld x 305 18446744073709551616 by omega,
      show (1 + 2 * fld x 305 18446744073709551616) % 2 = 1 by omega]
    rw [h4] at h
    simp only [show Nat.beq 4 4 = true from rfl, show Nat.beq 4 2 = false from rfl, Bool.cond_false, Bool.true_or,
      Bool.and_true] at h
    exact guardF_intro fun hg ↦ ex_ok h0 hterm hres (hP hg) hE hxq hJ h4 h
  · rw [beq_t ht, beq_ne h4, Bool.cond_false,
      show (0 + 2 * fld x 305 18446744073709551616) / 2 = fld x 305 18446744073709551616 by omega,
      show (0 + 2 * fld x 305 18446744073709551616) % 2 = 0 by omega]
    simp only [↓reduceIte]
    exact guardF_intro fun hg ↦ lt_ok h0 hterm hres (hP hg) hE hxq hJ h4 h

theorem pk3_dec {a b d : ℕ} (ha : a < 2097152) (hb : b < 2097152) :
    pk3 a b d % 2097152 = a ∧ pk3 a b d / 2097152 % 2097152 = b ∧ pk3 a b d / 4398046511104 = d := by
  unfold pk3; omega

/-- **A zero arm's equation holds where it is established** (kind 9, `lv = 1`, `EqAt`): `A[r3]` says the path's
`zero J` is the sum of the two values, so they are one word (characteristic 2), the second's by the `E` row before. -/
theorem eq_ok {g : G} (W : Wk g S.ss) (hroot : ∀ cd ∈ g.root, cd.Holds S.σ) {r : ℕ} {so : Option Stmt} {c : Ctx}
    {pp fs : List Fr} {x : ℕ} (hea : EqAt W r q so c pp fs x)
    (hE : ∀ r' < r, live (lane g.T.E (3 * r' + 2)) q = true → S.Hd (envOf g.T r') q)
    (hA : ∀ r' < g.T.nA, live (lane g.T.A (2 * r' + 1)) q = true → S.Hd (sumOf g.T r') q) (hrun : S.Runs q) :
    S.Hd (envOf g.T r) q := by
  obtain ⟨hsite, hx, hk, hlv, hxq, h89, h109, hz⟩ := hea
  have hpath := hsite.path_ok hroot fun _ ↦ hrun
  have h := def_copy (item_k (W.hI x hx) hk (by omega))
  rw [hxq, h89] at h
  simp only [dCopy, natSeq_eq, hlv, show Nat.beq 1 1 = true from rfl, Bool.not_true, Bool.false_or,
    Bool.and_eq_true, Bool.or_eq_true, nmod, ndiv] at h
  obtain ⟨⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, h5⟩, ⟨⟨⟨hJ, hc⟩, hr3⟩, hlA⟩, hpk⟩ := h
  obtain ⟨cd, hcd, hcb⟩ := List.any_eq_true.mp hz
  obtain rfl := CCond.beq_eq hcb
  have h0 : vw S.σ (fld x 169 18446744073709551616) = 0 := hpath _ hcd
  obtain ⟨-, hv2, hl2⟩ := isE_spec h4
  have hb := HFact.env_valW (hE _ h109 hl2)
  rw [hv2] at hb
  have hJ := blt_t hJ; have hc := blt_t hc
  have hsum : ∀ u v, lane g.T.A (2 * fld x 129 1048576) = pk3 (fld x 169 18446744073709551616) u v →
      u < 2097152 → vw S.σ u + vw S.σ v = 0 := fun u v he hu ↦ by
    have hs : vw S.σ (lane g.T.A (2 * fld x 129 1048576) % 2097152) =
        (baseC (lane g.T.A (2 * fld x 129 1048576) / 2097152 % 2097152)).valW (vw S.σ) +
          (baseC (lane g.T.A (2 * fld x 129 1048576) / 4398046511104)).valW (vw S.σ) := hA _ (blt_t hr3) hlA
    obtain ⟨e1, e2, e3⟩ := pk3_dec hJ hu (d := v)
    rw [he, e1, e2, e3, valW_baseC, valW_baseC, h0] at hs
    exact hs.symm
  have hab : vw S.σ (fld x 25 18446744073709551616 % 2097152) =
      vw S.σ (fld x 25 18446744073709551616 / 2097152) := by
    rcases hpk with hpk | hpk
    · exact (add_eq_zero_iff_eq_neg.mp (hsum _ _ (beq_t hpk) (Nat.mod_lt _ (by norm_num)))).trans
        (CharTwo.neg_eq _)
    · exact ((add_eq_zero_iff_eq_neg.mp (hsum _ _ (beq_t hpk) (by omega))).trans (CharTwo.neg_eq _)).symm
  refine HFact.env_of_valW ?_
  rw [beq_t h3, beq_t h5, hab]
  exact hb

/-- **A selector's word holds where it is established** (kind 10, `lv = 1`, `SelAt`): the path's `arm J c`. -/
theorem sel_ok {g : G} (W : Wk g S.ss) (h0 : B0 g.T) (hroot : ∀ cd ∈ g.root, cd.Holds S.σ) {r : ℕ}
    {so : Option Stmt} {c : Ctx} {pp fs : List Fr} {x : ℕ} (hsa : SelAt W r q so c pp fs x)
    (hrun : so.isSome → S.Runs q) : S.Hd (envOf g.T r) q := by
  obtain ⟨hsite, hx, hk, -, -, rfl, hJ⟩ := hsa
  obtain ⟨cd, hcd, hcb⟩ := List.any_eq_true.mp hJ
  obtain rfl := CCond.beq_eq hcb
  exact (defE_const h0 (S := S) (item_k (W.hI x hx) hk (by omega)) (hsite.path_ok hroot hrun _ hcd)).2.2 _

end

end LeanVM.Guest.CoreMode.HLoc
