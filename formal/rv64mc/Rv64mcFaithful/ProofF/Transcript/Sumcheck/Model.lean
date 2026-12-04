/-
  Rv64mcFaithful.ProofF.Transcript.Sumcheck.Model

  **The Model's side of `sumcheck`'s rounds**, over the cuts' `Acc` and `Msg`: a round's polynomial from `Msg` and
  the grind (`Msg.rp_some`, `Msg.rp_none`); the first `k + 1` rounds from the first `k` (`Acc.succ`), all of them
  (`Acc.full`); a round that fails ends the fold with `none` (`Acc.run_none`). Kept apart, for the stops and the
  no-abort side (WFcommon rule 18): a round's panic is `sumcheck`'s (`Msg.fail`, `Acc.fail`), and a round that fails
  without its panic leaves `sumcheck` without one (`Msg.notFail`, `Acc.notFail`).

  ## Main results

  * `rp_none_of_fail`, `sumcheck_split`, `Acc.succ`, `Acc.full`, `Acc.run_none`, `Msg.rp_some`, `Msg.rp_none`
  * `Acc.fail`, `Acc.notFail`, `Msg.fail`, `Msg.notFail`
-/

import Rv64mcFaithful.ProofF.Transcript.Sumcheck.Keep
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep

namespace Rv64mc.ProofF.Transcript.Sumcheck

open Rv64mc.ProofF.Shared
open LeanVM.Parameters (E)

/-! ## One round -/

/-- `grind_check`'s panic makes it `none`. -/
theorem grind_none_of_fail {bits : Nat} {t : Model.TState} (h : grindFail bits t) :
    (Model.TM.grindCheck bits).run t = none := by
  obtain ⟨hb, hs, hg⟩ := h
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.1 hg
  simp [StateT.run, Model.TM.grindCheck, hb, hx, Model.SpongeRust.absorbNonce, Model.SpongeRust.absorb, he]

theorem nextScalar_none_of_fail {t : Model.TState} (h : nextScalarFail t) : Model.TM.nextScalar.run t = none := by
  cases h1 : Model.TM.nextScalar.run t with
  | none => rfl
  | some p => exact absurd h (NextScalars.notFail_step (v := p.1) (t1 := p.2) h1)

theorem nextScalars_none_of_fail {n : Nat} {t : Model.TState} (h : nextScalarsFail n t) :
    (Model.TM.nextScalars n).run t = none := by
  cases h1 : (Model.TM.nextScalars n).run t with
  | none => rfl
  | some p => exact absurd h (NextScalars.notFail_of_some (vs := p.1) (t' := p.2) h1)

/-- `sumcheck_round_poly` without an equality, step by step. -/
theorem rp_run_none (count : Nat) (c : E) (t : Model.TState) :
    (Model.TM.sumcheckRoundPoly count c none).run t =
      (Model.TM.nextScalar.run t).bind fun p => ((Model.TM.nextScalars (Model.usizeSub count 2)).run p.2).bind
        fun q => ((Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128
          (Model.usizeAdd (Model.usizeSub count 1) 0)))).run q.2).map
            fun r => ([p.1, c + Model.sumRust q.1] ++ q.1, r.2) := by
  simp only [Model.TM.sumcheckRoundPoly, StateT.run_bind, StateT.run_pure, Option.bind_eq_bind, Option.pure_def]
  rcases Model.TM.nextScalar.run t with _ | ⟨c0, t1⟩ <;> simp only [Option.bind_none, Option.bind_some]
  rcases (Model.TM.nextScalars _).run t1 with _ | ⟨tl, t2⟩ <;> simp only [Option.bind_none, Option.bind_some]
  rcases (Model.TM.grindCheck _).run t2 with _ | ⟨u, t3⟩ <;> rfl

/-- `sumcheck_round_poly` with an equality, step by step. -/
theorem rp_run_some (count : Nat) (c f : E) (t : Model.TState) :
    (Model.TM.sumcheckRoundPoly count c (some f)).run t =
      ((Model.TM.nextScalars (Model.usizeSub count 1)).run t).bind fun q =>
        ((Model.TM.grindCheck (Model.grindingBitsRust (BitVec.ofNat 128
          (Model.usizeAdd (Model.usizeSub count 1) 1)))).run q.2).map
            fun r => ([c + f * Model.sumRust q.1] ++ q.1, r.2) := by
  simp only [Model.TM.sumcheckRoundPoly, StateT.run_bind, StateT.run_pure, Option.bind_eq_bind, Option.pure_def]
  rcases (Model.TM.nextScalars _).run t with _ | ⟨tl, t2⟩ <;> simp only [Option.bind_none, Option.bind_some]
  rcases (Model.TM.grindCheck _).run t2 with _ | ⟨u, t3⟩ <;> rfl

/-- **A round's panic makes its polynomial `none`.** -/
theorem rp_none_of_fail {count : Nat} {c : E} {e : Option E} {t : Model.TState} (h : roundPolyFail count e t) :
    (Model.TM.sumcheckRoundPoly count c e).run t = none := by
  cases e with
  | none =>
    rw [rp_run_none]
    rcases h with h | ⟨v, t1, hv, h | ⟨vs, t2, hvs, h⟩⟩
    · rw [nextScalar_none_of_fail h]; rfl
    · rw [hv]; simp only [Option.bind_some]; rw [nextScalars_none_of_fail h]; rfl
    · rw [hv]; simp only [Option.bind_some]; rw [hvs]; simp only [Option.bind_some]
      rw [grind_none_of_fail h]; rfl
  | some f =>
    rw [rp_run_some]
    rcases h with h | ⟨vs, t1, hvs, h⟩
    · rw [nextScalars_none_of_fail h]; rfl
    · rw [hvs]; simp only [Option.bind_some]; rw [grind_none_of_fail h]; rfl

/-- One round: the polynomial, the challenge, the claim at it. -/
theorem round_run (count : Nat) (acc : List E × E) (e : Option E) (t : Model.TState) :
    (Model.TM.sumcheckRound count acc e).run t = ((Model.TM.sumcheckRoundPoly count acc.2 e).run t).map
      fun p => ((acc.1 ++ [p.2.sponge.sample.1], Model.polyEvalRust p.1 p.2.sponge.sample.1),
        { p.2 with sponge := p.2.sponge.sample.2 }) := by
  simp only [Model.TM.sumcheckRound, StateT.run_bind, StateT.run_pure, Option.bind_eq_bind, Option.pure_def]
  rcases (Model.TM.sumcheckRoundPoly count acc.2 e).run t with _ | ⟨poly, t1⟩ <;> rfl

/-! ## The fold -/

/-- **The rounds over `l₁ ++ l₂`**: `l₁`'s, then `l₂`'s from where they end. -/
theorem fold_append (count : Nat) (l₁ l₂ : List (Option E)) (acc : List E × E) (t : Model.TState) :
    ((l₁ ++ l₂).foldlM (Model.TM.sumcheckRound count) acc).run t =
      ((l₁.foldlM (Model.TM.sumcheckRound count) acc).run t).bind
        fun p => (l₂.foldlM (Model.TM.sumcheckRound count) p.1).run p.2 := by
  rw [List.foldlM_append, StateT.run_bind]
  rfl

theorem fold_cons (count : Nat) (e : Option E) (l : List (Option E)) (acc : List E × E) (t : Model.TState) :
    ((e :: l).foldlM (Model.TM.sumcheckRound count) acc).run t =
      ((Model.TM.sumcheckRound count acc e).run t).bind
        fun p => (l.foldlM (Model.TM.sumcheckRound count) p.1).run p.2 := by
  rw [List.foldlM_cons, StateT.run_bind]
  rfl

/-- The fold succeeding has no panic. -/
theorem notFail_of_fold {count : Nat} : ∀ (l : List (Option E)) {acc : List E × E} {t : Model.TState}
    {acc' : List E × E} {t' : Model.TState}, (l.foldlM (Model.TM.sumcheckRound count) acc).run t = some (acc', t') →
    ¬ sumcheckFail count l acc t
  | [], _, _, _, _, _ => fun h => h
  | e :: l, acc, t, acc', t', h => by
    rw [fold_cons] at h
    cases h1 : (Model.TM.sumcheckRound count acc e).run t with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      rintro (hf | ⟨a, t1, ha, hf⟩)
      · rw [round_run, rp_none_of_fail hf] at h1; cases h1
      · rw [h1] at ha; cases ha
        exact notFail_of_fold l h hf

/-- A panic after a prefix that succeeds is `sumcheck`'s. -/
theorem fail_mid {count : Nat} : ∀ (l₁ : List (Option E)) (l₂ : List (Option E)) {acc : List E × E}
    {t : Model.TState} {acc' : List E × E} {t' : Model.TState},
    (l₁.foldlM (Model.TM.sumcheckRound count) acc).run t = some (acc', t') → sumcheckFail count l₂ acc' t' →
    sumcheckFail count (l₁ ++ l₂) acc t
  | [], _, _, _, _, _, h, hf => by cases h; exact hf
  | e :: l, l₂, acc, t, acc', t', h, hf => by
    rw [fold_cons] at h
    cases h1 : (Model.TM.sumcheckRound count acc e).run t with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      exact .inr ⟨p.1, p.2, h1, fail_mid l l₂ h hf⟩

/-- No panic past a prefix that succeeds, where the next round fails without its panic. -/
theorem notFail_mid {count : Nat} : ∀ (l₁ : List (Option E)) (e : Option E) (l₂ : List (Option E))
    {acc : List E × E} {t : Model.TState} {acc' : List E × E} {t' : Model.TState},
    (l₁.foldlM (Model.TM.sumcheckRound count) acc).run t = some (acc', t') →
    (Model.TM.sumcheckRoundPoly count acc'.2 e).run t' = none → ¬ roundPolyFail count e t' →
    ¬ sumcheckFail count (l₁ ++ e :: l₂) acc t
  | [], e, l₂, acc, t, acc', t', h, hn, hnf => by
    cases h
    rintro (hf | ⟨a, t1, ha, -⟩)
    · exact hnf hf
    · rw [round_run, hn] at ha; cases ha
  | e₁ :: l, e, l₂, acc, t, acc', t', h, hn, hnf => by
    rw [fold_cons] at h
    cases h1 : (Model.TM.sumcheckRound count acc e₁).run t with
    | none => rw [h1] at h; cases h
    | some p =>
      rw [h1] at h
      rintro (hf | ⟨a, t1, ha, hf⟩)
      · rw [round_run, rp_none_of_fail hf] at h1; cases h1
      · rw [h1] at ha; cases ha
        exact notFail_mid l e l₂ h hn hnf hf

/-! ## Over one call -/

variable {X : Ctx}

theorem e_eq {k : Nat} (hk : k < X.n) : X.e k = X.eqs[k] := by
  unfold Ctx.e; rw [List.getD_eq_getElem _ _ hk]

/-- The equalities split at round `k`. -/
theorem eqs_split {k : Nat} (hk : k < X.n) : X.eqs = X.eqs.take k ++ X.e k :: X.eqs.drop (k + 1) := by
  rw [e_eq hk, ← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- `sumcheck` is its fold from `([], claim)`. -/
theorem sumcheck_split {k : Nat} (hk : k < X.n) :
    (Model.TM.sumcheck X.claim X.count X.eqs).run X.t =
      ((Model.TM.sumcheck X.claim X.count (X.eqs.take k)).run X.t).bind
        fun p => ((X.e k :: X.eqs.drop (k + 1)).foldlM (Model.TM.sumcheckRound X.count) p.1).run p.2 := by
  unfold Model.TM.sumcheck
  conv => lhs; rw [eqs_split hk]
  exact fold_append ..

/-- **The first `k + 1` rounds**, from the first `k` and round `k`'s polynomial. -/
theorem Acc.succ {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    {poly : List E} {t3 : Model.TState} (hr : (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = some (poly, t3)) :
    Acc X (k + 1) (pt ++ [t3.sponge.sample.1]) (Model.polyEvalRust poly t3.sponge.sample.1)
      { t3 with sponge := t3.sponge.sample.2 } := by
  unfold Acc at *
  have e : X.eqs.take (k + 1) = X.eqs.take k ++ [X.e k] := by
    rw [e_eq hk]; exact List.take_succ_eq_append_getElem hk
  unfold Model.TM.sumcheck at *
  rw [e, fold_append, hA, Option.bind_some, fold_cons, round_run, hr]
  rfl

/-- **All the rounds.** -/
theorem Acc.full {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X X.n pt c tk) :
    (Model.TM.sumcheck X.claim X.count X.eqs).run X.t = some ((pt, c), tk) := by
  unfold Acc at hA; rwa [Ctx.n, List.take_length] at hA

/-- **A round's polynomial `none` ends `sumcheck` with `none`.** -/
theorem Acc.run_none {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (hr : (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = none) :
    (Model.TM.sumcheck X.claim X.count X.eqs).run X.t = none := by
  unfold Acc at hA
  rw [sumcheck_split hk, hA, Option.bind_some, fold_cons, round_run, hr]
  rfl

/-- **A round's panic is `sumcheck`'s** (the stop side). -/
theorem Acc.fail {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (hf : roundPolyFail X.count (X.e k) tk) : sumcheckFail X.count X.eqs ([], X.claim) X.t := by
  rw [eqs_split hk]
  exact fail_mid _ _ hA (.inl hf)

/-- **A round failing without its panic leaves `sumcheck` without one** (the no-abort side). -/
theorem Acc.notFail {k : Nat} {pt : List E} {c : E} {tk : Model.TState} (hA : Acc X k pt c tk) (hk : k < X.n)
    (hr : (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = none)
    (hnf : ¬ roundPolyFail X.count (X.e k) tk) : ¬ sumcheckFail X.count X.eqs ([], X.claim) X.t := by
  rw [eqs_split hk]
  exact notFail_mid _ _ _ hA hr hnf

/-! ## A round's polynomial and the grind -/

/-- The grind's bits at round `k`. -/
abbrev bits (X : Ctx) (k : Nat) : Nat := Model.grindingBitsRust (BitVec.ofNat 128 (X.numer k))

theorem Msg.rp_some {k : Nat} {c : E} {tk : Model.TState} {poly : List E} {t2 : Model.TState}
    (hM : Msg X k c tk poly t2) {t3 : Model.TState} (hg : (Model.TM.grindCheck (bits X k)).run t2 = some ((), t3)) :
    (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = some (poly, t3) := by
  unfold Msg at hM; unfold bits Ctx.numer Ctx.tag at hg
  cases he : X.e k with
  | none =>
    rw [he] at hM hg
    obtain ⟨c0, t1, tail, h1, h2, rfl⟩ := hM
    rw [rp_run_none, h1, Option.bind_some, h2, Option.bind_some]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hg
    rw [hg]; rfl
  | some f =>
    rw [he] at hM hg
    obtain ⟨tail, h2, rfl⟩ := hM
    rw [rp_run_some, h2, Option.bind_some]
    simp only [Option.isSome_some, ↓reduceIte] at hg
    rw [hg]; rfl

theorem Msg.rp_none {k : Nat} {c : E} {tk : Model.TState} {poly : List E} {t2 : Model.TState}
    (hM : Msg X k c tk poly t2) (hg : (Model.TM.grindCheck (bits X k)).run t2 = none) :
    (Model.TM.sumcheckRoundPoly X.count c (X.e k)).run tk = none := by
  unfold Msg at hM; unfold bits Ctx.numer Ctx.tag at hg
  cases he : X.e k with
  | none =>
    rw [he] at hM hg
    obtain ⟨c0, t1, tail, h1, h2, rfl⟩ := hM
    rw [rp_run_none, h1, Option.bind_some, h2, Option.bind_some]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hg
    rw [hg]; rfl
  | some f =>
    rw [he] at hM hg
    obtain ⟨tail, h2, rfl⟩ := hM
    rw [rp_run_some, h2, Option.bind_some]
    simp only [Option.isSome_some, ↓reduceIte] at hg
    rw [hg]; rfl

/-- **The grind's panic is the round's** (the stop side). -/
theorem Msg.fail {k : Nat} {c : E} {tk : Model.TState} {poly : List E} {t2 : Model.TState}
    (hM : Msg X k c tk poly t2) (hf : grindFail (bits X k) t2) : roundPolyFail X.count (X.e k) tk := by
  unfold Msg at hM; unfold bits Ctx.numer Ctx.tag at hf
  cases he : X.e k with
  | none =>
    rw [he] at hM hf
    obtain ⟨c0, t1, tail, h1, h2, -⟩ := hM
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hf
    exact .inr ⟨c0, t1, h1, .inr ⟨tail, _, h2, hf⟩⟩
  | some f =>
    rw [he] at hM hf
    obtain ⟨tail, h2, -⟩ := hM
    simp only [Option.isSome_some, ↓reduceIte] at hf
    exact .inr ⟨tail, _, h2, hf⟩

/-- **The grind failing without its panic leaves the round without one** (the no-abort side). -/
theorem Msg.notFail {k : Nat} {c : E} {tk : Model.TState} {poly : List E} {t2 : Model.TState}
    (hM : Msg X k c tk poly t2) (hnf : ¬ grindFail (bits X k) t2) : ¬ roundPolyFail X.count (X.e k) tk := by
  unfold Msg at hM; unfold bits Ctx.numer Ctx.tag at hnf
  cases he : X.e k with
  | none =>
    rw [he] at hM hnf
    obtain ⟨c0, t1, tail, h1, h2, -⟩ := hM
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hnf
    rintro (hf | ⟨v, t1', hv, hf | ⟨vs, t2', hvs, hf⟩⟩)
    · exact NextScalars.notFail_step h1 hf
    · rw [h1] at hv; cases hv; exact NextScalars.notFail_of_some h2 hf
    · rw [h1] at hv; cases hv; rw [h2] at hvs; cases hvs; exact hnf hf
  | some f =>
    rw [he] at hM hnf
    obtain ⟨tail, h2, -⟩ := hM
    simp only [Option.isSome_some, ↓reduceIte] at hnf
    rintro (hf | ⟨vs, t2', hvs, hf⟩)
    · exact NextScalars.notFail_of_some h2 hf
    · rw [h2] at hvs; cases hvs; exact hnf hf

end Rv64mc.ProofF.Transcript.Sumcheck
