/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelR

  **`table_sumcheck`'s Model, as its loops compute it** (`campaign/faithful/maps/table_sumcheck.md`, "Cut predicates
  and invariants"): `maxHeight` bounds every height; the rows' `mapM` one row at a time (`rowsK`), and `rowsFail` at
  the first failing row; `tableSumcheckRust`'s run split at the sumcheck, the rows and the checked terminal; the
  widths and constraint counts as the static tables give them.

  ## Main definitions

  * `rowsK`

  ## Main results

  * `le_maxHeight`, `maxHeight_nil`, `mapM_take_succ`, `rowsK_succ_some`, `rowsK_succ_none`, `rowsFail_of_take`,
    `not_nsFail_of_rows`, `tableSumcheckRust_run`, `nextScalars_length`, `collectCap_ne`, `width_lt`,
    `nConstraints_le`
-/

import Rv64mcFaithful.ProofF.Bus.TableSumcheck.ModelL

namespace Rv64mc.ProofF.Bus.TableSumcheck

open Rv64mc.Model Rv64mc.ProofF.Shared LeanVM.Parameters LeanVM.Protocol.Verifier

/-! ## `n_rounds` -/

theorem le_foldl_max : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ h ∈ l, h ≤ l.foldl max a
  | [], a => ⟨le_rfl, fun _ h => absurd h List.not_mem_nil⟩
  | x :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a x)
    refine ⟨le_trans (le_max_left a x) h1, fun h hh => ?_⟩
    rcases List.mem_cons.1 hh with rfl | hm
    · exact le_trans (le_max_right a h) h1
    · exact h2 h hm

/-- **Every height is at most `n_rounds`.** -/
theorem le_maxHeight {heights : List Nat} {h : Nat} (hh : h ∈ heights) : h ≤ maxHeight heights :=
  (le_foldl_max heights 0).2 h hh

theorem maxHeight_nil : maxHeight [] = 0 := rfl

/-! ## The rows, one at a time -/

/-- **A `mapM` over a prefix one longer.** -/
theorem mapM_take_succ {α β : Type} (f : α → TM β) {l : List α} {k : Nat} (h : k < l.length) :
    (l.take (k + 1)).mapM f =
      ((l.take k).mapM f >>= fun rs => f l[k] >>= fun r => Pure.pure (rs ++ [r])) := by
  rw [List.take_succ_eq_append_getElem h, List.mapM_append]
  simp [List.mapM_cons]

/-- The first `k` rows and the transcript after them. -/
def rowsK (pt : List E) (Z : List (Model.TableRust × Nat)) (t₁ : TState) (k : Nat) :
    Option (List (List E × List E) × TState) :=
  ((Z.take k).mapM (rowStep pt)).run t₁

theorem rowsK_zero (pt : List E) (Z : List (Model.TableRust × Nat)) (t₁ : TState) : rowsK pt Z t₁ 0 = some ([], t₁) :=
  by simp [rowsK]

/-- **One more row**, its `next_scalars` succeeding. -/
theorem rowsK_succ_some {pt : List E} {Z : List (Model.TableRust × Nat)} {t₁ t t' : TState}
    {rs : List (List E × List E)} {vs : List E} {k : Nat} (hk : k < Z.length) (h : rowsK pt Z t₁ k = some (rs, t))
    (hn : (TM.nextScalars Z[k].1.width).run t = some (vs, t')) :
    rowsK pt Z t₁ (k + 1) = some (rs ++ [(pt.take Z[k].2, vs)], t') := by
  unfold rowsK at h ⊢
  rw [mapM_take_succ _ hk]
  simp [StateT.run_bind, h, rowStep, hn]

/-- **One more row**, its `next_scalars` failing. -/
theorem rowsK_succ_none {pt : List E} {Z : List (Model.TableRust × Nat)} {t₁ t : TState}
    {rs : List (List E × List E)} {k : Nat} (hk : k < Z.length) (h : rowsK pt Z t₁ k = some (rs, t))
    (hn : (TM.nextScalars Z[k].1.width).run t = none) : rowsK pt Z t₁ (k + 1) = none := by
  unfold rowsK at h ⊢
  rw [mapM_take_succ _ hk]
  simp [StateT.run_bind, h, rowStep, hn]

/-- A failing prefix fails the whole. -/
theorem rowsK_none_mono {pt : List E} {Z : List (Model.TableRust × Nat)} {t₁ : TState} {k : Nat}
    (h : rowsK pt Z t₁ k = none) : ∀ d, rowsK pt Z t₁ (k + d) = none
  | 0 => h
  | d + 1 => by
    have ih := rowsK_none_mono h d
    by_cases hk : k + d < Z.length
    · unfold rowsK at ih ⊢
      rw [← Nat.add_assoc, mapM_take_succ _ hk]
      simp [StateT.run_bind, ih]
    · unfold rowsK at ih ⊢
      rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (l := Z) (i := k + d) (by omega)]

theorem rowsK_full (pt : List E) (Z : List (Model.TableRust × Nat)) (t₁ : TState) :
    rowsK pt Z t₁ Z.length = (Z.mapM (rowStep pt)).run t₁ := by
  rw [rowsK, List.take_of_length_le le_rfl]

/-- `rowsFail` through a successful prefix. -/
theorem rowsFail_drop : ∀ {Z : List (Model.TableRust × Nat)} {t₁ t : TState} {k : Nat} {pt : List E}
    {rs : List (List E × List E)}, rowsK pt Z t₁ k = some (rs, t) →
      rowsFail ((Z.drop k).map (·.1)) t → rowsFail (Z.map (·.1)) t₁
  | Z, t₁, t, 0, pt, rs, h, hf => by
    simp only [rowsK_zero, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2] at hf; simpa using hf
  | [], t₁, t, k + 1, pt, rs, h, hf => by simp [rowsFail] at hf
  | x :: Z, t₁, t, k + 1, pt, rs, h, hf => by
    unfold rowsK at h
    simp only [List.take_succ_cons, List.mapM_cons, StateT.run_bind] at h
    simp only [rowStep, StateT.run_bind] at h
    rcases hx : (TM.nextScalars x.1.width).run t₁ with _ | ⟨vs, t'⟩
    · simp [hx] at h
    · simp only [hx, Option.bind_eq_bind, Option.bind_some] at h
      refine .inr ⟨vs, t', hx, ?_⟩
      rcases hr : ((Z.take k).mapM (rowStep pt)).run t' with _ | ⟨rs', t''⟩
      · simp [hr] at h
      · have hrs : rowsK pt Z t' k = some (rs', t'') := hr
        simp [hr] at h
        rw [← h.2] at hf
        exact rowsFail_drop hrs (by simpa using hf)

/-- **A row's `next_scalars` panic after `k` rows is `rowsFail`'s.** -/
theorem rowsFail_of_take {pt : List E} {Z : List (Model.TableRust × Nat)} {t₁ t : TState}
    {rs : List (List E × List E)} {k : Nat} (hk : k < Z.length) (h : rowsK pt Z t₁ k = some (rs, t))
    (hf : nextScalarsFail Z[k].1.width t) : rowsFail (Z.map (·.1)) t₁ := by
  refine rowsFail_drop h ?_
  rw [List.drop_eq_getElem_cons hk]
  exact .inl hf

/-- **Outside `rowsFail`, no row's `next_scalars` panics.** -/
theorem not_nsFail_of_rows {pt : List E} {Z : List (Model.TableRust × Nat)} {t₁ t : TState}
    {rs : List (List E × List E)} {k : Nat} (hk : k < Z.length) (h : rowsK pt Z t₁ k = some (rs, t))
    (hf : ¬ rowsFail (Z.map (·.1)) t₁) : ¬ nextScalarsFail Z[k].1.width t :=
  fun h' => hf (rowsFail_of_take hk h h')

/-! ## The run, split -/

/-- **`tableSumcheckRust`'s run** after the sumcheck and the rows: unchecked, the rows; checked, the rows where the
terminal is the claim. -/
theorem tableSumcheckRust_run {tables : List Model.TableRust} {heights : List Nat} {busForms : List (List Form)}
    {cps fps eqp : List E} {target c : E} {t t₁ t₂ : TState} {ch : List E} {rows : List (List E × List E)}
    (hs : (TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁))
    (hr : ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t₂)) :
    (tableSumcheckRust tables heights busForms cps fps eqp target).run t =
      if t₂.checked then
        (match termsRust tables rows busForms (tableWeightsRust tables.length heights eqp ch.reverse) cps fps with
          | some e => if e = c then some (rows, t₂) else none
          | none => none)
      else some (rows, t₂) := by
  have hr' : ((tables.zip heights).mapM fun (x : Model.TableRust × Nat) => (do
      let evaluations ← TM.nextScalars x.1.width
      Pure.pure (ch.reverse.take x.2, evaluations) : TM _)).run t₁ = some (rows, t₂) := hr
  unfold tableSumcheckRust
  simp only [maxHeight] at hs
  simp only [StateT.run_bind, hs, Option.bind_eq_bind, Option.bind_some]
  rw [hr']
  simp only [Option.bind_some, TM.whenChecked, StateT.run_bind]
  have hck : TM.checked.run t₂ = some (t₂.checked, t₂) := rfl
  cases hc : t₂.checked
  · simp [hck, hc]
  · simp only [hck, hc, ↓reduceIte]
    rcases termsRust tables rows busForms (tableWeightsRust tables.length heights eqp ch.reverse) cps fps with
      _ | e
    · rfl
    · simp only [TM.ofOption]
      by_cases he : e = c
      · subst he; simp [StateT.run, TM.require]; rfl
      · simp [he, StateT.run, TM.require]

/-! ## `next_scalars` -/

theorem nextScalars_length : ∀ (n : ℕ) {t t' : Model.TState} {xs : List E},
    (Model.TM.nextScalars n).run t = some (xs, t') → xs.length = n
  | 0, t, t', xs, h => by
    simp only [Model.TM.nextScalars, StateT.run, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, t, t', xs, h => by
    simp only [Model.TM.nextScalars, StateT.run, bind, StateT.bind] at h
    cases h1 : Model.TM.nextScalar t with
    | none => rw [h1] at h; cases h
    | some r =>
      rw [h1] at h
      cases h2 : Model.TM.nextScalars n r.2 with
      | none => simp only [Option.bind, h2] at h; cases h
      | some r2 =>
        simp only [Option.bind, h2, Pure.pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        rw [← h.1, List.length_cons, nextScalars_length n (t := r.2) h2]

/-- **A collected `Vec<E>`'s capacity is not the `Err` niche**: a multiple of four. -/
theorem collectCap_ne (n : Nat) : BitVec.ofNat 64 (collectCap n) ≠ 18446744073709551615#64 := by
  have h4 : 4 ∣ collectCap n := by
    unfold collectCap
    rcases hl : (collectCaps n).getLast? with _ | c
    · simp
    · have hm := List.mem_of_getLast? hl
      unfold collectCaps at hm
      split at hm
      · simp at hm
      · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hm
        exact ⟨2 ^ j, rfl⟩
  obtain ⟨q, hq⟩ := h4
  intro e
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat, hq] at this
  omega

/-! ## The static tables -/

theorem width_lt (tb : Model.TableRust) : tb.width < 2 ^ 64 := by
  unfold Model.TableRust.width
  have : ∀ k, Model.tableWidthsRust.getD k 0 < 2 ^ 64 := by
    intro k
    unfold Model.tableWidthsRust
    rcases k with _ | _ | _ | _ | _ | _ | k <;> simp <;> decide
  exact this _

theorem nConstraints_le (tb : Model.TableRust) : tb.nConstraints ≤ 2 := by
  unfold Model.TableRust.nConstraints Model.nConstraintsRust
  rcases tb.opcode with _ | _ | _ | _ | _ | _ | k <;> simp

/-- info: 'Rv64mc.ProofF.Bus.TableSumcheck.tableSumcheckRust_run' depends on axioms: [propext, Classical.choice,
Quot.sound] -/
#guard_msgs in
#print axioms tableSumcheckRust_run

end Rv64mc.ProofF.Bus.TableSumcheck
