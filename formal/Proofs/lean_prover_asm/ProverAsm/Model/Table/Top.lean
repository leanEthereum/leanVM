module

public import ProverAsm.Model.Table.Equiv
public import ProverAsm.Model.Table.Batch
import Mathlib.Tactic.Ring

/-!
# The table phase is `tableFast`

`tablePhase_eq`: the caller's part (`ξ`, `table_inputs`) and `table_sumcheck::prove` make
`tableFast`'s moves, given the instance's columns of the tables' heights (`ColsOk`), each table's
three Rust bus forms agreeing with the specification's (`FormsOk`), six log-heights, and a bus
point covering the tallest table.
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- Every table's columns are in the instance, `2^τ_t` values each. -/
def ColsOk (cols : Array (Array K)) (taus : List Nat) : Prop :=
  ∀ t < 6, globalColumnBases.getD t 0 + (tables.getD t default).width ≤ cols.size ∧
    ∀ i < (tables.getD t default).width,
      (cols.getD (globalColumnBases.getD t 0 + i) #[]).size = 2 ^ taus.getD t 0

/-- Every table's three Rust bus forms (`forms[s][t]`) agree with the specification's
(`bus.forms[t][s]`). -/
def FormsOk (forms : List (List BusForm)) (bus : BusResult) : Prop :=
  ∀ t < 6, ∃ g0 g1 g2, bus.forms.getD t [] = [g0, g1, g2] ∧
    FormAgrees (tables.getD t default).width ((forms.getD 0 []).getD t default) g0 ∧
    FormAgrees (tables.getD t default).width ((forms.getD 1 []).getD t default) g1 ∧
    FormAgrees (tables.getD t default).width ((forms.getD 2 []).getD t default) g2

theorem le_foldl_max : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => ⟨le_rfl, by simp⟩
  | y :: l, a => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max a y)
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx ↦ ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x hx

theorem nat_fold_sum (N : Nat) (g : Nat → E) :
    Nat.fold N (fun y _ acc ↦ acc + g y) 0 = ∑ y ∈ Finset.range N, g y := by
  induction N with
  | zero => simp
  | succ N ih => rw [Nat.fold_succ, ih, Finset.sum_range_succ]

theorem getD_tableInputs (taus : List Nat) (forms : List (List BusForm)) (cols : Array (Array K))
    (xi : E) {t : Nat} (ht : t < 6) :
    (tableInputs taus forms cols xi).getD t default =
      { tau := taus.getD t 0
        cols := (cols.toList.drop (globalColumnBases.getD t 0)).take (tables.getD t default).width
        form := BusForm.sum ((List.range nTrees).map fun s ↦
          ((forms.getD s []).getD t default).scaled ((powers xi nTrees).getD s 0)) } := by
  simp [tableInputs, List.getD_eq_getElem?_getD, ht]

theorem powers_three (xi : E) : powers xi nTrees = [1, xi, xi * xi] := by
  simp [powers, powersFrom, nTrees]

/-- **The table phase makes `tableFast`'s moves.** -/
theorem tablePhase_eq (cols : Array (Array K)) (taus : List Nat) (forms : List (List BusForm))
    (bus : BusResult) (htaus : taus.length = 6) (hpoint : taus.foldl max 0 ≤ bus.point.length)
    (hcols : ColsOk cols taus) (hforms : FormsOk forms bus) :
    (tablePhase cols taus forms bus.point).bind (fun _ ↦ .ret ()) = tableFast cols taus bus := by
  rw [tablePhase, Script.bind_assoc]
  unfold tableFast
  show Script.sample _ = Script.sample _
  refine congrArg Script.sample (funext fun xi ↦ ?_)
  show (prove (tableInputs taus forms cols xi) bus.point).bind (fun _ ↦ .ret ()) = _
  let inputs := tableInputs taus forms cols xi
  let S : Setup := ⟨bus.point, taus, tableTermsOf xi bus,
    tableSigmas bus.point taus (tableTermsOf xi bus) (tableInit cols),
    fun t ↦ Summand.new (inputs.getD t default).form, fun t ↦ (inputs.getD t default).cols,
    tableInit cols, taus.foldl max 0⟩
  have hw : ∀ t < 6, ((tableInit cols).getD t #[]).size = (tables.getD t default).width := by
    intro t ht; simp [tableInit, getD_ofFn6 _ ht]
  have hF : ∀ t < 6, ∀ i < (tables.getD t default).width, ((tableInit cols).getD t #[]).getD i #[] =
      (cols.getD (globalColumnBases.getD t 0 + i) #[]).map ofK := by
    intro t ht i hi; simp only [tableInit]; rw [getD_ofFn6 _ ht, getD_ofFn _ hi]
  have hI : InputsOf S inputs := by
    refine ⟨by simp [inputs, tableInputs], fun t ht ↦ ?_, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_⟩
    · simp only [inputs, getD_tableInputs _ _ _ _ ht]; rfl
    · show (inputs.map (·.tau)).foldl max 0 = taus.foldl max 0
      congr 1
      apply List.ext_getElem (by simp [inputs, tableInputs, htaus])
      intro i h1 h2
      simp [inputs, tableInputs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have hS : S.Ok := by
    refine ⟨fun t ht ↦ ?_, hpoint, fun t ht ↦ ?_, fun t _ ↦ usedCovers_new _, fun t ht i ↦ ?_,
      fun t ht ↦ ?_, fun t ht i hi ↦ ?_, fun t ht hlt ↦ ?_⟩
    · show taus.getD t 0 ≤ taus.foldl max 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact (le_foldl_max taus 0).2 _ (List.getElem_mem _)
    · obtain ⟨g0, g1, g2, hg, h0, h1, h2⟩ := hforms t ht
      show Represents (Summand.new (inputs.getD t default).form) ((tableTermsOf xi bus).getD t [])
      simp only [inputs, getD_tableInputs _ _ _ _ ht, tableTermsOf, getD_ofFn6 _ ht, hg,
        powers_three]
      simp only [nTrees, List.range_succ, List.range_zero, List.nil_append]
      exact batch_represents _ xi _ _ _ g0 g1 g2 h0 h1 h2
    · show (((inputs.getD t default).cols).getD i #[]).map ofK = ((tableInit cols).getD t #[]).getD i #[]
      simp only [inputs, getD_tableInputs _ _ _ _ ht]
      obtain ⟨hsz, -⟩ := hcols t ht
      by_cases hi : i < (tables.getD t default).width
      · rw [hF t ht i hi]
        have hi' : i < (tables[t]?.getD default).width := by
          simpa [List.getD_eq_getElem?_getD] using hi
        simp [List.getD_eq_getElem?_getD, hi', List.getElem?_drop,
          Array.getD_eq_getD_getElem?]
      · have h1 : ((cols.toList.drop (globalColumnBases.getD t 0)).take
            (tables.getD t default).width).getD i #[] = #[] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_take]; omega)]
          rfl
        have h2 : ((tableInit cols).getD t #[]).getD i #[] = #[] := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by rw [hw t ht]; omega)]; rfl
        rw [h1, h2]; simp
    · show ((inputs.getD t default).cols).length = ((tableInit cols).getD t #[]).size
      simp only [inputs, getD_tableInputs _ _ _ _ ht, hw t ht]
      have := (hcols t ht).1
      rw [List.length_take, List.length_drop, Array.length_toList]
      omega
    · show (((tableInit cols).getD t #[]).getD i #[]).size = 2 ^ taus.getD t 0
      rw [hw t ht] at hi
      rw [hF t ht i hi, Array.size_map, (hcols t ht).2 i hi]
    · show (tableSigmas bus.point taus (tableTermsOf xi bus) (tableInit cols)).getD t 0 = _
      simp only [tableSigmas]
      rw [getD_ofFn6 _ ht]
      have hlt' : taus.getD t 0 < taus.foldl max 0 := hlt
      simp only [tableSigma, hlt', ↓reduceIte, nat_fold_sum]
      rfl
  exact prove_eq hS hI

/-- **`FormsOk` from the bus's facts**: the verifier's result has three forms per table, of
monomials of degree at most two; each Rust form has a coefficient per column of its table and
products over those columns; and each Rust form (`forms[s][t]`) evaluates as the verifier's
(`bus.forms[t][s]`) at every point. -/
theorem formsOk_of (forms : List (List BusForm)) (bus : BusResult)
    (hlen : ∀ t < 6, (bus.forms.getD t []).length = 3)
    (hdeg : ∀ t < 6, ∀ g ∈ bus.forms.getD t [], ∀ term ∈ g.terms, term.1.length ≤ 2)
    (hshape : ∀ s < 3, ∀ t < 6,
      ((forms.getD s []).getD t default).coeffs.length = (tables.getD t default).width ∧
        ∀ p ∈ ((forms.getD s []).getD t default).prods,
          p.1 < (tables.getD t default).width ∧ p.2.1 < (tables.getD t default).width)
    (heval : ∀ s < 3, ∀ t < 6, ∀ col : Nat → E,
      ((forms.getD s []).getD t default).eval col = ((bus.forms.getD t []).getD s {}).evaluate col) :
    FormsOk forms bus := by
  intro t ht
  match h : bus.forms.getD t [], hlen t ht with
  | [g0, g1, g2], _ =>
    have hd := hdeg t ht
    rw [h] at hd
    have hv : ∀ s < 3, ∀ g, (bus.forms.getD t []).getD s {} = g →
        FormAgrees (tables.getD t default).width ((forms.getD s []).getD t default) g :=
      fun s hs g hg ↦ ⟨(hshape s hs t ht).1, (hshape s hs t ht).2,
        fun v ↦ by rw [← hg, heval s hs t ht v],
        fun term hterm ↦ hd g (by
          rw [h] at hg
          rcases s with _ | _ | _ | s
          · simp at hg; simp [← hg]
          · simp at hg; simp [← hg]
          · simp at hg; simp [← hg]
          · omega) term hterm⟩
    exact ⟨g0, g1, g2, rfl, hv 0 (by decide) g0 (by rw [h]; rfl),
      hv 1 (by decide) g1 (by rw [h]; rfl), hv 2 (by decide) g2 (by rw [h]; rfl)⟩

end ProverAsm.Model.Table

end
