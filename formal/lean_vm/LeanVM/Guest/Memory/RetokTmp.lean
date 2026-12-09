/-
  LeanVM.Guest.Memory.RetokTmp

  A valid tree with its temporaries re-read from another reader: valid on its own reader but at its temporaries'
  reads, which hold on the other (`validT_retemp`); a node's events, heap hint words and equations' words read off the
  temporaries.
-/

module

public import LeanVM.Guest.Memory.Retok
import LeanVM.Guest.Memory.RetokScope

/-!
# Temporaries read elsewhere

A range check's or a touch's temporaries are read words; re-chosen by `nuRead P rdT` they hold on `rdT` wherever the
tree's own reader is defined there, and the tree's other atoms keep their values. So a valid tree with its
temporaries re-read from `rdT` is valid on its reader but at its temporaries' reads, which hold on `rdT`
(`Tree.ValidT`).

Two valuations of a node agreeing off its function's temporaries take one path (`events_off_temps`), and its heap hint
words and its equations' words are the same (`heapHintAddrs_off_temps`, `evEqns_fst_off_temps`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

variable {P : Core.Program} {fs : FnId → ℕ} {rd0 rdT : Reader}

/-! ## Valuations agreeing off the temporaries -/

section OffTemps

variable (hF : P.Fresh)
include hF

/-- Two valuations agreeing off the temporaries agree on the body's values and parameters. -/
theorem agree_off_temps {f : FnId} {fn : Fn} (hf : P.find? f = some fn) {σ σ' : Val}
    (h : ∀ v, v ∉ P.temps f → σ' v = σ v) :
    (∀ v ∈ Stmt.usesList fn.body, σ' v = σ v) ∧ ∀ v ∈ fn.params, σ' v = σ v := by
  have hfr := hF fn (List.mem_of_find?_eq_some hf)
  refine ⟨fun v hv => h v fun ht => ?_, fun v hv => h v fun ht => ?_⟩
  · rw [Program.temps, hf] at ht; exact (hfr.2 v ht).1 hv
  · rw [Program.temps, hf] at ht; exact (hfr.2 v ht).2 hv

/-- Two valuations agreeing off the temporaries name one node's events. -/
theorem events_off_temps {f : FnId} {σ σ' : Val} (h : ∀ v, v ∉ P.temps f → σ' v = σ v) {bufs bufs' : List ℕ}
    {ks ks' : List Tree} : (Tree.node f σ' bufs ks).events P = (Tree.node f σ bufs' ks').events P := by
  unfold Tree.events
  simp only [Tree.name, Tree.val]
  cases hf : P.find? f with
  | none => rfl
  | some fn => dsimp only; rw [walk_congr fn.body (agree_off_temps hF hf h).1]

/-- A value an event of a node's path names is no temporary. -/
theorem uses_not_temp {f : FnId} {σ : Val} {e : Ev} (he : e ∈ (Tree.node f σ [] []).events P) {v : V}
    (hv : v ∈ e.uses) : v ∉ P.temps f := fun ht => by
  unfold Tree.events at he
  simp only [Tree.name, Tree.val] at he
  cases hf : P.find? f with
  | none => simp [hf] at he
  | some fn =>
    simp only [hf] at he
    have hwi := walk_within (σ := σ) fn.body
    have hfr := hF fn (List.mem_of_find?_eq_some hf)
    rw [Program.temps, hf] at ht
    cases hw : walk σ fn.body with
    | ret es vs => rw [hw] at he hwi; exact (hfr.2 v ht).1 (hwi.1 e he v hv)
    | fall _ => simp [hw] at he
    | stuck => simp [hw] at he

/-- A node's heap hint words, read off the temporaries. -/
theorem heapHintAddrs_off_temps {f : FnId} {σ σ' : Val} (h : ∀ v, v ∉ P.temps f → σ' v = σ v) :
    heapHintAddrs σ' ((Tree.node f σ' [] []).events P) = heapHintAddrs σ ((Tree.node f σ [] []).events P) := by
  rw [events_off_temps hF h (bufs := []) (bufs' := []) (ks := []) (ks' := [])]
  exact heapHintAddrs_congr fun e he v hv => h v (uses_not_temp hF he hv)

/-- A node's equations' words, read off the temporaries. -/
theorem evEqns_fst_off_temps {f : FnId} {σ σ' : Val} (h : ∀ v, v ∉ P.temps f → σ' v = σ v) :
    (evEqns σ' ((Tree.node f σ' [] []).events P)).map Prod.fst =
      (evEqns σ ((Tree.node f σ [] []).events P)).map Prod.fst := by
  rw [events_off_temps hF h (bufs := []) (bufs' := []) (ks := []) (ks' := [])]
  unfold evEqns
  rw [List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun e he => ?_
  cases e with
  | atom a => exact atomEqns_fst_congr a fun v hv => h v (uses_not_temp hF he (by simpa [Ev.uses] using hv))
  | _ => rfl

end OffTemps

/-- The events of a path with its temporaries re-read from `rdT` hold, the temporaries' atoms on `rdT`. -/
theorem events_holdsT_retemp (hF : P.Fresh) (hdef : ∀ A, (rd0 A).isSome → (rdT A).isSome) {fn : Fn} {f : FnId}
    (hf : P.find? f = some fn) {fp : ℕ} {σ : Val} {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    (hes : ∀ e ∈ es, e.Holds rd0 σ) : ∀ e ∈ es, e.HoldsT rd0 rdT (retempVal P (nuRead P rdT) fp f σ) := by
  have hag := evAgree_retemp (ν := nuRead P rdT) hF hf (fp := fp) hw
  intro e he
  cases e with
  | atom a =>
      simp only [Ev.HoldsT]
      by_cases ht : atomTmps a = []
      · simp only [ht, ↓reduceIte]
        refine (atom_holds_congr a fun v hv => ?_).mpr (hes _ he)
        rw [ht, List.append_nil] at hv
        exact hag _ he v hv
      · simp only [ht, ↓reduceIte]
        refine holds_of_tmpReads ht (hes _ he) (fun v hv => hag _ he v hv) fun r hr => ?_
        have hmem : Ev.atom a ∈ (Tree.node f σ [] []).events P := by rw [events_node hf hw]; exact he
        have h0 := tmpReads_read (hes _ he) hr
        obtain ⟨w, hwr⟩ := Option.isSome_iff_exists.mp (hdef r.2 (by rw [h0]; rfl))
        rw [hwr]
        simp only [retempVal, mem_temps_of_event hf hw he hr, ↓reduceIte]
        rw [nuRead_eq (t := r.1) (A := r.2) hF ⟨a, hmem, hr⟩ hwr]
  | inK c =>
      have := hes _ he
      simp only [Ev.HoldsT, Ev.Holds] at this ⊢
      rw [hag _ he c (by simp [Ev.uses])]
      exact this
  | call _ _ _ => trivial
  | skip _ _ => trivial

mutual
/-- **A valid tree with its temporaries re-read from `rdT`** is valid but at its temporaries' reads, which hold on
`rdT`, wherever its own reader is defined `rdT` is. -/
theorem validT_retemp (hF : P.Fresh) (hdef : ∀ A, (rd0 A).isSome → (rdT A).isSome) :
    ∀ (t : Tree) (pos : ℕ × ℕ) {args rets : List E}, t.Valid P rd0 args rets →
      (t.retemp P fs (nuRead P rdT) pos).ValidT P rd0 rdT args rets
  | .node f σ bufs kids, pos, args, rets, ⟨fn, hf, hp, es, vs, hw, hr, hes, hk⟩ => by
      have hag := evAgree_retemp (ν := nuRead P rdT) hF hf (fp := pos.1) hw
      have hw' : walk (retempVal P (nuRead P rdT) pos.1 f σ) fn.body = .ret es vs := by
        rw [walk_retemp hF hf]; exact hw
      have hvs : vs.map (retempVal P (nuRead P rdT) pos.1 f σ) = vs.map σ := by
        have := walk_within (σ := σ) fn.body
        rw [hw] at this
        exact List.map_congr_left fun v hv => retempVal_uses hF hf (this.2.2 v hv)
      rw [retemp_node]
      refine ⟨fn, hf, by rw [retempVal_params hF hf]; exact hp, es, vs, hw', by rw [hvs]; exact hr,
        events_holdsT_retemp hF hdef hf hw hes, ?_⟩
      refine retempKids_validT hF hdef kids σ _ (calls es) _ (by rw [length_kidPos, List.length_map])
        (fun c hc v hv => ?_) hk
      obtain ⟨e, he, hce⟩ := List.mem_filterMap.mp hc
      cases e with
      | call g a r =>
          cases hce
          exact hag _ he v (by simpa [Ev.uses] using hv)
      | skip g a =>
          cases hce
          exact hag _ he v (by simpa [Ev.uses] using hv)
      | atom _ => simp [Ev.call?] at hce
      | inK _ => simp [Ev.call?] at hce
  | .phantom .., _, _, _, h => h.elim

/-- `validT_retemp` for the callees. -/
theorem retempKids_validT (hF : P.Fresh) (hdef : ∀ A, (rd0 A).isSome → (rdT A).isSome) :
    ∀ (ks : List Tree) (σ σ' : Val) (cs : List Call) (ps : List (ℕ × ℕ)),
    ps.length = ks.length → (∀ c ∈ cs, ∀ v ∈ c.args ++ c.rets, σ' v = σ v) →
    Tree.KidsValid P rd0 σ cs ks →
      Tree.KidsValidT P rd0 rdT σ' cs (Tree.retempKids P fs (nuRead P rdT) ps ks)
  | [], _, _, [], _, _, _, _ => by rw [retempKids_nil]; trivial
  | _ :: _, _, _, _, [], hl, _, _ => absurd hl (by simp)
  | k :: ks, σ, σ', c :: cs, p :: ps, hl, hag, ⟨hn, hc, hks⟩ => by
      rw [retempKids_cons]
      have hargs : c.args.map σ' = c.args.map σ :=
        List.map_congr_left fun v hv => hag c List.mem_cons_self v (List.mem_append_left _ hv)
      have hrets : c.rets.map σ' = c.rets.map σ :=
        List.map_congr_left fun v hv => hag c List.mem_cons_self v (List.mem_append_right _ hv)
      refine ⟨by rw [name_retemp]; exact hn, ?_, retempKids_validT hF hdef ks σ σ' cs ps (by simpa using hl)
        (fun c' hc' => hag c' (List.mem_cons_of_mem _ hc')) hks⟩
      by_cases ht : c.taken = true
      · rw [ite_eq_left ht] at hc ⊢
        rw [hargs, hrets]
        exact validT_retemp hF hdef k p hc
      · rw [ite_eq_right ht] at hc ⊢
        obtain ⟨⟨f, σk, rfl⟩, hph⟩ := hc
        rw [retemp_phantom, hargs]
        exact ⟨⟨f, σk, rfl⟩, hph⟩
  | [], _, _, _ :: _, _, _, _, h => h.elim
  | _ :: _, _, _, [], _ :: _, _, _, h => h.elim
end

end

end LeanVM.Guest.Memory
