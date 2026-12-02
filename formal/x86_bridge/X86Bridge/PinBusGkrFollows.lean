module

public import X86Bridge.PinBusDefs
public import LeanVM.Prover.Gkr

/-!
# The bus's GKR follows the verifier (a piece of `BusFollowsD`)

`follows_of_corr`: a script with the moves of one that follows the verifier follows it too. `follows_gkrS`: the bus
phase's GKR (`gkrA` over the stored layers) follows `verifyGkrGrandProducts`, returning the verifier's result, from
`formal/`'s Clean-free `corr_gkrA` and `follows_verifyGkrGrandProducts`, given the sides' sizes and the balance.
-/

@[expose] public section

namespace X86Bridge.Pin

open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover LeanVM.Protocol.Whir.Complete
open LeanVM.Protocol.EndToEnd.Complete (hGkr follows_verifyGkrGrandProducts)

/-- **A script with the moves of one that follows the verifier follows it**, the results related through it. -/
theorem follows_of_corr {α β γ : Type} {R : α → β → Prop} {R2 : Commits → β → γ → Prop} :
    ∀ (S1 : Script α) (S2 : Script β) (P : VerifierProgram γ) (cs : Commits), Corr R S1 S2 →
      Follows R2 S2 P cs → Follows (fun cs a c => ∃ b, R a b ∧ R2 cs b c) S1 P cs
  | .ret a, .ret b, P, cs, hc, hf => by
    cases P <;> simp only [Follows] at hf ⊢
    exact ⟨b, hc, hf⟩
  | .send x k, .send y k', P, cs, hc, hf => by
    obtain ⟨rfl, hc⟩ := hc
    cases P <;> simp only [Follows] at hf ⊢
    exact follows_of_corr k k' _ cs hc hf
  | .sample k, .sample k', P, cs, hc, hf => by
    cases P <;> simp only [Follows] at hf ⊢
    exact fun c => follows_of_corr (k c) (k' c) _ cs (hc c) (hf c)
  | .grind o k, .grind o' k', P, cs, hc, hf => by
    obtain ⟨rfl, hc⟩ := hc
    cases P <;> simp only [Follows] at hf ⊢
    exact follows_of_corr k k' _ cs hc hf
  | .commit w k, .commit w' k', P, cs, hc, hf => by
    obtain ⟨rfl, hc⟩ := hc
    cases P <;> simp only [Follows] at hf ⊢
    exact ⟨hf.1, follows_of_corr k k' _ _ hc hf.2⟩
  | .query k, .query k', P, cs, hc, hf => by
    cases P <;> simp only [Follows] at hf ⊢
    obtain ⟨rows, h1, h2⟩ := hf
    exact ⟨rows, h1, follows_of_corr (k rows) (k' rows) _ cs (hc rows) h2⟩
  | .ret _, .send _ _, _, _, hc, _ | .ret _, .sample _, _, _, hc, _ | .ret _, .grind _ _, _, _, hc, _
  | .ret _, .commit _ _, _, _, hc, _ | .ret _, .query _, _, _, hc, _ | .send _ _, .ret _, _, _, hc, _
  | .send _ _, .sample _, _, _, hc, _ | .send _ _, .grind _ _, _, _, hc, _ | .send _ _, .commit _ _, _, _, hc, _
  | .send _ _, .query _, _, _, hc, _ | .sample _, .ret _, _, _, hc, _ | .sample _, .send _ _, _, _, hc, _
  | .sample _, .grind _ _, _, _, hc, _ | .sample _, .commit _ _, _, _, hc, _ | .sample _, .query _, _, _, hc, _
  | .grind _ _, .ret _, _, _, hc, _ | .grind _ _, .send _ _, _, _, hc, _ | .grind _ _, .sample _, _, _, hc, _
  | .grind _ _, .commit _ _, _, _, hc, _ | .grind _ _, .query _, _, _, hc, _ | .commit _ _, .ret _, _, _, hc, _
  | .commit _ _, .send _ _, _, _, hc, _ | .commit _ _, .sample _, _, _, hc, _ | .commit _ _, .grind _ _, _, _, hc, _
  | .commit _ _, .query _, _, _, hc, _ | .query _, .ret _, _, _, hc, _ | .query _, .send _ _, _, _, hc, _
  | .query _, .sample _, _, _, hc, _ | .query _, .grind _ _, _, _, hc, _ | .query _, .commit _ _, _, _, hc, _ =>
    hc.elim

/-- **The bus's GKR follows `verifyGkrGrandProducts`**, the verifier returning the script's result: the count
root the third side's product, a point of the depth, the sides' extensions there. -/
theorem follows_gkrS (L : LeanVM.Protocol.Verifier.Layout) (cols : Array (Array K)) (w : List E) (beta : E)
    (cs : Commits) (hD : 0 < busD L) (hs : ∀ t < 3, (sideLeaves L cols w beta t).size = 2 ^ busD L)
    (hbal : (sideLeaves L cols w beta 0).toList.prod = (sideLeaves L cols w beta 1).toList.prod) :
    Follows (fun cs' g b => cs' = cs ∧ g = b ∧ b.1 = (sideLeaves L cols w beta 2).toList.prod ∧
        b.2.1.length = busD L)
      (gkrS L cols w beta) (verifyGkrGrandProducts (busD L)) cs := by
  have hl : ∀ t < 3, (sideLeaves L cols w beta t).toList.length = 2 ^ busD L := fun t ht => by
    rw [Array.length_toList, hs t ht]
  have hA : ∀ t, ∀ k ≤ busD L, ((treeLayers (busD L) (sideLeaves L cols w beta t)).getD k #[]).toList =
      LeanVM.Protocol.EndToEnd.Complete.up k (sideLeaves L cols w beta t).toList :=
    fun t k hk => getD_treeLayers _ _ k hk
  have hc := corr_gkrA hD (hl 0 (by decide)) (hl 1 (by decide)) (hl 2 (by decide)) (hA 0) (hA 1) (hA 2)
  have hf := follows_verifyGkrGrandProducts (busD L) _ _ _ (hl 0 (by decide)) (hl 1 (by decide))
    (hl 2 (by decide)) hbal cs
  refine Follows.mono ?_ _ _ _ (follows_of_corr _ _ _ cs hc hf)
  rintro cs' g c ⟨b, ⟨rfl, hpl, -⟩, rfl, rfl, h1, -, -⟩
  exact ⟨rfl, rfl, h1, hpl⟩

end X86Bridge.Pin

end
