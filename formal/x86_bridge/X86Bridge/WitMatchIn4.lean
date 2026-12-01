module

public import X86Bridge.WitMatchIn3
public import X86Bridge.WitRun
public import X86Bridge.WitSigOf

/-!
# The raw signers' streams (`hsig`) from the pool's results

`hsig_of`: the pool closure's results after the children's, read as `E`, are `pushStrm` of each raw signer's pushes,
where each signer task's result is (`PX`, `PS`; `sigX_of` and `sigS_of` give them under `WitPin`).
-/

@[expose] public section

namespace X86Bridge.Wit

open X86 LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.FvEntry LeanVM.Node
open LeanVM.Protocol.Verifier LeanVM.Guest.Prover
open X86.Pilot.NodeAggModel (Fns In Region Defer ChildV item)
open X86.Pilot.ADCallees (Strm)

/-- **`hsig`'s list equation** from the pointwise results. -/
theorem hsig_of {F : Fns} {I : In} {rx rs : Region} {pis : List (List X86.Model.V)}
    {ws : List (List X86.Model.V × List Strm)}
    (hws : (List.range (I.children.length + rx.rawOrder.length + rs.rawOrder.length)).mapM (item F I rx rs pis) =
      some ws) {sigPs : List (List (String × Entry))} (hl : sigPs.length = rx.rawOrder.length + rs.rawOrder.length)
    (PX : ∀ j < rx.rawOrder.length, ∀ hs, F.witX (I.xmssEl.getD (rx.rawOrder.getD j 0) []) = some hs →
      strmE hs = pushStrm (sigPs.getD j []))
    (PS : ∀ j < rs.rawOrder.length, ∀ hs, F.witS (I.sphincsEl.getD (rs.rawOrder.getD j 0) []) = some hs →
      strmE hs = pushStrm (sigPs.getD (rx.rawOrder.length + j) [])) :
    ((ws.drop I.children.length).map (·.2)).map strmE = sigPs.map pushStrm := by
  have h2 := mapM_forall₂ hws
  have hlen := h2.length_eq
  simp only [List.length_range] at hlen
  have e2 := (List.forall₂_iff_get.mp h2).2
  apply List.ext_getElem
  · simp only [List.length_map, List.length_drop]
    omega
  · intro j h1 h2'
    simp only [List.length_map, List.length_drop] at h1 h2'
    have hk : I.children.length + j < ws.length := by omega
    have a := e2 (I.children.length + j) (by simp only [List.length_range]; omega) hk
    simp only [List.get_eq_getElem, List.getElem_range] at a
    simp only [List.getElem_map, List.getElem_drop]
    unfold item at a
    by_cases hj : j < rx.rawOrder.length
    · have hc1 : ¬ I.children.length + j < I.children.length := by omega
      have hc2 : I.children.length + j < I.children.length + rx.rawOrder.length := by omega
      simp only [hc1, hc2, ↓reduceIte, Nat.add_sub_cancel_left, Option.map_eq_some_iff] at a
      obtain ⟨hs, hw, hws'⟩ := a
      rw [← hws']
      have := PX j hj hs hw
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      exact this
    · have hc1 : ¬ I.children.length + j < I.children.length := by omega
      have hc2 : ¬ I.children.length + j < I.children.length + rx.rawOrder.length := by omega
      simp only [hc1, hc2, ↓reduceIte, Option.map_eq_some_iff] at a
      obtain ⟨hs, hw, hws'⟩ := a
      rw [← hws']
      have hj' : j - rx.rawOrder.length < rs.rawOrder.length := by omega
      have e : I.children.length + j - I.children.length - rx.rawOrder.length = j - rx.rawOrder.length := by omega
      rw [e] at hw
      have := PS (j - rx.rawOrder.length) hj' hs hw
      rw [show rx.rawOrder.length + (j - rx.rawOrder.length) = j by omega,
        List.getD_eq_getElem _ _ (by omega)] at this
      exact this

end X86Bridge.Wit

end
