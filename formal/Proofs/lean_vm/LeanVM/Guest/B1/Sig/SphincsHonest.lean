/-
  LeanVM.Guest.B1.Sig.SphincsHonest

  An addressed hash's command holds at honest values: the rows of `verify_lean_sphincs`'s FORS trees
  and paths, and of its layers' chains.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestVerify

/-!
# The hashes' rows, honestly

A hash `Th(P, ADRS, x)` of the check is one row (`thValue`, `thNode`, `ThRow.lean`). It holds when
its prefix's words hold `P ‖ ADRS`, its inputs are their values' words (`valueWord`) and its output
is the word of the step's value, or its two words where a block boundary cuts it (`cutWords`):

* `value_sat`: one value, a chain step or a FORS leaf;
* `node_sat`: a node of a tree, its children in the order of a bit (`spNode`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value.Keccak

@[expose] public section

/-- A value written whole is its word. -/
theorem cutWords_zero (v : List UInt8) : cutWords 0 v = [valueWord v] := rfl

theorem length_streamCells {α : Type} (st : ℕ → α) (i : ℕ) :
    (streamCells st i).length = if streamCut i = 0 then 1 else 2 := by
  unfold streamCells
  split_ifs <;> rfl

/-- **A hash of one value holds** when its output is the step's value. -/
theorem value_sat {X : Type} {rd : Reader} {ρ : X → E} {c0 t a x : Tm X} {outs : List (Tm X)} {cut : ℕ}
    {pre W : List UInt8} (hpre : ThHolds (c0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
      thPre (c0.eval ρ) (t.eval ρ) (a.eval ρ) = pre)
    (hW : W.length = 20) (hx : x.eval ρ = valueWord W) (hc : cut = 0 ∨ ∃ p : Fin 5, cut = packOffset p)
    (ho : outs.length = if cut = 0 then 1 else 2) (hout : outs.map (Tm.eval ρ) = cutWords cut (kstep pre W)) :
    (thValue c0 t a x outs cut).Sat rd ρ := by
  obtain ⟨h, hv⟩ := valueWord_facts hW
  refine (thValue_iff hc ho).mpr ⟨hpre.1, ?_, ?_⟩ <;> rw [hx]
  · exact h
  · rw [hpre.2, hv, hout]

/-- **A node's hash holds** when its output is the step's value over its children, in the order of
`bit`. -/
theorem node_sat {rd : Reader} {ρ : SphName → E} {t a x s : Tm SphName} {outs : List (Tm SphName)} {cut bit : ℕ}
    {pre W Y : List UInt8} (hpre : ThHolds (spC0.eval ρ) (t.eval ρ) (a.eval ρ) ∧
      thPre (spC0.eval ρ) (t.eval ρ) (a.eval ρ) = pre)
    (hW : W.length = 20) (hY : Y.length = 20) (hx : x.eval ρ = valueWord W) (hs : s.eval ρ = valueWord Y)
    (hc : cut = 0 ∨ ∃ p : Fin 5, cut = packOffset p) (ho : outs.length = if cut = 0 then 1 else 2)
    (hout : outs.map (Tm.eval ρ) = cutWords cut (kstep pre (if bit = 0 then W ++ Y else Y ++ W))) :
    (spNode t a bit x s outs cut).Sat rd ρ := by
  obtain ⟨hw, hwv⟩ := valueWord_facts hW
  obtain ⟨hy, hyv⟩ := valueWord_facts hY
  unfold spNode
  split_ifs at hout ⊢ <;> refine (thNode_iff hc ho).mpr ⟨hpre.1, ?_, ?_⟩ <;> rw [hx, hs]
  · exact ⟨hw, hy⟩
  · rw [hpre.2, hwv, hyv, hout]
  · exact ⟨hy, hw⟩
  · rw [hpre.2, hwv, hyv, hout]

end
end LeanVM.Guest.B1.Sig
