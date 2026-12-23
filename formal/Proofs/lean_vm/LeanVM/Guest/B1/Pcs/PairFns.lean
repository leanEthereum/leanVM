/-
  LeanVM.Guest.B1.Pcs.PairFns

  B1 for `pcs_pair`, `pcs_odd_value` and `pcs_pack`: a leanPCS claim's elements laid out in its
  cells, and lanes packed two a cell.
-/

module

public import LeanVM.Guest.B1.Pcs.ByteFns
public import LeanVM.Guest.B1.Pcs.ClaimCells
public import LeanVM.Guest.B1.Eq.RsEqRun
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.Vc
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits

/-!
# `pcs_pair`, `pcs_odd_value`, `pcs_pack`

`pcs_pair(tabs, el, cells, carry)` (`guests/lean_ethereum.py`) hints two elements of a claim into
`el[0]`, `el[1]`, takes their pieces (`pcs_element`) and writes three of the claim's cells and the
carry of the next pair. `pcs_odd_value(tabs, el_value, carry, at)` does the same for the last
element of a claim of an odd number of variables. `pcs_pack(lanes, cells, n_g)` writes each cell
of two lanes. On a memory image and the window table the relations of the first two are their meanings, both ways
(`pcs_pair_holds`, `pcs_odd_value_holds`), the cells as numbers of the elements'
pieces (`pNat`, `qNat`, `rNat`, `sNat`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-! ## `pcs_pair` -/

/-- **What `pcs_pair` establishes** of the elements `x`, `x'` at `el` and the carry `c` at `carry`:
the three cells from `cells[2]` are `c` joined by `x`'s piece `P`, `x`'s `Q` and `R`, `x`'s `S`
with `x'`'s `P` and `Q`, and the next carry is `x'`'s `R` and `S`. -/
def PairOut (rd : Reader) (el cells carry : E) (x x' c : E) : Prop :=
  LoadHolds rd el 0 x ∧ LoadHolds rd el 1 x' ∧ LoadHolds rd carry 0 c ∧
    LoadHolds rd cells 2 (c + word 0 1 * word (2 ^ 16 * pNat x) 0) ∧
    LoadHolds rd cells 3 (Sig.cellOf (qNat x) (rNat x)) ∧
    LoadHolds rd cells 4 (Sig.cellOf (sNat x + 2 ^ 16 * pNat x') (qNat x')) ∧
    LoadHolds rd carry 1 (Sig.cellOf (rNat x') (sNat x'))

/-- **`pcs_pair(tabs, el, cells, carry)`**: it returns nothing and lays out two elements. -/
def MeaningPcsPair (rd : Reader) : List E → List E → Prop
  | [_, el, cells, carry], rets => rets = [] ∧ ∃ x x' c, PairOut rd el cells carry x x' c
  | _, _ => False

/-- **`pcs_pair`'s core IR is its meaning**, on a memory image and the window table. -/
theorem pcs_pair_holds {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (el cells carry : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_pair» [tabs, el, cells, carry] rets ↔
      MeaningPcsPair rd [tabs, el, cells, carry] rets := by
  rw [rel_iff_fnSem (find% «pcs_pair»)]
  vc []
  simp only [pcs_element_holds hr ht, elementPieces_nat, MeaningPcsPair, PairOut]
  constructor
  · rintro ⟨x, hx, _, _, _, _, hp, x', hx', _, _, _, _, hp', c, hc, h2, h3, h4, h5, rfl⟩
    simp only [List.cons.injEq, and_true] at hp hp'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp'
    rw [word_pack] at h3 h5
    rw [word_add_disjoint _ (sNat_lt x), word_pack] at h4
    exact ⟨rfl, x, x', c, hx, hx', hc, h2, h3, h4, h5⟩
  · rintro ⟨rfl, x, x', c, hx, hx', hc, h2, h3, h4, h5⟩
    refine ⟨x, hx, _, _, _, _, rfl, x', hx', _, _, _, _, rfl, c, hc, h2, ?_, ?_, ?_, rfl⟩
    · rw [word_pack]
      exact h3
    · rw [word_add_disjoint _ (sNat_lt x), word_pack]
      exact h4
    · rw [word_pack]
      exact h5

/-! ## `pcs_odd_value` -/

/-- **What `pcs_odd_value` establishes** of the element `x` at `el` and the carry `c` at `carry`:
the three cells at `dst` are `c` joined by `x`'s piece `P`, `x`'s `Q` and `R`, and `x`'s `S`. -/
def OddValueOut (rd : Reader) (el carry dst : E) (x c : E) : Prop :=
  LoadHolds rd el 0 x ∧ LoadHolds rd carry 0 c ∧
    LoadHolds rd dst 0 (c + word 0 1 * word (2 ^ 16 * pNat x) 0) ∧
    LoadHolds rd dst 1 (Sig.cellOf (qNat x) (rNat x)) ∧ LoadHolds rd dst 2 (word (sNat x) 0)

/-- **`pcs_odd_value(tabs, el_value, carry, at)`**: it returns nothing and lays out the last
element. -/
def MeaningPcsOddValue (rd : Reader) : List E → List E → Prop
  | [_, el, carry, dst], rets => rets = [] ∧ ∃ x c, OddValueOut rd el carry dst x c
  | _, _ => False

/-- **`pcs_odd_value`'s core IR is its meaning**, on a memory image and the window table. -/
theorem pcs_odd_value_holds {rd : Reader} (hr : GrindImage rd) {tabs : E} (ht : WinTabs rd tabs)
    (el carry dst : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_odd_value» [tabs, el, carry, dst] rets ↔
      MeaningPcsOddValue rd [tabs, el, carry, dst] rets := by
  rw [rel_iff_fnSem (find% «pcs_odd_value»)]
  vc []
  simp only [pcs_element_holds hr ht, elementPieces_nat, MeaningPcsOddValue, OddValueOut]
  constructor
  · rintro ⟨x, hx, _, _, _, _, hp, c, hc, h0, h1, h2, rfl⟩
    simp only [List.cons.injEq, and_true] at hp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hp
    rw [word_pack] at h1
    exact ⟨rfl, x, c, hx, hc, h0, h1, h2⟩
  · rintro ⟨rfl, x, c, hx, hc, h0, h1, h2⟩
    refine ⟨x, hx, _, _, _, _, rfl, c, hc, h0, ?_, h2, rfl⟩
    rw [word_pack]
    exact h1

/-! ## `pcs_pack` -/

/-- Cell `i` of `cells` holds the lanes `2 i` and `2 i + 1` of `lanes`. -/
def PackAt (rd : Reader) (lanes cells : E) (i : ℕ) : Prop :=
  ∃ u v, LoadHolds rd lanes (2 * i) u ∧ LoadHolds rd lanes (2 * i + 1) v ∧
    LoadHolds rd cells i (u + word 0 1 * v)

/-- The body of `pcs_pack`'s loop at `x`. -/
def PackBody (rd : Reader) (lanes cells x : E) : Prop :=
  ∃ u, LoadHolds rd (lanes * (x * x)) 0 u ∧ ∃ v, LoadHolds rd (lanes * (x * x)) 1 v ∧
    LoadHolds rd (cells * x) 0 (u + word 0 1 * v)

end
end LeanVM.Guest.B1.Pcs
