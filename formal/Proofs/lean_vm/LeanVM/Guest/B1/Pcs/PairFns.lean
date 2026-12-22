/-
  LeanVM.Guest.B1.Pcs.PairFns

  B1 for `pcs_pair`, `pcs_odd_value` and `pcs_pack`: a leanPCS claim's elements laid out in its
  cells, and lanes packed two a cell.
-/

module

public import LeanVM.Guest.B1.Pcs.ByteFns
public import LeanVM.Guest.B1.Pcs.ClaimDigits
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
of two lanes. On a memory image and the window table each relation is its meaning, both ways
(`pcs_pair_holds`, `pcs_odd_value_holds`, `pcs_pack_holds`), the cells as numbers of the elements'
pieces (`pNat`, `qNat`, `rNat`, `sNat`).
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Cells of pieces -/

/-- Two words of `K` as a cell: `a + Y_TOWER·b`. -/
theorem word_pack (a b : ℕ) : word a 0 + word 0 1 * word b 0 = Sig.cellOf a b := by
  rw [word_y, Sig.pack_y]

/-- A piece two bytes up joins a cell whose high lane holds two bytes. -/
theorem cellOf_add_piece {a b : ℕ} (p : ℕ) (hb : b < 2 ^ 16) :
    Sig.cellOf a b + word 0 1 * word (2 ^ 16 * p) 0 = Sig.cellOf a (b + 2 ^ 16 * p) := by
  rw [← word_pack, add_assoc, ← mul_add, word_add_disjoint p hb, word_pack]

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

theorem packBody_gen_pow (rd : Reader) (lanes cells : E) (i : ℕ) :
    PackBody rd lanes cells (gen ^ i) ↔ PackAt rd lanes cells i := by
  simp only [PackBody, PackAt, ← pow_add, ← two_mul, loadHolds_mul_gen_pow, Nat.add_zero]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, v, hu, hv, h⟩, fun ⟨u, v, hu, hv, h⟩ ↦ ⟨u, hu, v, hv, h⟩⟩

/-- `pcs_pack`'s loop, one step at depth `d + 1`. -/
theorem pack_loop_sound (rd : Reader) (N cells lanes : E) (d : ℕ) (x : E)
    (h : coreProgram.relN rd (d + 1) fn_idx% «pcs_pack_loop0» (x :: [N, cells, lanes]) []) :
    PackBody rd lanes cells x ∧ IsInK (x * gen + N) ∧
      (x * gen + N ≠ 0 →
        coreProgram.relN rd d fn_idx% «pcs_pack_loop0» (x * gen :: [N, cells, lanes]) []) := by
  revert h
  rw [relN_succ_iff_fnSem (find% «pcs_pack_loop0»)]
  vc [word_gen]
  simp only [and_true, PackBody]
  rintro ⟨u, hu, v, hv, hc, hK, hn⟩
  exact ⟨⟨u, hu, v, hv, hc⟩, hK, hn⟩

/-- `pcs_pack`'s loop, one step back. -/
theorem pack_loop_complete (rd : Reader) (N cells lanes : E) (x : E)
    (hB : PackBody rd lanes cells x) (hK : IsInK (x * gen + N))
    (hnext : x * gen + N ≠ 0 →
      coreProgram.Rel rd fn_idx% «pcs_pack_loop0» (x * gen :: [N, cells, lanes]) []) :
    coreProgram.Rel rd fn_idx% «pcs_pack_loop0» (x :: [N, cells, lanes]) [] := by
  rw [rel_iff_fnSem (find% «pcs_pack_loop0»)]
  vc [word_gen]
  simp only [and_true]
  obtain ⟨u, hu, v, hv, hc⟩ := hB
  exact ⟨u, hu, v, hv, hc, hK, hnext⟩

/-- **`pcs_pack(lanes, cells, n_g)`**: it returns nothing, `n_g` is `g^m` and each of the first `m`
cells holds two lanes. -/
def MeaningPcsPack (rd : Reader) : List E → List E → Prop
  | [lanes, cells, ng], rets => rets = [] ∧
      ∃ m < ordG, ng = gen ^ m ∧ ∀ i < m, PackAt rd lanes cells i
  | _, _ => False

/-- **`pcs_pack`'s core IR is its meaning.** -/
theorem pcs_pack_holds (rd : Reader) (lanes cells ng : E) (rets : List E) :
    coreProgram.Rel rd fn_idx% «pcs_pack» [lanes, cells, ng] rets ↔
      MeaningPcsPack rd [lanes, cells, ng] rets := by
  rw [rel_iff_fnSem (find% «pcs_pack»)]
  vc [word_one]
  rw [← and_assoc, guarded_loop_rel_iff (B := PackBody rd lanes cells)
    (pack_loop_sound rd ng cells lanes) (pack_loop_complete rd ng cells lanes), MeaningPcsPack]
  simp only [packBody_gen_pow]
  exact ⟨fun ⟨h, e⟩ ↦ ⟨e.symm, h⟩, fun ⟨e, h⟩ ↦ ⟨h, e.symm⟩⟩

end
end LeanVM.Guest.B1.Pcs
