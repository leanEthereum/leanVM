/-
  Guest.CoreMode.CellLanes

  A function's values' cells (`BytecodeLevel.cellJ`) as a lane vector the generator writes, checked against the certificate's
  cells in one streamed pass (`Packed.lanesEq`): a pointer's or a returned value's cell is then one shift of a literal.
-/

module

public import Guest.CoreMode.Route
public import Guest.Packed.Lanes

/-!
# The cells as lanes

Where `L` holds the certificate's cells in lanes of `Bridge.cellBits` (`lanesEq`), `BytecodeLevel.cellJ j` is `L`'s lane at the
value's number (`cellJ_of_lanes`), so the pointers' and returned values' checks with the cells read from `L`
(`ptrCellAt`, `retCellAt` at `laneCell L`) are `ptrCellB j`, `retCellB j`, and `honL L D j` at its view `D = FnV.of j` gives
`honB j` (`honB_of_honL`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Packed (lane lanesEq lanesEq_getD)

/-- A value's cell read from the lanes `L`. -/
@[expose] public def laneCell (L : ℕ) (v : V) : ℕ := lane L Bridge.cellBits v.idx

/-- **`honB` with its cells read from the lanes `L`**, which hold them, at the function's view `D` (`FnV.of`): one pass
over the cells, then each cell one shift. -/
@[expose] public noncomputable def honL (L : ℕ) (D : FnV) (j : ℕ) (fn : Fn) : Bool :=
  lanesEq Bridge.cellBits D.locs L && honAt (laneCell L) D j fn

public section

theorem cellJ_of_lanes {j L : ℕ} (h : lanesEq Bridge.cellBits (certOf j).locs L = true) :
    BytecodeLevel.cellJ j = laneCell L :=
  funext fun v ↦ lanesEq_getD h v.idx

/-- **The pointers' cells, from the lanes** `L`, which hold them, at the function's view `D`. -/
theorem all_ptrCellB_of_P {j L : ℕ} {D : FnV} {l : List Stmt} (hD : FnV.of j = D)
    (h : lanesEq Bridge.cellBits D.locs L = true) (hl : l.all (ptrCellAt (laneCell L) D) = true) :
    l.all (ptrCellB j) = true := by
  subst hD
  rw [ptrCellB, cellJ_of_lanes h]
  exact hl

/-- **The returned values' cells, from the lanes.** -/
theorem all_retCellB_of_P {j L : ℕ} {D : FnV} {l : List Stmt} (hD : FnV.of j = D)
    (h : lanesEq Bridge.cellBits D.locs L = true) (hl : l.all (retCellAt (laneCell L) D) = true) :
    l.all (retCellB j) = true := by
  subst hD
  rw [retCellB, cellJ_of_lanes h]
  exact hl

/-- **The selectors' check from the lanes**, remembering only the atoms using a selector of `S` (`keepIn`). -/
theorem selGo_of_keepL {j L : ℕ} {D : FnV} {ps : List V} {B : List Stmt} (S : ℕ) (hD : FnV.of j = D)
    (h : lanesEq Bridge.cellBits D.locs L = true)
    (hl : selGoK (valCell (laneCell L) D) ps B (keepIn S) [] B = true) : selGo j ps B [] B = true := by
  subst hD
  show selGoK (valCell (BytecodeLevel.cellJ j) (FnV.of j)) ps B List.cons [] B = true
  rw [cellJ_of_lanes h]
  exact selGo_of_up (keepIn_sub S) B [] [] (fun _ h ↦ h) hl

/-- **The rest of a long body's frame check from the lanes.** -/
theorem honRest_of_L {j L : ℕ} {D : FnV} {fn : Fn} (hD : FnV.of j = D)
    (h : lanesEq Bridge.cellBits D.locs L = true) (hr : honRestAt (laneCell L) D j fn = true) : honRest j fn = true := by
  subst hD
  rw [honRest, cellJ_of_lanes h]
  exact hr

/-- Lanes of `w` bits hold numbers below `2 ^ w`. -/
theorem lanes_lt {w : ℕ} : ∀ {cs : List ℕ} {L : ℕ}, lanesEq w cs L = true → cs.all (fun c ↦ Nat.blt c (2 ^ w)) = true
  | [], _, _ => rfl
  | c :: cs, L, h => by
    change (Nat.beq (Nat.mod L (Nat.pow 2 w)) c && lanesEq w cs (Nat.div L (Nat.pow 2 w))) = true at h
    rw [Bool.and_eq_true] at h
    rw [List.all_cons, lanes_lt h.2, Bool.and_true, Nat.blt_eq, ← Nat.eq_of_beq_eq_true h.1]
    exact Nat.mod_lt _ (Nat.two_pow_pos w)

/-- `honRestAt` but for its cells' bound, which lanes holding them give (`honRest_of_LR`). -/
@[expose] def honRestR (c : V → ℕ) (D : FnV) (j : ℕ) (fn : Fn) : Bool :=
  paramsN fn.params 0 && ((List.range fn.params.length).all fun k ↦ Nat.beq (c (V.n k)) (2 + k) && decide (2 + k < D.fs)) &&
    Nat.blt 0 j

/-- **The rest of a long body's frame check from the lanes**, its cells' bound by them (`lanes_lt`). -/
theorem honRest_of_LR {j L : ℕ} {D : FnV} {fn : Fn} (hD : FnV.of j = D)
    (h : lanesEq Bridge.cellBits D.locs L = true) (hr : honRestR (laneCell L) D j fn = true) : honRest j fn = true := by
  refine honRest_of_L hD h ?_
  rw [honRestAt, lanes_lt h, Bool.true_and]
  exact hr

/-- **`honB` from the lanes**: its cells read from `L`, which hold them, at its view `D`. -/
theorem honB_of_honL {j L : ℕ} {D : FnV} {fn : Fn} (hD : FnV.of j = D) (h : honL L D j fn = true) :
    honB j fn = true := by
  subst hD
  rw [honL, Bool.and_eq_true] at h
  rw [honB, cellJ_of_lanes h.1]
  exact h.2

end

end LeanVM.Guest.CoreMode
