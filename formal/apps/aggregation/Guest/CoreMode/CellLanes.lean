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
(`ptrCellAt`, `retCellAt` at `laneCell L`) are `ptrCellB j`, `retCellB j`, and `honLS L S D j` at its view `D = FnV.of j`
gives `honB j` with the body's shape (`honB_of_honLS`).
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest LeanVM.Guest.Core
open LeanVM.Guest.Packed (lane lanesEq lanesEq_getD)

/-- A value's cell read from the lanes `L`. -/
@[expose] public def laneCell (L : ℕ) (v : V) : ℕ := lane L Bridge.cellBits v.idx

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

/-- **The pointers' and returned values' cells, from the lanes**, in one walk by the recursors (`cellPRK`). -/
theorem all_cellB_of_PR {j L : ℕ} {D : FnV} {body : List Stmt} (hD : FnV.of j = D)
    (h : lanesEq Bridge.cellBits D.locs L = true) (hk : stmtsAll (cellPRK (laneCell L) D) body = true) :
    (Bridge.stmtsOf body).all (ptrCellB j) = true ∧ (Bridge.stmtsOf body).all (retCellB j) = true := by
  rw [cellPRK_eq, stmtsAll_and, Bool.and_eq_true, stmtsAll_eq, stmtsAll_eq] at hk
  exact ⟨all_ptrCellB_of_P hD h hk.1, all_retCellB_of_P hD h hk.2⟩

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

/-- **The rest of a long body's frame check from the lanes**, its cells' bound by them (`lanes_lt`). -/
theorem honRest_of_LR {j L : ℕ} {D : FnV} {fn : Fn} (hD : FnV.of j = D)
    (h : lanesEq Bridge.cellBits D.locs L = true) (hr : honRestR (laneCell L) D j fn = true) : honRest j fn = true := by
  refine honRest_of_L hD h ?_
  rw [honRestAt, lanes_lt h, Bool.true_and]
  exact hr

/-- `honAt` but for its body's shape (`bodyCore`, which the route's own check decides), its selectors' check remembering
only the atoms using a selector of `S` (`keepIn`). -/
@[expose] noncomputable def honAtS (S : ℕ) (c : V → ℕ) (D : FnV) (j : ℕ) (fn : Fn) : Bool :=
  D.locs.all (fun c ↦ Nat.blt c (2 ^ Bridge.cellBits)) && stmtsAll (ptrCellAt c D) fn.body && paramsN fn.params 0 &&
    ((List.range fn.params.length).all fun k ↦ Nat.beq (c (V.n k)) (2 + k) && decide (2 + k < D.fs)) &&
    stmtsAll (retCellAt c D) fn.body && Nat.blt 0 j &&
    (selGoK (valCell c D) fn.params fn.body (keepIn S) [] fn.body || loopBC fn)

/-- **`honAtS` with its cells read from the lanes `L`**, which hold them, at the function's view `D` (`FnV.of`): one pass
over the cells, then each cell one shift. -/
@[expose] noncomputable def honLS (L S : ℕ) (D : FnV) (j : ℕ) (fn : Fn) : Bool :=
  lanesEq Bridge.cellBits D.locs L && honAtS S (laneCell L) D j fn

/-- **`honLS` for the kernel** (`honLS_of_K`): the cells' bound left to the lanes (`lanes_lt`), the pointers' and
returned values' cells in one walk by the recursors (`cellPRK`), the selectors' check by the recursors (`selGoF`) on raw
tests (`valCellK`). -/
@[expose] noncomputable def honLSK (L S : ℕ) (D : FnV) (j : ℕ) (fn : Fn) : Bool :=
  lanesEq Bridge.cellBits D.locs L && stmtsAll (cellPRK (laneCell L) D) fn.body && paramsN fn.params 0 &&
    ((List.range fn.params.length).all fun k ↦ Nat.beq (laneCell L (V.n k)) (2 + k) && decide (2 + k < D.fs)) &&
    Nat.blt 0 j && (selGoF (valCellK (laneCell L) D) fn.params fn.body (keepIn S) [] fn.body || loopBC fn)

theorem honLS_of_K {L S j : ℕ} {D : FnV} {fn : Fn} (h : honLSK L S D j fn = true) : honLS L S D j fn = true := by
  simp only [honLSK, cellPRK_eq, stmtsAll_and, valCellK_eq, ← selGoK_eq_F, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hl, hp, hr⟩, ha⟩, hk⟩, hj⟩, hs⟩ := h
  simp only [honLS, honAtS, hl, lanes_lt hl, hp, hr, ha, hk, hj, hs, Bool.and_self]

/-- **`honB` from the lanes and the body's shape**, the selectors' atoms kept by `S`. -/
theorem honB_of_honLS {j L S : ℕ} {D : FnV} {fn : Fn} (hD : FnV.of j = D) (hb : (bodyCore fn.body || loopBC fn) = true)
    (hK : honLSK L S D j fn = true) : honB j fn = true := by
  have h := honLS_of_K hK
  subst hD
  rw [honLS, Bool.and_eq_true] at h
  rw [honB, cellJ_of_lanes h.1]
  simp only [honAtS, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h.2
  simp only [honAt, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨h1, Bool.or_eq_true_iff.mp hb⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩,
    h7.imp_left (selGo_of_up (keepIn_sub S) _ [] [] fun _ h ↦ h)⟩

end

end LeanVM.Guest.CoreMode
