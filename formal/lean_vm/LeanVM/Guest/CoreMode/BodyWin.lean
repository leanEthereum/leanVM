/-
  LeanVM.Guest.CoreMode.BodyWin

  A long loop helper's checks of a window of its body, in one walk.
-/

module

public import LeanVM.Guest.CoreMode.RouteWin

/-!
# A window of a long body, one walk

A long loop helper's body windows each meet three checks over the same slice: the loop's (`winL`), the cells'
(`cellsB`) and the selectors' (`selGo`, `noRetTop`). `cellsWinL` walks the slice's statements once for the first two
(`stmtsAll_and`), and the selectors' check sits in the same kernel evaluation; `bodyWin_spec` gives each check back,
so the windows' chains (`LWins`, `BWins`, `SWins`) read them as before.
-/

namespace LeanVM.Guest.CoreMode

open LeanVM.Guest.Core

@[expose] public section

/-- **`cellsB` and `winL` in one walk** of a slice's statements. -/
noncomputable def cellsWinL (j : ℕ) (Cf : CFun) (l : List Stmt) (ml : List (ℕ × ℕ)) : Bool :=
  stmtsAll (fun s ↦ (ptrCellB j s && retCellB j s) && (isBW s && winP Cf s)) l && l.all topOk &&
    decide (matchLens l = ml)

end

public section

/-- A walk of two predicates is the two walks. -/
theorem stmtsAll_and (p q : Stmt → Bool) (l : List Stmt) :
    stmtsAll (fun s ↦ p s && q s) l = (stmtsAll p l && stmtsAll q l) := by
  simp only [stmtsAll_eq]
  generalize Bridge.stmtsOf l = L
  induction L with
  | nil => rfl
  | cons s ss ih => simp only [List.all_cons, ih]; cases p s <;> cases q s <;> simp

/-- **`cellsWinL`'s test of a statement**, one dispatch on it: its pointer's cell (`ptrCellAt`), its returned values'
(`retCellAt`), a statement of a window (`isBW`) meeting `winP` (`cellWinK_eq`). -/
@[expose] noncomputable def cellWinK (c : V → ℕ) (D : FnV) (Cf : CFun) : Stmt → Bool
  | .atom (.load _ p _) => valCell c D p
  | .atom (.hint h) => match hintHeap h with
    | some q => valCell c D q.1
    | none => true
  | .atom (.frameAddr ..) => false
  | .atom (.const ..) | .atom (.add ..) | .atom (.mul ..) | .atom (.copy ..) | .atom (.assertEq ..)
  | .atom (.assertNe ..) | .atom (.rangeCheck ..) | .atom (.assertInK ..) | .atom (.keccak ..) | .atom (.touch ..)
  | .ite .. | .match_ .. => true
  | .call g args _ => callChk Cf g args && (Cf.sigOf g).postPR.isEmpty && (Cf.sigOf g).postP.isEmpty &&
      (Cf.sigOf g).postQ.isEmpty && (Cf.sigOf g).postPR.all fun p ↦ runIn p.1 (Cf.sigOf g).postR
  | .callIf .. | .dispatch .. | .ret _ => false

theorem cellWinK_eq (c : V → ℕ) (D : FnV) (Cf : CFun) (s : Stmt) :
    cellWinK c D Cf s = ((ptrCellAt c D s && retCellAt c D s) && (isBW s && winP Cf s)) := by
  cases s with
  | atom a =>
    cases a with
    | hint h =>
      simp only [cellWinK, ptrCellAt, retCellAt, isBW, winP, calleePtrOk, ptrOf]
      cases hintHeap h <;> simp
    | _ => simp [cellWinK, ptrCellAt, retCellAt, isBW, winP, calleePtrOk, ptrOf]
  | call g args rets => simp [cellWinK, ptrCellAt, retCellAt, isBW, winP, calleePtrOk, Bool.and_assoc]
  | _ => simp [cellWinK, ptrCellAt, retCellAt, isBW, winP, calleePtrOk]

/-- `(l.lookup i).isNone`, by the recursor. -/
@[expose] noncomputable def lookupNoneK (l : List (ℕ × ℕ)) (i : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ Bool) true (fun p _ r ↦ Bool.rec r false (Nat.beq i p.1)) l

theorem lookupNoneK_eq (i : ℕ) : ∀ l : List (ℕ × ℕ), lookupNoneK l i = (l.lookup i).isNone
  | [] => rfl
  | (a, b) :: l => by
    show Bool.rec (motive := fun _ ↦ Bool) (lookupNoneK l i) false (Nat.beq i a) = _
    cases h : Nat.beq i a
    · have hne : (i == a) = false := by rw [beq_eq_false_iff_ne]; exact fun e ↦ by rw [e, Nat.beq_refl] at h; cases h
      simp only [List.lookup, hne, lookupNoneK_eq i l]
    · obtain rfl := Nat.eq_of_beq_eq_true h
      simp [List.lookup]

/-- `valCell` by the raw tests, the cell evaluated once (`valCellK_eq`). -/
@[expose] noncomputable def valCellK (c : V → ℕ) (D : FnV) (v : V) : Bool :=
  lookupNoneK D.ex v.idx && Nat.blt v.idx (Nat.pow 2 30) && Exec.natSeq (c v) fun x ↦ Nat.ble 2 x && Nat.blt x D.fs

theorem valCellK_eq (c : V → ℕ) (D : FnV) : valCellK c D = valCell c D := by
  have h1 : ∀ a b, Nat.blt a b = decide (a < b) := fun a b ↦ by rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  have h2 : ∀ a b, Nat.ble a b = decide (a ≤ b) := fun a b ↦ by rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  funext v
  simp only [valCellK, valCell, lookupNoneK_eq, Exec.natSeq_eq, Nat.pow_eq, h1, h2, Bool.and_assoc]

/-- **`cellWinK` by the recursors** (`cellWinKK_eq`): one dispatch on the statement and its atom. -/
@[expose] noncomputable def cellWinKK (c : V → ℕ) (D : FnV) (Cf : CFun) (s : Stmt) : Bool :=
  Stmt.casesOn (motive_1 := fun _ ↦ Bool) s
    (fun a ↦ Atom.casesOn (motive := fun _ ↦ Bool) a (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ p _ ↦ valCellK c D p) (fun _ _ ↦ true) (fun _ _ _ ↦ true) (fun _ _ _ _ _ ↦ true)
      (fun _ _ ↦ true) (fun _ _ _ _ ↦ true) (fun _ _ ↦ false)
      (fun h ↦ Option.rec (motive := fun _ ↦ Bool) true (fun q ↦ valCellK c D q.1) (hintHeap h)) (fun _ _ ↦ true))
    (fun _ _ _ ↦ true) (fun _ _ ↦ true)
    (fun g args _ ↦ callChk Cf g args && (Cf.sigOf g).postPR.isEmpty && (Cf.sigOf g).postP.isEmpty &&
      (Cf.sigOf g).postQ.isEmpty && (Cf.sigOf g).postPR.all fun p ↦ runIn p.1 (Cf.sigOf g).postR)
    (fun _ _ _ ↦ false) (fun _ _ _ _ ↦ false) (fun _ ↦ false)

theorem cellWinKK_eq (c : V → ℕ) (D : FnV) (Cf : CFun) : cellWinKK c D Cf = cellWinK c D Cf := by
  funext s
  cases s with
  | atom a =>
    cases a with
    | hint h => simp only [cellWinKK, cellWinK, valCellK_eq]; cases hintHeap h <;> rfl
    | _ => simp [cellWinKK, cellWinK, valCellK_eq]
  | _ => rfl

/-- A window statement (`cellWinK`) is no `ret` and no `dispatch`, nested ones included: the slice's top-level
statements are `topOk`. -/
theorem all_topOk_of_cellWinK {c : V → ℕ} {D : FnV} {Cf : CFun} {l : List Stmt}
    (h : stmtsAll (cellWinK c D Cf) l = true) : l.all topOk = true := by
  rw [stmtsAll_eq, List.all_eq_true] at h
  have hn : ∀ x, cellWinK c D Cf x = true → (!retS x && !isDsp x) = true := fun x hx ↦ by
    cases x <;> simp_all [cellWinK, retS, isDsp]
  refine List.all_eq_true.mpr fun s hs ↦ ?_
  have hsub : ∀ x ∈ Bridge.stmtsSub s, (!retS x && !isDsp x) = true := fun x hx ↦
    hn x (h x (Bridge.sub_stmtsOf (Bridge.mem_stmtsOf hs) hx))
  cases s with
  | ret => rfl
  | call => rfl
  | dispatch => rfl
  | _ => simpa only [topOk, subAll_eq, List.all_eq_true] using hsub

/-- `cellsWinL` with the cells `c` (`valCell_cellJ`), each statement's tests in one dispatch by the recursors
(`cellWinKK`), the top-level statements' shape that those tests imply left out (`all_topOk_of_cellWinK`), the
`match`es' lengths by the recursor (`matchLens_eqK`). -/
theorem cellsWinL_cell {j : ℕ} {c : V → ℕ} {D : FnV} (h : valCell (B2C.cellJ j) (FnV.of j) = valCell c D)
    (Cf : CFun) (l : List Stmt) (ml : List (ℕ × ℕ)) :
    cellsWinL j Cf l ml = (stmtsAll (cellWinKK c D Cf) l && decide (stmtsFold matchLenS l [] = ml)) := by
  rw [cellsWinL, ptrCellB, retCellB, ptrCellAt_congr h, retCellAt_congr h,
    show (fun s ↦ (ptrCellAt c D s && retCellAt c D s) && (isBW s && winP Cf s)) = cellWinK c D Cf
      from funext fun s ↦ (cellWinK_eq c D Cf s).symm, cellWinKK_eq, matchLens_eqK]
  cases hs : stmtsAll (cellWinK c D Cf) l
  · rfl
  · rw [all_topOk_of_cellWinK hs]; rfl

/-- `cellsB` with the cells `c` (`valCell_cellJ`). -/
theorem cellsB_cell {j : ℕ} {c : V → ℕ} {D : FnV} (h : valCell (B2C.cellJ j) (FnV.of j) = valCell c D)
    (l : List Stmt) : cellsB j l = (stmtsAll (fun s ↦ ptrCellAt c D s && retCellAt c D s) l && l.all topOk) := by
  rw [cellsB, ptrCellB, retCellB, ptrCellAt_congr h, retCellAt_congr h]

/-- **A body window's checks**, from its one evaluation: the selectors' `s`, the loop's and the cells'. -/
theorem bodyWin_spec {s : Bool} {j : ℕ} {Cf : CFun} {l : List Stmt} {ml : List (ℕ × ℕ)}
    (h : (s && cellsWinL j Cf l ml) = true) : s = true ∧ winL Cf l ml = true ∧ cellsB j l = true := by
  rw [cellsWinL, stmtsAll_and] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hs, ⟨⟨hc, hw⟩, ht⟩, hm⟩ := h
  refine ⟨hs, ?_, ?_⟩
  · rw [winL, hw, ht, hm]; rfl
  · rw [cellsB, hc, ht]; rfl

end

end LeanVM.Guest.CoreMode
