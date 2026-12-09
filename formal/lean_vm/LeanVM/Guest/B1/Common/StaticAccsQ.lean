/-
  LeanVM.Guest.B1.Common.StaticAccsQ

  A flat run's token accesses read off its statements when its branches' arms are atoms touching no token.
-/

module

public import LeanVM.Guest.B1.Common.StaticAccs

/-!
# Token accesses of a flat run with quiet branches

A quiet atom (`aQuiet`: a plain atom other than a load, a copy or a `KECCAK`) accesses no token, defines none and
allocates nothing. A run of flat statements and branches whose arms are quiet atoms (`sFlatQ`) has the token
accesses and `HeapBuf`s of the same run with its branches' arms emptied (`emptyArms`), a flat run: `evAccs_flatQ`,
`allocDsts_flatQ`. `realize_replicate`: a run of call markers takes as many callees' accesses.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- An atom touching no token and placing nothing: a plain atom other than a load, a copy or a `KECCAK`. -/
def aQuiet : Atom → Bool
  | .load .. | .copy .. | .keccak .. => false
  | a => a.plain

/-- A quiet atom statement. -/
def sQuiet : Stmt → Bool
  | .atom a => aQuiet a
  | _ => false

/-- A flat statement, or a branch whose arms are quiet atoms. -/
def sFlatQ : Stmt → Bool
  | .ite _ z n => z.all sQuiet && n.all sQuiet
  | s => sFlat s

/-- A statement with its branch's arms emptied. -/
def emptyArms : Stmt → Stmt
  | .ite c _ _ => .ite c [] []
  | s => s

theorem sFlat_emptyArms : ∀ l : List Stmt, l.all sFlatQ = true → (l.map emptyArms).all sFlat = true
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.map_cons, List.all_cons, sFlat_emptyArms l h.2, Bool.and_true]
    cases s <;> first | rfl | exact h.1

theorem sItems_emptyArms (tkf : V → Bool) : ∀ (D : List V) (l : List Stmt),
    sItems tkf D (l.map emptyArms) = sItems tkf D l
  | _, [] => rfl
  | D, s :: l => by
    have e : sStmt tkf D (emptyArms s) = sStmt tkf D s := by cases s <;> rfl
    rw [List.map_cons, sItems, sItems, e, sItems_emptyArms tkf _ l]

theorem sAllocs_emptyArms : ∀ l : List Stmt, sAllocs (l.map emptyArms) = sAllocs l
  | [] => rfl
  | s :: l => by
    have ih := sAllocs_emptyArms l
    simp only [sAllocs, List.map_cons, List.filterMap_cons] at ih ⊢
    rw [ih]
    cases s <;> rfl

theorem aQuiet_plain : ∀ {a : Atom}, aQuiet a = true → a.plain = true := by
  intro a h
  cases a <;> first | exact h | simp [aQuiet] at h

variable {tk : FnId → V → Bool} {f : FnId} {σ : Val}

/-- **Quiet atoms' events access no token**, and define none. -/
theorem evAccs_quiet : ∀ (l : List Stmt), l.all sQuiet = true → ∀ (D : List V) (es : List Ev)
    (ks : List (List TokAcc)), evAccs tk f σ D (atomsOf l ++ es) ks = evAccs tk f σ D es ks
  | [], _, _, _, _ => rfl
  | .atom a :: l, h, D, es, ks => by
    simp only [List.all_cons, Bool.and_eq_true, sQuiet] at h
    have e1 : evAcc tk f σ D (.atom a) ks = ([], ks) := by
      cases a <;> first | rfl | simp [aQuiet] at h
    have e2 : evDefs (tk f) D (.atom a) = [] := by
      cases a <;> first | rfl | simp [aQuiet] at h
    rw [show atomsOf (.atom a :: l) ++ es = .atom a :: (atomsOf l ++ es) from rfl, evAccs, e1, e2,
      List.append_nil, List.nil_append]
    exact evAccs_quiet l h.2 D es ks
  | .ite .. :: _, h, _, _, _ | .call .. :: _, h, _, _, _ | .callIf .. :: _, h, _, _, _
  | .dispatch .. :: _, h, _, _, _ | .match_ .. :: _, h, _, _, _ | .ret .. :: _, h, _, _, _ => by
    simp [sQuiet] at h

/-- A branch over quiet arms accesses no token. -/
theorem evAccs_ite {c : V} {z n : List Stmt} (hz : z.all sQuiet = true) (hn : n.all sQuiet = true)
    (D : List V) (es : List Ev) (ks : List (List TokAcc)) :
    evAccs tk f σ D (flEvs σ (.ite c z n) ++ es) ks = evAccs tk f σ D es ks := by
  rw [flEvs, List.cons_append, evAccs]
  simp only [evAcc, evDefs, List.nil_append, List.append_nil]
  split
  · exact evAccs_quiet z hz D es ks
  · exact evAccs_quiet n hn D es ks

/-- Events agreeing in their accesses agree after any prefix. -/
theorem evAccs_append_congr {r1 r2 : List Ev}
    (h : ∀ D ks, evAccs tk f σ D r1 ks = evAccs tk f σ D r2 ks) :
    ∀ (pre : List Ev) (D : List V) (ks : List (List TokAcc)),
      evAccs tk f σ D (pre ++ r1) ks = evAccs tk f σ D (pre ++ r2) ks
  | [], D, ks => h D ks
  | e :: pre, D, ks => by
    rw [List.cons_append, List.cons_append, evAccs, evAccs, evAccs_append_congr h pre]

theorem evAccs_emptyArms : ∀ (l : List Stmt), l.all sFlatQ = true → ∀ (D : List V) (ks : List (List TokAcc)),
    evAccs tk f σ D (l.flatMap (flEvs σ)) ks = evAccs tk f σ D ((l.map emptyArms).flatMap (flEvs σ)) ks
  | [], _, _, _ => rfl
  | s :: l, h, D, ks => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := evAccs_emptyArms l h.2
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons]
    cases s with
    | ite c z n =>
      simp only [sFlatQ, Bool.and_eq_true] at h
      rw [evAccs_ite h.1.1 h.1.2, emptyArms, evAccs_ite (z := []) (n := []) rfl rfl]
      exact ih D ks
    | _ => exact evAccs_append_congr (fun D ks => ih D ks) _ D ks

/-- **`evAccs` of a flat run with quiet branches** is its static accesses evaluated. -/
theorem evAccs_flatQ (l : List Stmt) (D : List V) (ks : List (List TokAcc)) (h : l.all sFlatQ = true) :
    evAccs tk f σ D (l.flatMap (flEvs σ)) ks = realize σ (sItems (tk f) D l) ks := by
  rw [evAccs_emptyArms l h, evAccs_flat _ _ _ (sFlat_emptyArms l h), sItems_emptyArms]

/-- A branch over quiet arms allocates nothing. -/
theorem allocDsts_ite {c : V} {z n : List Stmt} (hz : z.all sQuiet = true) (hn : n.all sQuiet = true) :
    allocDsts (flEvs σ (.ite c z n)) = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun e he => ?_
  simp only [flEvs, List.mem_cons] at he
  rcases he with rfl | he
  · rfl
  · obtain ⟨s, hs, hse⟩ := List.mem_filterMap.mp he
    have hq : sQuiet s = true := by
      split at hs
      · exact List.all_eq_true.mp hz s hs
      · exact List.all_eq_true.mp hn s hs
    cases s with
    | atom a =>
      simp only [Option.some.injEq] at hse
      subst hse
      exact (atom_plain_parts σ a (aQuiet_plain hq)).1
    | _ => simp [sQuiet] at hq

theorem allocDsts_emptyArms : ∀ l : List Stmt, l.all sFlatQ = true →
    allocDsts (l.flatMap (flEvs σ)) = allocDsts ((l.map emptyArms).flatMap (flEvs σ))
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := allocDsts_emptyArms l h.2
    simp only [allocDsts, List.map_cons, List.flatMap_cons, List.filterMap_append] at ih ⊢
    rw [ih]
    congr 1
    cases s with
    | ite c z n =>
      simp only [sFlatQ, Bool.and_eq_true] at h
      exact (allocDsts_ite h.1.1 h.1.2).trans (allocDsts_ite (σ := σ) (c := c) (z := []) (n := []) rfl rfl).symm
    | _ => rfl

/-- **A flat run with quiet branches allocates** its atoms' `HeapBuf`s. -/
theorem allocDsts_flatQ {l : List Stmt} (h : l.all sFlatQ = true) : allocDsts (l.flatMap (flEvs σ)) = sAllocs l := by
  rw [allocDsts_emptyArms l h, allocDsts_flat (sFlat_emptyArms l h), sAllocs_emptyArms]

/-- `sItems` with each statement's tokens put before the earlier ones, so that they are read without unfolding a long
chain of appends. -/
def sItemsR (tkf : V → Bool) : List V → List Stmt → List SAcc
  | _, [] => []
  | D, s :: l => (sStmt tkf D s).1 ++ sItemsR tkf ((sStmt tkf D s).2 ++ D) l

theorem sStmt_congr (tkf : V → Bool) {D D' : List V} (h : ∀ x, x ∈ D ↔ x ∈ D') (s : Stmt) :
    sStmt tkf D s = sStmt tkf D' s := by
  cases s with
  | atom a => cases a <;> simp [sStmt, sAtom, evDefs, h]
  | _ => rfl

theorem sItems_eq_R (tkf : V → Bool) : ∀ (l : List Stmt) (D D' : List V), (∀ x, x ∈ D ↔ x ∈ D') →
    sItems tkf D l = sItemsR tkf D' l
  | [], _, _, _ => rfl
  | s :: l, D, D', h => by
    rw [sItems, sItemsR, sStmt_congr tkf h s]
    congr 1
    exact sItems_eq_R tkf l _ _ fun x => by simp only [List.mem_append, h x, or_comm]

/-- **A run of call markers** takes as many callees' accesses. -/
theorem realize_replicate (xs : List SAcc) : ∀ (a : ℕ) (ks : List (List TokAcc)),
    realize σ (List.replicate a .kid ++ xs) ks = (ks.take a).flatten ++ realize σ xs (ks.drop a)
  | 0, ks => by simp
  | a + 1, [] => by
    rw [List.replicate_succ, List.cons_append, realize, realize_replicate xs a []]
    simp
  | a + 1, k :: ks => by
    rw [List.replicate_succ, List.cons_append, realize, realize_replicate xs a ks]
    simp

end

end LeanVM.Guest.B1
