/-
  LeanVM.Guest.B1.Common.StaticAccs

  A node's token accesses along a flat run, read off its statements: each token load's whether it stores, pointer
  and offset, and its callees' accesses at their calls.
-/

module

public import LeanVM.Guest.Memory.RetokOwner
public import LeanVM.Guest.B1.Tables.FlatAt

/-!
# Token accesses of a flat run

A flat run (`sFlat`: atoms, calls, `callIf`s, dispatches and branches with empty arms) has events that read the
valuation only at the addresses of its loads. `sItems tkf D l`: its token loads in order, each with whether it
stores (its value defined before it, from `D` on), and a marker at each call. `evAccs_flat`: `evAccs` of its events
is `sItems` with the addresses evaluated and the callees' accesses at the markers (`realize`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory

@[expose] public section

/-- A token access of a run, statically: a token load (whether it stores, its value, pointer and offset), or a
callee's accesses. -/
inductive SAcc where
  | ld (st : Bool) (d p : V) (off : ℕ)
  | kid
deriving DecidableEq

/-- A statement whose events read the valuation only at its loads' addresses and a `callIf`'s guard. -/
def sFlat : Stmt → Bool
  | .atom _ | .call .. | .callIf .. | .dispatch .. => true
  | .ite _ z n => z.isEmpty && n.isEmpty
  | _ => false

/-- An atom's token load, from the tokens `D` defined before it. -/
def sAtom (tkf : V → Bool) (D : List V) : Atom → List SAcc
  | .load d p off => if tkf d = true then [.ld (decide (d ∈ D)) d p off] else []
  | _ => []

/-- A flat statement's static accesses and the tokens it defines. -/
def sStmt (tkf : V → Bool) (D : List V) : Stmt → List SAcc × List V
  | .atom a => (sAtom tkf D a, evDefs tkf D (.atom a))
  | .call _ _ rets => ([.kid], rets.filter tkf)
  | .callIf .. => ([.kid], [])
  | .dispatch _ _ _ rets => ([.kid], rets.filter tkf)
  | _ => ([], [])

/-- **A flat run's static accesses**, from the tokens `D` defined before it. -/
def sItems (tkf : V → Bool) : List V → List Stmt → List SAcc
  | _, [] => []
  | D, s :: l => (sStmt tkf D s).1 ++ sItems tkf (D ++ (sStmt tkf D s).2) l

/-- Static accesses evaluated at `σ`, the callees' accesses `ks` at the markers. -/
def realize (σ : Val) : List SAcc → List (List TokAcc) → List TokAcc
  | [], _ => []
  | .ld st _ p off :: xs, ks => (st, ldAddr σ p off) :: realize σ xs ks
  | .kid :: xs, [] => realize σ xs []
  | .kid :: xs, k :: ks => k ++ realize σ xs ks

variable {tk : FnId → V → Bool} {f : FnId} {σ : Val}

theorem realize_nil_ks_of (ks : List (List TokAcc)) : ∀ xs : List SAcc, (∀ x ∈ xs, x ≠ .kid) →
    ∀ ys, realize σ (xs ++ ys) ks = realize σ xs [] ++ realize σ ys ks
  | [], _, _ => by simp [realize]
  | .ld st d p off :: xs, h, ys => by
    simp only [List.cons_append, realize, List.cons_append]
    rw [realize_nil_ks_of ks xs (fun x hx => h x (List.mem_cons_of_mem _ hx)) ys]
  | .kid :: _, h, _ => absurd rfl (h _ List.mem_cons_self)

theorem sAtom_noKid (tkf : V → Bool) (D : List V) (a : Atom) : ∀ x ∈ sAtom tkf D a, x ≠ .kid := by
  cases a <;> simp only [sAtom] <;> (try split) <;> simp

/-- **`evAccs` of a flat run** is its static accesses evaluated. -/
theorem evAccs_flat : ∀ (l : List Stmt) (D : List V) (ks : List (List TokAcc)), l.all sFlat = true →
    evAccs tk f σ D (l.flatMap (flEvs σ)) ks = realize σ (sItems (tk f) D l) ks
  | [], _, _, _ => by simp [evAccs, sItems, realize]
  | s :: l, D, ks, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := evAccs_flat l
    rw [List.flatMap_cons, sItems]
    cases s with
    | atom a =>
      have he : flEvs σ (.atom a) = [.atom a] := rfl
      rw [he, List.singleton_append, evAccs]
      have hk : (evAcc tk f σ D (.atom a) ks).2 = ks := by
        cases a <;> simp only [evAcc]
      have h1 : (evAcc tk f σ D (.atom a) ks).1 = realize σ (sAtom (tk f) D a) [] := by
        cases a
        case load d p off => simp only [evAcc, sAtom]; split <;> simp [realize]
        all_goals rfl
      rw [hk, h1, ih _ _ h.2]
      simp only [sStmt]
      rw [realize_nil_ks_of ks _ (sAtom_noKid _ _ a)]
    | call g args rets =>
      have he : flEvs σ (.call g args rets) = [.call g args rets] := rfl
      rw [he, List.singleton_append, evAccs]
      cases ks with
      | nil => simp only [evAcc, sStmt, List.singleton_append, realize, List.nil_append]; rw [ih _ _ h.2]; rfl
      | cons k ks => simp only [evAcc, sStmt, List.singleton_append, realize]; rw [ih _ _ h.2]; rfl
    | callIf c g args =>
      have he : flEvs σ (.callIf c g args) = [.inK c, if σ c = 0 then .skip g args else .call g args []] := rfl
      rw [he, List.cons_append, List.singleton_append, evAccs, evAccs]
      have hd : evDefs (tk f) (D ++ evDefs (tk f) D (.inK c)) (if σ c = 0 then .skip g args else .call g args []) =
          [] := by split <;> simp [evDefs]
      have hd0 : evDefs (tk f) D (.inK c) = [] := rfl
      rw [hd, hd0]
      by_cases hc : σ c = 0 <;> simp only [hc, ↓reduceIte] <;> cases ks <;>
        simp only [evAcc, sStmt, List.singleton_append, realize, List.nil_append, List.append_nil] <;>
        rw [ih _ _ h.2]
    | dispatch x gs args rets =>
      have he : flEvs σ (.dispatch x gs args rets) = [.call (gs.getD (logG (σ x)) 0) args rets] := rfl
      rw [he, List.singleton_append, evAccs]
      cases ks with
      | nil => simp only [evAcc, sStmt, evDefs, List.singleton_append, realize, List.nil_append]; rw [ih _ _ h.2]
      | cons k ks => simp only [evAcc, sStmt, evDefs, List.singleton_append, realize]; rw [ih _ _ h.2]
    | ite c z n =>
      simp only [sFlat, Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨⟨rfl, rfl⟩, h2⟩ := h
      have he : flEvs σ (.ite c [] []) = [.inK c] := by simp [flEvs, atomsOf]
      rw [he, List.singleton_append, evAccs]
      simp only [evAcc, sStmt, evDefs, List.nil_append, List.append_nil]
      exact ih _ _ h2
    | match_ x arms => simp [sFlat] at h
    | ret vs => simp [sFlat] at h

/-- **An atom event of a flat run is one of its atom statements.** -/
theorem atom_mem_flat : ∀ {l : List Stmt}, l.all sFlat = true → ∀ {a : Atom},
    Ev.atom a ∈ l.flatMap (flEvs σ) → Stmt.atom a ∈ l
  | [], _, _, h => by simp at h
  | s :: l, hl, a, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [List.flatMap_cons, List.mem_append] at h
    rcases h with h | h
    · cases s with
      | atom b =>
        have : Ev.atom a ∈ [Ev.atom b] := h
        simp only [List.mem_singleton, Ev.atom.injEq] at this
        exact this ▸ List.mem_cons_self
      | call => simp [flEvs, Main.slEvs] at h
      | callIf c g args =>
        simp only [flEvs, Main.slEvs, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | h
        · cases h
        · split at h <;> cases h
      | dispatch => simp [flEvs] at h
      | ite c z n =>
        simp only [sFlat, Bool.and_eq_true, List.isEmpty_iff] at hl
        obtain ⟨⟨rfl, rfl⟩, -⟩ := hl
        simp [flEvs, atomsOf] at h
      | match_ => simp [sFlat] at hl
      | ret => simp [sFlat] at hl
    · exact List.mem_cons_of_mem _ (atom_mem_flat hl.2 h)

/-- A flat run's `HeapBuf` pointers. -/
def sAllocs (l : List Stmt) : List V :=
  l.filterMap fun s => match s with
    | .atom a => (Ev.atom a).allocDst?
    | _ => none

/-- **A flat run's `HeapBuf` pointers** are its allocations'. -/
theorem allocDsts_flat : ∀ {l : List Stmt}, l.all sFlat = true → allocDsts (l.flatMap (flEvs σ)) = sAllocs l
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := allocDsts_flat h.2
    simp only [allocDsts] at ih ⊢
    rw [List.flatMap_cons, List.filterMap_append, ih]
    simp only [sAllocs, List.filterMap_cons]
    cases s with
    | atom a =>
      show List.filterMap Ev.allocDst? [Ev.atom a] ++ _ = _
      cases ha : (Ev.atom a).allocDst? <;> simp [ha]
    | call => rfl
    | callIf c g args => simp only [flEvs, Main.slEvs]; split <;> rfl
    | dispatch => rfl
    | ite c z n =>
      simp only [sFlat, Bool.and_eq_true, List.isEmpty_iff] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      simp [flEvs, atomsOf, Ev.allocDst?]
    | match_ => simp [sFlat] at h
    | ret => simp [sFlat] at h

/-- **A node's accesses** along its walk. -/
theorem accs_node {P : Core.Program} {bufs : List ℕ} {kids : List Tree} {fn : Fn} {es : List Ev} {vs : List V}
    (hf : P.find? f = some fn) (hw : walk σ fn.body = .ret es vs) :
    (Tree.node f σ bufs kids).accs P tk = evAccs tk f σ (fn.params.filter (tk f)) es (Tree.accsKids P tk kids) := by
  rw [Tree.accs, events_node hf hw, hf]
  rfl

end

end LeanVM.Guest.B1
