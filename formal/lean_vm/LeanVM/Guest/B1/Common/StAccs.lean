/-
  LeanVM.Guest.B1.Common.StAccs

  The token accesses of a node of a straight-line body, read off its statements.
-/

module

public import LeanVM.Guest.Memory.RetokOwner
public import LeanVM.Guest.Memory.Straight

/-!
# Token accesses of a straight-line body

`Tree.accs` walks a node's events. On a straight-line body (atoms and calls, then a return) the events are the
statements', so the accesses are the statements' (`stAccs`: each token load's stores flag, pointer and offset, a slot
for each callee) with the valuation's addresses and the callees' accesses filled in (`expandAccs`):
`accs_straight`. A tree whose functions hold no token values makes no access (`accs_nil`).
-/

namespace LeanVM.Guest.Memory

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core

@[expose] public section

/-- A straight statement's token accesses from the defined tokens `D`: a token load's stores flag, pointer and
offset; `none` for the callee a call enters or a conditional call enters or skips. -/
def stAcc (tkf : V → Bool) (D : List V) : Stmt → List (Option (Bool × V × ℕ))
  | .atom (.load d p off) => if tkf d = true then [some (decide (d ∈ D), p, off)] else []
  | .call .. => [none]
  | .callIf .. => [none]
  | _ => []

/-- The token values a straight statement defines, those `D` defined before it. -/
def stDefs (tkf : V → Bool) (D : List V) : Stmt → List V
  | .atom a => evDefs tkf D (.atom a)
  | .call _ _ rets => rets.filter tkf
  | _ => []

/-- **A straight block's token accesses**, from the defined tokens `D`. -/
def stAccs (tkf : V → Bool) : List V → List Stmt → List (Option (Bool × V × ℕ))
  | _, [] => []
  | D, s :: ss => stAcc tkf D s ++ stAccs tkf (D ++ stDefs tkf D s) ss

/-- The accesses `stAccs` names at the valuation `σ`, each callee's slot its accesses `ks` in order. -/
def expandAccs (σ : Val) : List (Option (Bool × V × ℕ)) → List (List TokAcc) → List TokAcc
  | [], _ => []
  | some q :: xs, ks => (q.1, ldAddr σ q.2.1 q.2.2) :: expandAccs σ xs ks
  | none :: xs, [] => expandAccs σ xs []
  | none :: xs, k :: ks => k ++ expandAccs σ xs ks

variable {tk : FnId → V → Bool}

/-- **The accesses of a straight block's events** are its statements'. -/
theorem evAccs_straight (f : FnId) (σ : Val) : ∀ (pre : List Stmt) (D : List V) (ks : List (List TokAcc)),
    pre.all Stmt.straight = true →
      evAccs tk f σ D (pre.flatMap (slEvs σ)) ks = expandAccs σ (stAccs (tk f) D pre) ks
  | [], _, _, _ => by simp [evAccs, stAccs, expandAccs]
  | s :: pre, D, ks, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := evAccs_straight f σ pre
    rw [List.flatMap_cons, stAccs]
    match s, h.1 with
    | .atom a, _ =>
      rw [show slEvs σ (.atom a) ++ pre.flatMap (slEvs σ) = .atom a :: pre.flatMap (slEvs σ) from rfl, evAccs]
      cases a with
      | load d p off =>
        cases hd : tk f d
        · simp only [evAcc, stAcc, hd, Bool.false_eq_true, ↓reduceIte, List.nil_append, stDefs]
          exact ih _ ks h.2
        · simp only [evAcc, stAcc, hd, ↓reduceIte, List.cons_append, List.nil_append, expandAccs, stDefs]
          rw [ih _ ks h.2]
      | _ => exact ih _ ks h.2
    | .call g args rets, _ =>
      rw [show slEvs σ (.call g args rets) ++ pre.flatMap (slEvs σ) = .call g args rets :: pre.flatMap (slEvs σ)
        from rfl, evAccs]
      cases ks with
      | nil =>
        simp only [evAcc, List.nil_append, stAcc, stDefs, evDefs, List.singleton_append, expandAccs]
        exact ih _ [] h.2
      | cons k ks =>
        simp only [evAcc, stAcc, stDefs, evDefs, List.singleton_append, expandAccs]
        rw [ih _ ks h.2]
    | .callIf c g args, _ =>
      rw [show slEvs σ (.callIf c g args) ++ pre.flatMap (slEvs σ) =
        .inK c :: (if σ c = 0 then Ev.skip g args else .call g args []) :: pre.flatMap (slEvs σ) from rfl,
        evAccs, evAccs]
      have hD : D ++ evDefs (tk f) D (.inK c) ++
          evDefs (tk f) (D ++ evDefs (tk f) D (.inK c)) (if σ c = 0 then Ev.skip g args else .call g args []) =
          D ++ stDefs (tk f) D (.callIf c g args) := by
        split <;> simp [evDefs, stDefs]
      cases ks with
      | nil =>
        have e : ∀ e : Ev, (e = .skip g args ∨ e = .call g args []) →
            evAcc tk f σ (D ++ evDefs (tk f) D (.inK c)) e (evAcc tk f σ D (.inK c) []).2 = ([], []) := by
          rintro e (rfl | rfl) <;> rfl
        rw [e _ (by split <;> simp), hD]
        simp only [evAcc, List.nil_append, stAcc, List.singleton_append, expandAccs]
        exact ih _ [] h.2
      | cons k ks =>
        have e : ∀ e : Ev, (e = .skip g args ∨ e = .call g args []) →
            evAcc tk f σ (D ++ evDefs (tk f) D (.inK c)) e (evAcc tk f σ D (.inK c) (k :: ks)).2 = (k, ks) := by
          rintro e (rfl | rfl) <;> rfl
        rw [e _ (by split <;> simp), hD]
        simp only [evAcc, List.nil_append, stAcc, List.singleton_append, expandAccs]
        rw [ih _ ks h.2]

/-- **A node of a straight-line body accesses its statements' tokens.** -/
theorem accs_straight {P : Core.Program} {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} {fn : Fn}
    {pre : List Stmt} {vs : List V} (hf : P.find? f = some fn) (hb : fn.body = pre ++ [.ret vs])
    (hs : pre.all Stmt.straight = true) :
    (Tree.node f σ bufs kids).accs P tk =
      expandAccs σ (stAccs (tk f) (fn.params.filter (tk f)) pre) (Tree.accsKids P tk kids) := by
  have hw : walk σ fn.body = .ret (pre.flatMap (slEvs σ)) vs := by rw [hb]; exact walk_straight σ vs pre hs
  rw [Tree.accs, events_node hf hw, hf]
  exact evAccs_straight f σ pre _ _ hs

/-- The accesses of events naming no token, the callees' none. -/
theorem evAccs_nil (f : FnId) (σ : Val) (htk : ∀ v, tk f v = false) : ∀ (es : List Ev) (D : List V)
    (ks : List (List TokAcc)), (∀ k ∈ ks, k = []) → evAccs tk f σ D es ks = []
  | [], _, _, _ => by rw [evAccs]
  | e :: es, D, ks, hk => by
    rw [evAccs]
    have h : (evAcc tk f σ D e ks).1 = [] ∧ ∀ k ∈ (evAcc tk f σ D e ks).2, k = [] := by
      cases e with
      | atom a =>
        cases a with
        | load d p off => simp only [evAcc, htk d, Bool.false_eq_true, ↓reduceIte, true_and]; exact hk
        | _ => exact ⟨rfl, hk⟩
      | inK c => exact ⟨rfl, hk⟩
      | call g args rets =>
        cases ks with
        | nil => exact ⟨rfl, hk⟩
        | cons k ks => exact ⟨hk k List.mem_cons_self, fun k' h => hk k' (List.mem_cons_of_mem _ h)⟩
      | skip g args =>
        cases ks with
        | nil => exact ⟨rfl, hk⟩
        | cons k ks => exact ⟨hk k List.mem_cons_self, fun k' h => hk k' (List.mem_cons_of_mem _ h)⟩
    rw [h.1, List.nil_append]
    exact evAccs_nil f σ htk es _ _ h.2

/-- **A tree whose functions hold no token values makes no access.** -/
theorem accs_nil {P : Core.Program} :
    ∀ (t : Tree), t.Every (fun f _ => ∀ v, tk f v = false) → t.accs P tk = [] := by
  refine Tree.rec_mem (fun f σ bufs kids ih => ?_) (fun f σ => fun _ => accs_phantom)
  intro h
  rw [Tree.every_node] at h
  have hk : ∀ ks : List Tree, (∀ k ∈ ks, k ∈ kids) → Tree.EveryKids (fun f _ => ∀ v, tk f v = false) ks →
      ∀ k ∈ Tree.accsKids P tk ks, k = [] := by
    intro ks
    induction ks with
    | nil => intro _ _ k hk; rw [Tree.accsKids] at hk; exact absurd hk List.not_mem_nil
    | cons k0 ks ihk =>
      intro hs he k hk
      rw [accsKids_cons] at hk
      rw [Tree.EveryKids] at he
      rcases List.mem_cons.mp hk with rfl | hk
      · exact ih k0 (hs k0 List.mem_cons_self) he.1
      · exact ihk (fun k' h => hs k' (List.mem_cons_of_mem _ h)) he.2 k hk
  rw [Tree.accs]
  exact evAccs_nil f σ h.1 _ _ _ (hk kids (fun _ h => h) h.2)

end

end LeanVM.Guest.Memory
