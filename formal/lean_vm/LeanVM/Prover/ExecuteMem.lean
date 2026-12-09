module

public import Common.FieldLaws
public import Statement.Prover.Execute

/-!
# The executor's memory only grows

`Mem.Le m m'`: every written cell of `m` holds its value in `m'`, `used` grows and every link is
kept. `Mem.WF`: a class a cell is in has a value slot, and a cell in use lies below `used`. Every
successful `put`, `putRun`, `ensure` and `link` (of two unwritten cells) is monotone and keeps
`WF`; `put c v` writes `v` at `c`, and `link a b` records `(a, b)`.
-/

namespace LeanVM.Prover.Exec

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## `Except` -/

theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    x >>= f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => exact ⟨fun h ↦ (by cases h), fun ⟨_, h, _⟩ ↦ (by cases h)⟩
  | ok a => exact ⟨fun h ↦ ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ ↦ by cases h; exact h'⟩

@[simp] theorem pure_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b :=
  ⟨fun h ↦ Except.ok.inj h, fun h ↦ h ▸ rfl⟩

@[simp] theorem throw_ok {ε α : Type} {e : ε} {b : α} : (throw e : Except ε α) = .ok b ↔ False :=
  ⟨fun h ↦ (by cases h), False.elim⟩

theorem mapError_ok {ε ε' α : Type} {f : ε → ε'} {x : Except ε α} {a : α} :
    x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-! ## Cells -/

/-- The cell at `c`, `free` past the array. -/
def Mem.cellOf (m : Mem) (c : ℕ) : Cell := m.cells[c]?.getD .free

/-- A cell's value given the classes' values. -/
def cval (vals : Array (Option E)) : Cell → Option E
  | .lit v => some v
  | .cls k => (vals[k]?).join
  | .free => none

/-- The token a cell's class holds, given the classes' tags. -/
def ctok (tags : Array (Option ℕ)) : Cell → Option ℕ
  | .cls k => (tags[k]?).join
  | _ => none

theorem Mem.tokenOf_eq (m : Mem) (d : ℕ) : m.tokenOf d = ctok m.tags (m.cellOf d) := by
  unfold Mem.tokenOf Mem.cellOf
  cases m.cells[d]? with
  | none => rfl
  | some x => cases x <;> rfl

theorem Mem.get_eq (m : Mem) (c : ℕ) : m.get c = cval m.vals (m.cellOf c) := by
  unfold Mem.get Mem.cellOf
  cases m.cells[c]? with
  | none => rfl
  | some x => cases x <;> rfl

/-- `m'` extends `m`: its written cells, `used`, its links, and its token cells. -/
structure Mem.Le (m m' : Mem) : Prop where
  get : ∀ c v, m.get c = some v → m'.get c = some v
  used : m.used ≤ m'.used
  links : ∀ p, p ∈ m.links → p ∈ m'.links
  tok : ∀ c j, m.tokenOf c = some j → m'.tokenOf c = some j

instance : LE Mem := ⟨Mem.Le⟩

theorem Mem.le_refl (m : Mem) : m ≤ m := ⟨fun _ _ h ↦ h, le_rfl, fun _ h ↦ h, fun _ _ h ↦ h⟩

theorem Mem.le_trans {a b c : Mem} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  ⟨fun x v h ↦ h2.get x v (h1.get x v h), h1.used.trans h2.used,
    fun p h ↦ h2.links p (h1.links p h), fun x j h ↦ h2.tok x j (h1.tok x j h)⟩

/-- The memory is well formed. -/
structure Mem.WF (m : Mem) : Prop where
  cls : ∀ c k, m.cellOf c = .cls k → k < m.vals.size
  used : ∀ c, m.cellOf c ≠ .free → c < m.used

theorem Mem.WF.get_lt {m : Mem} (hm : m.WF) {c : ℕ} {v : E} (h : m.get c = some v) :
    c < m.used := by
  refine hm.used c fun hc ↦ ?_
  rw [Mem.get_eq, hc] at h
  simp [cval] at h

/-- A step that keeps every written cell's value, `used`, the links and the token cells. -/
theorem Mem.le_of {m m' : Mem}
    (hc : ∀ c v, cval m.vals (m.cellOf c) = some v → cval m'.vals (m'.cellOf c) = some v)
    (hu : m.used ≤ m'.used) (hl : ∀ p, p ∈ m.links → p ∈ m'.links)
    (ht : ∀ c j, ctok m.tags (m.cellOf c) = some j → ctok m'.tags (m'.cellOf c) = some j) :
    m ≤ m' :=
  ⟨fun c v h ↦ by rw [Mem.get_eq] at h ⊢; exact hc c v h, hu, hl,
    fun c j h ↦ by rw [Mem.tokenOf_eq] at h ⊢; exact ht c j h⟩

/-! ## `ensure` -/

@[simp] theorem Mem.ensure_cells (m : Mem) (c : ℕ) : (m.ensure c).cells = m.cells := rfl
@[simp] theorem Mem.ensure_vals (m : Mem) (c : ℕ) : (m.ensure c).vals = m.vals := rfl
@[simp] theorem Mem.ensure_links (m : Mem) (c : ℕ) : (m.ensure c).links = m.links := rfl
@[simp] theorem Mem.ensure_used (m : Mem) (c : ℕ) : (m.ensure c).used = max m.used (c + 1) := rfl
@[simp] theorem Mem.ensure_cellOf (m : Mem) (c c' : ℕ) : (m.ensure c).cellOf c' = m.cellOf c' := rfl

theorem Mem.le_ensure (m : Mem) (c : ℕ) : m ≤ m.ensure c :=
  Mem.le_of (fun _ _ h ↦ h) (by simp) (fun _ h ↦ h) (fun _ _ h ↦ h)

theorem Mem.WF.ensure {m : Mem} (hm : m.WF) (c : ℕ) : (m.ensure c).WF :=
  ⟨fun c' k h ↦ hm.cls c' k h, fun c' h ↦ by
    have := hm.used c' h; simp only [Mem.ensure_used]; omega⟩

theorem Mem.foldl_ensure (l : List ℕ) (m : Mem) (hm : m.WF) :
    m ≤ l.foldl Mem.ensure m ∧ (l.foldl Mem.ensure m).WF := by
  induction l generalizing m with
  | nil => exact ⟨Mem.le_refl m, hm⟩
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih (m.ensure c) (hm.ensure c)
    exact ⟨Mem.le_trans (Mem.le_ensure m c) h1, h2⟩

/-! ## `setCell` -/

theorem Mem.setCell_eq (m : Mem) (c : ℕ) (x : Cell) : m.setCell c x =
    ⟨(if c < m.cells.size then m.cells
      else m.cells ++ Array.replicate (max (c + 1) (2 * m.cells.size) - m.cells.size) .free).set! c x,
      m.vals, m.members, m.links, m.used, m.tags⟩ := by
  cases m; rfl

theorem Mem.cellOf_setCell (m : Mem) (c c' : ℕ) (x : Cell) :
    (m.setCell c x).cellOf c' = if c' = c then x else m.cellOf c' := by
  rw [Mem.setCell_eq]
  unfold Mem.cellOf
  dsimp only
  generalize hA : (if c < m.cells.size then m.cells
    else m.cells ++ Array.replicate (max (c + 1) (2 * m.cells.size) - m.cells.size) Cell.free) = A
  have hc : c < A.size := by
    subst hA; split_ifs with h
    · exact h
    · simp only [Array.size_append, Array.size_replicate]; omega
  have hA' : ∀ c' : ℕ, A[c']?.getD Cell.free = m.cells[c']?.getD Cell.free := by
    intro c'; subst hA; split_ifs with h
    · rfl
    · simp only [Array.getElem?_append, Array.getElem?_replicate]
      split_ifs with h1 h2
      · rfl
      · rw [Array.getElem?_eq_none (by omega)]; rfl
      · rw [Array.getElem?_eq_none (by omega)]
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases h : c' = c
  · subst h; simp [hc]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, hA']

@[simp] theorem Mem.setCell_vals (m : Mem) (c : ℕ) (x : Cell) : (m.setCell c x).vals = m.vals := by
  cases m; rfl
@[simp] theorem Mem.setCell_links (m : Mem) (c : ℕ) (x : Cell) :
    (m.setCell c x).links = m.links := by
  cases m; rfl
@[simp] theorem Mem.setCell_used (m : Mem) (c : ℕ) (x : Cell) : (m.setCell c x).used = m.used := by
  cases m; rfl
@[simp] theorem Mem.setCell_tags (m : Mem) (c : ℕ) (x : Cell) : (m.setCell c x).tags = m.tags := by
  cases m; rfl

/-- Setting an unwritten cell holding no token is monotone. -/
theorem Mem.le_setCell {m : Mem} {c : ℕ} (x : Cell) (hc : m.get c = none)
    (ht : m.tokenOf c = none) : m ≤ m.setCell c x := by
  refine Mem.le_of (fun c' v h ↦ ?_) (by simp) (fun _ h ↦ by simpa using h) (fun c' j h ↦ ?_)
  · rw [Mem.cellOf_setCell, Mem.setCell_vals]
    by_cases h' : c' = c
    · subst h'; rw [Mem.get_eq, h] at hc; simp at hc
    · rw [ite_eq_right h']; exact h
  · rw [Mem.cellOf_setCell, Mem.setCell_tags]
    by_cases h' : c' = c
    · subst h'; rw [Mem.tokenOf_eq, h] at ht; simp at ht
    · rw [ite_eq_right h']; exact h

theorem Mem.WF.setCell {m : Mem} (hm : m.WF) {c : ℕ} {x : Cell}
    (hx : ∀ k, x = .cls k → k < m.vals.size) (hu : c < m.used) : (m.setCell c x).WF := by
  refine ⟨fun c' k h ↦ ?_, fun c' h ↦ ?_⟩
  · rw [Mem.cellOf_setCell] at h
    rw [Mem.setCell_vals]
    split_ifs at h
    · exact hx k h
    · exact hm.cls c' k h
  · rw [Mem.cellOf_setCell] at h
    rw [Mem.setCell_used]
    split_ifs at h with h'
    · exact h' ▸ hu
    · exact hm.used c' h

/-! ## `put` -/

theorem Mem.cellOf_mk (cells : Array Cell) (vals : Array (Option E)) (members : Array (Array ℕ))
    (links : Array (ℕ × ℕ)) (used : ℕ) (tags : Array (Option ℕ)) (c : ℕ) :
    (⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf c = cells[c]?.getD .free := rfl

/-- `put` writes `v` at `c`, monotonically. -/
theorem Mem.put_ok {m m' : Mem} {c : ℕ} {v : E} (hm : m.WF) (e : m.put c v = .ok m') :
    m ≤ m' ∧ m'.WF ∧ m'.get c = some v := by
  have hm1 := hm.ensure c
  have hle1 := Mem.le_ensure m c
  have hcu : c < (m.ensure c).used := by simp
  simp only [Mem.put] at e
  generalize m.ensure c = m1 at hm1 hle1 hcu e
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e hcu
  split at e
  · rename_i w hw
    split_ifs at e with hwv
    · simp only [pure_ok] at e; subst e hwv
      refine ⟨hle1, hm1, ?_⟩
      rw [Mem.get_eq, Mem.cellOf_mk, hw]; rfl
  · rename_i k hk
    have hkc : (⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf c = .cls k := by
      rw [Mem.cellOf_mk, hk]; rfl
    split at e
    · rename_i w hw'
      split_ifs at e with hwv
      · simp only [pure_ok] at e; subst e hwv
        refine ⟨hle1, hm1, ?_⟩
        rw [Mem.get_eq, hkc]; exact hw'
    · rename_i hn
      split_ifs at e
      simp only [pure_ok] at e; subst e
      have hks : k < vals.size := hm1.cls c k hkc
      refine ⟨Mem.le_trans hle1 (Mem.le_of (fun c' u h ↦ ?_) le_rfl (fun _ h ↦ h) fun _ _ h ↦ h),
        ⟨fun c' k' h ↦ ?_,
        fun c' h ↦ hm1.used c' h⟩, ?_⟩
      · rw [Mem.cellOf_mk] at h ⊢
        generalize cells[c']?.getD Cell.free = x at h ⊢
        cases x with
        | lit => exact h
        | free => exact h
        | cls k' =>
          have hne : k ≠ k' := by rintro rfl; simp only [cval] at h; rw [hn] at h; simp at h
          simp only [cval, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne hne]
          exact h
      · simp only [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
        exact hm1.cls c' k' h
      · rw [Mem.get_eq, Mem.cellOf_mk, hk]
        simp [cval, hks]
  · rename_i hx1 hx2
    simp only [pure_ok] at e; subst e
    have hfree : (⟨cells, vals, members, links, used, tags⟩ : Mem).cellOf c = .free := by
      rw [Mem.cellOf_mk]
      cases h : cells[c]? with
      | none => rfl
      | some x => cases x with
        | free => rfl
        | lit w => exact absurd h (hx1 w)
        | cls k => exact absurd h (hx2 k)
    have hg : (⟨cells, vals, members, links, used, tags⟩ : Mem).get c = none := by
      rw [Mem.get_eq, hfree]; rfl
    have ht : (⟨cells, vals, members, links, used, tags⟩ : Mem).tokenOf c = none := by
      rw [Mem.tokenOf_eq, hfree]; rfl
    refine ⟨Mem.le_trans hle1 (Mem.le_setCell _ hg ht),
      hm1.setCell (fun _ h ↦ Cell.noConfusion h) hcu, ?_⟩
    rw [Mem.get_eq, Mem.cellOf_setCell, ite_eq_left rfl]; rfl

/-- A `put` makes no cell a token cell. -/
theorem Mem.put_tokenOf {m m' : Mem} {c d : ℕ} {v : E} (e : m.put c v = .ok m')
    (hd : m.tokenOf d = none) : m'.tokenOf d = none := by
  have h1 : (m.ensure c).tokenOf d = none := hd
  simp only [Mem.put] at e
  generalize m.ensure c = m1 at e h1
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e
  split at e
  · split_ifs at e
    simp only [pure_ok] at e; subst e; exact h1
  · split at e
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact h1
    · split_ifs at e
      simp only [pure_ok] at e; subst e; exact h1
  · simp only [pure_ok] at e; subst e
    rw [Mem.tokenOf_eq, Mem.cellOf_setCell, Mem.setCell_tags]
    split_ifs
    · rfl
    · rw [← Mem.tokenOf_eq]; exact h1

/-- A `put` that succeeds on an unwritten cell writes no token cell. -/
theorem Mem.put_tokenOf_of_ok {m m' : Mem} {c : ℕ} {v : E} (e : m.put c v = .ok m')
    (hg : m.get c = none) : m.tokenOf c = none := by
  have h1 : (m.ensure c).get c = none := hg
  show (m.ensure c).tokenOf c = none
  simp only [Mem.put] at e
  generalize m.ensure c = m1 at e h1
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e
  split at e
  · rename_i w hw
    simp [Mem.get, hw] at h1
  · rename_i k hk
    split at e
    · rename_i w hw
      simp [Mem.get, hk, hw] at h1
    · split_ifs at e with htg
      simp only [Mem.tokenOf, hk]
      simpa using htg
  · rename_i hx1 hx2
    unfold Mem.tokenOf
    split
    · rename_i k hk; exact absurd hk (hx2 k)
    · rfl

/-- A fold of monotone writes. -/
theorem Mem.foldlM_ok {α : Type} (f : Mem → α → Except Fault Mem) (Q : α → Mem → Prop)
    (hQ : ∀ x m m', Q x m → m ≤ m' → Q x m')
    (hf : ∀ m x m', m.WF → f m x = .ok m' → m ≤ m' ∧ m'.WF ∧ Q x m') :
    ∀ (l : List α) (m m' : Mem), m.WF → l.foldlM f m = .ok m' →
      m ≤ m' ∧ m'.WF ∧ ∀ x ∈ l, Q x m'
  | [], m, m', hm, e => by
    simp only [List.foldlM_nil, pure_ok] at e; subst e
    exact ⟨Mem.le_refl m, hm, fun _ h ↦ nomatch h⟩
  | x :: l, m, m', hm, e => by
    rw [List.foldlM_cons, bind_ok] at e
    obtain ⟨m1, e1, e⟩ := e
    obtain ⟨h1, h2, h3⟩ := hf m x m1 hm e1
    obtain ⟨h4, h5, h6⟩ := Mem.foldlM_ok f Q hQ hf l m1 m' h2 e
    refine ⟨Mem.le_trans h1 h4, h5, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hQ _ _ _ h3 h4
    · exact h6 y hy

theorem putRun_ok {b : ℕ} {vs : List E} {m m' : Mem} (hm : m.WF) (e : putRun b vs m = .ok m') :
    m ≤ m' ∧ m'.WF := by
  unfold putRun at e
  obtain ⟨h1, h2, -⟩ := Mem.foldlM_ok _ (fun _ _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
    (fun m x m' hm e ↦ by
      obtain ⟨v, k⟩ := x
      obtain ⟨h1, h2, -⟩ := Mem.put_ok hm e
      exact ⟨h1, h2, trivial⟩) _ m m' hm e
  exact ⟨h1, h2⟩

/-! ## `link` -/

/-- Class `k`'s recorded members. -/
def Mem.mems (m : Mem) (k : ℕ) : Array ℕ := m.members[k]?.getD #[]

/-- Every class's members are recorded, and every class has a tag slot. -/
structure Mem.Tidy (m : Mem) : Prop where
  mem : ∀ c k, m.cellOf c = .cls k → c ∈ m.mems k
  tsize : m.tags.size = m.vals.size

/-- One move of `merge`'s fold. -/
def mergeStep (i j : ℕ) (cs : Array Cell) (c : ℕ) : Array Cell :=
  match cs[c]? with
  | some (.cls k) => if k = j then cs.set! c (.cls i) else cs
  | _ => cs

theorem Mem.merge_eq (m : Mem) (i j : ℕ) : m.merge i j =
    ⟨Array.foldl (mergeStep i j) m.cells (m.members[j]?.getD #[]), m.vals,
      (m.members.set! j #[]).modify i (fun a ↦ a ++ m.members[j]?.getD #[]), m.links, m.used,
      (if (m.tags[i]?).join.isSome then m.tags else m.tags.set! i (m.tags[j]?).join).set! j
        none⟩ := by
  cases m; rfl

/-- A cell `merge` leaves, or moves from class `j` to class `i`. -/
def Moved (i j : ℕ) (a b : Cell) : Prop := b = a ∨ (a = .cls j ∧ b = .cls i)

theorem mergeStep_moved {i j : ℕ} {cells cs : Array Cell}
    (h : ∀ c' : ℕ, Moved i j (cells[c']?.getD .free) (cs[c']?.getD .free)) (c : ℕ) :
    ∀ c' : ℕ, Moved i j (cells[c']?.getD .free) ((mergeStep i j cs c)[c']?.getD .free) := by
  intro c'
  unfold mergeStep
  split
  · rename_i k hk
    split_ifs with hkj
    · subst hkj
      simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases hc : c = c'
      · subst hc
        have hlt : c < cs.size := by
          by_contra hn; rw [Array.getElem?_eq_none (by omega)] at hk; simp at hk
        rw [ite_eq_left rfl, ite_eq_left hlt]
        have hcs : cs[c]?.getD .free = .cls k := by rw [hk]; rfl
        rcases h c with h' | ⟨h', -⟩
        · exact Or.inr ⟨h'.symm.trans hcs, rfl⟩
        · exact Or.inr ⟨h', rfl⟩
      · rw [ite_eq_right hc]; exact h c'
    · exact h c'
  · exact h c'

theorem foldl_mergeStep_moved (i j : ℕ) (cells : Array Cell) :
    ∀ (js : List ℕ) (cs : Array Cell),
      (∀ c' : ℕ, Moved i j (cells[c']?.getD .free) (cs[c']?.getD .free)) →
      ∀ c' : ℕ, Moved i j (cells[c']?.getD .free) ((js.foldl (mergeStep i j) cs)[c']?.getD .free)
  | [], _, h => h
  | c :: js, _, h => foldl_mergeStep_moved i j cells js _ (mergeStep_moved h c)

theorem Mem.merge_moved (m : Mem) (i j c : ℕ) :
    Moved i j (m.cellOf c) ((m.merge i j).cellOf c) := by
  rw [Mem.merge_eq]
  unfold Mem.cellOf
  dsimp only
  rw [← Array.foldl_toList]
  exact foldl_mergeStep_moved i j m.cells _ m.cells (fun _ ↦ Or.inl rfl) c

@[simp] theorem Mem.merge_vals (m : Mem) (i j : ℕ) : (m.merge i j).vals = m.vals := by
  rw [Mem.merge_eq]
@[simp] theorem Mem.merge_links (m : Mem) (i j : ℕ) : (m.merge i j).links = m.links := by
  rw [Mem.merge_eq]
@[simp] theorem Mem.merge_used (m : Mem) (i j : ℕ) : (m.merge i j).used = m.used := by
  rw [Mem.merge_eq]

theorem Mem.merge_wf {m : Mem} {i j : ℕ} (hm : m.WF) (hi : i < m.vals.size) :
    (m.merge i j).WF := by
  refine ⟨fun c k h ↦ ?_, fun c h ↦ ?_⟩
  · rw [Mem.merge_vals]
    rcases m.merge_moved i j c with h' | ⟨-, h'⟩
    · rw [h'] at h; exact hm.cls c k h
    · rw [h'] at h; cases h; exact hi
  · rw [Mem.merge_used]
    refine hm.used c fun hc ↦ h ?_
    rcases m.merge_moved i j c with h' | ⟨h', -⟩
    · rw [h', hc]
    · rw [hc] at h'; exact absurd h' (fun h ↦ Cell.noConfusion h)

theorem Mem.merge_tags (m : Mem) (i j : ℕ) : (m.merge i j).tags =
    ((if (m.tags[i]?).join.isSome then m.tags else m.tags.set! i (m.tags[j]?).join).set! j none) := by
  rw [Mem.merge_eq]

open scoped Classical

theorem mergeStep_get {i j : ℕ} (hij : i ≠ j) (cs : Array Cell) (x c : ℕ) :
    (mergeStep i j cs x)[c]?.getD .free =
      if c = x ∧ cs[c]?.getD .free = .cls j then .cls i else cs[c]?.getD .free := by
  unfold mergeStep
  split
  · rename_i k hk
    have hlt : x < cs.size := by
      by_contra hn; rw [Array.getElem?_eq_none (by omega)] at hk; cases hk
    split_ifs with hkj h1 h1
    · subst hkj
      rw [h1.1, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, ite_eq_left rfl,
        ite_eq_left hlt]
      rfl
    · rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases hxc : x = c
      · subst hxc; subst hkj; rw [hk] at h1; exact absurd ⟨rfl, rfl⟩ h1
      · rw [ite_eq_right hxc]
    · rw [h1.1, hk] at *; simp only [Option.getD_some, Cell.cls.injEq] at h1; exact absurd h1.2 hkj
    · rfl
  · rename_i hn
    rw [ite_eq_right]
    rintro ⟨rfl, h2⟩
    cases h : cs[c]? with
    | none => rw [h] at h2; cases h2
    | some y => rw [h] at h2; cases h2; exact hn j h

theorem foldl_mergeStep_get {i j : ℕ} (hij : i ≠ j) :
    ∀ (l : List ℕ) (cs : Array Cell) (c : ℕ), (l.foldl (mergeStep i j) cs)[c]?.getD .free =
      if c ∈ l ∧ cs[c]?.getD .free = .cls j then .cls i else cs[c]?.getD .free
  | [], cs, c => by simp
  | x :: l, cs, c => by
    rw [List.foldl_cons, foldl_mergeStep_get hij l, mergeStep_get hij]
    generalize cs[c]?.getD .free = y
    by_cases hx : c = x <;> by_cases hl : c ∈ l <;> by_cases hy : y = .cls j <;>
      simp [hx, hl, hy, hij]

theorem Mem.merge_cellOf {m : Mem} {i j : ℕ} (hij : i ≠ j)
    (hacc : ∀ c, m.cellOf c = .cls j → c ∈ m.mems j) (c : ℕ) :
    (m.merge i j).cellOf c = if m.cellOf c = .cls j then .cls i else m.cellOf c := by
  rw [Mem.merge_eq]
  unfold Mem.cellOf
  dsimp only
  rw [← Array.foldl_toList, foldl_mergeStep_get hij]
  by_cases h : m.cells[c]?.getD .free = .cls j
  · rw [ite_eq_left ⟨Array.mem_toList_iff.mpr (hacc c h), h⟩, ite_eq_left h]
  · rw [ite_eq_right (fun h' ↦ h h'.2), ite_eq_right h]

/-- Merging class `j`, its members recorded and its value none, into class `i`, of the same token
if both have one, is monotone. -/
theorem Mem.merge_ok {m : Mem} {i j : ℕ} (hm : m.WF) (hi : i < m.vals.size)
    (hj : (m.vals[j]?).join = none) (hij : i ≠ j) (hit : i < m.tags.size)
    (hacc : ∀ c, m.cellOf c = .cls j → c ∈ m.mems j)
    (htag : ∀ t t', (m.tags[i]?).join = some t → (m.tags[j]?).join = some t' → t = t') :
    m ≤ m.merge i j ∧ (m.merge i j).WF := by
  have hmc := Mem.merge_cellOf hij hacc
  refine ⟨Mem.le_of (fun c v h ↦ ?_) (by simp) (fun _ h ↦ by simpa using h) (fun c t h ↦ ?_),
    Mem.merge_wf hm hi⟩
  · rw [Mem.merge_vals, hmc]
    split_ifs with h'
    · rw [h'] at h; simp only [cval] at h; rw [hj] at h; simp at h
    · exact h
  · rw [Mem.merge_tags, hmc]
    simp only [Array.set!_eq_setIfInBounds]
    by_cases hcj : m.cellOf c = .cls j
    · rw [ite_eq_left hcj]
      rw [hcj] at h
      simp only [ctok] at h ⊢
      rw [Array.getElem?_setIfInBounds_ne (Ne.symm hij)]
      by_cases hti : (m.tags[i]?).join.isSome
      · rw [ite_eq_left hti]
        obtain ⟨t0, ht0⟩ := Option.isSome_iff_exists.mp hti
        rw [ht0, htag t0 t ht0 h]
      · rw [ite_eq_right hti, Array.getElem?_setIfInBounds_self_of_lt hit]
        exact h
    · rw [ite_eq_right hcj]
      generalize hx : m.cellOf c = x at h hcj
      cases x with
      | cls k =>
        have hkj : k ≠ j := fun hk ↦ hcj (by rw [hk])
        simp only [ctok] at h ⊢
        rw [Array.getElem?_setIfInBounds_ne (Ne.symm hkj)]
        by_cases hti : (m.tags[i]?).join.isSome
        · rw [ite_eq_left hti]; exact h
        · rw [ite_eq_right hti]
          by_cases hki : k = i
          · subst hki; simp only [Option.isSome_iff_ne_none, ne_eq, not_not] at hti
            rw [hti] at h; cases h
          · rw [Array.getElem?_setIfInBounds_ne (Ne.symm hki)]; exact h
      | _ => simp [ctok] at h

@[simp] theorem Mem.join_vals (m : Mem) (c i : ℕ) : (m.join c i).vals = m.vals := by
  cases m; rfl
@[simp] theorem Mem.join_links (m : Mem) (c i : ℕ) : (m.join c i).links = m.links := by
  cases m; rfl
@[simp] theorem Mem.join_used (m : Mem) (c i : ℕ) : (m.join c i).used = m.used := by
  cases m; rfl
theorem Mem.join_cellOf (m : Mem) (c i c' : ℕ) :
    (m.join c i).cellOf c' = if c' = c then .cls i else m.cellOf c' := by
  rw [← Mem.cellOf_setCell]; cases m; rfl

@[simp] theorem Mem.join_tags (m : Mem) (c i : ℕ) : (m.join c i).tags = m.tags := by
  cases m; rfl

theorem Mem.join_ok {m : Mem} {c i : ℕ} (hm : m.WF) (hi : i < m.vals.size) (hc : m.get c = none)
    (hu : c < m.used) (hct : m.tokenOf c = none ∨ m.cellOf c = .cls i) :
    m ≤ m.join c i ∧ (m.join c i).WF := by
  have h2 := hm.setCell (x := .cls i) (fun k h ↦ by cases h; exact hi) hu
  refine ⟨Mem.le_of (fun c' v h ↦ ?_) (by simp) (fun _ h ↦ by simpa using h) (fun c' t h ↦ ?_),
    ⟨fun c' k h ↦ ?_, fun c' h ↦ ?_⟩⟩
  · rw [Mem.join_cellOf, Mem.join_vals]
    split_ifs with h'
    · subst h'; rw [Mem.get_eq, h] at hc; simp at hc
    · exact h
  · rw [Mem.join_cellOf, Mem.join_tags]
    split_ifs with h'
    · subst h'
      rcases hct with hct | hct
      · rw [Mem.tokenOf_eq, h] at hct; simp at hct
      · rw [hct] at h; exact h
    · exact h
  · rw [Mem.join_cellOf] at h; rw [Mem.join_vals]
    have := h2.cls c' k; rw [Mem.cellOf_setCell, Mem.setCell_vals] at this; exact this h
  · rw [Mem.join_cellOf] at h; rw [Mem.join_used]
    have := h2.used c'; rw [Mem.cellOf_setCell, Mem.setCell_used] at this; exact this h

theorem cval_push_none (vals : Array (Option E)) (x : Cell) :
    cval (vals.push none) x = cval vals x := by
  cases x with
  | cls k =>
    simp only [cval, Array.getElem?_push]
    split_ifs with h
    · subst h; rw [Array.getElem?_eq_none le_rfl]; rfl
    · rfl
  | _ => rfl

theorem Mem.cellOf_of_get_none {m : Mem} {c : ℕ} (hg : m.get c = none)
    (hn : ∀ k, m.cells[c]? = some (.cls k) → False) : m.cellOf c = .free := by
  rw [Mem.get_eq] at hg
  unfold Mem.cellOf at hg ⊢
  cases h : m.cells[c]? with
  | none => rfl
  | some x =>
    rw [h] at hg
    cases x with
    | free => rfl
    | lit w => cases hg
    | cls k => exact absurd h (hn k)

/-- Joining unwritten cells to the unwritten class `k`, one at a time. -/
theorem Mem.foldl_join (k : ℕ) : ∀ (cs : List ℕ) (m : Mem), m.WF → k < m.vals.size →
    (m.vals[k]?).join = none →
    (∀ c ∈ cs, m.get c = none ∧ c < m.used ∧ (m.tokenOf c = none ∨ m.cellOf c = .cls k)) →
      m ≤ cs.foldl (fun m c ↦ m.join c k) m ∧ (cs.foldl (fun m c ↦ m.join c k) m).WF ∧
      (∀ c ∈ cs, (cs.foldl (fun m c ↦ m.join c k) m).cellOf c = .cls k) ∧
      (cs.foldl (fun m c ↦ m.join c k) m).vals = m.vals ∧
      (cs.foldl (fun m c ↦ m.join c k) m).tags = m.tags ∧
      (cs.foldl (fun m c ↦ m.join c k) m).links = m.links ∧
      (cs.foldl (fun m c ↦ m.join c k) m).used = m.used ∧
      ∀ c, c ∉ cs → (cs.foldl (fun m c ↦ m.join c k) m).cellOf c = m.cellOf c
  | [], m, hm, _, _, _ => by
    refine ⟨Mem.le_refl m, hm, ?_, rfl, rfl, rfl, rfl, fun _ _ ↦ rfl⟩
    intro c hc; simp at hc
  | c0 :: cs, m, hm, hk, hkn, hc => by
    obtain ⟨hg0, hu0, ht0⟩ := hc c0 (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := Mem.join_ok hm hk hg0 hu0 ht0
    have hc' : ∀ c ∈ cs, (m.join c0 k).get c = none ∧ c < (m.join c0 k).used ∧
        ((m.join c0 k).tokenOf c = none ∨ (m.join c0 k).cellOf c = .cls k) := by
      intro c hcs
      obtain ⟨hg, hu, ht⟩ := hc c (List.mem_cons_of_mem _ hcs)
      refine ⟨?_, by rw [Mem.join_used]; exact hu, ?_⟩
      · rw [Mem.get_eq, Mem.join_cellOf, Mem.join_vals]
        split_ifs
        · exact hkn
        · rw [← Mem.get_eq]; exact hg
      · rw [Mem.tokenOf_eq, Mem.join_cellOf, Mem.join_tags]
        split_ifs
        · exact Or.inr rfl
        · rw [← Mem.tokenOf_eq]; exact ht
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
      Mem.foldl_join k cs (m.join c0 k) h2 (by rw [Mem.join_vals]; exact hk)
        (by rw [Mem.join_vals]; exact hkn) hc'
    rw [Mem.join_vals] at r4; rw [Mem.join_tags] at r5; rw [Mem.join_links] at r6
    rw [Mem.join_used] at r7
    simp only [List.foldl_cons]
    refine ⟨Mem.le_trans h1 r1, r2, fun c hc ↦ ?_, r4, r5, r6, r7, fun c hc ↦ ?_⟩
    · by_cases hcs : c ∈ cs
      · exact r3 c hcs
      · have hc0 : c = c0 := by
          rcases List.mem_cons.mp hc with h | h
          · exact h
          · exact absurd h hcs
        rw [r8 c hcs, Mem.join_cellOf, ite_eq_left hc0]
    · rw [r8 c (fun h ↦ hc (List.mem_cons_of_mem _ h)), Mem.join_cellOf,
        ite_eq_right (fun h ↦ hc (by subst h; exact List.mem_cons_self ..))]

/-- A fresh class of unwritten cells, tagged `tag`. -/
theorem Mem.newClass_ok {m : Mem} {cs : List ℕ} {tag : Option ℕ} (hm : m.WF)
    (hc : ∀ c ∈ cs, m.cellOf c = .free ∧ c < m.used) :
    m ≤ m.newClass cs tag ∧ (m.newClass cs tag).WF ∧
      (∀ c ∈ cs, (m.newClass cs tag).cellOf c = .cls m.vals.size) ∧
      (m.newClass cs tag).vals = m.vals.push none ∧ (m.newClass cs tag).tags = m.tags.push tag ∧
      (m.newClass cs tag).links = m.links ∧ (m.newClass cs tag).used = m.used ∧
      ∀ c, c ∉ cs → (m.newClass cs tag).cellOf c = m.cellOf c := by
  set m2 : Mem := ⟨m.cells, m.vals.push none, m.members.push #[], m.links, m.used, m.tags.push tag⟩
  have hnew : m.newClass cs tag = cs.foldl (fun m' c ↦ m'.join c m.vals.size) m2 := by
    cases m; rfl
  have hle : m ≤ m2 := Mem.le_of (fun c v h ↦ by
    simp only [m2]; rw [cval_push_none]; exact h) le_rfl (fun _ h ↦ h) (fun c t h ↦ by
    show ctok (m.tags.push tag) (m.cellOf c) = some t
    generalize m.cellOf c = x at h
    cases x with
    | cls k =>
      simp only [ctok, Array.getElem?_push] at h ⊢
      split_ifs with hk
      · subst hk; rw [Array.getElem?_eq_none le_rfl] at h; cases h
      · exact h
    | _ => simp [ctok] at h)
  have hwf : m2.WF := ⟨fun c k h ↦ by
    have := hm.cls c k h; simp only [m2, Array.size_push]; omega, fun c h ↦ hm.used c h⟩
  have hc2 : ∀ c ∈ cs, m2.get c = none ∧ c < m2.used ∧
      (m2.tokenOf c = none ∨ m2.cellOf c = .cls m.vals.size) := fun c h ↦ by
    obtain ⟨hf, hu⟩ := hc c h
    have hf2 : m2.cellOf c = .free := hf
    refine ⟨?_, hu, Or.inl ?_⟩
    · rw [Mem.get_eq, hf2]; rfl
    · rw [Mem.tokenOf_eq, hf2]; rfl
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := Mem.foldl_join m.vals.size cs m2 hwf
    (by simp [m2]) (by simp [m2]) hc2
  rw [hnew]
  exact ⟨Mem.le_trans hle r1, r2, r3, r4, r5, r6, r7, r8⟩

/-- Linking two unwritten cells is monotone and records the link. -/
theorem Mem.link_ok {m : Mem} {a b : ℕ} (hm : m.WF) (ha : m.get a = none) (hb : m.get b = none)
    (hok : m.linkOk a b = true) (ht : m.Tidy) :
    m ≤ m.link a b ∧ (m.link a b).WF ∧ (a, b) ∈ (m.link a b).links ∧ a < (m.link a b).used ∧
      b < (m.link a b).used := by
  obtain ⟨cells, vals, members, links, used, tags⟩ := m
  set m1 : Mem := ⟨cells, vals, members, links.push (a, b), max used (max a b + 1), tags⟩
  have hle1 : (⟨cells, vals, members, links, used, tags⟩ : Mem) ≤ m1 :=
    Mem.le_of (fun _ _ h ↦ h) (by simp [m1]) (fun _ h ↦ by simp [m1, h]) (fun _ _ h ↦ h)
  have hwf1 : m1.WF := ⟨fun c k h ↦ hm.cls c k h, fun c h ↦ by
    have := hm.used c h; dsimp only at this; simp only [m1]; omega⟩
  have ha1 : m1.get a = none := ha
  have hb1 : m1.get b = none := hb
  have hau : a < m1.used := by simp only [m1]; omega
  have hbu : b < m1.used := by simp only [m1]; omega
  have hab : (a, b) ∈ m1.links := by simp [m1]
  have key : ∀ r : Mem, m1 ≤ r → r.WF → r.links = m1.links → r.used = m1.used →
      (⟨cells, vals, members, links, used, tags⟩ : Mem) ≤ r ∧ r.WF ∧ (a, b) ∈ r.links ∧ a < r.used ∧
        b < r.used :=
    fun r h1 h2 h3 h4 ↦ ⟨Mem.le_trans hle1 h1, h2, h3 ▸ hab, h4 ▸ hau, h4 ▸ hbu⟩
  have hcls : ∀ c i, cells[c]? = some (.cls i) → m1.cellOf c = .cls i := fun c i h ↦ by
    simp only [m1, Mem.cellOf_mk, h]; rfl
  have hnone : ∀ c j, m1.get c = none → cells[c]? = some (.cls j) → (vals[j]?).join = none :=
    fun c j h hc ↦ by rw [Mem.get_eq, hcls c j hc] at h; exact h
  simp only [Mem.link]
  split
  · rename_i i j hi hj
    split_ifs
    · exact key m1 (Mem.le_refl m1) hwf1 rfl rfl
    · rename_i hij _
      have hai := hcls a i hi
      have hbj := hcls b j hj
      obtain ⟨h1, h2⟩ := Mem.merge_ok hwf1 (hwf1.cls a i hai) (hnone b j hb1 hj) hij
        (by rw [show m1.tags.size = m1.vals.size from ht.tsize]; exact hwf1.cls a i hai)
        (fun c hc ↦ ht.mem c j hc) (fun t t' ht ht' ↦ by
          rw [show m1.tags = tags from rfl] at ht ht'
          have := hok; simp only [Mem.linkOk, Mem.tokenOf, hi, hj, ht, ht'] at this
          simpa using this)
      exact key _ h1 h2 (Mem.merge_links _ _ _) (Mem.merge_used _ _ _)
    · rename_i hij _
      have hai := hcls a i hi
      have hbj := hcls b j hj
      obtain ⟨h1, h2⟩ := Mem.merge_ok hwf1 (hwf1.cls b j hbj) (hnone a i ha1 hi) (Ne.symm hij)
        (by rw [show m1.tags.size = m1.vals.size from ht.tsize]; exact hwf1.cls b j hbj)
        (fun c hc ↦ ht.mem c i hc) (fun t t' ht ht' ↦ by
          rw [show m1.tags = tags from rfl] at ht ht'
          have := hok; simp only [Mem.linkOk, Mem.tokenOf, hi, hj, ht, ht'] at this
          exact (by simpa using this : t' = t).symm)
      exact key _ h1 h2 (Mem.merge_links _ _ _) (Mem.merge_used _ _ _)
  · rename_i i hi hn
    have hbf : m1.cellOf b = .free := Mem.cellOf_of_get_none hb1 fun j hj ↦ hn j hj
    obtain ⟨h1, h2⟩ := Mem.join_ok hwf1 (hwf1.cls a i (hcls a i hi)) hb1 hbu
      (Or.inl (by rw [Mem.tokenOf_eq, hbf]; rfl))
    exact key _ h1 h2 (Mem.join_links _ _ _) (Mem.join_used _ _ _)
  · rename_i j hj hn
    have haf : m1.cellOf a = .free := Mem.cellOf_of_get_none ha1 fun i hi ↦ hn i hi
    obtain ⟨h1, h2⟩ := Mem.join_ok hwf1 (hwf1.cls b j (hcls b j hj)) ha1 hau
      (Or.inl (by rw [Mem.tokenOf_eq, haf]; rfl))
    exact key _ h1 h2 (Mem.join_links _ _ _) (Mem.join_used _ _ _)
  · rename_i hna hnb _
    have haf : m1.cellOf a = .free := Mem.cellOf_of_get_none ha1 hna
    have hbf : m1.cellOf b = .free := Mem.cellOf_of_get_none hb1 hnb
    obtain ⟨h1, h2, -, -, -, h6, h7, -⟩ := Mem.newClass_ok (cs := [a, b]) (tag := none) hwf1
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]
          rintro c (rfl | rfl) <;> [exact ⟨haf, hau⟩; exact ⟨hbf, hbu⟩])
    exact key _ h1 h2 h6 h7

/-- A successful `putToken` wrote to an unwritten cell holding no token. -/
theorem Mem.putToken_pre {m m' : Mem} {c j : ℕ} (e : m.putToken c j = .ok m') :
    m.get c = none ∧ m.tokenOf c = none := by
  show (m.ensure c).get c = none ∧ (m.ensure c).tokenOf c = none
  simp only [Mem.putToken] at e
  generalize m.ensure c = m1 at e
  obtain ⟨cells, vals, members, links, used, tags⟩ := m1
  simp only at e
  split at e
  · simp at e
  · rename_i k hk
    split_ifs at e with h
    have h1 : (vals[k]?).join = none := by
      cases hv : (vals[k]?).join <;> simp_all
    have h2 : (tags[k]?).join = none := by
      cases hv : (tags[k]?).join <;> simp_all
    simp [Mem.get, Mem.tokenOf, hk, h1, h2]
  · rename_i hx1 hx2
    constructor
    · unfold Mem.get; split
      · rename_i w hw; exact absurd hw (hx1 w)
      · rename_i k hk; exact absurd hk (hx2 k)
      · rfl
    · unfold Mem.tokenOf; split
      · rename_i k hk; exact absurd hk (hx2 k)
      · rfl

end

end LeanVM.Prover.Exec
