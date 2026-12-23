module

public import Spec.Prover.Execute
import Mathlib.Tactic.SplitIfs

/-!
# The statement's write-once memory

Lemmas on `Exec.Mem` (`formal/Spec/Prover/Execute.lean`): its cells read through `cellD`, which
reads a cell past the array as `free`; the effect of `setCell`, `ensure`, `put`, `join`, `merge`
and `link` on them; and the invariant `ProverAsm.SpecMem.WF` of its link classes (each class's
member list holds exactly its cells), which `join` and `merge` keep.

`WF`, its lemmas and the lemmas `lean_vm` proves under the same names in `LeanVM.Prover.Exec.Mem`
(`get_eq`, `ensure_*`, `join_*`, `merge_*`, `setCell_*`, `Proofs/lean_vm/LeanVM/Prover/ExecuteMem.lean`)
are in `ProverAsm.SpecMem`, so that a module can import this one beside `lean_vm`'s
(`Proofs/prover_end`).
-/

namespace LeanVM.Prover.Exec.Mem

open LeanVM.Parameters

@[expose] public section

/-- The class a cell is in, if any. -/
def _root_.LeanVM.Prover.Exec.Cell.cls? : Cell → Option Nat
  | .cls k => some k
  | _ => none

/-- Cell `c`, `free` past the array. -/
def cellD (m : Mem) (c : Nat) : Cell := m.cells[c]?.getD .free

/-- The class of cell `c`, if in one. -/
def clsOf (m : Mem) (c : Nat) : Option Nat := (m.cellD c).cls?

/-- Cell `c` is in a class without a value: linked, unwritten. -/
def Pending (m : Mem) (c : Nat) : Prop := ∃ k, m.clsOf c = some k ∧ (m.vals[k]?).join = none

/-- The classes' member lists hold exactly their cells. -/
structure _root_.ProverAsm.SpecMem.WF (m : Mem) : Prop where
  size : m.members.size = m.vals.size
  cls : ∀ c k, m.clsOf c = some k → k < m.vals.size ∧ c ∈ m.members[k]?.getD #[]
  mem : ∀ k c, c ∈ m.members[k]?.getD #[] → m.clsOf c = some k

open ProverAsm.SpecMem

theorem cls?_eq_some {x : Cell} {k : Nat} : x.cls? = some k ↔ x = .cls k := by
  cases x <;> simp [Cell.cls?]

theorem clsOf_eq_some {m : Mem} {c k : Nat} : m.clsOf c = some k ↔ m.cellD c = .cls k :=
  cls?_eq_some

theorem _root_.ProverAsm.SpecMem.get_eq (m : Mem) (c : Nat) :
    m.get c = match m.cellD c with
      | .lit v => some v
      | .cls k => (m.vals[k]?).join
      | .free => none := by
  unfold Mem.get cellD
  rcases m.cells[c]? with _ | (_ | _ | _) <;> rfl

theorem read_eq (m : Mem) (c : Nat) :
    m.read c = match m.get c with
      | some v => .ok v
      | none => .error (.unwrittenRead c) := by
  unfold Mem.read
  rcases m.get c with _ | _ <;> rfl

theorem peek_eq (m : Mem) (c : Nat) : m.peek c = (m.get c).getD 0 := rfl

theorem written_eq (m : Mem) (c : Nat) : m.written c = (m.get c).isSome := rfl

/-! ## `ensure` -/

theorem _root_.ProverAsm.SpecMem.ensure_cells (m : Mem) (a : Nat) : (m.ensure a).cells = m.cells := rfl
theorem _root_.ProverAsm.SpecMem.ensure_vals (m : Mem) (a : Nat) : (m.ensure a).vals = m.vals := rfl
theorem ensure_members (m : Mem) (a : Nat) : (m.ensure a).members = m.members := rfl
theorem _root_.ProverAsm.SpecMem.ensure_used (m : Mem) (a : Nat) : (m.ensure a).used = max m.used (a + 1) := rfl
theorem cellD_ensure (m : Mem) (a c : Nat) : (m.ensure a).cellD c = m.cellD c := rfl
theorem clsOf_ensure (m : Mem) (a c : Nat) : (m.ensure a).clsOf c = m.clsOf c := rfl
theorem get_ensure (m : Mem) (a c : Nat) : (m.ensure a).get c = m.get c := rfl

theorem _root_.ProverAsm.SpecMem.WF.ensure {m : Mem} (h : WF m) (a : Nat) : WF (m.ensure a) := ⟨h.size, h.cls, h.mem⟩

/-! ## `setCell` -/

theorem cellD_setCell (m : Mem) (c : Nat) (x : Cell) (i : Nat) :
    (m.setCell c x).cellD i = if i = c then x else m.cellD i := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  unfold Mem.setCell cellD
  dsimp only
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hic : i = c
  · subst hic
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left]
    · rfl
    · split_ifs with h
      · exact h
      · simp only [Array.size_append, Array.size_replicate]; omega
  · rw [ite_eq_right (Ne.symm hic), ite_eq_right hic]
    split_ifs with h
    · rfl
    · rcases Nat.lt_or_ge i cells.size with hi | hi
      · rw [Array.getElem?_append_left hi]
      · rw [Array.getElem?_append_right hi, Array.getElem?_replicate, Array.getElem?_eq_none hi]
        split_ifs <;> rfl

theorem clsOf_setCell (m : Mem) (c : Nat) (x : Cell) (i : Nat) :
    (m.setCell c x).clsOf i = if i = c then x.cls? else m.clsOf i := by
  unfold clsOf; rw [cellD_setCell]; split_ifs <;> rfl

theorem _root_.ProverAsm.SpecMem.setCell_vals (m : Mem) (c : Nat) (x : Cell) : (m.setCell c x).vals = m.vals := rfl
theorem _root_.ProverAsm.SpecMem.setCell_members (m : Mem) (c : Nat) (x : Cell) : (m.setCell c x).members = m.members := rfl
theorem _root_.ProverAsm.SpecMem.setCell_used (m : Mem) (c : Nat) (x : Cell) : (m.setCell c x).used = m.used := rfl

/-! ## `put` -/

theorem put_eq (m : Mem) (c : Nat) (v : E) :
    m.put c v = match m.cellD c with
      | .lit w => if w = v then .ok (m.ensure c) else .error (.conflict c w v)
      | .cls k =>
        match (m.vals[k]?).join with
        | some w => if w = v then .ok (m.ensure c) else .error (.conflict c w v)
        | none => .ok { m.ensure c with vals := m.vals.set! k (some v) }
      | .free => .ok ((m.ensure c).setCell c (.lit v)) := by
  unfold Mem.put cellD
  simp only [ensure_cells]
  rcases m.cells[c]? with _ | (_ | w | k)
  · rfl
  · rfl
  · simp only [Option.getD_some]; split_ifs <;> rfl
  · simp only [Option.getD_some, ensure_vals]
    rcases (m.vals[k]?).join with _ | w
    · rfl
    · simp only; split_ifs <;> rfl

/-- A write to a written cell: no change if it agrees, a conflict otherwise. -/
theorem put_of_get_some {m : Mem} {c : Nat} {w : E} (h : m.get c = some w) (v : E) :
    (∃ e, m.put c v = .error e) ∨ (w = v ∧ m.put c v = .ok (m.ensure c)) := by
  rw [put_eq]
  rw [get_eq] at h
  split at h
  · cases h; split_ifs with hv
    · exact .inr ⟨hv, rfl⟩
    · exact .inl ⟨_, rfl⟩
  · simp only [h]; split_ifs with hv
    · exact .inr ⟨hv, rfl⟩
    · exact .inl ⟨_, rfl⟩
  · cases h

/-- A write to a written cell. -/
theorem put_of_get_some' {m : Mem} {c : Nat} {w : E} (h : m.get c = some w) (v : E) :
    m.put c v = if w = v then .ok (m.ensure c) else .error (.conflict c w v) := by
  rw [put_eq]
  rw [get_eq] at h
  split at h
  · cases h; rfl
  · simp only [h]
  · cases h

/-- A cell neither written nor in a class is free. -/
theorem cellD_of_none {m : Mem} {c : Nat} (hg : m.get c = none) (hc : m.clsOf c = none) :
    m.cellD c = .free := by
  rw [get_eq] at hg
  unfold clsOf at hc
  split at hg
  · cases hg
  · simp [Cell.cls?, *] at hc
  · assumption

theorem put_of_pending {m : Mem} {c k : Nat} (hc : m.clsOf c = some k)
    (hk : (m.vals[k]?).join = none) (v : E) :
    m.put c v = .ok { m.ensure c with vals := m.vals.set! k (some v) } := by
  rw [put_eq, clsOf_eq_some.1 hc]; simp only [hk]

theorem put_of_free {m : Mem} {c : Nat} (hc : m.cellD c = .free) (v : E) :
    m.put c v = .ok ((m.ensure c).setCell c (.lit v)) := by
  rw [put_eq, hc]

theorem ensure_ensure (m : Mem) (a b : Nat) : (m.ensure a).ensure b = (m.ensure b).ensure a := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  simp only [Mem.ensure, Mem.mk.injEq, true_and]
  omega

theorem ensure_setCell (m : Mem) (a c : Nat) (x : Cell) :
    (m.setCell c x).ensure a = (m.ensure a).setCell c x := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  rfl

/-- `put` commutes with `ensure`. -/
theorem put_ensure (m : Mem) (c d : Nat) (v : E) :
    (m.ensure d).put c v = (m.put c v).map (·.ensure d) := by
  rw [put_eq, put_eq, cellD_ensure]
  simp only [ensure_vals]
  split
  · split_ifs <;> simp [Except.map, ensure_ensure]
  · split
    · split_ifs <;> simp [Except.map, ensure_ensure]
    · simp only [Except.map]
      obtain ⟨cells, vals, members, links, used⟩ := m
      simp only [Mem.ensure, Except.ok.injEq, Mem.mk.injEq, true_and]
      omega
  · simp [Except.map, ensure_setCell, ensure_ensure]

theorem get_setCell_lit (m : Mem) (c : Nat) (v : E) (i : Nat) :
    (m.setCell c (.lit v)).get i = if i = c then some v else m.get i := by
  rw [get_eq, get_eq, cellD_setCell, setCell_vals]
  split_ifs <;> rfl

theorem pending_iff {m : Mem} {c : Nat} :
    m.Pending c ↔ ∃ k, m.clsOf c = some k ∧ (m.vals[k]?).join = none := Iff.rfl

theorem get_of_clsOf {m : Mem} {c k : Nat} (h : m.clsOf c = some k) :
    m.get c = (m.vals[k]?).join := by
  rw [get_eq, clsOf_eq_some.1 h]

/-- A class's value set. -/
def setVal (m : Mem) (k : Nat) (o : Option E) : Mem := { m with vals := m.vals.set! k o }

theorem setVal_cellD (m : Mem) (k : Nat) (o : Option E) (i : Nat) :
    (m.setVal k o).cellD i = m.cellD i := rfl
theorem setVal_clsOf (m : Mem) (k : Nat) (o : Option E) (i : Nat) :
    (m.setVal k o).clsOf i = m.clsOf i := rfl
theorem setVal_used (m : Mem) (k : Nat) (o : Option E) : (m.setVal k o).used = m.used := rfl
theorem setVal_vals_getElem? (m : Mem) (k : Nat) (o : Option E) (j : Nat) :
    (m.setVal k o).vals[j]? = if k = j ∧ k < m.vals.size then some o else m.vals[j]? := by
  unfold setVal
  dsimp only
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
  by_cases hkj : k = j
  · subst hkj; by_cases hk : k < m.vals.size <;> simp [hk]
  · simp [hkj]

theorem setVal_get (m : Mem) (k : Nat) (o : Option E) (i : Nat) :
    (m.setVal k o).get i =
      if m.clsOf i = some k ∧ k < m.vals.size then o else m.get i := by
  rw [get_eq, get_eq, setVal_cellD]
  unfold clsOf
  rcases m.cellD i with _ | w | j
  · simp [Cell.cls?]
  · simp [Cell.cls?]
  · simp only [Cell.cls?, Option.some.injEq]
    rw [setVal_vals_getElem?]
    by_cases hjk : j = k
    · subst hjk; by_cases hj : j < m.vals.size <;> simp [hj]
    · simp [Ne.symm hjk, hjk]

theorem _root_.ProverAsm.SpecMem.WF.setVal {m : Mem} (h : WF m) (k : Nat) (o : Option E) : WF (m.setVal k o) where
  size := by unfold Mem.setVal; simp [h.size]
  cls c j hc := by
    rw [setVal_clsOf] at hc
    have := h.cls c j hc
    unfold Mem.setVal; simpa using this
  mem j c hc := h.mem j c hc

/-- `setCell c` with a literal on a cell in no class keeps the classes. -/
theorem _root_.ProverAsm.SpecMem.WF.setCell_lit {m : Mem} (h : WF m) {c : Nat} (hc : m.clsOf c = none) (v : E) :
    WF (m.setCell c (.lit v)) where
  size := h.size
  cls i k hi := by
    rw [clsOf_setCell] at hi
    split_ifs at hi with hic
    · cases hi
    · exact h.cls i k hi
  mem k i hi := by
    rw [clsOf_setCell]
    have := h.mem k i hi
    split_ifs with hic
    · subst hic; rw [hc] at this; cases this
    · exact this

/-! ## `join` and `merge` -/

theorem join_eq (m : Mem) (c i : Nat) :
    m.join c i = { m.setCell c (.cls i) with members := m.members.modify i (·.push c) } := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  rfl

theorem clsOf_join (m : Mem) (c i x : Nat) :
    (m.join c i).clsOf x = if x = c then some i else m.clsOf x := by
  rw [join_eq]; exact clsOf_setCell m c _ x

theorem cellD_join (m : Mem) (c i x : Nat) :
    (m.join c i).cellD x = if x = c then .cls i else m.cellD x := by
  rw [join_eq]; exact cellD_setCell m c _ x

theorem _root_.ProverAsm.SpecMem.join_vals (m : Mem) (c i : Nat) : (m.join c i).vals = m.vals := by
  rw [join_eq]; rfl

theorem _root_.ProverAsm.SpecMem.join_members (m : Mem) (c i : Nat) :
    (m.join c i).members = m.members.modify i (·.push c) := by
  rw [join_eq]

theorem _root_.ProverAsm.SpecMem.join_used (m : Mem) (c i : Nat) : (m.join c i).used = m.used := by
  rw [join_eq]; rfl

theorem getD_modify {α : Type} (xs : Array (Array α)) (i k : Nat) (f : Array α → Array α) :
    (xs.modify i f)[k]?.getD #[] =
      if i = k ∧ k < xs.size then f (xs[k]?.getD #[]) else xs[k]?.getD #[] := by
  rw [Array.getElem?_modify]
  by_cases hik : i = k
  · subst hik
    rcases Nat.lt_or_ge i xs.size with h | h
    · simp [h]
    · simp [Nat.not_lt.2 h]
  · simp [hik]

/-- `join c i` with `i` a class: `c` joins class `i`. -/
theorem _root_.ProverAsm.SpecMem.WF.join {m : Mem} (h : WF m) {c i : Nat} (hi : i < m.vals.size)
    (hc : ∀ k, m.clsOf c = some k → k = i) : WF (m.join c i) where
  size := by rw [join_members, join_vals, Array.size_modify, h.size]
  cls x k hx := by
    rw [clsOf_join] at hx
    rw [join_vals, join_members, getD_modify]
    split_ifs at hx with hxc
    · cases hx; subst hxc
      refine ⟨hi, ?_⟩
      rw [ite_eq_left ⟨rfl, h.size ▸ hi⟩]; exact Array.mem_push.2 (.inr rfl)
    · obtain ⟨hk, hmem⟩ := h.cls x k hx
      refine ⟨hk, ?_⟩
      split_ifs with hik
      · obtain ⟨rfl, _⟩ := hik; exact Array.mem_push.2 (.inl hmem)
      · exact hmem
  mem k x hx := by
    rw [join_members, getD_modify] at hx
    rw [clsOf_join]
    split_ifs at hx with hik
    · obtain ⟨rfl, _⟩ := hik
      rcases Array.mem_push.1 hx with hx | rfl
      · split_ifs with hxc
        · rfl
        · exact h.mem _ _ hx
      · rw [ite_eq_left rfl]
    · split_ifs with hxc
      · subst hxc
        have hck := h.mem k _ hx
        exact absurd (hc k hck).symm fun e ↦ hik ⟨e, h.size ▸ (h.cls _ _ hck).1⟩
      · exact h.mem k x hx

/-- `merge`'s fold. -/
def mergeStep (i j : Nat) (cs : Array Cell) (c : Nat) : Array Cell :=
  match cs[c]? with
  | some (.cls k) => if k = j then cs.set! c (.cls i) else cs
  | _ => cs

/-- The fold of `merge`: every listed cell of class `j` moves to class `i`. -/
theorem foldl_mergeStep (i j : Nat) (hij : i ≠ j) :
    ∀ (L : List Nat) (cs : Array Cell) (x : Nat),
      (L.foldl (mergeStep i j) cs)[x]?.getD .free =
      if x ∈ L ∧ (cs[x]?.getD .free).cls? = some j then .cls i else cs[x]?.getD .free
  | [], cs, x => by simp
  | c :: L, cs, x => by
    rw [List.foldl_cons, foldl_mergeStep i j hij L _ x]
    have hstep : ∀ y, (mergeStep i j cs c)[y]?.getD .free =
        if y = c ∧ (cs[y]?.getD .free).cls? = some j then .cls i else cs[y]?.getD .free := by
      intro y
      unfold mergeStep
      rcases hcs : cs[c]? with _ | (_ | _ | k)
      · by_cases hy : y = c
        · subst hy; simp [hcs, Cell.cls?]
        · simp [hy]
      · by_cases hy : y = c
        · subst hy; simp [hcs, Cell.cls?]
        · simp [hy]
      · by_cases hy : y = c
        · subst hy; simp [hcs, Cell.cls?]
        · simp [hy]
      · by_cases hkj : k = j
        · subst hkj
          by_cases hy : y = c
          · subst hy
            have : y < cs.size := (Array.getElem?_eq_some_iff.1 hcs).1
            rw [hcs]
            simp [this, Cell.cls?]
          · simp [Ne.symm hy, hy]
        · by_cases hy : y = c
          · subst hy; simp [hcs, hkj, Cell.cls?]
          · simp [hy, hkj]
    rw [hstep x]
    by_cases hx : x = c
    · subst hx
      by_cases hj : (cs[x]?.getD Cell.free).cls? = some j
      · rw [ite_eq_left (⟨rfl, hj⟩ : x = x ∧ _), ite_self,
          ite_eq_left (⟨by simp, hj⟩ : x ∈ x :: L ∧ _)]
      · rw [ite_eq_right (fun h ↦ hj h.2 : ¬(x = x ∧ _)), ite_eq_right (fun h ↦ hj h.2),
          ite_eq_right (fun h ↦ hj h.2 : ¬(x ∈ x :: L ∧ _))]
    · simp [hx]

theorem _root_.ProverAsm.SpecMem.merge_eq (m : Mem) (i j : Nat) : m.merge i j =
    ⟨(m.members[j]?.getD #[]).foldl (mergeStep i j) m.cells, m.vals,
      (m.members.set! j #[]).modify i (· ++ m.members[j]?.getD #[]), m.links, m.used⟩ := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  rfl

/-- `merge i j`: class `j`'s cells move to class `i`. -/
theorem clsOf_merge {m : Mem} (h : WF m) {i j : Nat} (hij : i ≠ j) (x : Nat) :
    (m.merge i j).clsOf x = if m.clsOf x = some j then some i else m.clsOf x := by
  rw [merge_eq]
  unfold clsOf cellD
  dsimp only
  rw [← Array.foldl_toList, foldl_mergeStep i j hij]
  by_cases hx : (m.cells[x]?.getD Cell.free).cls? = some j
  · have := (h.cls x j hx).2
    rw [ite_eq_left ⟨Array.mem_def.1 this, hx⟩, ite_eq_left hx]; rfl
  · rw [ite_eq_right fun e ↦ hx e.2, ite_eq_right hx]

/-- `merge i j` keeps a cell outside class `j`. -/
theorem cellD_merge_of_ne (m : Mem) {i j x : Nat} (hij : i ≠ j) (hx : m.clsOf x ≠ some j) :
    (m.merge i j).cellD x = m.cellD x := by
  rw [merge_eq]
  unfold cellD
  dsimp only
  rw [← Array.foldl_toList, foldl_mergeStep i j hij]
  exact ite_eq_right fun h ↦ hx h.2

theorem _root_.ProverAsm.SpecMem.merge_vals (m : Mem) (i j : Nat) : (m.merge i j).vals = m.vals := by
  rw [merge_eq]

theorem _root_.ProverAsm.SpecMem.merge_used (m : Mem) (i j : Nat) : (m.merge i j).used = m.used := by
  rw [merge_eq]

theorem merge_members_getD (m : Mem) (i j k : Nat) (hij : i ≠ j) (hi : i < m.members.size) :
    (m.merge i j).members[k]?.getD #[] =
      if k = i then m.members[i]?.getD #[] ++ m.members[j]?.getD #[]
      else if k = j then #[] else m.members[k]?.getD #[] := by
  rw [merge_eq]; dsimp only
  rw [getD_modify, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases hki : k = i
  · subst hki; simp [hi, Ne.symm hij]
  · by_cases hkj : k = j
    · subst hkj
      by_cases hj : k < m.members.size <;> simp [hki, Ne.symm hki, hj]
    · simp [hki, hkj, Ne.symm hki, Ne.symm hkj]

theorem _root_.ProverAsm.SpecMem.WF.merge {m : Mem} (h : WF m) {i j : Nat} (hij : i ≠ j) (hi : i < m.vals.size) :
    WF (m.merge i j) where
  size := by rw [merge_eq]; simp [h.size]
  cls x k hx := by
    rw [clsOf_merge h hij] at hx
    rw [merge_vals, merge_members_getD m i j k hij (h.size ▸ hi)]
    split_ifs at hx with hxj
    · cases hx
      exact ⟨hi, by rw [ite_eq_left rfl]; exact Array.mem_append.2 (.inr (h.cls x j hxj).2)⟩
    · obtain ⟨hk, hmem⟩ := h.cls x k hx
      have hkj : k ≠ j := fun e ↦ hxj (e ▸ hx)
      refine ⟨hk, ?_⟩
      split_ifs with hki
      · subst hki; exact Array.mem_append.2 (.inl hmem)
      · exact hmem
  mem k x hx := by
    rw [merge_members_getD m i j k hij (h.size ▸ hi)] at hx
    rw [clsOf_merge h hij]
    split_ifs at hx with hki hkj
    · subst hki
      rcases Array.mem_append.1 hx with hx | hx
      · have := h.mem _ _ hx
        rw [ite_eq_right (by rw [this]; intro e; cases e; exact hij rfl)]; exact this
      · rw [ite_eq_left (h.mem _ _ hx)]
    · simp at hx
    · have := h.mem _ _ hx
      rw [ite_eq_right (by rw [this]; intro e; cases e; exact hkj rfl)]; exact this

/-! ## `link` -/

/-- `link a b` with `used` covering both, before it joins their classes. -/
def linked0 (m : Mem) (a b : Nat) : Mem :=
  ⟨m.cells, m.vals, m.members, m.links.push (a, b), max m.used (max a b + 1)⟩

theorem link_eq (m : Mem) (a b : Nat) : m.link a b =
    match m.clsOf a, m.clsOf b with
    | some i, some j =>
      if i = j then linked0 m a b
      else if (m.members[j]?.getD #[]).size ≤ (m.members[i]?.getD #[]).size
      then (linked0 m a b).merge i j else (linked0 m a b).merge j i
    | some i, none => (linked0 m a b).join b i
    | none, some j => (linked0 m a b).join a j
    | none, none =>
      (Mem.join { linked0 m a b with vals := m.vals.push none, members := m.members.push #[] } a
        m.vals.size).join b m.vals.size := by
  obtain ⟨cells, vals, members, links, used⟩ := m
  unfold Mem.link linked0 clsOf cellD
  dsimp only
  rcases cells[a]? with _ | (_ | _ | i) <;> rcases cells[b]? with _ | (_ | _ | j) <;> rfl

theorem linked0_clsOf (m : Mem) (a b x : Nat) : (linked0 m a b).clsOf x = m.clsOf x := rfl
theorem linked0_vals (m : Mem) (a b : Nat) : (linked0 m a b).vals = m.vals := rfl
theorem linked0_members (m : Mem) (a b : Nat) : (linked0 m a b).members = m.members := rfl
theorem linked0_used (m : Mem) (a b : Nat) : (linked0 m a b).used = max m.used (max a b + 1) := rfl

theorem _root_.ProverAsm.SpecMem.WF.linked0 {m : Mem} (h : WF m) (a b : Nat) : WF (Mem.linked0 m a b) :=
  ⟨h.size, h.cls, h.mem⟩

end

end LeanVM.Prover.Exec.Mem
