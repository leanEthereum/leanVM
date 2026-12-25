/-
  LeanVM.Guest.B1.Pcs.Loads

  A flat block whose loads are data: the words it reads, as a list.
-/

module

public import LeanVM.Guest.B1.Opening.QueriesFlatC
public import LeanVM.Guest.Memory.Uniform

/-!
# Blocks whose loads are data

The converse of a guest function builds the honest valuation of its body. What the body's loads
read is then a list of words, `Loads`: pointer, offset, word. At a valuation `σ`, a block's loads
are among `L` and its other statements hold (`BlockIn C rd σ L ss`), which is proved a statement
at a time: a load by the list's entry, the rest from the values.

* `BlockIn.blockOkC`: such a block holds on a memory that holds `L` (`LoadsHeld`);
* `BlockIn.loadS`: each of its loads, by pointer and offset (`Stmt.loadS`), is an entry of `L`,
  which is what a placed lemma asks of a body's loads;
* `blockIn_append`, `blockIn_cons`, `blockIn_nil`, `blockIn_blocks`, `BlockIn.mono`: by parts.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.B1 LeanVM.Guest.Memory

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-- The words a block loads: pointer, offset, word. -/
abbrev Loads : Type := List (E × ℕ × E)

/-- The memory holds the loads. -/
def LoadsHeld (rd : Reader) (L : Loads) : Prop := ∀ x ∈ L, LoadHolds rd x.1 x.2.1 x.2.2

theorem loadsHeld_append {L L' : Loads} :
    LoadsHeld rd (L ++ L') ↔ LoadsHeld rd L ∧ LoadsHeld rd L' := by
  simp only [LoadsHeld, List.mem_append]
  exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
    fun h x hx ↦ hx.elim (h.1 x) (h.2 x)⟩

/-- What a statement of a flat block asks of a valuation, its loads among `L`: a load reads a word
of `L`, any other statement holds. -/
def StmtIn (C : CallRel) (rd : Reader) (σ : Val) (L : Loads) : Stmt → Prop
  | .atom (.load d p off) => (σ p, off, σ d) ∈ L
  | s => StmtOkC C rd σ s

/-- The statements of a block hold but its loads, which read words of `L`. -/
def BlockIn (C : CallRel) (rd : Reader) (σ : Val) (L : Loads) (ss : List Stmt) : Prop :=
  ∀ s ∈ ss, StmtIn C rd σ L s

variable {L L' : Loads}

/-- A load reads a word of `L`: its pointer's word, its offset and the word read. -/
theorem stmtIn_load {d p : V} {off : ℕ} :
    StmtIn C rd σ L (.atom (.load d p off)) ↔ (σ p, off, σ d) ∈ L := Iff.rfl

/-- A statement that is no load is asked to hold. -/
theorem stmtIn_of {s : Stmt} (hs : Stmt.loadS s = none) (h : StmtOkC C rd σ s) :
    StmtIn C rd σ L s := by
  cases s with
  | atom a =>
    cases a <;> first
      | exact h
      | exact nomatch (show (some _ : Option (V × ℕ)) = none from hs)
  | _ => exact h

theorem blockIn_nil : BlockIn C rd σ L [] := fun _ h ↦ absurd h List.not_mem_nil

theorem blockIn_cons {s : Stmt} {ss : List Stmt} :
    BlockIn C rd σ L (s :: ss) ↔ StmtIn C rd σ L s ∧ BlockIn C rd σ L ss := by
  simp [BlockIn]

theorem blockIn_append {xs ys : List Stmt} :
    BlockIn C rd σ L (xs ++ ys) ↔ BlockIn C rd σ L xs ∧ BlockIn C rd σ L ys := by
  simp only [BlockIn, List.mem_append]
  exact ⟨fun h ↦ ⟨fun s hs ↦ h s (Or.inl hs), fun s hs ↦ h s (Or.inr hs)⟩,
    fun h s hs ↦ hs.elim (h.1 s) (h.2 s)⟩

/-- Blocks in a row, a block an index. -/
theorem blockIn_blocks {n : ℕ} {f : ℕ → List Stmt} (h : ∀ i < n, BlockIn C rd σ L (f i)) :
    BlockIn C rd σ L ((List.range n).map f).flatten := by
  intro s hs
  obtain ⟨_, hl, hs⟩ := List.mem_flatten.mp hs
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
  exact h i (List.mem_range.mp hi) s hs

theorem stmtIn_mono (hL : ∀ x ∈ L, x ∈ L') : ∀ s : Stmt, StmtIn C rd σ L s → StmtIn C rd σ L' s
  | .atom a, h => by
    cases a <;> first | exact hL _ h | exact h
  | .ite _ _ _, h => h
  | .match_ _ _, h => h
  | .call _ _ _, h => h
  | .callIf _ _ _, h => h
  | .dispatch _ _ _ _, h => h
  | .ret _, h => h

/-- A block's loads among `L` are among any list that has `L`'s words. -/
theorem BlockIn.mono {ss : List Stmt} (h : BlockIn C rd σ L ss) (hL : ∀ x ∈ L, x ∈ L') :
    BlockIn C rd σ L' ss := fun s hs ↦ stmtIn_mono hL s (h s hs)

theorem stmtIn_ok (hL : LoadsHeld rd L) : ∀ s : Stmt, StmtIn C rd σ L s → StmtOkC C rd σ s
  | .atom a, h => by
    cases a <;> first | exact hL _ h | exact h
  | .ite _ _ _, h => h
  | .match_ _ _, h => h
  | .call _ _ _, h => h
  | .callIf _ _ _, h => h
  | .dispatch _ _ _ _, h => h
  | .ret _, h => h

/-- **A block whose loads are among `L` holds on a memory that holds `L`.** -/
theorem BlockIn.blockOkC {ss : List Stmt} (h : BlockIn C rd σ L ss) (hL : LoadsHeld rd L) :
    BlockOkC C rd σ ss := fun s hs ↦ stmtIn_ok hL s (h s hs)

/-- **Each load of a block whose loads are among `L` is in `L`**: its pointer's word, its offset
and the word read. -/
theorem BlockIn.loadS {ss : List Stmt} (h : BlockIn C rd σ L ss) :
    ∀ q ∈ ss.filterMap Stmt.loadS, ∃ v, (σ q.1, q.2, v) ∈ L := by
  intro q hq
  obtain ⟨s, hs, hsq⟩ := List.mem_filterMap.mp hq
  have hin := h s hs
  cases s with
  | atom a =>
    cases a <;> first
      | exact nomatch (show (none : Option (V × ℕ)) = some q from hsq)
      | (obtain rfl : (_, _) = q := Option.some.inj hsq
         exact ⟨_, hin⟩)
  | _ => exact nomatch (show (none : Option (V × ℕ)) = some q from hsq)

end

end LeanVM.Guest.B1.Pcs
