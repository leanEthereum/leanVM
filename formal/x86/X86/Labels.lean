module

public import X86.Basic

/-!
# Where every label of a program is, checked once

`Placed F k` asks that each label of `F` be the first of its name in the program, which deciding label by label
costs a scan of the program before it: quadratic in the program. Here one linear check does it for every function:
a tree from labels to positions (`LabelTree`, keyed by each label's bytes as a number, `labelKey`, so that the kernel
compares numbers, not strings) finds each label directive at its own position (`labelsAt`). As `find` is a function,
a label found at its own position has no other: it is the first of its name (`findIdx?_of_labelsAt`), so a function
is placed where it sits (`Placed.of_labelsAt`). The tree's order makes the lookups fast; nothing relies on it.
-/

namespace X86

@[expose] public section

/-- A label's bytes as a number, base 256. -/
def labelKey (l : Label) : Nat := l.toByteArray.data.toList.foldl (fun acc b => acc * 256 + b.toNat) 0

/-- A search tree from label keys to positions. -/
inductive LabelTree where
  | leaf
  | node (left : LabelTree) (key pos : Nat) (right : LabelTree)

/-- The position the tree gives a key. -/
def LabelTree.find : LabelTree → Nat → Option Nat
  | .leaf, _ => none
  | .node l k p r, x => if x = k then some p else if x < k then l.find x else r.find x

/-- Each label directive of `ds`, the first at position `o`, is found at its own position. -/
def labelsAt (t : LabelTree) : Nat → List Directive → Bool
  | _, [] => true
  | o, .label l :: ds => (t.find (labelKey l) == some o) && labelsAt t (o + 1) ds
  | o, _ :: ds => labelsAt t (o + 1) ds

theorem labelsAt_append {t : LabelTree} :
    ∀ {o : Nat} (a b : List Directive), labelsAt t o (a ++ b) = (labelsAt t o a && labelsAt t (o + a.length) b)
  | _, [], _ => by simp [labelsAt]
  | o, d :: a, b => by
    cases d <;> simp only [List.cons_append, labelsAt, labelsAt_append a b, List.length_cons, Bool.and_assoc] <;>
      rw [show o + 1 + a.length = o + (a.length + 1) by omega]

/-- The check over a list of pieces, piece after piece. -/
theorem labelsAt_flatten_cons {t : LabelTree} {o o' : Nat} {a : List Directive} {rest : List (List Directive)}
    (ha : labelsAt t o a = true) (hlen : o + a.length = o') (hrest : labelsAt t o' rest.flatten = true) :
    labelsAt t o (a :: rest).flatten = true := by
  rw [List.flatten_cons, labelsAt_append, ha, hlen, hrest]
  rfl

theorem find_of_labelsAt {t : LabelTree} :
    ∀ {ds : List Directive} {o p : Nat} {l : Label}, labelsAt t o ds = true → ds[p]? = some (.label l) →
      t.find (labelKey l) = some (o + p)
  | [], _, _, _, _, hp => by simp at hp
  | d :: ds, o, p, l, h, hp => by
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hp
      subst hp
      simp only [labelsAt, Bool.and_eq_true, beq_iff_eq] at h
      exact h.1
    | succ p =>
      simp only [List.getElem?_cons_succ] at hp
      have h' : labelsAt t (o + 1) ds = true := by
        cases d with
        | label l' => simp only [labelsAt, Bool.and_eq_true] at h; exact h.2
        | instr _ => exact h
        | byteArray _ => exact h
        | word _ _ => exact h
      rw [find_of_labelsAt h' hp]
      congr 1
      omega

/-- **A label found at its own position is the first of its name.** -/
theorem findIdx?_of_labelsAt {t : LabelTree} {ds : List Directive} (h : labelsAt t 0 ds = true) {p : Nat}
    {l : Label} (hp : ds[p]? = some (.label l)) : ds.findIdx? (· = .label l) = some p := by
  have hfp := find_of_labelsAt h hp
  obtain ⟨hlt, hpl⟩ := List.getElem?_eq_some_iff.mp hp
  rw [List.findIdx?_eq_some_iff_getElem]
  refine ⟨hlt, by simp [hpl], fun j hj => ?_⟩
  simp only [decide_eq_true_eq]
  intro hjl
  have hfj := find_of_labelsAt h (p := j) (List.getElem?_eq_some_iff.mpr ⟨by omega, hjl⟩)
  rw [hfp] at hfj
  simp at hfj
  omega

variable [Host]

/-- **A function is placed where it sits**, once the program's labels are checked. -/
theorem Placed.of_labelsAt {t : LabelTree} (ht : labelsAt t 0 Host.prog = true) {F : List Directive} {k : Nat}
    (hF : F.IsInfixAt Host.prog k) : Placed F k := by
  refine ⟨hF, fun j hj => ?_⟩
  unfold labelFirst
  split
  · next l hl => exact findIdx?_of_labelsAt ht (hF.getElem? (by rw [List.getElem?_eq_getElem hj, hl]))
  all_goals trivial

end

end X86
