/-
  LeanVM.Guest.B1.Digest.AtomIdx

  A body's atoms indexed by the value each is searched by, and the kernel's forms of the chain,
  load and product checks reading the index, equal to the checks.
-/

module

public import LeanVM.Guest.B1.Digest.Steps
public import LeanVM.Guest.B2C.KernelList
import LeanVM.Guest.TrieFacts
public import LeanVM.Guest.Check

/-!
# Searches by key

The checkers search a body's atoms for the one defining a value (`atoms.any (isLoadAt x p o)`,
`mulOf atoms x`, …), a pass over the body each. `atomIdx atoms` holds the atoms by their key
`searchKey` (the value an atom defines, a `KECCAK`'s first output, a range check's value), each
bucket in the body's order (`cands_eq`), so a search reads one bucket (`any_cands`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak

open scoped VDec

@[expose] public section

/-! ## The index -/

/-- The value an atom is searched by. -/
def searchKey : Atom → Option ℕ
  | .const d _ | .add d _ _ | .mul d _ _ | .copy d _ | .load d _ _ => some d.idx
  | .keccak _ outs _ => outs.head?.map V.idx
  | .rangeCheck x _ _ _ _ => some x.idx
  | _ => none

/-- The bucket of key `k`. -/
noncomputable def cands (T : Exec.Trie (List Atom)) (k : ℕ) : List Atom :=
  Option.rec (motive := fun _ => List Atom) [] (fun b => b) (Check.getF T k)

/-- The bucket of the value `x`. -/
noncomputable def bucket (T : Exec.Trie (List Atom)) (x : V) : List Atom := cands T x.idx

/-- An atom added in front of its key's bucket. -/
noncomputable def idxAdd (a : Atom) (t : Exec.Trie (List Atom)) : Exec.Trie (List Atom) :=
  Option.rec (motive := fun _ => Exec.Trie (List Atom)) t
    (fun k => Check.setF (a :: cands t k) (Nat.succ k) t k) (searchKey a)

/-- The atoms of `l` added in order, each trie evaluated. -/
noncomputable def idxGo (l : List Atom) : Exec.Trie (List Atom) → Exec.Trie (List Atom) :=
  List.rec (motive := fun _ => Exec.Trie (List Atom) → Exec.Trie (List Atom)) (fun t => t)
    (fun a _ ih t => (idxAdd a t).seq ih) l

/-- **The index**: the atoms added from the last, so that each bucket is in the body's order. -/
noncomputable def atomIdx (atoms : List Atom) : Exec.Trie (List Atom) := idxGo atoms.reverse .nil

theorem cands_def (T : Exec.Trie (List Atom)) (k : ℕ) : cands T k = (Check.getF T k).getD [] := by
  unfold cands; cases Check.getF T k <;> rfl

theorem cands_idxAdd (a : Atom) (t : Exec.Trie (List Atom)) (k : ℕ) :
    cands (idxAdd a t) k = (if searchKey a = some k then [a] else []) ++ cands t k := by
  unfold idxAdd
  cases h : searchKey a with
  | none => simp
  | some n =>
    simp only [cands_def, Check.getF_eq, Check.setF_eq]
    rw [Check.get_set_eq _ _ _ _ _ (Nat.lt_two_pow_self (n := n + 1))]
    by_cases hk : k = n
    · subst hk; simp
    · simp [hk, Ne.symm hk]

theorem cands_idxGo (l : List Atom) (t : Exec.Trie (List Atom)) (k : ℕ) :
    cands (idxGo l t) k = (l.reverse.filter fun a => searchKey a == some k) ++ cands t k := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    show cands ((idxAdd a t).seq (idxGo l)) k = _
    rw [Exec.Trie.seq_eq, ih, cands_idxAdd, List.reverse_cons, List.filter_append]
    by_cases h : searchKey a = some k <;> simp [h]

/-- **The buckets**: the atoms of each key, in order. -/
theorem cands_eq (atoms : List Atom) (k : ℕ) :
    cands (atomIdx atoms) k = atoms.filter fun a => searchKey a == some k := by
  rw [atomIdx, cands_idxGo, List.reverse_reverse]
  exact List.append_nil _

theorem any_cands {atoms : List Atom} {k : ℕ} {p : Atom → Bool}
    (hp : ∀ a, p a = true → searchKey a = some k) : (cands (atomIdx atoms) k).any p = atoms.any p := by
  rw [cands_eq]
  induction atoms with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : searchKey a = some k
    · simp [ha, ih]
    · have : p a = false := Bool.eq_false_iff.mpr fun h => ha (hp a h)
      simp [ha, ih, this]

/-! ## Searches by key -/

variable {atoms : List Atom}

/-! ## Range checks and loads by value -/

/-- The bound of the first range check of `x`. -/
def rcOf (atoms : List Atom) (x : V) : Option V :=
  atoms.findSome? fun a => match a with
    | .rangeCheck x' _ _ _ k => if x' = x then some k else none
    | _ => none

theorem rcOf_sound {rd : Reader} {σ : Val} {atoms : List Atom} {x k : V}
    (h : rcOf atoms x = some k) (hat : ∀ a ∈ atoms, a.Holds rd σ) :
    ∃ y t1 t2 : E, LoadHolds rd (σ x) 0 t1 ∧ σ k = σ x * y ∧ LoadHolds rd y 0 t2 := by
  obtain ⟨a, ha, hs⟩ := List.exists_of_findSome?_eq_some h
  have := hat a ha
  cases a <;> simp only [reduceCtorEq] at hs
  rename_i x' y t1 t2 k'
  split at hs
  · rename_i hd
    obtain rfl := Option.some.inj hs
    subst hd
    exact ⟨σ y, σ t1, σ t2, this⟩
  · exact absurd hs (by simp)

end
end LeanVM.Guest.B1.Digest
