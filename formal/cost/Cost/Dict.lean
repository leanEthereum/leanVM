module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Logic.Function.Basic

/-!
# The dictionary

A map from numbers to numbers, `0` where never written: the RAM's memory above the heap, read and
written at the price of the key's limbs (`Cost/Runs.lean`, `DictOK`). A source threads one
dictionary linearly, as an explicit argument `d : Dict` and a result `Dict × α`; the compiler
checks the threading (a stale dictionary has no rule). Values are numbers (a position, an index, a
count); several tables share the one dictionary by disjoint key ranges (`k <<< 8 ||| tag`).
-/

namespace LeanVM.Ram

@[expose] public section

/-- A dictionary: its value at every key, `0` where never written. -/
@[ext] structure Dict where
  /-- The value at a key. -/
  get : ℕ → ℕ

namespace Dict

/-- The dictionary never written. -/
def empty : Dict := ⟨fun _ ↦ 0⟩

instance : Inhabited Dict := ⟨empty⟩

/-- `d` with key `k` set to `v`. -/
def set (d : Dict) (k v : ℕ) : Dict := ⟨Function.update d.get k v⟩

@[simp] theorem get_empty (k : ℕ) : empty.get k = 0 := rfl

@[simp] theorem get_set_self (d : Dict) (k v : ℕ) : (d.set k v).get k = v := by
  simp only [set, Function.update_self]

@[simp] theorem get_set_of_ne (d : Dict) {k j : ℕ} (v : ℕ) (h : j ≠ k) :
    (d.set k v).get j = d.get j := by
  simp only [set, Function.update_of_ne h]

theorem get_set (d : Dict) (k v j : ℕ) : (d.set k v).get j = if j = k then v else d.get j := by
  by_cases h : j = k
  · subst h; simp
  · simp [h]

end Dict

end

end LeanVM.Ram
