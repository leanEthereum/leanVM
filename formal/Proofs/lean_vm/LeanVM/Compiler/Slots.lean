/-
  LeanVM.Compiler.Slots

  The jump tables' slots, and which functions read which.
-/

module

public import LeanVM.Compiler.Ir

/-!
# The jump tables' slots

The slots lie one after another past `main`'s own cells. `__jump_tables` writes the first `early` of them, whatever the
run does. Each other slot is of a group: a branch at the start of `main` writes the group's slots where the group's guard,
a cell of `main`'s frame, is not zero, and a call of `main` whose condition is that cell is the only way into the functions
that read them. So a function that runs finds every slot it reads written.

`Keys` says it as data, a check's input: each function's group (`0`: none), each group's guard and slots. `forFn` is the
slots as a function finds them, the ones it may not find written blank.
-/

namespace LeanVM.Compiler

open LeanVM.Core

@[expose] public section

/-- The groups of slots written only on some runs. -/
structure Keys where
  /-- The group of each function, four bits each: `0` for none. -/
  fns : Nat := 0
  /-- Group `k ≥ 1`, the `k - 1`-th: its guard, a cell of `main`'s frame, its first slot and the one past its last. -/
  groups : List (Cell × Nat × Nat) := []
  deriving Inhabited

/-- The group of the function `f`. -/
def Keys.fn (K : Keys) (f : FnId) : Nat := Nat.land (Nat.shiftRight K.fns (Nat.mul 4 f)) 15

/-- Group `k`. -/
def Keys.group (K : Keys) (k : Nat) : Option (Cell × Nat × Nat) :=
  match k with
  | 0 => none
  | k + 1 => K.groups[k]?

/-- The jump tables' slots. -/
structure Slots where
  vals : Array KVal
  /-- `__jump_tables` writes the slots before this one. -/
  early : Nat
  keys : Keys := {}
  deriving Inhabited

namespace Slots

/-- Slots that `__jump_tables` writes, all of them. -/
def ofArray (vals : Array KVal) : Slots := ⟨vals, vals.size, {}⟩

def size (S : Slots) : Nat := S.vals.size

def isEmpty (S : Slots) : Bool := S.vals.isEmpty

instance : GetElem? Slots Nat KVal fun S i => i < S.size where
  getElem S i h := S.vals[i]'h
  getElem? S i := S.vals[i]?

/-- A function of group `k` finds slot `s` written: `__jump_tables` writes it, or `main` with the slots of group `k`. -/
def sees (S : Slots) (k s : Nat) : Bool :=
  Nat.blt s S.early || match S.keys.group k with
    | some (_, a, b) => Nat.ble a s && Nat.blt s b
    | none => false

/-- A function of group `k` finds the `n` slots from `a` on written. -/
def seesRun (S : Slots) (k a n : Nat) : Bool :=
  Nat.ble (a + n) S.early || match S.keys.group k with
    | some (_, lo, hi) => Nat.ble lo a && Nat.ble (a + n) hi
    | none => false

theorem sees_of_run {S : Slots} {k a n i : Nat} (h : S.seesRun k a n = true) (hi : i < n) :
    S.sees k (a + i) = true := by
  unfold seesRun at h
  unfold sees
  split at h <;> simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Bool.or_false, Nat.blt_eq] at h ⊢ <;> omega

/-- The slots as a function of group `k` finds them: `0` in place of those it may not find written. -/
def forGroup (S : Slots) (k : Nat) : Array KVal :=
  (S.vals.toList.zipIdx.map fun x => bif S.sees k x.2 then x.1 else .const 0 0 0).toArray

/-- The slots as the function `f` finds them. -/
def forFn (S : Slots) (f : FnId) : Array KVal := S.forGroup (S.keys.fn f)

theorem forGroup_get (S : Slots) (k s : Nat) :
    (S.forGroup k)[s]? = S.vals[s]?.map fun v => bif S.sees k s then v else .const 0 0 0 := by
  simp only [forGroup, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList,
    Option.map_map, Nat.zero_add]
  rfl

theorem forGroup_of_sees {S : Slots} {k s : Nat} (h : S.sees k s = true) : (S.forGroup k)[s]? = S.vals[s]? := by
  rw [forGroup_get, h]
  simp

/-- A slot of a group's that is no `0` is one it finds written. -/
theorem forGroup_some {S : Slots} {k s : Nat} {v : KVal} (h : (S.forGroup k)[s]? = some v) :
    v = .const 0 0 0 ∨ S.sees k s = true ∧ S.vals[s]? = some v := by
  rw [forGroup_get] at h
  cases hs : S.sees k s with
  | true => rw [hs] at h; exact .inr ⟨rfl, by simpa using h⟩
  | false =>
      rw [hs] at h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
      exact .inl rfl

/-- `__jump_tables` writes what a function of no group finds. -/
theorem sees_zero {S : Slots} {s : Nat} : S.sees 0 s = true ↔ s < S.early := by
  simp [sees, Keys.group, Nat.blt_eq]

theorem sees_iff {S : Slots} {k s : Nat} : S.sees k s = true ↔
    s < S.early ∨ ∃ c a b, S.keys.group k = some (c, a, b) ∧ a ≤ s ∧ s < b := by
  unfold sees
  cases h : S.keys.group k with
  | none => simp [Nat.blt_eq]
  | some g => obtain ⟨c, a, b⟩ := g; simp [Nat.blt_eq, Nat.ble_eq, ← and_assoc]

end Slots

end
end LeanVM.Compiler
