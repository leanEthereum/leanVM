/-
  LeanVM.Compiler.Map

  The back end's maps and sequences, written so that the kernel evaluates them: tries keyed by
  `ℕ`, maps of values and of names over them, and sequences built at their end.
-/

module

public import LeanVM.Core
public import LeanVM.Core.Trie
public import LeanVM.Compiler.Lib

/-!
# Maps the kernel evaluates

The back end runs compiled (`guest-backend`) and in the kernel (`decide +kernel`, `kernel_rfl`, on
whole programs), so its state is in structures the kernel reduces quickly: `Std.HashMap` does not
reduce there, `Std.TreeMap` does but slowly, an `Array` is a list (an index, a push and a size are
linear), and comparing two strings decodes both.

* `NMap α` (keys `ℕ`, a `Trie`, `LeanVM/Core/Trie.lean`), `PMap α` (keys `ℕ × ℕ`, a trie of tries), and the bucketed
  `VMap α` (keys `Core.V`, by `vKey`): a bucket holds the keys of one number, the last inserted first.
* `Rev α`: a sequence built at its end, as a reversed list with its length.

Each map's lemmas are its reads after a write (`get?_insert`, `get?_insertIfNew`), which is all the
back end's proofs use.
-/

namespace LeanVM.Compiler

open LeanVM.Core
open LeanVM.Core (V)

@[expose] public section

/-! ## Maps -/

/-- A map keyed by `ℕ`. -/
structure NMap (α : Type) where
  t : Trie α := .nil
  deriving Inhabited

namespace NMap

variable {α : Type}

/-- The value at key `k`. -/
def get? (m : NMap α) (k : ℕ) : Option α := m.t.get k

/-- Store `a` at key `k`. -/
def insert (m : NMap α) (k : ℕ) (a : α) : NMap α := ⟨m.t.set k a⟩

/-- Whether key `k` has a value. -/
def contains (m : NMap α) (k : ℕ) : Bool := (m.get? k).isSome

@[simp] theorem get?_empty (k : ℕ) : ({} : NMap α).get? k = none := rfl

theorem get?_insert (m : NMap α) (k : ℕ) (a : α) (k' : ℕ) :
    (m.insert k a).get? k' = if k' = k then some a else m.get? k' :=
  Trie.get_set _ _ _ _

end NMap

/-- A map keyed by pairs of `ℕ`: a trie of tries. -/
structure PMap (α : Type) where
  t : Trie (Trie α) := .nil
  deriving Inhabited

namespace PMap

variable {α : Type}

/-- The value at key `k`. -/
def get? (m : PMap α) (k : ℕ × ℕ) : Option α := (m.t.get k.1).bind (·.get k.2)

/-- Store `a` at key `k`. -/
def insert (m : PMap α) (k : ℕ × ℕ) (a : α) : PMap α :=
  ⟨m.t.set k.1 (((m.t.get k.1).getD .nil).set k.2 a)⟩

/-- Whether key `k` has a value. -/
def contains (m : PMap α) (k : ℕ × ℕ) : Bool := (m.get? k).isSome

/-- Store `a` at key `k` unless it has a value. -/
def insertIfNew (m : PMap α) (k : ℕ × ℕ) (a : α) : PMap α :=
  match m.get? k with
  | some _ => m
  | none => m.insert k a

@[simp] theorem get?_empty (k : ℕ × ℕ) : ({} : PMap α).get? k = none := rfl

theorem get?_insert (m : PMap α) (k : ℕ × ℕ) (a : α) (k' : ℕ × ℕ) :
    (m.insert k a).get? k' = if k' = k then some a else m.get? k' := by
  obtain ⟨k1, k2⟩ := k
  obtain ⟨k1', k2'⟩ := k'
  simp only [get?, insert, Trie.get_set, Prod.mk.injEq]
  by_cases h1 : k1' = k1
  · subst h1
    cases m.t.get k1' <;> by_cases h2 : k2' = k2 <;> simp [h2, Trie.get_set]
  · simp [h1]

end PMap

/-- A map keyed by triples of `ℕ` (a word's three limbs): a trie of `PMap`s. -/
structure TMap (α : Type) where
  t : Trie (PMap α) := .nil
  deriving Inhabited

namespace TMap

variable {α : Type}

/-- The value at key `k`. -/
def get? (m : TMap α) (k : ℕ × ℕ × ℕ) : Option α := (m.t.get k.1).bind (·.get? k.2)

/-- Store `a` at key `k`. -/
def insert (m : TMap α) (k : ℕ × ℕ × ℕ) (a : α) : TMap α :=
  ⟨m.t.set k.1 (((m.t.get k.1).getD {}).insert k.2 a)⟩

/-- Whether key `k` has a value. -/
def contains (m : TMap α) (k : ℕ × ℕ × ℕ) : Bool := (m.get? k).isSome

/-- Store `a` at key `k` unless it has a value. -/
def insertIfNew (m : TMap α) (k : ℕ × ℕ × ℕ) (a : α) : TMap α :=
  match m.get? k with
  | some _ => m
  | none => m.insert k a

@[simp] theorem get?_empty (k : ℕ × ℕ × ℕ) : ({} : TMap α).get? k = none := rfl

end TMap

/-- A key's number: the bucket of a `KMap` it is in. -/
class Keyed (κ : Type) where
  key : κ → ℕ

/-- A map keyed by `κ`, each key in the bucket of its number, the last inserted first. -/
structure KMap (κ α : Type) where
  t : Trie (List (κ × α)) := .nil
  deriving Inhabited

namespace KMap

variable {κ α : Type} [DecidableEq κ] [Keyed κ]

/-- The value at key `k`. -/
def get? (m : KMap κ α) (k : κ) : Option α :=
  ((m.t.get (Keyed.key k)).getD []).lookup k

/-- Store `a` at key `k`. -/
def insert (m : KMap κ α) (k : κ) (a : α) : KMap κ α :=
  ⟨m.t.set (Keyed.key k) ((k, a) :: (m.t.get (Keyed.key k)).getD [])⟩

/-- Whether key `k` has a value. -/
def contains (m : KMap κ α) (k : κ) : Bool := (m.get? k).isSome

/-- The value at key `k`, or `d`. -/
def getD (m : KMap κ α) (k : κ) (d : α) : α := (m.get? k).getD d

instance : GetElem? (KMap κ α) κ α (fun m k => m.contains k = true) where
  getElem m k h := (m.get? k).get (by simpa [contains] using h)
  getElem? m k := m.get? k

theorem getElem?_eq (m : KMap κ α) (k : κ) : m[k]? = m.get? k := rfl

@[simp] theorem get?_empty (k : κ) : ({} : KMap κ α).get? k = none := rfl

@[simp] theorem getElem?_empty (k : κ) : ({} : KMap κ α)[k]? = none := rfl

@[simp] theorem getD_empty (k : κ) (d : α) : ({} : KMap κ α).getD k d = d := rfl

theorem get?_insert (m : KMap κ α) (k : κ) (a : α) (k' : κ) :
    (m.insert k a).get? k' = if k' = k then some a else m.get? k' := by
  simp only [get?, insert, Trie.get_set]
  by_cases hk : Keyed.key k' = Keyed.key k
  · rw [ite_eq_left hk, Option.getD_some, List.lookup_cons, hk]
    by_cases e : k' = k
    · simp [e]
    · have : (k' == k) = false := beq_false_of_ne e
      simp [e, this]
  · rw [ite_eq_right hk]
    have : k' ≠ k := fun e => hk (e ▸ rfl)
    simp [this]

@[simp] theorem getElem?_insert (m : KMap κ α) (k : κ) (a : α) (k' : κ) :
    (m.insert k a)[k']? = if k' = k then some a else m[k']? :=
  get?_insert m k a k'

theorem getD_eq_getD_getElem? (m : KMap κ α) (k : κ) (d : α) : m.getD k d = (m[k]?).getD d := rfl

theorem contains_eq_isSome (m : KMap κ α) (k : κ) : m.contains k = (m[k]?).isSome := rfl

end KMap

/-- A value's number: twice its index for a value of no path and tag `0` (every value of the
guest's renumbered input, `V.n`), else odd, by its hash modulo a prime below `2^20`, which keeps
the trie shallow. Values of one number share a bucket. -/
def vKey (v : V) : ℕ :=
  if v.path.isEmpty && v.tag == 0 then 2 * v.idx else 2 * ((hash v).toNat % 1048573) + 1

instance : Keyed V := ⟨vKey⟩

/-- The places of values, by `vKey`. -/
abbrev VMap (α : Type) := KMap V α

/-- A name's number: its bytes folded modulo a prime past `2^20`. Names of one number share a
bucket. -/
def nameKey (s : String) : ℕ :=
  s.toByteArray.data.toList.foldl (fun n b => (n * 257 + b.toNat) % 1048583) 0

instance : Keyed String := ⟨nameKey⟩

/-- A function's number is its index (`FnId`). -/
instance : Keyed ℕ := ⟨id⟩

/-- A map keyed by functions (`FnId`). -/
abbrev FMap (α : Type) := KMap ℕ α

/-! ## Sequences built at their end -/

/-- A sequence built at its end: its elements in reverse, and its length. -/
structure Rev (α : Type) where
  rev : List α := []
  size : ℕ := 0
  size_eq : size = rev.length := by rfl

namespace Rev

variable {α : Type}

instance : Inhabited (Rev α) := ⟨{}⟩

/-- The elements in order. -/
def toList (r : Rev α) : List α := r.rev.reverse

/-- Add `a` at the end. -/
def push (r : Rev α) (a : α) : Rev α := ⟨a :: r.rev, r.size + 1, by rw [r.size_eq]; rfl⟩

/-- The last element. -/
def back? (r : Rev α) : Option α := r.rev.head?

/-- Without its last element. -/
def pop (r : Rev α) : Rev α := ⟨r.rev.tail, r.size - 1, by rw [r.size_eq, List.length_tail]⟩

/-- Add the elements of `l` at the end, in order. -/
def appendList (r : Rev α) (l : List α) : Rev α := l.foldl push r

@[simp] theorem toList_empty : ({} : Rev α).toList = [] := rfl

@[simp] theorem size_push (r : Rev α) (a : α) : (r.push a).size = r.size + 1 := rfl

@[simp] theorem size_empty : ({} : Rev α).size = 0 := rfl

@[simp] theorem toList_push (r : Rev α) (a : α) : (r.push a).toList = r.toList ++ [a] := by
  simp [toList, push]

@[simp] theorem toList_appendList (r : Rev α) (l : List α) :
    (r.appendList l).toList = r.toList ++ l := by
  induction l generalizing r with
  | nil => simp [appendList]
  | cons a l ih =>
    simp only [appendList, List.foldl_cons] at ih ⊢
    rw [ih, toList_push, List.append_assoc, List.singleton_append]

theorem size_eq_length (r : Rev α) : r.size = r.toList.length := by
  rw [r.size_eq, toList, List.length_reverse]

end Rev

end
end LeanVM.Compiler
