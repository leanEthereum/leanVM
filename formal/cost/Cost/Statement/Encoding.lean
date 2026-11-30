module

public import Cost.Statement.Machine
public import Common.Statement.Field

/-!
# The encoding: a value as a list of numbers

The cost machine (`Cost/Statement/Machine.lean`) reads and writes lists of numbers. Four primitive
encodings: a number is itself; a pair, its two parts in order; a list, its length then its
elements; a function on `Fin n`, its values in order (its length is in its type). Every other type
is encoded as one of these (`Encode.via`): a structure as the tuple of its fields, a choice among
constructors as the constructor's index and its fields. Here the generic instances and the field
words; the proof system's types are `Snark/Statement/CostMachine.lean`'s, the guest's
`Guest/Statement/LeanVmGuest.lean`'s.
-/

namespace LeanVM.CostMachine

@[expose] public section

/-- A machine encoding of `α`. -/
class Encode (α : Type) where
  /-- The numbers of `a`. -/
  encode : α → List ℕ

export Encode (encode)

/-- The encoding of `α` as that of `f a`. -/
abbrev Encode.via {α β : Type} [Encode β] (f : α → β) : Encode α := ⟨fun a ↦ encode (f a)⟩

open LeanVM.Parameters

variable {α β : Type} [Encode α] [Encode β]

instance : Encode ℕ := ⟨fun n ↦ [n]⟩
instance : Encode (α × β) := ⟨fun (a, b) ↦ encode a ++ encode b⟩
instance : Encode (List α) := ⟨fun l ↦ l.length :: l.flatMap encode⟩
instance {n : ℕ} : Encode (Fin n → α) := ⟨fun f ↦ (List.ofFn f).flatMap encode⟩

instance {n : ℕ} : Encode (Fin n) := .via (·.val)
instance : Encode UInt64 := .via (·.toNat)
instance {w : ℕ} : Encode (BitVec w) := .via (·.toNat)
instance : Encode Bool := .via (·.toNat)
instance : Encode K := .via (·.lane)
instance : Encode E := .via (·.limb)
instance {n : ℕ} : Encode (Vector α n) := .via (·.get)
instance : Encode (Option α) := .via (·.toList)

end

end LeanVM.CostMachine
