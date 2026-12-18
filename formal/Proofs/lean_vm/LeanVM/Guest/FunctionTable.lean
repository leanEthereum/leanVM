/-
  LeanVM.Guest.FunctionTable

  The compiled functions' table, chunked as stored.
-/

module

public import LeanVM.Guest.Data.Functions
import all LeanVM.Guest.Data.Functions
public import LeanVM.Core.Code
import LeanVM.Guest.B2C.KernelList

/-!
# The function table, chunked

`functions_wellChunked`: every compiled function's chunks hold exactly its instructions, checked
once by the kernel. Apart from `Bytecode.lean` (the program `guest`, which imports the statement
of the guest), so that the kernel-checked certificates do not import that statement.
-/

namespace LeanVM.Guest

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- `l.length == n`, a step an element, counting `n` down by the recursor on its literal. -/
private noncomputable def lenEqR {α : Type} (l : List α) (n : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun n ↦ Nat.beq n 0)
    (fun _ _ r n ↦ Nat.casesOn (motive := fun _ ↦ Bool) n false r) l n

private theorem lenEqR_eq {α : Type} : ∀ (l : List α) (n : ℕ), lenEqR l n = (l.length == n)
  | [], n => by cases n <;> rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => by
    rw [show lenEqR (_ :: l) (n + 1) = lenEqR l n from rfl, lenEqR_eq l n, List.length_cons]
    simp

/-- `chunked`, by the recursors and the kernel's own operations. -/
private noncomputable def chunkedR (C : ℕ) (cs : List (List OffsetInstruction)) (n : ℕ) : Bool :=
  List.rec (motive := fun _ ↦ ℕ → Bool) (fun n ↦ Nat.beq n 0)
    (fun c cs r n ↦ Bool.rec (lenEqR c C && r (Nat.sub n C)) (cs.isEmpty && lenEqR c n) (Nat.ble n C)) cs n

private theorem chunkedR_eq (C : ℕ) : ∀ cs n, chunkedR C cs n = chunked C cs n
  | [], n => by cases n <;> rfl
  | c :: cs, n => by
    have e : chunkedR C (c :: cs) n =
        Bool.rec (lenEqR c C && chunkedR C cs (n - C)) (cs.isEmpty && lenEqR c n) (Nat.ble n C) := rfl
    rw [e, chunked, lenEqR_eq, lenEqR_eq, chunkedR_eq C cs]
    by_cases h : n ≤ C
    · simp only [Nat.ble_eq_true_of_le h, h, ↓reduceIte]
    · have hb : Nat.ble n C = false := Bool.eq_false_iff.mpr fun hb ↦ h (Nat.le_of_ble_eq_true hb)
      simp only [hb, h, ↓reduceIte]

/-- Every function's chunks hold exactly its instructions, by one kernel walk (`chunkedR`). -/
theorem functions_wellChunked : Data.functions.all (fun f ↦ chunked chunkSize f.chunks f.instructionCount) = true := by
  have h : ListK.allK Data.functions
      (fun f ↦ chunkedR chunkSize f.chunks f.instructionCount) = true := by
    decide +kernel
  simpa only [ListK.allK_eq, chunkedR_eq] using h

end
end LeanVM.Guest
