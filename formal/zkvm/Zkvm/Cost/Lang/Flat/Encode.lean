module

public import Zkvm.Statement.CostMachine
import Zkvm.Facts.Encode

/-!
# The flat encoder of an execution

The statement's encoding of an execution (`CostMachine.Encode`, `Statement/CostMachine.lean`) written as
a plain loop for `ram_compile`, with the loops over `Fin n` and lists and the numbers' and words' encoders
the other flat encoders (`Encode.lean`) share: each type's encoder takes the list that follows its
numbers (`tail`) and conses onto it.

* `flatExecution t = CostMachine.encode t` (`flatExecution_eq`): the memory's log-size, its words'
  limbs, the steps.
-/

namespace LeanVM.Ram.Lang.Flat

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.CostMachine

@[expose] public section

/-! ## Loops over `Fin n` -/

/-- The flattening of the values `F i, …, F (n - 1)`, then `tail`, given its step. -/
theorem finLoop_eq {n : ℕ} (F : Fin n → List ℕ) (tail : List ℕ) (G : ℕ → List ℕ)
    (hG : ∀ i, G i = if h : i < n then F ⟨i, h⟩ ++ G (i + 1) else tail) :
    ∀ i, G i = ((List.ofFn F).drop i).flatten ++ tail := by
  intro i
  induction h : n - i generalizing i with
  | zero =>
    rw [hG, dite_eq_right_of_eq_false (by simp only [eq_iff_iff, iff_false, not_lt]; omega),
      List.drop_of_length_le (by simp only [List.length_ofFn]; omega)]
    rfl
  | succ k ih =>
    have hi : i < n := by omega
    rw [hG, dite_eq_left_of_eq_true (eq_true hi), ih (i + 1) (by omega)]
    conv_rhs => rw [List.drop_eq_getElem_cons (by simp only [List.length_ofFn]; exact hi)]
    simp

/-- A function of `Fin n` is its values' encodings, flattened. -/
theorem encode_fin {α : Type} [Encode α] {n : ℕ} (f : Fin n → α) :
    encode f = (List.ofFn fun i ↦ encode (f i)).flatten := by
  show (List.ofFn f).flatMap encode = _
  rw [List.flatMap_def, List.map_ofFn]
  rfl

/-! ## Loops over lists -/

/-- A loop over a list whose step conses its element's numbers: preceded by the length, the
list's encoding. -/
theorem listLoop_eq {α : Type} [Encode α] (L : List α → List ℕ → List ℕ)
    (g : α → List ℕ → List ℕ) (hg : ∀ a tail, g a tail = encode a ++ tail)
    (hnil : ∀ tail, L [] tail = tail) (hcons : ∀ a l tail, L (a :: l) tail = g a (L l tail))
    (l : List α) (tail : List ℕ) : l.length :: L l tail = encode l ++ tail := by
  have h : ∀ l : List α, L l tail = l.flatMap encode ++ tail := by
    intro l
    induction l with
    | nil => exact hnil tail
    | cons a l ih => rw [hcons, hg, ih, List.flatMap_cons, List.append_assoc]
  rw [h]
  rfl

/-! ## Numbers and words -/

/-- A word of `E`: its two limbs. -/
def flatE (x : E) (tail : List ℕ) : List ℕ :=
  (x.limb 0).lane.toNat :: (x.limb 1).lane.toNat :: tail

theorem flatE_eq (x : E) (tail : List ℕ) : flatE x tail = encode x ++ tail := rfl

/-- Bit vectors `f i, …, f (n - 1)`, then `tail`. -/
def flatBitsFrom {w n : ℕ} (f : Fin n → BitVec w) (i : ℕ) (tail : List ℕ) : List ℕ :=
  if h : i < n then (f ⟨i, h⟩).toNat :: flatBitsFrom f (i + 1) tail else tail
termination_by n - i

theorem flatBits_eq {w n : ℕ} (f : Fin n → BitVec w) (tail : List ℕ) :
    flatBitsFrom f 0 tail = encode f ++ tail := by
  rw [finLoop_eq (fun i ↦ encode (f i)) tail (flatBitsFrom f · tail)
    (fun i ↦ by rw [flatBitsFrom]; rfl) 0, List.drop_zero, encode_fin]

/-- Words `f i, …, f (n - 1)` of a memory, then `tail`. -/
def flatMemoryFrom {n : ℕ} (f : Fin n → E) (i : ℕ) (tail : List ℕ) : List ℕ :=
  if h : i < n then flatE (f ⟨i, h⟩) (flatMemoryFrom f (i + 1) tail) else tail
termination_by n - i

theorem flatMemory_eq {n : ℕ} (f : Fin n → E) (tail : List ℕ) :
    flatMemoryFrom f 0 tail = encode f ++ tail := by
  rw [finLoop_eq (fun i ↦ encode (f i)) tail (flatMemoryFrom f · tail)
    (fun i ↦ by rw [flatMemoryFrom]; rfl) 0, List.drop_zero, encode_fin]

/-- A Keccak digest: its four lanes. -/
def flatDigest (d : Digest256) (tail : List ℕ) : List ℕ :=
  d[0].toNat :: d[1].toNat :: d[2].toNat :: d[3].toNat :: tail

theorem flatDigest_eq (d : Digest256) (tail : List ℕ) : flatDigest d tail = encode d ++ tail := by
  obtain ⟨⟨l⟩, hl⟩ := d
  match l, hl with
  | [a, b, c, e], _ => rfl

/-! ## The execution -/

/-- **An execution, flat**: its memory's log-size `κ`, its `2^κ` words' limbs, its steps. -/
def flatExecution {prog : LeanIsaProgram} (t : Execution prog) : List ℕ :=
  t.logMemorySize :: flatMemoryFrom t.memory 0 [t.stepCount]

theorem flatExecution_eq {prog : LeanIsaProgram} (t : Execution prog) :
    flatExecution t = encode t := by
  rw [flatExecution, flatMemory_eq]
  rfl

end

end LeanVM.Ram.Lang.Flat
