module

public import Zkvm.Statement.CostMachine
public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CompletenessChoice
import Zkvm.Facts.Encode

/-!
# The flat encoders of an execution and of a proof

The statement's encodings (`CostMachine.Encode`, `Cost/Statement/Encoding.lean`,
`Zkvm/Statement/CostMachine.lean`) written as plain loops for `ram_compile`: each type's encoder takes
the list that follows its numbers (`tail`) and conses onto it, so every number is consed once; a
list is its length, then its elements by structural recursion; a function of `Fin n` its values
from index `i` on, by recursion on `n - i`; no type class.

`flatExecution t = Cost.Machine.encode t` (`flatExecution_eq`): the memory's log-size, its words'
limbs, the steps. A decoding's encoders are `Guest/Cost/Lang/Flat/Encode.lean`'s.
-/

namespace LeanVM.Ram.Lang.Flat

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash Common Common.Parameters
open LeanVM.Protocol.Compile Iop LeanVM.Protocol.Verifier LeanVM.CostMachine Common.Transcript
  Cost.Machine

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

/-! ## Lists -/

/-- Words of `E`, then `tail`. -/
def flatEs : List E → List ℕ → List ℕ
  | [], tail => tail
  | x :: xs, tail => flatE x (flatEs xs tail)

theorem flatEs_eq (l : List E) (tail : List ℕ) :
    l.length :: flatEs l tail = encode l ++ tail :=
  listLoop_eq flatEs flatE flatE_eq (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- Words of `K`, then `tail`. -/
def flatKs : List K → List ℕ → List ℕ
  | [], tail => tail
  | x :: xs, tail => x.lane.toNat :: flatKs xs tail

theorem flatKs_eq (l : List K) (tail : List ℕ) :
    l.length :: flatKs l tail = encode l ++ tail :=
  listLoop_eq flatKs (fun x t ↦ x.lane.toNat :: t) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- Keccak digests, then `tail`. -/
def flatDigests : List Digest256 → List ℕ → List ℕ
  | [], tail => tail
  | d :: ds, tail => flatDigest d (flatDigests ds tail)

theorem flatDigests_eq (l : List Digest256) (tail : List ℕ) :
    l.length :: flatDigests l tail = encode l ++ tail :=
  listLoop_eq flatDigests flatDigest flatDigest_eq (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- Pairs of words, then `tail`. -/
def flatEPairs : List (E × E) → List ℕ → List ℕ
  | [], tail => tail
  | p :: ps, tail => flatE p.1 (flatE p.2 (flatEPairs ps tail))

theorem flatEPairs_eq (l : List (E × E)) (tail : List ℕ) :
    l.length :: flatEPairs l tail = encode l ++ tail :=
  listLoop_eq flatEPairs (fun p t ↦ flatE p.1 (flatE p.2 t)) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- Rows of words, then `tail`. -/
def flatRows : List (List E) → List ℕ → List ℕ
  | [], tail => tail
  | r :: rs, tail => r.length :: flatEs r (flatRows rs tail)

theorem flatRows_eq (l : List (List E)) (tail : List ℕ) :
    l.length :: flatRows l tail = encode l ++ tail :=
  listLoop_eq flatRows (fun r t ↦ r.length :: flatEs r t) flatEs_eq
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-! ## Proofs -/

/-- A Merkle opening: its leaf's position, its leaf, its path. -/
def flatOpening (o : Opening) (tail : List ℕ) : List ℕ :=
  o.leafIndex :: o.leaf.length :: flatKs o.leaf (o.path.length :: flatDigests o.path tail)

theorem flatOpening_eq (o : Opening) (tail : List ℕ) :
    flatOpening o tail = encode o ++ tail := by
  rw [flatOpening, flatDigests_eq, flatKs_eq]
  show _ = (([o.leafIndex] ++ encode o.leaf) ++ encode o.path) ++ tail
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Openings, then `tail`. -/
def flatOpenings : List Opening → List ℕ → List ℕ
  | [], tail => tail
  | o :: os, tail => flatOpening o (flatOpenings os tail)

theorem flatOpenings_eq (l : List Opening) (tail : List ℕ) :
    l.length :: flatOpenings l tail = encode l ++ tail :=
  listLoop_eq flatOpenings flatOpening flatOpening_eq (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- Phases of openings, then `tail`. -/
def flatPhases : List (List Opening) → List ℕ → List ℕ
  | [], tail => tail
  | p :: ps, tail => p.length :: flatOpenings p (flatPhases ps tail)

theorem flatPhases_eq (l : List (List Opening)) (tail : List ℕ) :
    l.length :: flatPhases l tail = encode l ++ tail :=
  listLoop_eq flatPhases (fun p t ↦ p.length :: flatOpenings p t) flatOpenings_eq
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- A proof: its stream, its openings. -/
def flatProof (π : Proof) (tail : List ℕ) : List ℕ :=
  π.stream.length :: flatEs π.stream (π.openings.length :: flatPhases π.openings tail)

theorem flatProof_eq (π : Proof) (tail : List ℕ) : flatProof π tail = encode π ++ tail := by
  rw [flatProof, flatPhases_eq, flatEs_eq]
  show _ = (encode π.stream ++ encode π.openings) ++ tail
  rw [List.append_assoc]

end

end LeanVM.Ram.Lang.Flat
