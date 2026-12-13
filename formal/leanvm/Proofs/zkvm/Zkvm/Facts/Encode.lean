/-
  Zkvm.Facts.Encode

  The statement's encodings (`CostMachine.Encode`), each type's stated directly.
-/

module

public import Security.Snark
public import Security.LeanVm
public import Theory.Zkvm.CompletenessChoice
import Mathlib.Data.Nat.Notation

/-!
# The statement's encodings, unfolded

The statement builds every encoding from four primitives (a number, a pair, a list, a function of
`Fin n`) and gives every other type through `Encode.via`. These lemmas state each type's encoding
as its fields' encodings appended (right-nested, as the tuples are), so proofs rewrite with them
rather than unfold the instances.
-/

namespace LeanVM.CostMachine

open Cost.Machine

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common.Parameters Common.Transcript

public section

variable {α β : Type} [Encode α] [Encode β]

/-! ## The primitives -/

@[simp] theorem encode_nat (n : ℕ) : encode n = [n] := rfl

@[simp] theorem encode_prod (a : α) (b : β) : encode (a, b) = encode a ++ encode b := rfl

theorem encode_fun {n : ℕ} (f : Fin n → α) : encode f = (List.ofFn f).flatMap encode := rfl

/-! ## Numbers, words, vectors, options -/

@[simp] theorem encode_fin_val {n : ℕ} (i : Fin n) : encode i = [i.val] := rfl

@[simp] theorem encode_uint8 (x : UInt8) : encode x = [x.toNat] := rfl

@[simp] theorem encode_uint64 (x : UInt64) : encode x = [x.toNat] := rfl

@[simp] theorem encode_bitVec {w : ℕ} (v : BitVec w) : encode v = [v.toNat] := rfl

@[simp] theorem encode_bool (b : Bool) : encode b = [if b then 1 else 0] := by
  cases b <;> rfl

@[simp] theorem encode_K (a : K) : encode a = [a.lane.toNat] := rfl

theorem encode_E (x : E) : encode x = encode (x.limb 0) ++ encode (x.limb 1) := rfl

theorem encode_vector {n : ℕ} (v : Vector α n) : encode v = v.toList.flatMap encode := by
  rw [show encode v = encode v.get from rfl, encode_fun]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h _
  simp [Vector.get]

@[simp] theorem encode_none : encode (none : Option α) = [0] := rfl

@[simp] theorem encode_some (a : α) : encode (some a) = 1 :: encode a := by
  show 1 :: [a].flatMap encode = _
  rw [List.flatMap_singleton]

/-! ## The ISA -/

theorem encode_derefMode (m : DerefMode) : encode m = [m.ctorIdx] := rfl

theorem encode_keccakFlags (f : KeccakFlags) :
    encode f = [(LeanVM.Arithmetization.keccakFlagWord f).lane.toNat] := rfl

/-! The instructions: the tag, then the tuple of the operands. -/

@[simp] theorem encode_xor (a b c : K) :
    encode (LeanIsaInstruction.xor a b c) = 0 :: encode (a, b, c) := rfl

@[simp] theorem encode_mulNative (a b c : K) :
    encode (LeanIsaInstruction.mulNative a b c) = 1 :: encode (a, b, c) := rfl

@[simp] theorem encode_setConstant (o : K) (k : E) :
    encode (LeanIsaInstruction.setConstant o k) = 2 :: encode (o, k) := rfl

@[simp] theorem encode_deref (a b c : K) (m : DerefMode) :
    encode (LeanIsaInstruction.deref a b c m) = 3 :: encode (a, b, c, m) := rfl

@[simp] theorem encode_jump (c d f : K) :
    encode (LeanIsaInstruction.jump c d f) = 4 :: encode (c, d, f) := rfl

@[simp] theorem encode_keccak (om : Fin 4 → K) (t b c o : K) (x : Fin 2 → K)
    (f : KeccakFlags) :
    encode (LeanIsaInstruction.keccak om t b c o x f) = 5 :: encode (om, t, b, c, o, x, f) :=
  rfl

/-! ## The proof -/

/-- A proof: its length, then its bytes. -/
theorem encode_proof (π : Iop.Proof) : encode π = π.length :: π.map (·.toNat) := by
  rw [List.map_eq_flatMap]
  rfl

theorem length_encode_proof (π : Iop.Proof) : (encode π).length = π.length + 1 := by
  rw [encode_proof, List.length_cons, List.length_map]

end

end LeanVM.CostMachine
