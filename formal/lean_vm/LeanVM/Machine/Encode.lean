module

public import LeanVM.Machine.Simulate

/-!
# The two machines' encodings agree

`Compat α`: the compiler's machine encodes `α` without closures (`Compat.free`), and its encoding,
translated, is the statement's (`Compat.tr`). Instances for every type the extractor and the guest
decoder read or output.
-/

namespace LeanVM.Machine

open LeanVM.Cost (MachineValue)
open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

public section

theorem closureFreeList_iff :
    ∀ l : List MachineValue, closureFreeList l = true ↔ ∀ x ∈ l, closureFree x = true
  | [] => by simp [closureFreeList]
  | x :: xs => by simp [closureFreeList, closureFreeList_iff xs]

@[simp] theorem closureFree_nat (n : ℕ) : closureFree (.nat n) = true := rfl

@[simp] theorem closureFree_constructor (k : ℕ) (fs : List MachineValue) :
    closureFree (.constructor k fs) = true ↔ ∀ x ∈ fs, closureFree x = true := by
  rw [← closureFreeList_iff]; rfl

@[simp] theorem closureFree_array (xs : Array MachineValue) :
    closureFree (.array xs) = true ↔ ∀ x ∈ xs, closureFree x = true := by
  rw [show closureFree (.array xs) = closureFreeList xs.toList from rfl, closureFreeList_iff]
  simp

theorem closureFree_ofList : ∀ l : List MachineValue, (∀ x ∈ l, closureFree x = true) →
    closureFree (MachineValue.ofList l) = true
  | [], _ => rfl
  | x :: xs, h => by
    simp only [MachineValue.ofList, closureFree_constructor, List.mem_cons, forall_eq_or_imp]
    refine ⟨h x (.head _), ?_⟩
    simpa using closureFree_ofList xs fun y hy ↦ h y (.tail _ hy)

@[simp] theorem closureFree_ofList_iff (l : List MachineValue) :
    closureFree (MachineValue.ofList l) = true ↔ ∀ x ∈ l, closureFree x = true := by
  refine ⟨fun h ↦ ?_, closureFree_ofList l⟩
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [MachineValue.ofList, closureFree_constructor, List.mem_cons, forall_eq_or_imp,
      List.not_mem_nil, false_imp_iff, implies_true, and_true] at h ⊢
    exact ⟨h.1, ih h.2⟩

/-- The compiler's machine encodes `α` without closures, and its encoding translated is the
statement's. -/
class Compat (α : Type) [Cost.MachineEncoding α] [Encode α] : Prop where
  /-- Without closures. -/
  free : ∀ x : α, closureFree (Cost.encodeValue x) = true
  /-- Translated, the statement's. -/
  tr : ∀ (keys : List (ℕ × ℕ)) (x : α), trValue keys (Cost.encodeValue x) = encode x

attribute [simp] Compat.free Compat.tr

@[simp] theorem closureFree_ofBool (b : Bool) : closureFree (MachineValue.ofBool b) = true := by
  cases b <;> rfl

attribute [simp] trValue_ofBool trValue_ofList

/-- One unfolding of the compiler's encoding at the top, the encodings inside it left as they
are. -/
macro "unfold_top" : tactic =>
  `(tactic| simp (config := { singlePass := true }) only [Cost.encodeValue, encode])

instance : Compat UInt64 := ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [Cost.encodeValue, encode]⟩
instance : Compat ℕ := ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [Cost.encodeValue, encode]⟩
instance {n : ℕ} : Compat (Fin n) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [Cost.encodeValue, encode]⟩
instance : Compat Bool where
  free b := by cases b <;> rfl
  tr keys b := by cases b <;> rfl
instance {w : ℕ} : Compat (BitVec w) :=
  ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [Cost.encodeValue, encode]⟩
instance : Compat K := ⟨fun _ ↦ rfl, fun _ _ ↦ by simp [Cost.encodeValue, encode]⟩

instance : Compat E where
  free x := by unfold_top; simp
  tr keys x := by unfold_top; simp

instance {α : Type} [Cost.MachineEncoding α] [Encode α] [Compat α] : Compat (List α) where
  free l := closureFree_ofList _ (by simp)
  tr keys l := by unfold_top; simp [trValue_ofList, Function.comp_def]

instance {α β : Type} [Cost.MachineEncoding α] [Encode α] [Compat α] [Cost.MachineEncoding β]
    [Encode β] [Compat β] : Compat (α × β) where
  free p := by unfold_top; simp
  tr keys p := by unfold_top; simp

instance {α : Type} [Cost.MachineEncoding α] [Encode α] [Compat α] : Compat (Option α) where
  free o := by cases o <;> unfold_top <;> simp
  tr keys o := by cases o <;> unfold_top <;> simp

instance {α : Type} [Cost.MachineEncoding α] [Encode α] [Compat α] {n : ℕ} :
    Compat (Vector α n) where
  free v := by unfold_top; simp
  tr keys v := by unfold_top; simp [Function.comp_def]

theorem tr_encodeFiniteFunction {α : Type} [Cost.MachineEncoding α] [Encode α] [Compat α]
    {n : ℕ} (keys : List (ℕ × ℕ)) (f : Fin n → α) :
    trValue keys (Cost.encodeFiniteFunction f) = encodeFiniteFunction f := by
  simp [Cost.encodeFiniteFunction, encodeFiniteFunction, Array.map_ofFn, Function.comp_def]

theorem free_encodeFiniteFunction {α : Type} [Cost.MachineEncoding α] [Encode α] [Compat α]
    {n : ℕ} (f : Fin n → α) : closureFree (Cost.encodeFiniteFunction f) = true := by
  simp [Cost.encodeFiniteFunction, Array.mem_ofFn]

attribute [simp] tr_encodeFiniteFunction free_encodeFiniteFunction

instance {α : Type} [Cost.MachineEncoding α] [Encode α] [Compat α] {n : ℕ} :
    Compat (Fin n → α) where
  free f := free_encodeFiniteFunction f
  tr keys f := tr_encodeFiniteFunction keys f

instance {S : Type} [Cost.MachineEncoding S] [Encode S] [Compat S] :
    Compat (PermutationQuery S) where
  free q := by cases q <;> unfold_top <;> simp
  tr keys q := by cases q <;> unfold_top <;> simp

instance : Compat PublicInput where
  free p := by unfold_top; simp
  tr keys p := by unfold_top; simp

instance : Compat DerefMode where
  free m := by cases m <;> rfl
  tr keys m := by cases m <;> rfl

instance : Compat KeccakOutputCells where
  free m := by cases m <;> rfl
  tr keys m := by cases m <;> rfl

instance : Compat LeanIsaInstruction where
  free i := by cases i <;> unfold_top <;> simp <;> rename_i x <;> cases x <;> rfl
  tr keys i := by cases i <;> unfold_top <;> simp <;> rename_i x <;> cases x <;> rfl

instance : Compat LeanIsaProgram where
  free p := by unfold_top; simp
  tr keys p := by unfold_top; simp

instance : Compat Opening where
  free o := by unfold_top; simp
  tr keys o := by unfold_top; simp [Function.comp_def]

instance : Compat Proof where
  free p := by unfold_top; simp
  tr keys p := by unfold_top; simp [Function.comp_def]

instance {program : LeanIsaProgram} : Compat (Execution program) where
  free t := by unfold_top; simp
  tr keys t := by unfold_top; simp

/-! ## The guest decoder's types -/

instance : Compat HashSig.PublicKey where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp

instance : Compat Sphincs.PublicKey where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp

instance : Compat LeanXmss.LayerSignature where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp

instance : Compat LeanXmss.Signature where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp

instance : Compat Sphincs.ForsTreeOpening where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp

instance (layer : Sphincs.Layer) : Compat (Sphincs.LayerSignature layer) where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp

instance : Compat Sphincs.Signature where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp [Function.comp_def]

instance : Compat BytecodeClaim where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp [Function.comp_def]

instance : Compat DaClaim where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp [Function.comp_def]

instance : Compat Da.MatrixWitness where
  free x := by unfold_top; simp (config := { contextual := true })
  tr keys x := by unfold_top; simp [Function.comp_def]

instance : Compat NodeClaims where
  free x := by
    show closureFree (.constructor 0 [Cost.encodeValue x.xmss, Cost.encodeValue x.sphincs,
      Cost.encodeValue x.daDigest]) = true
    simp
  tr keys x := by
    show trValue keys (.constructor 0 [Cost.encodeValue x.xmss, Cost.encodeValue x.sphincs,
      Cost.encodeValue x.daDigest]) =
      .block 0 #[encode x.xmss, encode x.sphincs, encode x.daDigest]
    simp

instance : Compat NodeStatement where
  free x := by
    show closureFree (.constructor 0 [Cost.encodeValue x.claims,
      Cost.encodeValue x.deferredClaim]) = true
    simp
  tr keys x := by
    show trValue keys (.constructor 0 [Cost.encodeValue x.claims,
      Cost.encodeValue x.deferredClaim]) =
      .block 0 #[encode x.claims, encode x.deferredClaim]
    simp

instance : Compat Child where
  free x := by
    show closureFree (.constructor 0 [Cost.encodeValue x.statement, Cost.encodeValue x.freshClaim,
      Cost.encodeValue x.proof]) = true
    simp
  tr keys x := by
    show trValue keys (.constructor 0 [Cost.encodeValue x.statement, Cost.encodeValue x.freshClaim,
      Cost.encodeValue x.proof]) =
      .block 0 #[encode x.statement, encode x.freshClaim, encode x.proof]
    simp

instance : Compat BatchingHints where
  free x := by
    show closureFree (.constructor 0 [Cost.encodeValue x.lambdaGrindNonce,
      Cost.encodeValue x.sumcheckMessages, Cost.encodeValue x.finalBytecodeValue]) = true
    simp
  tr keys x := by
    show trValue keys (.constructor 0 [Cost.encodeValue x.lambdaGrindNonce,
      Cost.encodeValue x.sumcheckMessages, Cost.encodeValue x.finalBytecodeValue]) =
      .block 0 #[encode x.lambdaGrindNonce, encode x.sumcheckMessages, encode x.finalBytecodeValue]
    simp

instance : Compat NodeWitness where
  free x := by
    show closureFree (.constructor 0 [Cost.encodeValue x.children,
      Cost.encodeValue x.xmssSignatures, Cost.encodeValue x.sphincsSignatures,
      Cost.encodeValue x.daMatrix, Cost.encodeValue x.batchingHints]) = true
    simp
  tr keys x := by
    show trValue keys (.constructor 0 [Cost.encodeValue x.children,
      Cost.encodeValue x.xmssSignatures, Cost.encodeValue x.sphincsSignatures,
      Cost.encodeValue x.daMatrix, Cost.encodeValue x.batchingHints]) =
      .block 0 #[encode x.children, encode x.xmssSignatures, encode x.sphincsSignatures,
        encode x.daMatrix, encode x.batchingHints]
    simp

instance : Compat Decoding where
  free x := by
    show closureFree (.constructor 0 [Cost.encodeValue x.seed, Cost.encodeValue x.statement,
      Cost.encodeValue x.witness]) = true
    simp
  tr keys x := by
    show trValue keys (.constructor 0 [Cost.encodeValue x.seed, Cost.encodeValue x.statement,
      Cost.encodeValue x.witness]) =
      .block 0 #[encode x.seed, encode x.statement, encode x.witness]
    simp

end

end LeanVM.Machine
