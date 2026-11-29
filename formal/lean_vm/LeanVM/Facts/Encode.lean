/-
  LeanVM.Facts.Encode

  The statement's encodings (`Machine.Encode`), each type's stated directly.
-/

module

public import Statement.LeanVmGuest

/-!
# The statement's encodings, unfolded

The statement builds every encoding from four primitives (a number, a pair, a list, a function of
`Fin n`) and gives every other type through `Encode.via`. These lemmas state each type's encoding
as its fields' encodings appended (right-nested, as the tuples are), so proofs rewrite with them
rather than unfold the instances.
-/

namespace LeanVM.Machine

open LeanVM.Parameters LeanVM.Semantics Common LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Node

public section

variable {α β : Type} [Encode α] [Encode β]

/-! ## The primitives -/

@[simp] theorem encode_nat (n : ℕ) : encode n = [n] := rfl

@[simp] theorem encode_prod (a : α) (b : β) : encode (a, b) = encode a ++ encode b := rfl

theorem encode_list (l : List α) : encode l = l.length :: l.flatMap encode := rfl

theorem encode_fun {n : ℕ} (f : Fin n → α) : encode f = (List.ofFn f).flatMap encode := rfl

/-! ## Numbers, words, vectors, options -/

@[simp] theorem encode_fin_val {n : ℕ} (i : Fin n) : encode i = [i.val] := rfl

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

@[simp] theorem encode_forward {S : Type} [Encode S] (x : S) :
    encode (PermutationQuery.forward x) = 0 :: encode x := rfl

@[simp] theorem encode_inverse {S : Type} [Encode S] (y : S) :
    encode (PermutationQuery.inverse y) = 1 :: encode y := rfl

@[simp] theorem encode_publicInput (p : PublicInput) : encode p = encode p.lanes := rfl

theorem encode_derefMode (m : DerefMode) : encode m = [m.ctorIdx] := rfl

theorem encode_keccakOutputCells (c : KeccakOutputCells) : encode c = [c.ctorIdx] := rfl

@[simp] theorem encode_derefMode_cell : encode DerefMode.cell = [0] := rfl
@[simp] theorem encode_derefMode_pc : encode DerefMode.pc = [1] := rfl
@[simp] theorem encode_derefMode_fp : encode DerefMode.fp = [2] := rfl

@[simp] theorem encode_keccakOutputCells_one : encode KeccakOutputCells.one = [0] := rfl
@[simp] theorem encode_keccakOutputCells_two : encode KeccakOutputCells.two = [1] := rfl
@[simp] theorem encode_keccakOutputCells_all : encode KeccakOutputCells.all = [2] := rfl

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

@[simp] theorem encode_keccak (om : Fin 4 → K) (t b c o : K) (i j : Bool) (n : KeccakOutputCells) :
    encode (LeanIsaInstruction.keccak om t b c o i j n) = 5 :: encode (om, t, b, c, o, i, j, n) :=
  rfl

theorem encode_program (p : LeanIsaProgram) :
    encode p = encode p.logSize ++ encode p.instructions := rfl

theorem encode_opening (o : Opening) :
    encode o = encode o.leafIndex ++ (encode o.leaf ++ encode o.path) := rfl

theorem encode_proof (π : Proof) : encode π = encode π.stream ++ encode π.openings := rfl

theorem encode_execution {program : LeanIsaProgram} (t : Execution program) :
    encode t = encode t.logMemorySize ++ encode t.memory ++ encode t.stepCount := rfl

/-! ## A decoding's types -/

theorem encode_xmssPublicKey (k : HashSig.PublicKey) :
    encode k = encode k.root ++ encode k.parameter := rfl

theorem encode_sphincsPublicKey (k : Sphincs.PublicKey) :
    encode k = encode k.publicSeed ++ encode k.root := rfl

theorem encode_xmssLayerSignature (σ : LeanXmss.LayerSignature) :
    encode σ = encode σ.randomizer ++ (encode σ.chainValues ++ encode σ.authenticationPath) := rfl

theorem encode_xmssSignature (σ : LeanXmss.Signature) :
    encode σ = encode σ.leafIndex ++ encode σ.layers := rfl

theorem encode_forsTreeOpening (o : Sphincs.ForsTreeOpening) :
    encode o = encode o.secret ++ encode o.path := rfl

theorem encode_sphincsLayerSignature {layer : Sphincs.Layer} (σ : Sphincs.LayerSignature layer) :
    encode σ = encode σ.counter ++ (encode σ.chainValues ++ encode σ.authenticationPath) := rfl

theorem encode_sphincsSignature (σ : Sphincs.Signature) :
    encode σ = encode σ.randomizer ++ encode σ.forsOpening ++
      (List.ofFn fun l ↦ encode (σ.layers l)).flatten := rfl

theorem encode_bytecodeClaim (c : BytecodeClaim) :
    encode c = encode c.bytecodePoint ++ encode c.bytecodeValue := rfl

theorem encode_daClaim (c : DaClaim) :
    encode c = encode c.daRoot ++ encode c.membershipChallenge := rfl

theorem encode_matrixWitness (m : Da.MatrixWitness) : encode m = encode m.rows := rfl

theorem encode_nodeClaims (c : NodeClaims) :
    encode c = encode c.xmss ++ (encode c.sphincs ++ encode c.daDigest) := rfl

theorem encode_nodeStatement (s : NodeStatement) :
    encode s = encode s.claims ++ encode s.deferredClaim := rfl

theorem encode_child (c : Child) :
    encode c = encode c.statement ++ (encode c.freshClaim ++ encode c.proof) := rfl

theorem encode_batchingHints (h : BatchingHints) :
    encode h = encode h.lambdaGrindNonce ++
      (encode h.sumcheckMessages ++ encode h.finalBytecodeValue) := rfl

theorem encode_nodeWitness (w : NodeWitness) :
    encode w = encode w.children ++ (encode w.xmssSignatures ++ (encode w.sphincsSignatures ++
      (encode w.daMatrix ++ encode w.batchingHints))) := rfl

theorem encode_decoding (d : Decoding) :
    encode d = encode d.seed ++ (encode d.statement ++ encode d.witness) := rfl

end

end LeanVM.Machine
