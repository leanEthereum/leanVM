module

public import Security.GuestSoundness
import LeanVM.Facts.Encode
import Mathlib.Data.Nat.Notation

/-!
# The flat encoders of an execution and of a decoding

The statement's encodings (`CostMachine.Encode`, `Security/CostMachine.lean` and the end of
`Security/GuestSoundness.lean`) written as plain loops for `ram_compile`: each type's encoder takes
the list that follows its numbers (`tail`) and conses onto it, so every number is consed once; a
list is its length, then its elements by structural recursion; a function of `Fin n` its values
from index `i` on, by recursion on `n - i`; a vector of bytes (a key, a message, a signature) its
list's; no type class.

* `flatExecution t = CostMachine.encode t` (`flatExecution_eq`): the memory's log-size, its words'
  limbs, the steps;
* `flatDecoding d = CostMachine.encode d` (`flatDecoding_eq`): the IV, the statement, the
  witness.
-/

namespace LeanVM.Ram.Lang.Flat

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.CostMachine

@[expose] public section

/-! ## Loops over `Fin n` -/

/-- The flattening of the values `F i, …, F (n - 1)`, then `tail`, given its step. -/
theorem finLoop_eq {β : Type} {n : ℕ} (F : Fin n → List β) (tail : List β) (G : ℕ → List β)
    (hG : ∀ i, G i = if h : i < n then F ⟨i, h⟩ ++ G (i + 1) else tail) :
    ∀ i, G i = ((List.ofFn F).drop i).flatten ++ tail := by
  intro i
  induction h : n - i generalizing i with
  | zero =>
    rw [hG, dite_eq_right_of_eq_false (by simp only [eq_iff_iff, iff_false, Nat.not_lt]; omega),
      List.drop_of_length_le (by simp only [List.length_ofFn]; omega)]
    rfl
  | succ k ih =>
    have hi : i < n := by omega
    rw [hG, dite_eq_left_of_eq_true (eq_true hi), ih (i + 1) (by omega)]
    conv => rhs; rw [List.drop_eq_getElem_cons (by simp only [List.length_ofFn]; exact hi)]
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

/-- A word of `E`: its three limbs. -/
def flatE (x : E) (tail : List ℕ) : List ℕ :=
  (x.limb 0).lane.toNat :: (x.limb 1).lane.toNat :: (x.limb 2).lane.toNat :: tail

theorem flatE_eq (x : E) (tail : List ℕ) : flatE x tail = encode x ++ tail := rfl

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

/-- Pairs of words, then `tail`. -/
def flatEPairs : List (E × E) → List ℕ → List ℕ
  | [], tail => tail
  | p :: ps, tail => flatE p.1 (flatE p.2 (flatEPairs ps tail))

theorem flatEPairs_eq (l : List (E × E)) (tail : List ℕ) :
    l.length :: flatEPairs l tail = encode l ++ tail :=
  listLoop_eq flatEPairs (fun p t ↦ flatE p.1 (flatE p.2 t)) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- A LeanDA symbol: its two limbs. -/
def flatSymbol (x : LeanDa.Symbol) (tail : List ℕ) : List ℕ :=
  x.lo.lane.toNat :: x.hi.lane.toNat :: tail

theorem flatSymbol_eq (x : LeanDa.Symbol) (tail : List ℕ) : flatSymbol x tail = encode x ++ tail :=
  rfl

/-- LeanDA symbols, then `tail`. -/
def flatSymbols : List LeanDa.Symbol → List ℕ → List ℕ
  | [], tail => tail
  | x :: xs, tail => flatSymbol x (flatSymbols xs tail)

theorem flatSymbols_eq (l : List LeanDa.Symbol) (tail : List ℕ) :
    l.length :: flatSymbols l tail = encode l ++ tail :=
  listLoop_eq flatSymbols flatSymbol flatSymbol_eq (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- Rows of symbols, then `tail`. -/
def flatRows : List (List LeanDa.Symbol) → List ℕ → List ℕ
  | [], tail => tail
  | r :: rs, tail => r.length :: flatSymbols r (flatRows rs tail)

theorem flatRows_eq (l : List (List LeanDa.Symbol)) (tail : List ℕ) :
    l.length :: flatRows l tail = encode l ++ tail :=
  listLoop_eq flatRows (fun r t ↦ r.length :: flatSymbols r t) flatSymbols_eq
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-! ## Bytes -/

/-- Bytes, then `tail`. -/
def flatBytes : List UInt8 → List ℕ → List ℕ
  | [], tail => tail
  | b :: bs, tail => b.toNat :: flatBytes bs tail

theorem flatBytes_eq (l : List UInt8) (tail : List ℕ) :
    l.length :: flatBytes l tail = encode l ++ tail :=
  listLoop_eq flatBytes (fun b t ↦ b.toNat :: t) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- A vector of bytes, then `tail`. -/
theorem flatBytes_vector {n : ℕ} (v : Vector UInt8 n) (tail : List ℕ) :
    flatBytes v.toList tail = encode v ++ tail := by
  rw [encode_vector]
  exact (List.cons.inj (flatBytes_eq v.toList tail)).2

/-! ## Claims and statements -/

/-- A leanXMSS claim: the key's bytes, the message's. -/
def flatXmssClaim (c : LeanXmssClaim) (tail : List ℕ) : List ℕ :=
  flatBytes c.1.bytes.toList (flatBytes c.2.bytes.toList tail)

theorem flatXmssClaim_eq (c : LeanXmssClaim) (tail : List ℕ) :
    flatXmssClaim c tail = encode c ++ tail := by
  rw [flatXmssClaim, flatBytes_vector, flatBytes_vector, ← List.append_assoc]
  rfl

/-- A leanSPHINCS claim: the key's bytes, the message's. -/
def flatSphincsClaim (c : LeanSphincsClaim) (tail : List ℕ) : List ℕ :=
  flatBytes c.1.bytes.toList (flatBytes c.2.bytes.toList tail)

theorem flatSphincsClaim_eq (c : LeanSphincsClaim) (tail : List ℕ) :
    flatSphincsClaim c tail = encode c ++ tail := by
  rw [flatSphincsClaim, flatBytes_vector, flatBytes_vector, ← List.append_assoc]
  rfl

/-- leanXMSS claims, then `tail`. -/
def flatXmssClaims : List LeanXmssClaim → List ℕ → List ℕ
  | [], tail => tail
  | c :: cs, tail => flatXmssClaim c (flatXmssClaims cs tail)

theorem flatXmssClaims_eq (l : List LeanXmssClaim) (tail : List ℕ) :
    l.length :: flatXmssClaims l tail = encode l ++ tail :=
  listLoop_eq flatXmssClaims flatXmssClaim flatXmssClaim_eq
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- leanSPHINCS claims, then `tail`. -/
def flatSphincsClaims : List LeanSphincsClaim → List ℕ → List ℕ
  | [], tail => tail
  | c :: cs, tail => flatSphincsClaim c (flatSphincsClaims cs tail)

theorem flatSphincsClaims_eq (l : List LeanSphincsClaim) (tail : List ℕ) :
    l.length :: flatSphincsClaims l tail = encode l ++ tail :=
  listLoop_eq flatSphincsClaims flatSphincsClaim flatSphincsClaim_eq
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- leanPCS statements, each its `40` bytes, then `tail`. -/
def flatLeanPcsStatements : List LeanPcs.Statement → List ℕ → List ℕ
  | [], tail => tail
  | s :: ss, tail => flatBytes s.toList (flatLeanPcsStatements ss tail)

theorem flatLeanPcsStatements_eq (l : List LeanPcs.Statement) (tail : List ℕ) :
    l.length :: flatLeanPcsStatements l tail = encode l ++ tail :=
  listLoop_eq flatLeanPcsStatements (fun s t ↦ flatBytes s.toList t) flatBytes_vector
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- A claim on the bytecode: its point, its value. -/
def flatBytecodeClaim (c : BytecodeClaim) (tail : List ℕ) : List ℕ :=
  c.bytecodePoint.length :: flatEs c.bytecodePoint (flatE c.bytecodeValue tail)

theorem flatBytecodeClaim_eq (c : BytecodeClaim) (tail : List ℕ) :
    flatBytecodeClaim c tail = encode c ++ tail := by
  rw [flatBytecodeClaim, flatEs_eq, flatE_eq]
  show _ = (encode c.bytecodePoint ++ encode c.bytecodeValue) ++ tail
  rw [List.append_assoc]

/-- A node statement: its claims' lists, its leanPCS statements, its DA digest, its deferred
claim. -/
def flatStatement (s : NodeStatement) (tail : List ℕ) : List ℕ :=
  s.claims.xmss.length :: flatXmssClaims s.claims.xmss
    (s.claims.sphincs.length :: flatSphincsClaims s.claims.sphincs
      (s.claims.leanPcs.length :: flatLeanPcsStatements s.claims.leanPcs
        (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail))))

theorem flatStatement_eq (s : NodeStatement) (tail : List ℕ) :
    flatStatement s tail = encode s ++ tail := by
  rw [flatStatement, flatBytecodeClaim_eq, flatDigest_eq, flatLeanPcsStatements_eq,
    flatSphincsClaims_eq, flatXmssClaims_eq]
  rw [encode_nodeStatement, encode_nodeClaims]
  simp only [List.append_assoc]

/-! ## Proofs -/

/-- A proof: its length, its bytes. -/
def flatProof (π : Proof) (tail : List ℕ) : List ℕ :=
  π.length :: flatBytes π tail

theorem flatProof_eq (π : Proof) (tail : List ℕ) : flatProof π tail = encode π ++ tail :=
  flatBytes_eq π tail

/-- A child: its statement, its proof's claim, its proof. -/
def flatChild (c : Child) (tail : List ℕ) : List ℕ :=
  flatStatement c.statement (flatBytecodeClaim c.freshClaim (flatProof c.proof tail))

theorem flatChild_eq (c : Child) (tail : List ℕ) : flatChild c tail = encode c ++ tail := by
  rw [flatChild, flatProof_eq, flatBytecodeClaim_eq, flatStatement_eq]
  rw [encode_child c]
  simp only [List.append_assoc]

/-- Children, then `tail`. -/
def flatChildren : List Child → List ℕ → List ℕ
  | [], tail => tail
  | c :: cs, tail => flatChild c (flatChildren cs tail)

theorem flatChildren_eq (l : List Child) (tail : List ℕ) :
    l.length :: flatChildren l tail = encode l ++ tail :=
  listLoop_eq flatChildren flatChild flatChild_eq (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-! ## Signatures -/

/-- Raw leanXMSS signatures with their claims, then `tail`. -/
def flatXmssRaws : List (LeanXmssClaim × LeanXmss.Signature) → List ℕ → List ℕ
  | [], tail => tail
  | p :: ps, tail => flatXmssClaim p.1 (flatBytes p.2.bytes.toList (flatXmssRaws ps tail))

theorem flatXmssRaws_eq (l : List (LeanXmssClaim × LeanXmss.Signature))
    (tail : List ℕ) : l.length :: flatXmssRaws l tail = encode l ++ tail :=
  listLoop_eq flatXmssRaws
    (fun p t ↦ flatXmssClaim p.1 (flatBytes p.2.bytes.toList t))
    (fun p t ↦ by rw [flatBytes_vector, flatXmssClaim_eq, ← List.append_assoc]; rfl)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- Raw leanSPHINCS signatures with their claims, then `tail`. -/
def flatSphincsRaws : List (LeanSphincsClaim × Sphincs.Signature) → List ℕ → List ℕ
  | [], tail => tail
  | p :: ps, tail => flatSphincsClaim p.1 (flatBytes p.2.bytes.toList (flatSphincsRaws ps tail))

theorem flatSphincsRaws_eq (l : List (LeanSphincsClaim × Sphincs.Signature)) (tail : List ℕ) :
    l.length :: flatSphincsRaws l tail = encode l ++ tail :=
  listLoop_eq flatSphincsRaws (fun p t ↦ flatSphincsClaim p.1 (flatBytes p.2.bytes.toList t))
    (fun p t ↦ by rw [flatBytes_vector, flatSphincsClaim_eq, ← List.append_assoc]; rfl)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-! ## The raw leanPCS statement's claims -/

/-- The raw leanPCS statement's claims, each its bytes and its opening proof, then `tail`. -/
def flatLeanPcsOpeningProofs : List OpenedLeanPcsClaim → List ℕ → List ℕ
  | [], tail => tail
  | p :: ps, tail => p.1.length :: flatBytes p.1 (flatProof p.2 (flatLeanPcsOpeningProofs ps tail))

theorem flatLeanPcsOpeningProofs_eq (l : List OpenedLeanPcsClaim) (tail : List ℕ) :
    l.length :: flatLeanPcsOpeningProofs l tail = encode l ++ tail :=
  listLoop_eq flatLeanPcsOpeningProofs (fun p t ↦ p.1.length :: flatBytes p.1 (flatProof p.2 t))
    (fun p t ↦ by rw [flatProof_eq, flatBytes_eq, ← List.append_assoc]; rfl)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-! ## The witness and the decoding -/

/-- The DA matrix with its claim, if any: `0`, or `1`, the claim's root and challenge, the rows. -/
def flatDaMatrix : Option (DaClaim × Da.MatrixWitness) → List ℕ → List ℕ
  | none, tail => 0 :: tail
  | some (c, m), tail =>
    1 :: flatDigest c.daRoot (flatE c.membershipChallenge (m.rows.length :: flatRows m.rows tail))

theorem flatDaMatrix_eq (o : Option (DaClaim × Da.MatrixWitness)) (tail : List ℕ) :
    flatDaMatrix o tail = encode o ++ tail := by
  match o with
  | none => rfl
  | some (c, m) =>
    rw [flatDaMatrix, flatRows_eq, flatE_eq, flatDigest_eq]
    rw [encode_some, encode_prod, encode_daClaim, encode_matrixWitness]
    simp only [List.append_assoc, List.cons_append]

/-- The merge's claim hashes, if any: `0`, or `1` and its two lists, each its length and its hashes'
bytes. -/
def flatMerge : Option (List LeanPcs.ClaimHash × List LeanPcs.ClaimHash) → List ℕ → List ℕ
  | none, tail => 0 :: tail
  | some (a, b), tail => 1 :: a.length :: flatLeanPcsStatements a (b.length :: flatLeanPcsStatements b tail)

theorem flatMerge_eq (o : Option (List LeanPcs.ClaimHash × List LeanPcs.ClaimHash)) (tail : List ℕ) :
    flatMerge o tail = encode o ++ tail := by
  match o with
  | none => rfl
  | some (a, b) =>
    rw [flatMerge, flatLeanPcsStatements_eq, flatLeanPcsStatements_eq, encode_some, encode_prod]
    simp only [List.append_assoc, List.cons_append]

/-- The batching's hints: the rounds' messages, the final value. -/
def flatHints (h : BatchingHints) (tail : List ℕ) : List ℕ :=
  h.sumcheckMessages.length :: flatEPairs h.sumcheckMessages (flatE h.finalBytecodeValue tail)

theorem flatHints_eq (h : BatchingHints) (tail : List ℕ) :
    flatHints h tail = encode h ++ tail := by
  rw [flatHints, flatE_eq, flatEPairs_eq, encode_batchingHints, List.append_assoc]

/-- A node's witness: its children, its raw signatures, its raw leanPCS statement's claims, its
merge's claim hashes, its DA matrix, its hints. -/
def flatWitness (w : NodeWitness) (tail : List ℕ) : List ℕ :=
  w.children.length :: flatChildren w.children
    (w.xmssSignatures.length :: flatXmssRaws w.xmssSignatures
      (w.sphincsSignatures.length :: flatSphincsRaws w.sphincsSignatures
        (w.leanPcsClaims.length :: flatLeanPcsOpeningProofs w.leanPcsClaims
          (flatMerge w.leanPcsMerge (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail))))))

theorem flatWitness_eq (w : NodeWitness) (tail : List ℕ) :
    flatWitness w tail = encode w ++ tail := by
  rw [flatWitness, flatHints_eq, flatDaMatrix_eq, flatMerge_eq, flatLeanPcsOpeningProofs_eq, flatSphincsRaws_eq,
    flatXmssRaws_eq, flatChildren_eq]
  rw [encode_nodeWitness w]
  simp only [List.append_assoc]

/-- **A decoding, flat**: its IV, its statement, its witness. -/
def flatDecoding (d : Decoding) : List ℕ :=
  flatDigest d.iv (flatStatement d.statement (flatWitness d.witness []))

theorem flatDecoding_eq (d : Decoding) : flatDecoding d = encode d := by
  rw [flatDecoding, flatWitness_eq, flatStatement_eq, flatDigest_eq, List.append_nil,
    encode_decoding]

end

end LeanVM.Ram.Lang.Flat
