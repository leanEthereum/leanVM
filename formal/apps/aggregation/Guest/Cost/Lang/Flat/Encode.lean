module

public import Zkvm.Cost.Lang.Flat.Encode
public import Guest.Statement.LeanVmGuest
import Zkvm.Facts.Encode
import Guest.Facts.Encode
import Mathlib.Data.Nat.Notation

/-!
# The flat encoders of a decoding

The guest's encodings (the end of `Guest/Statement/LeanVmGuest.lean`) written as plain loops for
`ram_compile`, as `Zkvm/Cost/Lang/Flat/Encode.lean` writes the proof system's:
`flatDecoding d = Cost.Machine.encode d` (`flatDecoding_eq`): the IV, the statement, the witness.
-/

namespace LeanVM.Ram.Lang.Flat

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Common.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.CostMachine Cost.Machine

@[expose] public section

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

/-- A claim on the bytecode: its point, its value. -/
def flatBytecodeClaim (c : BytecodeClaim) (tail : List ℕ) : List ℕ :=
  c.bytecodePoint.length :: flatEs c.bytecodePoint (flatE c.bytecodeValue tail)

theorem flatBytecodeClaim_eq (c : BytecodeClaim) (tail : List ℕ) :
    flatBytecodeClaim c tail = encode c ++ tail := by
  rw [flatBytecodeClaim, flatEs_eq, flatE_eq]
  show _ = (encode c.bytecodePoint ++ encode c.bytecodeValue) ++ tail
  rw [List.append_assoc]

/-- A node statement: its claims' lists, its DA digest, its deferred claim. -/
def flatStatement (s : NodeStatement) (tail : List ℕ) : List ℕ :=
  s.claims.xmss.length :: flatXmssClaims s.claims.xmss
    (s.claims.sphincs.length :: flatSphincsClaims s.claims.sphincs
      (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail)))

theorem flatStatement_eq (s : NodeStatement) (tail : List ℕ) :
    flatStatement s tail = encode s ++ tail := by
  rw [flatStatement, flatBytecodeClaim_eq, flatDigest_eq, flatSphincsClaims_eq,
    flatXmssClaims_eq]
  rw [encode_nodeStatement, encode_nodeClaims]
  simp only [List.append_assoc]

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

theorem flatXmssRaws_eq (l : List (LeanXmssClaim × LeanXmss.Signature)) (tail : List ℕ) :
    l.length :: flatXmssRaws l tail = encode l ++ tail :=
  listLoop_eq flatXmssRaws (fun p t ↦ flatXmssClaim p.1 (flatBytes p.2.bytes.toList t))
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

/-- The batching's hints: the nonce, the rounds' messages, the final value. -/
def flatHints (h : BatchingHints) (tail : List ℕ) : List ℕ :=
  flatE h.lambdaGrindNonce (h.sumcheckMessages.length :: flatEPairs h.sumcheckMessages
    (flatE h.finalBytecodeValue tail))

theorem flatHints_eq (h : BatchingHints) (tail : List ℕ) :
    flatHints h tail = encode h ++ tail := by
  rw [flatHints, flatE_eq, flatEPairs_eq, flatE_eq]
  show _ = (encode h.lambdaGrindNonce ++ encode h.sumcheckMessages ++
    encode h.finalBytecodeValue) ++ tail
  simp only [List.append_assoc]

/-- A node's witness: its children, its raw signatures, its DA matrix, its hints. -/
def flatWitness (w : NodeWitness) (tail : List ℕ) : List ℕ :=
  w.children.length :: flatChildren w.children
    (w.xmssSignatures.length :: flatXmssRaws w.xmssSignatures
      (w.sphincsSignatures.length :: flatSphincsRaws w.sphincsSignatures
        (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail))))

theorem flatWitness_eq (w : NodeWitness) (tail : List ℕ) :
    flatWitness w tail = encode w ++ tail := by
  rw [flatWitness, flatHints_eq, flatDaMatrix_eq, flatSphincsRaws_eq,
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
