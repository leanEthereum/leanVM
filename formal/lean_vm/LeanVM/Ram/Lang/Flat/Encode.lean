module

public import Statement.LeanVmGuest
public import LeanVM.Ram.Lang.Shapes
import LeanVM.Facts.Encode

/-!
# The flat encoders of an execution and of a decoding

The statement's encodings (`CostMachine.Encode`, `Statement/CostMachine.lean` and the end of
`Statement/LeanVmGuest.lean`) written as plain loops for `ram_compile`: each type's encoder takes
the list that follows its numbers (`tail`) and conses onto it, so every number is consed once; a
list is its length, then its elements by structural recursion; a function of `Fin n` its values
from index `i` on, by recursion on `n - i`; no type class.

* `flatExecution t = CostMachine.encode t` (`flatExecution_eq`): the memory's log-size, its words'
  limbs, the steps;
* `flatDecoding d = CostMachine.encode d` (`flatDecoding_eq`): the seed, the statement, the witness.
-/

namespace LeanVM.Ram.Lang.Flat

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node LeanVM.CostMachine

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

/-- Two lanes each, `v[i], …, v[n - 1]`, then `tail`. -/
def flatLanesFrom {n : ℕ} (v : Vector EthLib.Cryptography.Hash.Keccak.Lanes2 n) (i : ℕ)
    (tail : List ℕ) : List ℕ :=
  if h : i < n then lanes2Nat v[i] :: flatLanesFrom v (i + 1) tail else tail
termination_by n - i

theorem flatLanes_eq {n : ℕ} (v : Vector EthLib.Cryptography.Hash.Keccak.Lanes2 n)
    (tail : List ℕ) : flatLanesFrom v 0 tail = encode v ++ tail := by
  rw [finLoop_eq (fun i ↦ encode (v.get i)) tail (flatLanesFrom v · tail)
    (fun i ↦ by rw [flatLanesFrom]; rfl) 0, List.drop_zero]
  show _ = encode v.get ++ tail
  rw [encode_fin]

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

/-! ## Claims and statements -/

/-- A leanXMSS claim: the key's root and parameter, the message. -/
def flatXmssClaim (c : LeanXmssClaim) (tail : List ℕ) : List ℕ :=
  lanes2Nat c.1.root :: lanes2Nat c.1.publicParam :: c.2.toNat :: tail

theorem flatXmssClaim_eq (c : LeanXmssClaim) (tail : List ℕ) :
    flatXmssClaim c tail = encode c ++ tail := rfl

/-- A leanSPHINCS claim: the key's seed and root, the message. -/
def flatSphincsClaim (c : LeanSphincsClaim) (tail : List ℕ) : List ℕ :=
  c.1.publicSeed.toNat :: c.1.root.toNat :: c.2.toNat :: tail

theorem flatSphincsClaim_eq (c : LeanSphincsClaim) (tail : List ℕ) :
    flatSphincsClaim c tail = encode c ++ tail := rfl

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

/-- A leanXMSS layer's signature: its randomizer, its chains' values, its path. -/
def flatXmssLayer (s : EthLib.Cryptography.Xmss.LayerSignature) (tail : List ℕ) : List ℕ :=
  lanes2Nat s.randomizer :: flatLanesFrom s.chainValues 0 (flatLanesFrom s.path 0 tail)

theorem flatXmssLayer_eq (s : EthLib.Cryptography.Xmss.LayerSignature) (tail : List ℕ) :
    flatXmssLayer s tail = encode s ++ tail := by
  rw [flatXmssLayer, flatLanes_eq, flatLanes_eq]
  show _ = (encode s.randomizer ++ encode s.chainValues ++ encode s.path) ++ tail
  simp only [List.append_assoc]
  rfl

/-- A leanXMSS signature: its leaf index, its bottom and top layers' signatures. -/
def flatXmssSignature (σ : EthLib.Cryptography.Xmss.Signature) (tail : List ℕ) : List ℕ :=
  σ.leafIndex.toNat :: flatXmssLayer σ.bottom (flatXmssLayer σ.top tail)

theorem flatXmssSignature_eq (σ : EthLib.Cryptography.Xmss.Signature) (tail : List ℕ) :
    flatXmssSignature σ tail = encode σ ++ tail := by
  rw [flatXmssSignature, flatXmssLayer_eq, flatXmssLayer_eq]
  show _ = (encode σ.leafIndex ++ encode σ.bottom ++ encode σ.top) ++ tail
  simp only [List.append_assoc]
  rfl

/-- A FORS tree's opening: its secret, its path. -/
def flatForsOpening (o : Sphincs.ForsTreeOpening) (tail : List ℕ) : List ℕ :=
  o.secret.toNat :: flatBitsFrom o.path 0 tail

theorem flatForsOpening_eq (o : Sphincs.ForsTreeOpening) (tail : List ℕ) :
    flatForsOpening o tail = encode o ++ tail := by
  rw [flatForsOpening, flatBits_eq]
  rfl

/-- FORS openings `i, …`, then `tail`. -/
def flatForsFrom (f : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening) (i : ℕ)
    (tail : List ℕ) : List ℕ :=
  if h : i < Sphincs.forsTreeCount then flatForsOpening (f ⟨i, h⟩) (flatForsFrom f (i + 1) tail)
  else tail
termination_by Sphincs.forsTreeCount - i

/-- A leanSPHINCS layer's signature: its counter, its chains' values, its path. -/
def flatSphincsLayer {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer)
    (tail : List ℕ) : List ℕ :=
  s.counter.toNat :: flatBitsFrom s.chainValues 0 (flatBitsFrom s.authenticationPath 0 tail)

theorem flatSphincsLayer_eq {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer)
    (tail : List ℕ) : flatSphincsLayer s tail = encode s ++ tail := by
  rw [flatSphincsLayer, flatBits_eq, flatBits_eq]
  show _ = (encode s.counter ++ encode s.chainValues ++ encode s.authenticationPath) ++ tail
  simp only [List.append_assoc]
  rfl

/-- A leanSPHINCS signature's layers `i, …`, then `tail`. -/
def flatSphincsLayersFrom (σ : Sphincs.Signature) (i : ℕ) (tail : List ℕ) : List ℕ :=
  if h : i < Sphincs.layerCount then flatSphincsLayer (σ.layers ⟨i, h⟩)
    (flatSphincsLayersFrom σ (i + 1) tail) else tail
termination_by Sphincs.layerCount - i

/-- A leanSPHINCS signature: its randomizer, its FORS openings, its layers. -/
def flatSphincsSignature (σ : Sphincs.Signature) (tail : List ℕ) : List ℕ :=
  σ.randomizer.toNat :: flatForsFrom σ.forsOpening 0 (flatSphincsLayersFrom σ 0 tail)

theorem flatSphincsSignature_eq (σ : Sphincs.Signature) (tail : List ℕ) :
    flatSphincsSignature σ tail = encode σ ++ tail := by
  have hl := finLoop_eq (fun i ↦ encode (σ.layers i)) tail (flatSphincsLayersFrom σ · tail)
    (fun i ↦ by rw [flatSphincsLayersFrom]; simp only [flatSphincsLayer_eq]) 0
  have hf := finLoop_eq (fun i ↦ encode (σ.forsOpening i)) (flatSphincsLayersFrom σ 0 tail)
    (flatForsFrom σ.forsOpening · (flatSphincsLayersFrom σ 0 tail))
    (fun i ↦ by rw [flatForsFrom]; simp only [flatForsOpening_eq]) 0
  rw [flatSphincsSignature, hf, hl, List.drop_zero, List.drop_zero]
  show _ = (encode σ.randomizer ++ encode σ.forsOpening ++
    (List.ofFn fun layer ↦ encode (σ.layers layer)).flatten) ++ tail
  rw [encode_fin]
  simp only [List.append_assoc]
  rfl

/-- Raw leanXMSS signatures with their claims, then `tail`. -/
def flatXmssRaws : List (LeanXmssClaim × EthLib.Cryptography.Xmss.Signature) → List ℕ → List ℕ
  | [], tail => tail
  | p :: ps, tail => flatXmssClaim p.1 (flatXmssSignature p.2 (flatXmssRaws ps tail))

theorem flatXmssRaws_eq (l : List (LeanXmssClaim × EthLib.Cryptography.Xmss.Signature))
    (tail : List ℕ) :
    l.length :: flatXmssRaws l tail = encode l ++ tail :=
  listLoop_eq flatXmssRaws (fun p t ↦ flatXmssClaim p.1 (flatXmssSignature p.2 t))
    (fun p t ↦ by
    rw [flatXmssSignature_eq, flatXmssClaim_eq, ← List.append_assoc]; rfl)
    (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) l tail

/-- Raw leanSPHINCS signatures with their claims, then `tail`. -/
def flatSphincsRaws : List (LeanSphincsClaim × Sphincs.Signature) → List ℕ → List ℕ
  | [], tail => tail
  | p :: ps, tail => flatSphincsClaim p.1 (flatSphincsSignature p.2 (flatSphincsRaws ps tail))

theorem flatSphincsRaws_eq (l : List (LeanSphincsClaim × Sphincs.Signature)) (tail : List ℕ) :
    l.length :: flatSphincsRaws l tail = encode l ++ tail :=
  listLoop_eq flatSphincsRaws (fun p t ↦ flatSphincsClaim p.1 (flatSphincsSignature p.2 t))
    (fun p t ↦ by
    rw [flatSphincsSignature_eq, flatSphincsClaim_eq, ← List.append_assoc]; rfl)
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
  rw [flatWitness, flatHints_eq, flatDaMatrix_eq, flatSphincsRaws_eq, flatXmssRaws_eq,
    flatChildren_eq]
  rw [encode_nodeWitness w]
  simp only [List.append_assoc]

/-- **A decoding, flat**: its seed, its statement, its witness. -/
def flatDecoding (d : Decoding) : List ℕ :=
  flatDigest d.seed (flatStatement d.statement (flatWitness d.witness []))

theorem flatDecoding_eq (d : Decoding) : flatDecoding d = encode d := by
  rw [flatDecoding, flatWitness_eq, flatStatement_eq, flatDigest_eq, List.append_nil]
  show _ = encode d.seed ++ encode d.statement ++ encode d.witness
  simp only [List.append_assoc]

end

end LeanVM.Ram.Lang.Flat
