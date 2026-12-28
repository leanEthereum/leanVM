module

public import LeanVM.Ram.Decoder.CompiledFlat
import LeanVM.Ram.Price.Decoder.LinkKit
import LeanVM.Ram.Price.Extractor.LinkKit

/-!
# The decoder compiled: its output flattened

The decoding written as a list of numbers (`Ram/Lang/Flat/Encode.lean`), each writer onto a `tail`:
every number written costs at most `600`. A writer (`flatE`, a claim, the statement, the
witness, …) leaves `500` of its share: `price + 500 + 600·|tail| ≤ 600·|out|`; a walk over a list
leaves `150` an element, for its length's walk in its caller (`133` an element, `length_c0_le`):
`price + 150·|l| + 600·|tail| ≤ 600·|out| + 54`; a key, a message, a signature, a leanPCS
statement, a claim or its opening proof is the walk over its bytes' list. Every output below
`2^64` numbers (its lists' lengths words).

**`flatDecodingC_le`**: the decoding flattened, `600` a number.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Ram.Lang.Flat LeanVM.Parameters LeanVM.Node LeanVM.Protocol LeanVM.Protocol.Compile

@[expose] public section

/-! ## Lengths -/

/-- **A list's length walked**: `133` an element. -/
theorem length_c0_le {α : Type} : ∀ (l : List α), l.length < 2 ^ 64 →
    List.length.c0.price l ≤ 133 * l.length + 54
  | [], _ => by rw [List.length.c0.price_eq]; dl_omega
  | x :: l, h => by
    have := length_c0_le l (by simp at h; omega)
    have := Ext.op_le_word (o := .add) (a := l.length) (b := 1) (by simp at h; omega) (by omega)
    rw [List.length.c0.price_eq]
    simp only [List.length_cons, Nat.lt_add_one, ↓reduceIte]
    dl_omega

/-! ## Leaves -/

theorem flatBytes_c0_le : ∀ (l : List UInt8) (tail : List ℕ),
    flatBytes.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatBytes l tail).length + 54 ∧ l.length + tail.length ≤ (flatBytes l tail).length
  | [], tail => by
    rw [flatBytes.c0.price_eq]; simp only [flatBytes, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatBytes_c0_le l tail
    rw [flatBytes.c0.price_eq]
    simp only [flatBytes, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    constructor <;> dl_omega

theorem flatE_c0_le (x : E) (tail : List ℕ) :
    flatE.c0.price x tail + 500 + 600 * tail.length ≤ 600 * (flatE x tail).length := by
  rw [flatE.c0.price_eq]; simp only [flatE, List.length_cons]; dl_omega

theorem flatDigest_c0_le (d : Digest256) (tail : List ℕ) :
    flatDigest.c0.price d tail + 500 + 600 * tail.length ≤ 600 * (flatDigest d tail).length := by
  rw [flatDigest.c0.price_eq]; simp only [flatDigest, List.length_cons]; dl_omega

/-- A key's and a message's bytes, `40` each. -/
theorem flatXmssClaim_c0_le (c : LeanXmssClaim) (tail : List ℕ) :
    flatXmssClaim.c0.price c tail + 500 + 600 * tail.length ≤
      600 * (flatXmssClaim c tail).length := by
  obtain ⟨h1, -⟩ := flatBytes_c0_le c.2.bytes.toList tail
  obtain ⟨h2, -⟩ := flatBytes_c0_le c.1.bytes.toList (flatBytes c.2.bytes.toList tail)
  rw [flatXmssClaim.c0.price_eq]
  simp only [flatXmssClaim, Vector.length_toList] at h1 h2 ⊢
  dl_omega

/-- A key's and a message's bytes, `40` each. -/
theorem flatSphincsClaim_c0_le (c : LeanSphincsClaim) (tail : List ℕ) :
    flatSphincsClaim.c0.price c tail + 500 + 600 * tail.length ≤
      600 * (flatSphincsClaim c tail).length := by
  obtain ⟨h1, -⟩ := flatBytes_c0_le c.2.bytes.toList tail
  obtain ⟨h2, -⟩ := flatBytes_c0_le c.1.bytes.toList (flatBytes c.2.bytes.toList tail)
  rw [flatSphincsClaim.c0.price_eq]
  simp only [flatSphincsClaim, Vector.length_toList] at h1 h2 ⊢
  dl_omega

/-! ## Walks over lists -/

/-- A walk's element written: its price within its share but `150`, at least one number. -/
theorem flatEs_c0_le : ∀ (l : List E) (tail : List ℕ),
    flatEs.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatEs l tail).length + 54 ∧ l.length + tail.length ≤ (flatEs l tail).length
  | [], tail => by
    rw [flatEs.c0.price_eq]; simp only [flatEs, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatEs_c0_le l tail
    have h3 := flatE_c0_le x (flatEs l tail)
    rw [flatEs.c0.price_eq]
    simp only [flatEs, flatE, List.length_cons, Nat.lt_add_one, ↓reduceIte] at h3 ⊢
    constructor <;> dl_omega

theorem flatXmssClaims_c0_le : ∀ (l : List LeanXmssClaim) (tail : List ℕ),
    flatXmssClaims.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatXmssClaims l tail).length + 54 ∧
      l.length + tail.length ≤ (flatXmssClaims l tail).length
  | [], tail => by
    rw [flatXmssClaims.c0.price_eq]; simp only [flatXmssClaims, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatXmssClaims_c0_le l tail
    have h3 := flatXmssClaim_c0_le x (flatXmssClaims l tail)
    rw [flatXmssClaims.c0.price_eq]
    simp only [flatXmssClaims, flatXmssClaim, List.length_cons, Nat.lt_add_one,
      ↓reduceIte] at h3 ⊢
    constructor <;> dl_omega

theorem flatSphincsClaims_c0_le : ∀ (l : List LeanSphincsClaim) (tail : List ℕ),
    flatSphincsClaims.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatSphincsClaims l tail).length + 54 ∧
      l.length + tail.length ≤ (flatSphincsClaims l tail).length
  | [], tail => by
    rw [flatSphincsClaims.c0.price_eq]; simp only [flatSphincsClaims, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatSphincsClaims_c0_le l tail
    have h3 := flatSphincsClaim_c0_le x (flatSphincsClaims l tail)
    rw [flatSphincsClaims.c0.price_eq]
    simp only [flatSphincsClaims, flatSphincsClaim, List.length_cons, Nat.lt_add_one,
      ↓reduceIte] at h3 ⊢
    constructor <;> dl_omega

theorem flatEPairs_c0_le : ∀ (l : List (E × E)) (tail : List ℕ),
    flatEPairs.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatEPairs l tail).length + 54 ∧ l.length + tail.length ≤ (flatEPairs l tail).length
  | [], tail => by
    rw [flatEPairs.c0.price_eq]; simp only [flatEPairs, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatEPairs_c0_le l tail
    have h3 := flatE_c0_le x.2 (flatEPairs l tail)
    have h4 := flatE_c0_le x.1 (flatE x.2 (flatEPairs l tail))
    rw [flatEPairs.c0.price_eq]
    simp only [flatEPairs, flatE, List.length_cons, Nat.lt_add_one, ↓reduceIte] at h3 h4 ⊢
    constructor <;> dl_omega

theorem flatSymbols_c0_le : ∀ (l : List LeanDa.Symbol) (tail : List ℕ),
    flatSymbols.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatSymbols l tail).length + 54 ∧ l.length + tail.length ≤ (flatSymbols l tail).length
  | [], tail => by
    rw [flatSymbols.c0.price_eq]; simp only [flatSymbols, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatSymbols_c0_le l tail
    rw [flatSymbols.c0.price_eq]
    simp only [flatSymbols, flatSymbol, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    constructor <;> dl_omega

theorem flatRows_c0_le : ∀ (l : List (List LeanDa.Symbol)) (tail : List ℕ),
    (flatRows l tail).length < 2 ^ 64 →
    flatRows.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatRows l tail).length + 54 ∧ l.length + tail.length ≤ (flatRows l tail).length
  | [], tail, _ => by
    rw [flatRows.c0.price_eq]; simp only [flatRows, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail, hw => by
    simp only [flatRows, List.length_cons] at hw
    obtain ⟨h3, h4⟩ := flatSymbols_c0_le x (flatRows l tail)
    obtain ⟨h1, h2⟩ := flatRows_c0_le l tail (by omega)
    have h5 := length_c0_le x (by omega)
    rw [flatRows.c0.price_eq]
    simp only [flatRows, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    constructor <;> dl_omega

/-! ## leanPCS statements -/

/-- A statement's bytes, `40`. -/
theorem flatLeanPcsStatements_c0_le : ∀ (l : List LeanPcs.Statement) (tail : List ℕ),
    flatLeanPcsStatements.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatLeanPcsStatements l tail).length + 54 ∧
      l.length + tail.length ≤ (flatLeanPcsStatements l tail).length
  | [], tail => by
    rw [flatLeanPcsStatements.c0.price_eq]; simp only [flatLeanPcsStatements, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatLeanPcsStatements_c0_le l tail
    obtain ⟨h3, h4⟩ := flatBytes_c0_le x.toList (flatLeanPcsStatements l tail)
    rw [flatLeanPcsStatements.c0.price_eq]
    simp only [flatLeanPcsStatements, List.length_cons, Nat.lt_add_one, ↓reduceIte,
      Vector.length_toList] at h3 h4 ⊢
    constructor <;> dl_omega

/-- An opening proof with its claim: the claim's length and bytes, its proof's length and bytes. -/
theorem flatLeanPcsOpeningProofs_c0_le : ∀ (l : List OpenedLeanPcsClaim) (tail : List ℕ),
    (flatLeanPcsOpeningProofs l tail).length < 2 ^ 64 →
    flatLeanPcsOpeningProofs.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatLeanPcsOpeningProofs l tail).length + 54 ∧
      l.length + tail.length ≤ (flatLeanPcsOpeningProofs l tail).length
  | [], tail, _ => by
    rw [flatLeanPcsOpeningProofs.c0.price_eq]; simp only [flatLeanPcsOpeningProofs, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail, hw => by
    simp only [flatLeanPcsOpeningProofs, List.length_cons] at hw
    have hpl : (flatLeanPcsOpeningProofs l tail).length ≤
        (flatProof x.2 (flatLeanPcsOpeningProofs l tail)).length := by
      rw [flatProof_eq]; simp
    have hpf : (flatProof x.2 (flatLeanPcsOpeningProofs l tail)).length =
        (flatBytes x.2 (flatLeanPcsOpeningProofs l tail)).length + 1 := rfl
    obtain ⟨b1, b2⟩ := flatBytes_c0_le x.1 (flatProof x.2 (flatLeanPcsOpeningProofs l tail))
    obtain ⟨p1, p2⟩ := flatBytes_c0_le x.2 (flatLeanPcsOpeningProofs l tail)
    obtain ⟨h1, h2⟩ := flatLeanPcsOpeningProofs_c0_le l tail (by omega)
    have l1 := length_c0_le x.1 (by omega)
    have l2 := length_c0_le x.2 (by omega)
    rw [flatLeanPcsOpeningProofs.c0.price_eq]
    simp only [flatLeanPcsOpeningProofs, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    simp only [flatProof, List.length_cons] at *
    constructor <;> dl_omega

/-! ## The statement -/

theorem flatStatement_c0_le (s : NodeStatement) (tail : List ℕ)
    (hw : (flatStatement s tail).length < 2 ^ 64) :
    flatStatement.c0.price s tail + 500 + 600 * tail.length ≤
      600 * (flatStatement s tail).length := by
  simp only [flatStatement, flatBytecodeClaim, flatDigest, flatE, List.length_cons] at hw
  have hE := flatE_c0_le s.deferredClaim.bytecodeValue tail
  obtain ⟨h1, h2⟩ := flatEs_c0_le s.deferredClaim.bytecodePoint
    (flatE s.deferredClaim.bytecodeValue tail)
  have hD := flatDigest_c0_le s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail)
  obtain ⟨p1, p2⟩ := flatLeanPcsStatements_c0_le s.claims.leanPcs
    (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail))
  obtain ⟨h3, h4⟩ := flatSphincsClaims_c0_le s.claims.sphincs (s.claims.leanPcs.length ::
    flatLeanPcsStatements s.claims.leanPcs
      (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail)))
  obtain ⟨h5, h6⟩ := flatXmssClaims_c0_le s.claims.xmss (s.claims.sphincs.length ::
    flatSphincsClaims s.claims.sphincs (s.claims.leanPcs.length ::
      flatLeanPcsStatements s.claims.leanPcs
        (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail))))
  simp only [flatBytecodeClaim, flatDigest, flatE, List.length_cons] at *
  have l1 := length_c0_le s.claims.xmss (by omega)
  have l2 := length_c0_le s.claims.sphincs (by omega)
  have l4 := length_c0_le s.claims.leanPcs (by omega)
  have l3 := length_c0_le s.deferredClaim.bytecodePoint (by omega)
  rw [flatStatement.c0.price_eq]
  simp only [flatStatement, flatBytecodeClaim, flatDigest, flatE, List.length_cons]
  dl_omega

/-! ## The children -/

theorem flatChildren_c0_le : ∀ (l : List Child) (tail : List ℕ),
    (flatChildren l tail).length < 2 ^ 64 →
    flatChildren.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatChildren l tail).length + 54 ∧
      l.length + tail.length ≤ (flatChildren l tail).length
  | [], tail, _ => by
    rw [flatChildren.c0.price_eq]; simp only [flatChildren, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail, hw => by
    have hw' := hw
    simp only [flatChildren, flatChild] at hw'
    have hbc : (flatBytecodeClaim x.freshClaim (flatProof x.proof (flatChildren l tail))).length =
        (flatEs x.freshClaim.bytecodePoint (flatE x.freshClaim.bytecodeValue
          (flatProof x.proof (flatChildren l tail)))).length + 1 := by
      simp [flatBytecodeClaim]
    have hEl : (flatE x.freshClaim.bytecodeValue (flatProof x.proof (flatChildren l tail))).length =
        (flatProof x.proof (flatChildren l tail)).length + 3 := by simp [flatE]
    have hsl : (flatBytecodeClaim x.freshClaim (flatProof x.proof (flatChildren l tail))).length ≤
        (flatStatement x.statement (flatBytecodeClaim x.freshClaim
          (flatProof x.proof (flatChildren l tail)))).length := by
      rw [flatStatement_eq]; simp
    have hpl : (flatChildren l tail).length ≤ (flatProof x.proof (flatChildren l tail)).length := by
      rw [flatProof_eq]; simp
    have hs := flatStatement_c0_le x.statement (flatBytecodeClaim x.freshClaim
      (flatProof x.proof (flatChildren l tail))) hw'
    obtain ⟨h1, h2⟩ := flatEs_c0_le x.freshClaim.bytecodePoint
      (flatE x.freshClaim.bytecodeValue (flatProof x.proof (flatChildren l tail)))
    have hE := flatE_c0_le x.freshClaim.bytecodeValue (flatProof x.proof (flatChildren l tail))
    obtain ⟨hP, hP'⟩ := flatBytes_c0_le x.proof (flatChildren l tail)
    have hpf : (flatProof x.proof (flatChildren l tail)).length =
        (flatBytes x.proof (flatChildren l tail)).length + 1 := rfl
    obtain ⟨h3, h4⟩ := flatChildren_c0_le l tail (by omega)
    have l1 := length_c0_le x.freshClaim.bytecodePoint (by omega)
    have lP := length_c0_le x.proof (by omega)
    rw [flatChildren.c0.price_eq]
    simp only [flatChildren, flatChild, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    simp only [flatProof, List.length_cons] at *
    constructor <;> dl_omega

/-! ## The signatures -/

theorem flatXmssRaws_c0_le : ∀ (l : List (LeanXmssClaim × LeanXmss.Signature))
    (tail : List ℕ),
    flatXmssRaws.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatXmssRaws l tail).length + 54 ∧
      l.length + tail.length ≤ (flatXmssRaws l tail).length
  | [], tail => by
    rw [flatXmssRaws.c0.price_eq]; simp only [flatXmssRaws, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    have hn : LeanXmss.signatureByteCount = 2264 := rfl
    obtain ⟨h1, h2⟩ := flatXmssRaws_c0_le l tail
    obtain ⟨h3, h3'⟩ := flatBytes_c0_le x.2.bytes.toList (flatXmssRaws l tail)
    have h4 := flatXmssClaim_c0_le x.1 (flatBytes x.2.bytes.toList (flatXmssRaws l tail))
    rw [flatXmssRaws.c0.price_eq]
    simp only [flatXmssRaws, flatXmssClaim, List.length_cons, Nat.lt_add_one, ↓reduceIte,
      Vector.length_toList, hn] at h3 h3' h4 ⊢
    constructor <;> dl_omega

theorem flatSphincsRaws_c0_le : ∀ (l : List (LeanSphincsClaim × Sphincs.Signature))
    (tail : List ℕ),
    flatSphincsRaws.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatSphincsRaws l tail).length + 54 ∧
      l.length + tail.length ≤ (flatSphincsRaws l tail).length
  | [], tail => by
    rw [flatSphincsRaws.c0.price_eq]; simp only [flatSphincsRaws, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    have hn : Sphincs.signatureByteCount = 6772 := rfl
    obtain ⟨h1, h2⟩ := flatSphincsRaws_c0_le l tail
    obtain ⟨h3, h3'⟩ := flatBytes_c0_le x.2.bytes.toList (flatSphincsRaws l tail)
    have h4 := flatSphincsClaim_c0_le x.1 (flatBytes x.2.bytes.toList (flatSphincsRaws l tail))
    rw [flatSphincsRaws.c0.price_eq]
    simp only [flatSphincsRaws, flatSphincsClaim, List.length_cons, Nat.lt_add_one, ↓reduceIte,
      Vector.length_toList, hn] at h3 h3' h4 ⊢
    constructor <;> dl_omega

/-! ## The witness -/

theorem flatDaMatrix_c0_le (o : Option (DaClaim × Da.MatrixWitness)) (tail : List ℕ)
    (hw : (flatDaMatrix o tail).length < 2 ^ 64) :
    flatDaMatrix.c0.price o tail + 500 + 600 * tail.length ≤
      600 * (flatDaMatrix o tail).length := by
  rcases o with _ | ⟨c, m⟩
  · rw [flatDaMatrix.c0.price_eq]; simp only [flatDaMatrix, List.length_cons]; dl_omega
  · simp only [flatDaMatrix, flatDigest, flatE, List.length_cons] at hw
    obtain ⟨h1, h2⟩ := flatRows_c0_le m.rows tail (by omega)
    have h3 := flatE_c0_le c.membershipChallenge (m.rows.length :: flatRows m.rows tail)
    have h4 := flatDigest_c0_le c.daRoot
      (flatE c.membershipChallenge (m.rows.length :: flatRows m.rows tail))
    have l1 := length_c0_le m.rows (by omega)
    rw [flatDaMatrix.c0.price_eq]
    simp only [flatDaMatrix, flatDigest, flatE, List.length_cons] at h3 h4 ⊢
    dl_omega

theorem flatMerge_c0_le (o : Option (List LeanPcs.ClaimHash × List LeanPcs.ClaimHash)) (tail : List ℕ)
    (hw : (flatMerge o tail).length < 2 ^ 64) :
    flatMerge.c0.price o tail + 500 + 600 * tail.length ≤ 600 * (flatMerge o tail).length := by
  rcases o with _ | ⟨a, b⟩
  · rw [flatMerge.c0.price_eq]; simp only [flatMerge, List.length_cons]; dl_omega
  · simp only [flatMerge, List.length_cons] at hw
    obtain ⟨h1, h2⟩ := flatLeanPcsStatements_c0_le b tail
    obtain ⟨h3, h4⟩ := flatLeanPcsStatements_c0_le a (b.length :: flatLeanPcsStatements b tail)
    simp only [List.length_cons] at h3 h4
    have l1 := length_c0_le a (by omega)
    have l2 := length_c0_le b (by omega)
    rw [flatMerge.c0.price_eq]
    simp only [flatMerge, List.length_cons]
    dl_omega

theorem flatWitness_c0_le (w : NodeWitness) (tail : List ℕ)
    (hw : (flatWitness w tail).length < 2 ^ 64) :
    flatWitness.c0.price w tail + 500 + 600 * tail.length ≤
      600 * (flatWitness w tail).length := by
  rw [flatWitness.c0.price_eq]
  simp only [flatWitness, List.length_cons] at hw ⊢
  have hl1 : (flatHints w.batchingHints tail).length ≤
      (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)).length := by
    rw [flatDaMatrix_eq]; simp
  have hl2 : tail.length ≤ (flatHints w.batchingHints tail).length := by
    rw [flatHints_eq]; simp
  obtain ⟨s1, s2⟩ := flatSphincsRaws_c0_le w.sphincsSignatures (w.leanPcsClaims.length ::
    flatLeanPcsOpeningProofs w.leanPcsClaims
      (flatMerge w.leanPcsMerge (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail))))
  simp only [List.length_cons] at s1 s2
  obtain ⟨x1, x2⟩ := flatXmssRaws_c0_le w.xmssSignatures (w.sphincsSignatures.length ::
    flatSphincsRaws w.sphincsSignatures (w.leanPcsClaims.length ::
      flatLeanPcsOpeningProofs w.leanPcsClaims
        (flatMerge w.leanPcsMerge (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)))))
  simp only [List.length_cons] at x1 x2
  obtain ⟨c1, c2⟩ := flatChildren_c0_le w.children (w.xmssSignatures.length ::
    flatXmssRaws w.xmssSignatures (w.sphincsSignatures.length ::
      flatSphincsRaws w.sphincsSignatures (w.leanPcsClaims.length ::
        flatLeanPcsOpeningProofs w.leanPcsClaims
          (flatMerge w.leanPcsMerge (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)))))) (by omega)
  simp only [List.length_cons] at c1 c2
  obtain ⟨p1, p2⟩ := flatLeanPcsOpeningProofs_c0_le w.leanPcsClaims
    (flatMerge w.leanPcsMerge (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail))) (by omega)
  have hl0 : (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)).length ≤
      (flatMerge w.leanPcsMerge (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail))).length := by
    rw [flatMerge_eq]; simp
  have hm := flatMerge_c0_le w.leanPcsMerge (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail))
    (by omega)
  have hd := flatDaMatrix_c0_le w.daMatrix (flatHints w.batchingHints tail) (by omega)
  have hh1 := flatE_c0_le w.batchingHints.finalBytecodeValue tail
  obtain ⟨hh2, hh3⟩ := flatEPairs_c0_le w.batchingHints.sumcheckMessages
    (flatE w.batchingHints.finalBytecodeValue tail)
  have hfh : (flatHints w.batchingHints tail).length = (flatEPairs w.batchingHints.sumcheckMessages
      (flatE w.batchingHints.finalBytecodeValue tail)).length + 1 := by simp [flatHints]
  have hh4 := length_c0_le w.batchingHints.sumcheckMessages (by omega)
  have hlE : (flatE w.batchingHints.finalBytecodeValue tail).length = tail.length + 3 := by
    simp [flatE]
  have l1 := length_c0_le w.children (by omega)
  have l2 := length_c0_le w.xmssSignatures (by omega)
  have l3 := length_c0_le w.sphincsSignatures (by omega)
  have l4 := length_c0_le w.leanPcsClaims (by omega)
  dl_omega

/-- **The decoding flattened**: `600` a number. -/
theorem flatDecodingC_le (D : Decoding) (hw : (flatDecoding D).length < 2 ^ 64) :
    flatDecodingC.price D ≤ 600 * (flatDecoding D).length := by
  have hw' := hw
  simp only [flatDecoding] at hw'
  have hs : (flatWitness D.witness []).length ≤
      (flatStatement D.statement (flatWitness D.witness [])).length := by
    rw [flatStatement_eq]; simp
  have hd : (flatStatement D.statement (flatWitness D.witness [])).length ≤
      (flatDigest D.iv (flatStatement D.statement (flatWitness D.witness []))).length := by
    rw [flatDigest_eq]; simp
  have h1 := flatWitness_c0_le D.witness [] (by omega)
  have h2 := flatStatement_c0_le D.statement (flatWitness D.witness []) (by omega)
  have h3 := flatDigest_c0_le D.iv (flatStatement D.statement (flatWitness D.witness []))
  rw [flatDecodingC.price_eq]
  simp only [flatDecoding, List.length_nil] at h1 ⊢
  dl_omega

end

end LeanVM.Ram.Price.Dec
