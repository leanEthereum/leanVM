module

public import Guest.Cost.Price.Decoder.LinkLanes

/-!
# The decoder compiled: its output flattened

The decoding written as a list of numbers (`Zkvm/Cost/Lang/Flat/Encode.lean`), each writer onto a `tail`:
every number written costs at most `600`. A writer (`flatE`, a claim, a proof, the statement, the
witness, …) leaves `500` of its share: `price + 500 + 600·|tail| ≤ 600·|out|`; a walk over a list
leaves `150` an element, for its length's walk in its caller (`133` an element, `length_c0_le`):
`price + 150·|l| + 600·|tail| ≤ 600·|out| + 54`; a walk over a function's values from `i` on
leaves `200` a value: `price + 200·(n − i) + 600·|tail| ≤ 600·|out| + 76`. Every output below
`2^64` numbers (its lists' lengths words).

**`flatDecodingC_le`**: the decoding flattened, `600` a number.
-/

namespace LeanVM.Ram.Price.Dec

open LeanVM.Ram LeanVM.Ram.Price LeanVM.Ram.Price.Ext LeanVM.Ram.Decoder LeanVM.Ram.Auto
open LeanVM.Ram.Lang.Flat _root_.LeanVM.Parameters LeanVM.Ram.Auto.LeanVM.Parameters LeanVM.Node _root_.LeanVM.Protocol LeanVM.Ram.Auto.LeanVM.Protocol _root_.LeanVM.Protocol.Compile LeanVM.Ram.Auto.LeanVM.Protocol.Compile _root_.Iop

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

theorem flatE_c0_le (x : E) (tail : List ℕ) :
    flatE.c0.price x tail + 500 + 600 * tail.length ≤ 600 * (flatE x tail).length := by
  rw [flatE.c0.price_eq]; simp only [flatE, List.length_cons]; dl_omega

theorem flatDigest_c0_le (d : Digest256) (tail : List ℕ) :
    flatDigest.c0.price d tail + 500 + 600 * tail.length ≤ 600 * (flatDigest d tail).length := by
  rw [flatDigest.c0.price_eq]; simp only [flatDigest, List.length_cons]; dl_omega

theorem flatXmssClaim_c0_le (c : LeanXmssClaim) (tail : List ℕ) :
    flatXmssClaim.c0.price c tail + 500 + 600 * tail.length ≤
      600 * (flatXmssClaim c tail).length := by
  rw [flatXmssClaim.c0.price_eq]; simp only [flatXmssClaim, List.length_cons]; dl_omega

theorem flatSphincsClaim_c0_le (c : LeanSphincsClaim) (tail : List ℕ) :
    flatSphincsClaim.c0.price c tail + 500 + 600 * tail.length ≤
      600 * (flatSphincsClaim c tail).length := by
  rw [flatSphincsClaim.c0.price_eq]; simp only [flatSphincsClaim, List.length_cons]; dl_omega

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

theorem flatKs_c0_le : ∀ (l : List K) (tail : List ℕ),
    flatKs.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatKs l tail).length + 54 ∧ l.length + tail.length ≤ (flatKs l tail).length
  | [], tail => by
    rw [flatKs.c0.price_eq]; simp only [flatKs, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatKs_c0_le l tail
    rw [flatKs.c0.price_eq]
    simp only [flatKs, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    constructor <;> dl_omega

theorem flatDigests_c0_le : ∀ (l : List Digest256) (tail : List ℕ),
    flatDigests.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatDigests l tail).length + 54 ∧
      l.length + tail.length ≤ (flatDigests l tail).length
  | [], tail => by
    rw [flatDigests.c0.price_eq]; simp only [flatDigests, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatDigests_c0_le l tail
    have h3 := flatDigest_c0_le x (flatDigests l tail)
    rw [flatDigests.c0.price_eq]
    simp only [flatDigests, flatDigest, List.length_cons, Nat.lt_add_one, ↓reduceIte] at h3 ⊢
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

theorem flatRows_c0_le : ∀ (l : List (List E)) (tail : List ℕ),
    (flatRows l tail).length < 2 ^ 64 →
    flatRows.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatRows l tail).length + 54 ∧ l.length + tail.length ≤ (flatRows l tail).length
  | [], tail, _ => by
    rw [flatRows.c0.price_eq]; simp only [flatRows, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail, hw => by
    simp only [flatRows, List.length_cons] at hw
    obtain ⟨h3, h4⟩ := flatEs_c0_le x (flatRows l tail)
    obtain ⟨h1, h2⟩ := flatRows_c0_le l tail (by omega)
    have h5 := length_c0_le x (by omega)
    rw [flatRows.c0.price_eq]
    simp only [flatRows, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    constructor <;> dl_omega

/-! ## Walks over a function's values -/

/-- **A function's bit vectors from `i` on**, each value's closure at most `118`. -/
theorem flatBitsFrom_c0_le {w n : ℕ} (f : Fin n → BitVec w) (pf : Fin n → ℕ)
    (hpf : ∀ j, pf j ≤ 118) (hn : n < 2 ^ 64) (tail : List ℕ) : ∀ k i, n - i = k → i ≤ n →
      flatBitsFrom.c0.price f pf i tail + 200 * (n - i) + 600 * tail.length ≤
        600 * (flatBitsFrom f i tail).length + 76
  | 0, i, hk, hi => by
    obtain rfl : i = n := by omega
    rw [flatBitsFrom.c0.price_eq, flatBitsFrom]
    simp only [lt_irrefl, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have ih := flatBitsFrom_c0_le f pf hpf hn tail k (i + 1) (by omega) (by omega)
    have := hpf ⟨i, by omega⟩
    rw [flatBitsFrom.c0.price_eq, flatBitsFrom]
    simp only [show i < n by omega, ↓reduceDIte, show n - (i + 1) < n - i by omega, ↓reduceIte,
      List.length_cons]
    dl_ops; dl_omega

/-! ## Openings and proofs -/

theorem flatOpening_c0_le (o : Opening) (tail : List ℕ)
    (hw : (flatOpening o tail).length < 2 ^ 64) :
    flatOpening.c0.price o tail + 500 + 600 * tail.length ≤ 600 * (flatOpening o tail).length := by
  simp only [flatOpening, List.length_cons] at hw
  obtain ⟨h1, h2⟩ := flatDigests_c0_le o.path tail
  obtain ⟨h3, h4⟩ := flatKs_c0_le o.leaf (o.path.length :: flatDigests o.path tail)
  simp only [List.length_cons] at h3 h4
  have h5 := length_c0_le o.leaf (by omega)
  have h6 := length_c0_le o.path (by omega)
  rw [flatOpening.c0.price_eq]
  simp only [flatOpening, List.length_cons]
  dl_omega

theorem flatOpenings_c0_le : ∀ (l : List Opening) (tail : List ℕ),
    (flatOpenings l tail).length < 2 ^ 64 →
    flatOpenings.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatOpenings l tail).length + 54 ∧
      l.length + tail.length ≤ (flatOpenings l tail).length
  | [], tail, _ => by
    rw [flatOpenings.c0.price_eq]; simp only [flatOpenings, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail, hw => by
    have hx := flatOpening_c0_le x (flatOpenings l tail) (by simpa only [flatOpenings] using hw)
    have hl : (flatOpenings l tail).length < 2 ^ 64 := by
      simp only [flatOpenings, flatOpening, List.length_cons] at hw ⊢
      have := (flatKs_c0_le x.leaf (x.path.length :: flatDigests x.path
        (flatOpenings l tail))).2
      have := (flatDigests_c0_le x.path (flatOpenings l tail)).2
      simp only [List.length_cons] at *
      omega
    obtain ⟨h1, h2⟩ := flatOpenings_c0_le l tail hl
    have h3 := (flatKs_c0_le x.leaf (x.path.length :: flatDigests x.path
      (flatOpenings l tail))).2
    have h4 := (flatDigests_c0_le x.path (flatOpenings l tail)).2
    rw [flatOpenings.c0.price_eq]
    simp only [flatOpenings, flatOpening, List.length_cons, Nat.lt_add_one, ↓reduceIte] at hx h3 ⊢
    constructor <;> dl_omega

theorem flatPhases_c0_le : ∀ (l : List (List Opening)) (tail : List ℕ),
    (flatPhases l tail).length < 2 ^ 64 →
    flatPhases.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatPhases l tail).length + 54 ∧
      l.length + tail.length ≤ (flatPhases l tail).length
  | [], tail, _ => by
    rw [flatPhases.c0.price_eq]; simp only [flatPhases, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail, hw => by
    simp only [flatPhases, List.length_cons] at hw
    obtain ⟨h3, h4⟩ := flatOpenings_c0_le x (flatPhases l tail) (by omega)
    obtain ⟨h1, h2⟩ := flatPhases_c0_le l tail (by omega)
    have h5 := length_c0_le x (by omega)
    rw [flatPhases.c0.price_eq]
    simp only [flatPhases, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    constructor <;> dl_omega

theorem flatProof_c0_le (π : Proof) (tail : List ℕ) (hw : (flatProof π tail).length < 2 ^ 64) :
    flatProof.c0.price π tail + 500 + 600 * tail.length ≤ 600 * (flatProof π tail).length := by
  simp only [flatProof, List.length_cons] at hw
  obtain ⟨h1, h2⟩ := flatPhases_c0_le π.openings tail (by
    have := (flatEs_c0_le π.stream (π.openings.length :: flatPhases π.openings tail)).2
    simp only [List.length_cons] at this; omega)
  obtain ⟨h3, h4⟩ := flatEs_c0_le π.stream (π.openings.length :: flatPhases π.openings tail)
  simp only [List.length_cons] at h3 h4
  have h5 := length_c0_le π.stream (by omega)
  have h6 := length_c0_le π.openings (by omega)
  rw [flatProof.c0.price_eq]
  simp only [flatProof, List.length_cons]
  dl_omega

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
  obtain ⟨h3, h4⟩ := flatSphincsClaims_c0_le s.claims.sphincs
    (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail))
  obtain ⟨h5, h6⟩ := flatXmssClaims_c0_le s.claims.xmss (s.claims.sphincs.length ::
    flatSphincsClaims s.claims.sphincs
      (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail)))
  simp only [flatBytecodeClaim, flatDigest, flatE, List.length_cons] at *
  have l1 := length_c0_le s.claims.xmss (by omega)
  have l2 := length_c0_le s.claims.sphincs (by omega)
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
        (flatProof x.proof (flatChildren l tail)).length + 2 := by simp [flatE]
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
    have hP := flatProof_c0_le x.proof (flatChildren l tail) (by omega)
    obtain ⟨h3, h4⟩ := flatChildren_c0_le l tail (by omega)
    have l1 := length_c0_le x.freshClaim.bytecodePoint (by omega)
    rw [flatChildren.c0.price_eq]
    simp only [flatChildren, flatChild, List.length_cons, Nat.lt_add_one, ↓reduceIte]
    constructor <;> dl_omega

/-! ## The signatures -/

theorem flatXmssLayer_c0_le (s : LeanXmss.LayerSignature) (tail : List ℕ) :
    flatXmssLayer.c0.price s tail + 700 + 600 * tail.length ≤
      600 * (flatXmssLayer s tail).length := by
  have hc : 8 ≤ LeanXmss.chainCount ∧ LeanXmss.chainCount < 2 ^ 64 := by decide
  have hh : LeanXmss.layerHeight = 16 := rfl
  have b1 := flatBitsFrom_c0_le s.authenticationPath
    (fun a ↦ flatXmssLayer.c0.lam1.price s a + capture 1)
    (fun j ↦ by rw [flatXmssLayer.c0.lam1.price_eq]; link_norm; omega) (by omega) tail _ 0 rfl
    (by omega)
  have b2 := flatBitsFrom_c0_le s.chainValues
    (fun a : LeanXmss.ChainIndex ↦ flatXmssLayer.c0.lam0.price s a + capture 1)
    (fun j ↦ by rw [flatXmssLayer.c0.lam0.price_eq]; link_norm; omega) (by omega)
    (flatBitsFrom s.authenticationPath 0 tail) _ 0 rfl (by omega)
  rw [flatXmssLayer.c0.price_eq]
  simp only [flatXmssLayer, List.length_cons, Nat.sub_zero] at b1 b2 ⊢
  dl_omega

theorem flatXmssLayersFrom_c0_le (σ : LeanXmss.Signature) (tail : List ℕ) :
    ∀ k i, LeanXmss.layerCount - i = k → i ≤ LeanXmss.layerCount →
      flatXmssLayersFrom.c0.price σ i tail + 600 * tail.length ≤
        600 * (flatXmssLayersFrom σ i tail).length + 76
  | 0, i, hk, hi => by
    have : LeanXmss.layerCount = 2 := rfl
    rw [flatXmssLayersFrom, flatXmssLayersFrom.c0.price_eq]
    simp only [show ¬ i < LeanXmss.layerCount by omega, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have : LeanXmss.layerCount = 2 := rfl
    have ih := flatXmssLayersFrom_c0_le σ tail k (i + 1) (by omega) (by omega)
    have hl := flatXmssLayer_c0_le (σ.layers ⟨i, by omega⟩) (flatXmssLayersFrom σ (i + 1) tail)
    rw [flatXmssLayersFrom, flatXmssLayersFrom.c0.price_eq]
    simp only [show i < LeanXmss.layerCount by omega, ↓reduceDIte,
      show LeanXmss.layerCount - (i + 1) < LeanXmss.layerCount - i by omega, ↓reduceIte]
    dl_ops; dl_omega

theorem flatXmssRaws_c0_le : ∀ (l : List (LeanXmssClaim × LeanXmss.Signature)) (tail : List ℕ),
    flatXmssRaws.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatXmssRaws l tail).length + 54 ∧
      l.length + tail.length ≤ (flatXmssRaws l tail).length
  | [], tail => by
    rw [flatXmssRaws.c0.price_eq]; simp only [flatXmssRaws, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatXmssRaws_c0_le l tail
    have h3 := flatXmssLayersFrom_c0_le x.2 (flatXmssRaws l tail) _ 0 rfl (by decide)
    have h4 := flatXmssClaim_c0_le x.1 (flatXmssSignature x.2 (flatXmssRaws l tail))
    rw [flatXmssRaws.c0.price_eq]
    simp only [flatXmssRaws, flatXmssSignature, flatXmssClaim, List.length_cons, Nat.lt_add_one,
      ↓reduceIte] at h4 ⊢
    constructor <;> dl_omega

theorem flatSphincsLayer_c0_le {layer : Sphincs.Layer} (s : Sphincs.LayerSignature layer)
    (tail : List ℕ) :
    flatSphincsLayer.c0.price s tail + 700 + 600 * tail.length ≤
      600 * (flatSphincsLayer s tail).length := by
  have hc : 8 ≤ Sphincs.chainCount ∧ Sphincs.chainCount < 2 ^ 64 := by decide
  have hlh : ∀ l : Sphincs.Layer, Sphincs.layerHeight l ≤ 10 := by decide
  have := hlh layer
  have hl := layer.isLt
  have hlc : Sphincs.layerCount = 3 := rfl
  have hh : LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price layer ≤ 76 := by
    rw [LeanVM.Ram.Auto.Sphincs.layerHeight.c0.price_eq]
    simp only [ite_self]
    dl_ops; dl_omega
  have b1 := flatBitsFrom_c0_le s.authenticationPath
    (fun a ↦ flatSphincsLayer.c0.lam1.price s a + capture 2)
    (fun j ↦ by rw [flatSphincsLayer.c0.lam1.price_eq]; link_norm; omega)
    (by omega) tail _ 0 rfl (by omega)
  have b2 := flatBitsFrom_c0_le s.chainValues
    (fun a : Sphincs.ChainIndex ↦ flatSphincsLayer.c0.lam0.price s a + capture 2)
    (fun j ↦ by rw [flatSphincsLayer.c0.lam0.price_eq]; link_norm; omega) (by omega)
    (flatBitsFrom s.authenticationPath 0 tail) _ 0 rfl (by omega)
  rw [flatSphincsLayer.c0.price_eq]
  simp only [flatSphincsLayer, List.length_cons, Nat.sub_zero] at b1 b2 ⊢
  dl_omega

theorem flatSphincsLayersFrom_c0_le (σ : Sphincs.Signature) (tail : List ℕ) :
    ∀ k i, Sphincs.layerCount - i = k → i ≤ Sphincs.layerCount →
      flatSphincsLayersFrom.c0.price σ i tail + 600 * tail.length ≤
        600 * (flatSphincsLayersFrom σ i tail).length + 76
  | 0, i, hk, hi => by
    have : Sphincs.layerCount = 3 := rfl
    rw [flatSphincsLayersFrom, flatSphincsLayersFrom.c0.price_eq]
    simp only [show ¬ i < Sphincs.layerCount by omega, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have : Sphincs.layerCount = 3 := rfl
    have ih := flatSphincsLayersFrom_c0_le σ tail k (i + 1) (by omega) (by omega)
    have hl := flatSphincsLayer_c0_le (σ.layers ⟨i, by omega⟩)
      (flatSphincsLayersFrom σ (i + 1) tail)
    rw [flatSphincsLayersFrom, flatSphincsLayersFrom.c0.price_eq]
    simp only [show i < Sphincs.layerCount by omega, ↓reduceDIte,
      show Sphincs.layerCount - (i + 1) < Sphincs.layerCount - i by omega, ↓reduceIte,
      layerAtC.price_eq]
    dl_ops; dl_omega

/-- **The FORS openings from `i` on**, each opening's closure at most `118`. -/
theorem flatForsFrom_c0_le (f : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening)
    (pf : Sphincs.ForsTreeIndex → ℕ) (hpf : ∀ j, pf j ≤ 118) (tail : List ℕ) :
    ∀ k i, Sphincs.forsTreeCount - i = k → i ≤ Sphincs.forsTreeCount →
      flatForsFrom.c0.price f pf i tail + 200 * (Sphincs.forsTreeCount - i) +
          600 * tail.length ≤ 600 * (flatForsFrom f i tail).length + 76
  | 0, i, hk, hi => by
    have : Sphincs.forsTreeCount = 24 := rfl
    rw [flatForsFrom, flatForsFrom.c0.price_eq]
    simp only [show ¬ i < Sphincs.forsTreeCount by omega, ↓reduceDIte]
    dl_ops; dl_omega
  | k + 1, i, hk, hi => by
    have : Sphincs.forsTreeCount = 24 := rfl
    have : Sphincs.forsTreeHeight = 10 := rfl
    have ih := flatForsFrom_c0_le f pf hpf tail k (i + 1) (by omega) (by omega)
    have hp := hpf ⟨i, by omega⟩
    have b := flatBitsFrom_c0_le (f ⟨i, by omega⟩).path
      (fun a ↦ flatForsFrom.c0.lam0.price (f ⟨i, by omega⟩) a + capture 1)
      (fun j ↦ by rw [flatForsFrom.c0.lam0.price_eq]; link_norm; omega) (by omega)
      (flatForsFrom f (i + 1) tail) _ 0 rfl (by omega)
    rw [flatForsFrom, flatForsFrom.c0.price_eq]
    simp only [show i < Sphincs.forsTreeCount by omega, ↓reduceDIte,
      show Sphincs.forsTreeCount - (i + 1) < Sphincs.forsTreeCount - i by omega, ↓reduceIte,
      flatForsOpening, List.length_cons, Nat.sub_zero] at b ⊢
    dl_ops; dl_omega

theorem flatSphincsSignature_c0_le (σ : Sphincs.Signature) (tail : List ℕ) :
    flatSphincsSignature.c0.price σ tail + 500 + 600 * tail.length ≤
      600 * (flatSphincsSignature σ tail).length := by
  have hl := flatSphincsLayersFrom_c0_le σ tail _ 0 rfl (by decide)
  have hf := flatForsFrom_c0_le σ.forsOpening
    (fun a ↦ flatSphincsSignature.c0.lam0.price σ a + capture 1)
    (fun j ↦ by rw [flatSphincsSignature.c0.lam0.price_eq]; link_norm; omega)
    (flatSphincsLayersFrom σ 0 tail) _ 0 rfl (by decide)
  have : Sphincs.forsTreeCount = 24 := rfl
  rw [flatSphincsSignature.c0.price_eq]
  simp only [flatSphincsSignature, List.length_cons, Nat.sub_zero] at hf ⊢
  dl_omega

theorem flatSphincsRaws_c0_le : ∀ (l : List (LeanSphincsClaim × Sphincs.Signature))
    (tail : List ℕ),
    flatSphincsRaws.c0.price l tail + 150 * l.length + 600 * tail.length ≤
        600 * (flatSphincsRaws l tail).length + 54 ∧
      l.length + tail.length ≤ (flatSphincsRaws l tail).length
  | [], tail => by
    rw [flatSphincsRaws.c0.price_eq]; simp only [flatSphincsRaws, List.length_nil]
    constructor <;> dl_omega
  | x :: l, tail => by
    obtain ⟨h1, h2⟩ := flatSphincsRaws_c0_le l tail
    have h3 := flatSphincsSignature_c0_le x.2 (flatSphincsRaws l tail)
    have h4 := flatSphincsClaim_c0_le x.1 (flatSphincsSignature x.2 (flatSphincsRaws l tail))
    have h5 : (flatSphincsRaws l tail).length ≤
        (flatSphincsSignature x.2 (flatSphincsRaws l tail)).length := by
      rw [flatSphincsSignature_eq]; simp
    rw [flatSphincsRaws.c0.price_eq]
    simp only [flatSphincsRaws, flatSphincsClaim, List.length_cons, Nat.lt_add_one,
      ↓reduceIte] at h4 ⊢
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

theorem flatHints_c0_le (h : BatchingHints) (tail : List ℕ)
    (hw : (flatHints h tail).length < 2 ^ 64) :
    flatHints.c0.price h tail + 500 + 600 * tail.length ≤ 600 * (flatHints h tail).length := by
  simp only [flatHints, flatE, List.length_cons] at hw
  have h1 := flatE_c0_le h.finalBytecodeValue tail
  obtain ⟨h2, h3⟩ := flatEPairs_c0_le h.sumcheckMessages (flatE h.finalBytecodeValue tail)
  have h4 := flatE_c0_le h.lambdaGrindNonce (h.sumcheckMessages.length ::
    flatEPairs h.sumcheckMessages (flatE h.finalBytecodeValue tail))
  simp only [flatE, List.length_cons] at h1 h2 h3 h4
  have l1 := length_c0_le h.sumcheckMessages (by omega)
  rw [flatHints.c0.price_eq]
  simp only [flatHints, flatE, List.length_cons]
  dl_omega

theorem flatWitness_c0_le (w : NodeWitness) (tail : List ℕ)
    (hw : (flatWitness w tail).length < 2 ^ 64) :
    flatWitness.c0.price w tail + 500 + 600 * tail.length ≤
      600 * (flatWitness w tail).length := by
  simp only [flatWitness, List.length_cons] at hw
  have hl1 : (flatHints w.batchingHints tail).length ≤
      (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)).length := by
    rw [flatDaMatrix_eq]; simp
  have hl2 : tail.length ≤ (flatHints w.batchingHints tail).length := by
    rw [flatHints_eq]; simp
  obtain ⟨s1, s2⟩ := flatSphincsRaws_c0_le w.sphincsSignatures
    (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail))
  obtain ⟨x1, x2⟩ := flatXmssRaws_c0_le w.xmssSignatures (w.sphincsSignatures.length ::
    flatSphincsRaws w.sphincsSignatures (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)))
  simp only [List.length_cons] at x1 x2
  obtain ⟨c1, c2⟩ := flatChildren_c0_le w.children (w.xmssSignatures.length ::
    flatXmssRaws w.xmssSignatures (w.sphincsSignatures.length ::
      flatSphincsRaws w.sphincsSignatures
        (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)))) (by omega)
  simp only [List.length_cons] at c1 c2
  have hd := flatDaMatrix_c0_le w.daMatrix (flatHints w.batchingHints tail) (by omega)
  have hh := flatHints_c0_le w.batchingHints tail (by omega)
  have l1 := length_c0_le w.children (by omega)
  have l2 := length_c0_le w.xmssSignatures (by omega)
  have l3 := length_c0_le w.sphincsSignatures (by omega)
  rw [flatWitness.c0.price_eq]
  simp only [flatWitness, List.length_cons]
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
      (flatDigest D.seed (flatStatement D.statement (flatWitness D.witness []))).length := by
    rw [flatDigest_eq]; simp
  have h1 := flatWitness_c0_le D.witness [] (by omega)
  have h2 := flatStatement_c0_le D.statement (flatWitness D.witness []) (by omega)
  have h3 := flatDigest_c0_le D.seed (flatStatement D.statement (flatWitness D.witness []))
  rw [flatDecodingC.price_eq]
  simp only [flatDecoding, List.length_nil] at h1 ⊢
  dl_omega

end

end LeanVM.Ram.Price.Dec
