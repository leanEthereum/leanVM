module

public import LeanVM.Cost.Flat.ParsePrice
public import LeanVM.Cost.Bounds.ListLib

/-!
# The flat encoders' prices

The compiled encoders (`Cost/Flat/Compiled.lean`) cost at most a constant per number they write:
**`flatExecutionC_price`** (`17` per number of the execution's encoding),
**`flatDecodingC_price`** (`46` per number of the decoding's), for encodings of fewer than `2^64`
numbers (so that every count and index is one limb).
-/

namespace LeanVM.Cost.Flat

open LeanVM.Cost LeanVM.Cost.Bounds LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Node

public section

/-! ## Loops -/

/-- **A loop over `i < n`** whose step costs at most `c`, and `z` at `n`: `c` per index. -/
theorem finLoop_price (M : ℕ → ℕ) (n c z : ℕ) (h : ∀ i, i < n → M i ≤ c + M (i + 1))
    (hz : M n ≤ z) : ∀ i, i ≤ n → M i ≤ c * (n - i) + z := by
  intro i hi
  induction hk : n - i generalizing i with
  | zero => obtain rfl : i = n := by omega
            simpa using hz
  | succ k ih =>
    have := h i (by omega)
    have := ih (i + 1) (by omega) (by omega)
    rw [Nat.mul_succ]
    omega

/-- **A loop over a list** whose step costs at most `c` per number of the value it writes, and
`3` at the end: `c` per number. -/
theorem listLoop_price {α : Type} [Machine.Encode α] (M : List α → ℕ) (c : ℕ) (h0 : M [] ≤ 3) :
    ∀ l : List α, (∀ x ∈ l, ∀ xs, M (x :: xs) ≤ c * (Machine.encode x).length + M xs) →
      M l ≤ c * (l.flatMap Machine.encode).length + 3
  | [], _ => by simpa using h0
  | x :: xs, h => by
    have h1 := h x (by simp) xs
    have ih := listLoop_price M c h0 xs fun y hy ys ↦ h y (by simp [hy]) ys
    simp only [List.flatMap_cons, List.length_append, Nat.mul_add]
    omega

/-- The values of a function of `Fin n`, `k` numbers each: `k` numbers per value. -/
theorem len_fn {α : Type} [Machine.Encode α] {n k : ℕ} (f : Fin n → α)
    (hk : ∀ x : α, (Machine.encode x).length = k) : (Machine.encode f).length = k * n := by
  change ((List.ofFn f).flatMap Machine.encode).length = _
  rw [length_flatMap_const hk, List.length_ofFn]

/-- `app_cost [h]`: a closure's price as its function's, rewritten by `h`, then `omega`. -/
macro "app_cost " "[" h:term "]" : tactic => `(tactic| (
  simp only [appCost_fn, List.cons_append, List.nil_append, List.length_cons, List.length_nil]
  rw [$h:term]
  try omega))

variable (P : MachineProgram)

/-! ## Words, executions -/

theorem flatBitsFrom_price (hP : Includes P flatBitsFromC.costDeps) {w n : ℕ}
    (f : Fin n → BitVec w) (fVal : MachineValue)
    (hf : ∀ a, RunsApp P fVal [encodeValue a] (encodeValue (f a))) (B : ℕ)
    (hB : ∀ a : Fin n, appCost P fVal [encodeValue a] ≤ B) (hn : n < 2 ^ 64) (tail : List ℕ) :
    ∀ i, i ≤ n → machineCost P flatBitsFromC.costIdx
        [encodeValue w, encodeValue n, fVal, encodeValue i, encodeValue tail] ≤
      (B + 18) * (n - i) + 5 :=
  finLoop_price (fun i ↦ machineCost P flatBitsFromC.costIdx
      [encodeValue w, encodeValue n, fVal, encodeValue i, encodeValue tail]) n (B + 18) 5
    (fun i hi ↦ by
      rw [flatBitsFromC.costEq P hP f fVal hf i tail, dite_eq_left_of_eq_true (eq_true hi)]
      have := hB ⟨i, hi⟩
      limbs3
      omega)
    (by
      rw [flatBitsFromC.costEq P hP f fVal hf n tail,
        dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl n))]
      limbs3
      omega)

theorem flatMemoryFrom_price (hP : Includes P flatMemoryFromC.costDeps) {n : ℕ} (f : Fin n → E)
    (fVal : MachineValue) (hf : ∀ a, RunsApp P fVal [encodeValue a] (encodeValue (f a))) (B : ℕ)
    (hB : ∀ a : Fin n, appCost P fVal [encodeValue a] ≤ B) (hn : n < 2 ^ 64) (tail : List ℕ) :
    ∀ i, i ≤ n → machineCost P flatMemoryFromC.costIdx
        [encodeValue n, fVal, encodeValue i, encodeValue tail] ≤ (B + 26) * (n - i) + 5 :=
  finLoop_price (fun i ↦ machineCost P flatMemoryFromC.costIdx
      [encodeValue n, fVal, encodeValue i, encodeValue tail]) n (B + 26) 5
    (fun i hi ↦ by
      rw [flatMemoryFromC.costEq P hP f fVal hf i tail, dite_eq_left_of_eq_true (eq_true hi),
        flatEC.costEq P (by includes)]
      have := hB ⟨i, hi⟩
      limbs3
      omega)
    (by
      rw [flatMemoryFromC.costEq P hP f fVal hf n tail,
        dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl n))]
      limbs3
      omega)

/-- **Flattening an execution** costs at most `17` per number of its encoding. -/
theorem flatExecutionC_price (hP : Includes P flatExecutionC.costDeps) {prog : LeanIsaProgram}
    (t : Execution prog) (ht : (Machine.encode t).length < 2 ^ 64) :
    machineCost P flatExecutionC.costIdx [encodeValue prog, encodeValue t] ≤
      17 * (Machine.encode t).length := by
  have hl : (Machine.encode t).length = 2 * 2 ^ t.logMemorySize + 2 := by
    change ((t.logMemorySize :: Machine.encode t.memory) ++ [t.stepCount]).length = _
    simp only [List.length_append, List.length_cons, List.length_nil, len_fn t.memory len_e]
  have hκ : t.logMemorySize < 2 ^ t.logMemorySize := Nat.lt_two_pow_self
  have hm := flatMemoryFrom_price P (by includes) t.memory
    (.closure flatExecutionC.lam0.costIdx [encodeValue prog, encodeValue t])
    (fun a ↦ RunsApp.of_spec (flatExecutionC.lam0.costSpec P (by includes) t a)) 7
    (fun a ↦ by app_cost [flatExecutionC.lam0.costEq P (by includes)]) (by omega)
    [t.stepCount] 0 (Nat.zero_le _)
  rw [flatExecutionC.costEq P hP, Nat.one_shiftLeft, hl]
  limbs3
  omega

/-! ## The decoding's lengths -/

theorem len_le_flatMap {α β : Type} {f : α → List β} {l : List α} {x : α} (h : x ∈ l) :
    (f x).length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      omega

theorem len_list {α : Type} [Machine.Encode α] (l : List α) :
    (Machine.encode l).length = (l.flatMap Machine.encode).length + 1 := by
  change (l.length :: l.flatMap Machine.encode).length = _
  simp

theorem len_xclaim (c : LeanXmssClaim) : (Machine.encode c).length = 3 := rfl

theorem len_sclaim (c : LeanSphincsClaim) : (Machine.encode c).length = 3 := rfl

theorem len_pair (p : E × E) : (Machine.encode p).length = 4 := rfl

theorem len_statement (s : NodeStatement) : (Machine.encode s).length =
    9 + 3 * s.claims.xmss.length + 3 * s.claims.sphincs.length +
      2 * s.deferredClaim.bytecodePoint.length := by
  change ((Machine.encode s.claims.xmss ++ Machine.encode s.claims.sphincs ++
    Machine.encode s.claims.daDigest) ++ (Machine.encode s.deferredClaim.bytecodePoint ++
    Machine.encode s.deferredClaim.bytecodeValue)).length = _
  simp only [List.length_append, len_list, length_flatMap_const len_xclaim,
    length_flatMap_const len_sclaim, length_flatMap_const len_e, len_digest, len_e]
  ring

theorem len_proof (π : Proof) : (Machine.encode π).length =
    2 + 2 * π.stream.length + (π.openings.flatMap Machine.encode).length := by
  change (Machine.encode π.stream ++ Machine.encode π.openings).length = _
  simp only [List.length_append, len_list, length_flatMap_const len_e]
  ring

theorem len_child (c : Child) : (Machine.encode c).length = (Machine.encode c.statement).length +
    3 + 2 * c.freshClaim.bytecodePoint.length + (Machine.encode c.proof).length := by
  change (Machine.encode c.statement ++ (Machine.encode c.freshClaim.bytecodePoint ++
    Machine.encode c.freshClaim.bytecodeValue) ++ Machine.encode c.proof).length = _
  simp only [List.length_append, len_list, length_flatMap_const len_e, len_e]
  ring

theorem len_xmssLayer (σ : LeanXmss.LayerSignature) : (Machine.encode σ).length = 75 := by
  change (Machine.encode σ.randomizer ++ Machine.encode σ.chainValues ++
    Machine.encode σ.authenticationPath).length = _
  simp only [List.length_append, len_fn σ.chainValues (fun _ ↦ rfl),
    len_fn σ.authenticationPath (fun _ ↦ rfl)]
  rfl

theorem len_xmssSig (σ : LeanXmss.Signature) : (Machine.encode σ).length = 151 := by
  change (Machine.encode σ.leafIndex ++ Machine.encode σ.layers).length = _
  simp only [List.length_append, len_fn σ.layers len_xmssLayer]
  rfl

theorem len_sphincsLayer {layer : Sphincs.Layer} (σ : Sphincs.LayerSignature layer) :
    (Machine.encode σ).length = 65 + Sphincs.layerHeight layer := by
  change (Machine.encode σ.counter ++ Machine.encode σ.chainValues ++
    Machine.encode σ.authenticationPath).length = _
  simp only [List.length_append, len_fn σ.chainValues (fun _ ↦ rfl),
    len_fn σ.authenticationPath (fun _ ↦ rfl)]
  change 1 + 1 * 64 + 1 * _ = _
  omega

theorem len_fors (o : Sphincs.ForsTreeOpening) : (Machine.encode o).length = 11 := by
  change (Machine.encode o.secret ++ Machine.encode o.path).length = _
  simp only [List.length_append, len_fn o.path (fun _ ↦ rfl)]
  rfl

theorem len_sphincsSig (σ : Sphincs.Signature) : (Machine.encode σ).length = 486 := by
  change (Machine.encode σ.randomizer ++ Machine.encode σ.forsOpening ++
    (List.ofFn fun layer ↦ Machine.encode (σ.layers layer)).flatten).length = _
  rw [List.ofFn_eq_map, show List.finRange Sphincs.layerCount = [0, 1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, len_fn σ.forsOpening len_fors, len_sphincsLayer]
  rfl

theorem len_xraw (p : LeanXmssClaim × LeanXmss.Signature) : (Machine.encode p).length = 154 := by
  change (Machine.encode p.1 ++ Machine.encode p.2).length = _
  rw [List.length_append, len_xclaim, len_xmssSig]

theorem len_sraw (p : LeanSphincsClaim × Sphincs.Signature) :
    (Machine.encode p).length = 489 := by
  change (Machine.encode p.1 ++ Machine.encode p.2).length = _
  rw [List.length_append, len_sclaim, len_sphincsSig]

theorem len_hints (h : BatchingHints) :
    (Machine.encode h).length = 5 + 4 * h.sumcheckMessages.length := by
  change (Machine.encode h.lambdaGrindNonce ++ Machine.encode h.sumcheckMessages ++
    Machine.encode h.finalBytecodeValue).length = _
  simp only [List.length_append, len_list, length_flatMap_const len_pair, len_e]
  ring

/-! ## Lists of words, claims, the statement -/

theorem flatEs_price (hP : Includes P flatEsC.costDeps) (l : List E) (tail : List ℕ) :
    machineCost P flatEsC.costIdx [encodeValue l, encodeValue tail] ≤
      10 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatEsC.costIdx [encodeValue l, encodeValue tail]) 10
    (by rw [flatEsC.costEq_nil P hP]) l fun x _ xs ↦ by
      rw [flatEsC.costEq_cons P hP, flatEC.costEq P (by includes), len_e]
      omega

theorem flatKs_price (hP : Includes P flatKsC.costDeps) (l : List K) (tail : List ℕ) :
    machineCost P flatKsC.costIdx [encodeValue l, encodeValue tail] ≤
      11 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatKsC.costIdx [encodeValue l, encodeValue tail]) 11
    (by rw [flatKsC.costEq_nil P hP]) l fun x _ xs ↦ by
      rw [flatKsC.costEq_cons P hP, len_k]
      omega

theorem flatDigests_price (hP : Includes P flatDigestsC.costDeps) (l : List Digest256)
    (tail : List ℕ) :
    machineCost P flatDigestsC.costIdx [encodeValue l, encodeValue tail] ≤
      10 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatDigestsC.costIdx [encodeValue l, encodeValue tail]) 10
    (by rw [flatDigestsC.costEq_nil P hP]) l fun x _ xs ↦ by
      rw [flatDigestsC.costEq_cons P hP, flatDigestC.costEq P (by includes), len_digest]
      omega

theorem flatEPairs_price (hP : Includes P flatEPairsC.costDeps) (l : List (E × E))
    (tail : List ℕ) :
    machineCost P flatEPairsC.costIdx [encodeValue l, encodeValue tail] ≤
      9 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatEPairsC.costIdx [encodeValue l, encodeValue tail]) 9
    (by rw [flatEPairsC.costEq_nil P hP]) l fun x _ xs ↦ by
      rw [flatEPairsC.costEq_cons P hP, flatEC.costEq P (by includes),
        flatEC.costEq P (by includes), len_pair]
      omega

theorem flatRows_price (hP : Includes P flatRowsC.costDeps) (l : List (List E)) (tail : List ℕ)
    (hl : ∀ r ∈ l, r.length < 2 ^ 64) :
    machineCost P flatRowsC.costIdx [encodeValue l, encodeValue tail] ≤
      20 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatRowsC.costIdx [encodeValue l, encodeValue tail]) 20
    (by rw [flatRowsC.costEq_nil P hP]) l fun x hx xs ↦ by
      rw [flatRowsC.costEq_cons P hP, len_list, length_flatMap_const len_e]
      have := length_cost P (by includes) x (hl x hx)
      have := flatEs_price P (by includes) x (flatRows xs tail)
      rw [length_flatMap_const len_e] at this
      omega

theorem flatXmssClaims_price (hP : Includes P flatXmssClaimsC.costDeps) (l : List LeanXmssClaim)
    (tail : List ℕ) :
    machineCost P flatXmssClaimsC.costIdx [encodeValue l, encodeValue tail] ≤
      9 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatXmssClaimsC.costIdx [encodeValue l, encodeValue tail])
    9 (by rw [flatXmssClaimsC.costEq_nil P hP]) l fun x _ xs ↦ by
      rw [flatXmssClaimsC.costEq_cons P hP, flatXmssClaimC.costEq P (by includes), len_xclaim]
      omega

theorem flatSphincsClaims_price (hP : Includes P flatSphincsClaimsC.costDeps)
    (l : List LeanSphincsClaim) (tail : List ℕ) :
    machineCost P flatSphincsClaimsC.costIdx [encodeValue l, encodeValue tail] ≤
      9 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatSphincsClaimsC.costIdx [encodeValue l,
    encodeValue tail]) 9 (by rw [flatSphincsClaimsC.costEq_nil P hP]) l fun x _ xs ↦ by
      rw [flatSphincsClaimsC.costEq_cons P hP, flatSphincsClaimC.costEq P (by includes),
        len_sclaim]
      omega

theorem flatStatement_price (hP : Includes P flatStatementC.costDeps) (s : NodeStatement)
    (tail : List ℕ) (hs : (Machine.encode s).length < 2 ^ 64) :
    machineCost P flatStatementC.costIdx [encodeValue s, encodeValue tail] ≤
      14 * (Machine.encode s).length := by
  rw [len_statement] at hs ⊢
  rw [flatStatementC.costEq P hP, flatEC.costEq P (by includes),
    flatDigestC.costEq P (by includes)]
  have := length_cost P (by includes) s.claims.xmss (by omega)
  have := length_cost P (by includes) s.claims.sphincs (by omega)
  have := length_cost P (by includes) s.deferredClaim.bytecodePoint (by omega)
  have := flatEs_price P (by includes) s.deferredClaim.bytecodePoint
    (flatE s.deferredClaim.bytecodeValue tail)
  have := flatSphincsClaims_price P (by includes) s.claims.sphincs
    (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail))
  have := flatXmssClaims_price P (by includes) s.claims.xmss (s.claims.sphincs.length ::
    flatSphincsClaims s.claims.sphincs
      (flatDigest s.claims.daDigest (flatBytecodeClaim s.deferredClaim tail)))
  simp only [length_flatMap_const len_e, length_flatMap_const len_xclaim,
    length_flatMap_const len_sclaim] at *
  omega

/-! ## Proofs and children -/

theorem flatOpening_price (hP : Includes P flatOpeningC.costDeps) (o : Opening) (tail : List ℕ)
    (ho : (Machine.encode o).length < 2 ^ 64) :
    machineCost P flatOpeningC.costIdx [encodeValue o, encodeValue tail] ≤
      19 * (Machine.encode o).length := by
  rw [len_opening, length_flatMap_const len_k, length_flatMap_const len_digest] at ho ⊢
  rw [flatOpeningC.costEq P hP]
  have := length_cost P (by includes) o.leaf (by omega)
  have := length_cost P (by includes) o.path (by omega)
  have := flatDigests_price P (by includes) o.path tail
  have := flatKs_price P (by includes) o.leaf (o.path.length :: flatDigests o.path tail)
  rw [length_flatMap_const len_k] at *
  rw [length_flatMap_const len_digest] at *
  omega

theorem flatOpenings_price (hP : Includes P flatOpeningsC.costDeps) (l : List Opening)
    (tail : List ℕ) (hl : ∀ o ∈ l, (Machine.encode o).length < 2 ^ 64) :
    machineCost P flatOpeningsC.costIdx [encodeValue l, encodeValue tail] ≤
      22 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatOpeningsC.costIdx [encodeValue l, encodeValue tail])
    22 (by rw [flatOpeningsC.costEq_nil P hP]) l fun x hx xs ↦ by
      rw [flatOpeningsC.costEq_cons P hP]
      have := flatOpening_price P (by includes) x (flatOpenings xs tail) (hl x hx)
      have : 3 ≤ (Machine.encode x).length := by rw [len_opening]; omega
      omega

theorem flatPhases_price (hP : Includes P flatPhasesC.costDeps) (l : List (List Opening))
    (tail : List ℕ) (hl : ∀ p ∈ l, (Machine.encode p).length < 2 ^ 64) :
    machineCost P flatPhasesC.costIdx [encodeValue l, encodeValue tail] ≤
      30 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatPhasesC.costIdx [encodeValue l, encodeValue tail])
    30 (by rw [flatPhasesC.costEq_nil P hP]) l fun x hx xs ↦ by
      have hx' := hl x hx
      rw [len_list] at hx' ⊢
      have hle := length_le_flatMap (fun o : Opening ↦ by rw [len_opening]; omega) x
      have h3 : ∀ o ∈ x, (Machine.encode o).length < 2 ^ 64 := fun o ho ↦ by
        have := len_le_flatMap (f := Machine.encode) ho
        omega
      rw [flatPhasesC.costEq_cons P hP]
      have := length_cost P (by includes) x (by omega)
      have := flatOpenings_price P (by includes) x (flatPhases xs tail) h3
      omega

theorem flatProof_price (hP : Includes P flatProofC.costDeps) (π : Proof) (tail : List ℕ)
    (hπ : (Machine.encode π).length < 2 ^ 64) :
    machineCost P flatProofC.costIdx [encodeValue π, encodeValue tail] ≤
      38 * (Machine.encode π).length := by
  rw [len_proof] at hπ ⊢
  have hle := length_le_flatMap (fun p : List Opening ↦ by rw [len_list]; omega) π.openings
  have h3 : ∀ p ∈ π.openings, (Machine.encode p).length < 2 ^ 64 := fun p hp ↦ by
    have := len_le_flatMap (f := Machine.encode) hp
    omega
  rw [flatProofC.costEq P hP]
  have := length_cost P (by includes) π.stream (by omega)
  have := length_cost P (by includes) π.openings (by omega)
  have := flatPhases_price P (by includes) π.openings tail h3
  have := flatEs_price P (by includes) π.stream (π.openings.length :: flatPhases π.openings tail)
  rw [length_flatMap_const len_e] at *
  omega

theorem flatChildren_price (hP : Includes P flatChildrenC.costDeps) (l : List Child)
    (tail : List ℕ) (hl : ∀ c ∈ l, (Machine.encode c).length < 2 ^ 64) :
    machineCost P flatChildrenC.costIdx [encodeValue l, encodeValue tail] ≤
      38 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatChildrenC.costIdx [encodeValue l, encodeValue tail])
    38 (by rw [flatChildrenC.costEq_nil P hP]) l fun x hx xs ↦ by
      have hx' := hl x hx
      rw [len_child] at hx' ⊢
      rw [flatChildrenC.costEq_cons P hP, flatEC.costEq P (by includes)]
      have := length_cost P (by includes) x.freshClaim.bytecodePoint (by omega)
      have := flatProof_price P (by includes) x.proof (flatChildren xs tail) (by omega)
      have := flatEs_price P (by includes) x.freshClaim.bytecodePoint
        (flatE x.freshClaim.bytecodeValue (flatProof x.proof (flatChildren xs tail)))
      have := flatStatement_price P (by includes) x.statement
        (flatBytecodeClaim x.freshClaim (flatProof x.proof (flatChildren xs tail))) (by omega)
      rw [length_flatMap_const len_e] at *
      omega

/-! ## Signatures -/

theorem flatXmssLayer_price (hP : Includes P flatXmssLayerC.costDeps)
    (σ : LeanXmss.LayerSignature) (tail : List ℕ) :
    machineCost P flatXmssLayerC.costIdx [encodeValue σ, encodeValue tail] ≤ 1806 := by
  have h1 := flatBitsFrom_price P (by includes) σ.authenticationPath
    (.closure flatXmssLayerC.lam1.costIdx [encodeValue σ])
    (fun a ↦ RunsApp.of_spec (flatXmssLayerC.lam1.costSpec P (by includes) σ a)) 6
    (fun a ↦ by app_cost [flatXmssLayerC.lam1.costEq P (by includes)]) (by decide) tail 0
    (Nat.zero_le _)
  have h2 := flatBitsFrom_price P (by includes) σ.chainValues
    (.closure flatXmssLayerC.lam0.costIdx [encodeValue σ])
    (fun a ↦ RunsApp.of_spec (flatXmssLayerC.lam0.costSpec P (by includes) σ a)) 6
    (fun a ↦ by app_cost [flatXmssLayerC.lam0.costEq P (by includes)]) (by decide)
    (flatBitsFrom σ.authenticationPath 0 tail) 0 (Nat.zero_le _)
  have e1 : LeanXmss.layerHeight = 16 := rfl
  have e2 : LeanXmss.chainCount = 58 := rfl
  rw [flatXmssLayerC.costEq P hP]
  simp only [Nat.sub_zero, Nat.reduceAdd] at h1 h2
  omega

theorem flatXmssSignature_price (hP : Includes P flatXmssSignatureC.costDeps)
    (σ : LeanXmss.Signature) (tail : List ℕ) :
    machineCost P flatXmssSignatureC.costIdx [encodeValue σ, encodeValue tail] ≤ 3658 := by
  have e : LeanXmss.layerCount = 2 := rfl
  have h := finLoop_price (fun i ↦ machineCost P flatXmssLayersFromC.costIdx
      [encodeValue σ, encodeValue i, encodeValue tail]) LeanXmss.layerCount 1822 5
    (fun i hi ↦ by
      rw [flatXmssLayersFromC.costEq P (by includes), dite_eq_left_of_eq_true (eq_true hi)]
      have := flatXmssLayer_price P (by includes) (σ.layers ⟨i, hi⟩)
        (flatXmssLayersFrom σ (i + 1) tail)
      limbs3
      omega)
    (by
      rw [flatXmssLayersFromC.costEq P (by includes),
        dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
      limbs3
      omega) 0 (Nat.zero_le _)
  rw [flatXmssSignatureC.costEq P hP]
  simp only [e] at h
  omega

theorem flatXmssRaws_price (hP : Includes P flatXmssRawsC.costDeps)
    (l : List (LeanXmssClaim × LeanXmss.Signature)) (tail : List ℕ) :
    machineCost P flatXmssRawsC.costIdx [encodeValue l, encodeValue tail] ≤
      24 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatXmssRawsC.costIdx [encodeValue l, encodeValue tail])
    24 (by rw [flatXmssRawsC.costEq_nil P hP]) l fun x _ xs ↦ by
      rw [flatXmssRawsC.costEq_cons P hP, flatXmssClaimC.costEq P (by includes), len_xraw]
      have := flatXmssSignature_price P (by includes) x.2 (flatXmssRaws xs tail)
      omega

theorem flatSphincsLayer_price (hP : Includes P flatSphincsLayerC.costDeps) {layer : Sphincs.Layer}
    (σ : Sphincs.LayerSignature layer) (tail : List ℕ) :
    machineCost P flatSphincsLayerC.costIdx [encodeValue layer, encodeValue σ, encodeValue tail] ≤
      1890 := by
  have hh : Sphincs.layerHeight layer ≤ 10 := by
    unfold Sphincs.layerHeight
    split <;> omega
  have h1 := flatBitsFrom_price P (by includes) σ.authenticationPath
    (.closure flatSphincsLayerC.lam1.costIdx [encodeValue layer, encodeValue σ])
    (fun a ↦ RunsApp.of_spec (flatSphincsLayerC.lam1.costSpec P (by includes) σ a)) 7
    (fun a ↦ by app_cost [flatSphincsLayerC.lam1.costEq P (by includes)]) (by omega) tail 0
    (Nat.zero_le _)
  have h2 := flatBitsFrom_price P (by includes) σ.chainValues
    (.closure flatSphincsLayerC.lam0.costIdx [encodeValue layer, encodeValue σ])
    (fun a ↦ RunsApp.of_spec (flatSphincsLayerC.lam0.costSpec P (by includes) σ a)) 7
    (fun a ↦ by app_cost [flatSphincsLayerC.lam0.costEq P (by includes)]) (by decide)
    (flatBitsFrom σ.authenticationPath 0 tail) 0 (Nat.zero_le _)
  have h3 : machineCost P Auto.Sphincs.layerHeight.c386.costIdx [encodeValue layer] ≤ 5 := by
    rw [Auto.Sphincs.layerHeight.c386.costEq P (by includes)]
    have := layer.isLt
    have e : Sphincs.layerCount = 3 := rfl
    limbs3
    split <;> omega
  have e2 : Sphincs.chainCount = 64 := rfl
  rw [flatSphincsLayerC.costEq P hP]
  simp only [Nat.sub_zero, Nat.reduceAdd] at h1 h2
  omega

theorem flatSphincsLayers_price (hP : Includes P flatSphincsLayersFromC.costDeps)
    (σ : Sphincs.Signature) (tail : List ℕ) :
    machineCost P flatSphincsLayersFromC.costIdx [encodeValue σ, encodeValue 0, encodeValue tail] ≤
      5735 := by
  have e : Sphincs.layerCount = 3 := rfl
  have h := finLoop_price (fun i ↦ machineCost P flatSphincsLayersFromC.costIdx
      [encodeValue σ, encodeValue i, encodeValue tail]) Sphincs.layerCount 1910 5
    (fun i hi ↦ by
      rw [flatSphincsLayersFromC.costEq P (by includes), dite_eq_left_of_eq_true (eq_true hi)]
      have := flatSphincsLayer_price P (by includes) (σ.layers ⟨i, hi⟩)
        (flatSphincsLayersFrom σ (i + 1) tail)
      limbs3
      omega)
    (by
      rw [flatSphincsLayersFromC.costEq P (by includes),
        dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
      limbs3
      omega) 0 (Nat.zero_le _)
  simp only [e] at h
  omega

theorem flatForsFrom_price (hP : Includes P flatForsFromC.costDeps)
    (f : Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening) (fVal : MachineValue)
    (hf : ∀ a, RunsApp P fVal [encodeValue a] (encodeValue (f a))) (B : ℕ)
    (hB : ∀ a : Sphincs.ForsTreeIndex, appCost P fVal [encodeValue a] ≤ B) (tail : List ℕ) :
    machineCost P flatForsFromC.costIdx [fVal, encodeValue 0, encodeValue tail] ≤
      (B + 271) * 24 + 5 := by
  have e : Sphincs.forsTreeCount = 24 := rfl
  have e2 : Sphincs.forsTreeHeight = 10 := rfl
  have h := finLoop_price (fun i ↦ machineCost P flatForsFromC.costIdx
      [fVal, encodeValue i, encodeValue tail]) Sphincs.forsTreeCount (B + 271) 5
    (fun i hi ↦ by
      rw [flatForsFromC.costEq P hP f fVal hf, dite_eq_left_of_eq_true (eq_true hi)]
      have := hB ⟨i, hi⟩
      have hb := flatBitsFrom_price P (by includes) (f ⟨i, hi⟩).path
        (.closure flatForsFromC.lam0.costIdx [encodeValue (f ⟨i, hi⟩)])
        (fun a ↦ RunsApp.of_spec (flatForsFromC.lam0.costSpec P (by includes) (f ⟨i, hi⟩) a)) 6
        (fun a ↦ by app_cost [flatForsFromC.lam0.costEq P (by includes)]) (by decide)
        (flatForsFrom f (i + 1) tail) 0 (Nat.zero_le _)
      simp only [Nat.sub_zero, Nat.reduceAdd] at hb
      limbs3
      omega)
    (by
      rw [flatForsFromC.costEq P hP f fVal hf,
        dite_eq_right_of_eq_false (eq_false (Nat.lt_irrefl _))]
      limbs3
      omega) 0 (Nat.zero_le _)
  simp only [e, Nat.sub_zero] at h
  exact h

theorem flatSphincsSignature_price (hP : Includes P flatSphincsSignatureC.costDeps)
    (σ : Sphincs.Signature) (tail : List ℕ) :
    machineCost P flatSphincsSignatureC.costIdx [encodeValue σ, encodeValue tail] ≤ 12402 := by
  have h1 := flatSphincsLayers_price P (by includes) σ tail
  have h2 := flatForsFrom_price P (by includes) σ.forsOpening
    (.closure flatSphincsSignatureC.lam0.costIdx [encodeValue σ])
    (fun a ↦ RunsApp.of_spec (flatSphincsSignatureC.lam0.costSpec P (by includes) σ a)) 6
    (fun a ↦ by app_cost [flatSphincsSignatureC.lam0.costEq P (by includes)])
    (flatSphincsLayersFrom σ 0 tail)
  rw [flatSphincsSignatureC.costEq P hP]
  omega

theorem flatSphincsRaws_price (hP : Includes P flatSphincsRawsC.costDeps)
    (l : List (LeanSphincsClaim × Sphincs.Signature)) (tail : List ℕ) :
    machineCost P flatSphincsRawsC.costIdx [encodeValue l, encodeValue tail] ≤
      26 * (l.flatMap Machine.encode).length + 3 :=
  listLoop_price (fun l ↦ machineCost P flatSphincsRawsC.costIdx [encodeValue l, encodeValue tail])
    26 (by rw [flatSphincsRawsC.costEq_nil P hP]) l fun x _ xs ↦ by
      rw [flatSphincsRawsC.costEq_cons P hP, flatSphincsClaimC.costEq P (by includes), len_sraw]
      have := flatSphincsSignature_price P (by includes) x.2 (flatSphincsRaws xs tail)
      omega

/-! ## The witness and the decoding -/

theorem flatDaMatrix_price (hP : Includes P flatDaMatrixC.costDeps)
    (o : Option (DaClaim × Da.MatrixWitness)) (tail : List ℕ)
    (ho : (Machine.encode o).length < 2 ^ 64) :
    machineCost P flatDaMatrixC.costIdx [encodeValue o, encodeValue tail] ≤
      28 * (Machine.encode o).length := by
  rw [flatDaMatrixC.costEq P hP]
  match o with
  | none =>
    change 5 + 2 ≤ 28 * [0].length
    simp
  | some (c, m) =>
    have hl : (Machine.encode (some (c, m))).length =
        8 + (m.rows.flatMap Machine.encode).length := by
      change (1 :: ((Machine.encode c.daRoot ++ Machine.encode c.membershipChallenge) ++
        Machine.encode m.rows)).length = _
      simp only [List.length_cons, List.length_append, len_digest, len_e, len_list]
      omega
    rw [hl] at ho ⊢
    have hle := length_le_flatMap (fun r : List E ↦ by rw [len_list]; omega) m.rows
    have hr : ∀ r ∈ m.rows, r.length < 2 ^ 64 := fun r hr ↦ by
      have := len_le_flatMap (f := Machine.encode) hr
      rw [len_list, length_flatMap_const len_e] at this
      omega
    dsimp only
    rw [flatEC.costEq P (by includes), flatDigestC.costEq P (by includes)]
    have := length_cost P (by includes) m.rows (by omega)
    have := flatRows_price P (by includes) m.rows tail hr
    omega

theorem flatHints_price (hP : Includes P flatHintsC.costDeps) (h : BatchingHints)
    (tail : List ℕ) (hh : (Machine.encode h).length < 2 ^ 64) :
    machineCost P flatHintsC.costIdx [encodeValue h, encodeValue tail] ≤
      11 * (Machine.encode h).length := by
  rw [len_hints] at hh ⊢
  rw [flatHintsC.costEq P hP, flatEC.costEq P (by includes), flatEC.costEq P (by includes)]
  have := length_cost P (by includes) h.sumcheckMessages (by omega)
  have := flatEPairs_price P (by includes) h.sumcheckMessages (flatE h.finalBytecodeValue tail)
  rw [length_flatMap_const len_pair] at this
  omega

theorem len_witness (w : NodeWitness) : (Machine.encode w).length =
    (w.children.flatMap Machine.encode).length + (w.xmssSignatures.flatMap Machine.encode).length +
      (w.sphincsSignatures.flatMap Machine.encode).length + (Machine.encode w.daMatrix).length +
      (Machine.encode w.batchingHints).length + 3 := by
  change (Machine.encode w.children ++ Machine.encode w.xmssSignatures ++
    Machine.encode w.sphincsSignatures ++ Machine.encode w.daMatrix ++
    Machine.encode w.batchingHints).length = _
  simp only [List.length_append, len_list]
  omega

theorem flatWitness_price (hP : Includes P flatWitnessC.costDeps) (w : NodeWitness)
    (tail : List ℕ) (hw : (Machine.encode w).length < 2 ^ 64) :
    machineCost P flatWitnessC.costIdx [encodeValue w, encodeValue tail] ≤
      46 * (Machine.encode w).length := by
  rw [len_witness] at hw ⊢
  have hc := length_le_flatMap (fun c : Child ↦ by rw [len_child]; omega) w.children
  have hx := length_le_flatMap (fun p : LeanXmssClaim × LeanXmss.Signature ↦ by
    rw [len_xraw]; omega) w.xmssSignatures
  have hs := length_le_flatMap (fun p : LeanSphincsClaim × Sphincs.Signature ↦ by
    rw [len_sraw]; omega) w.sphincsSignatures
  have hcs : ∀ c ∈ w.children, (Machine.encode c).length < 2 ^ 64 := fun c hc ↦ by
    have := len_le_flatMap (f := Machine.encode) hc
    omega
  rw [flatWitnessC.costEq P hP]
  have := length_cost P (by includes) w.children (by omega)
  have := length_cost P (by includes) w.xmssSignatures (by omega)
  have := length_cost P (by includes) w.sphincsSignatures (by omega)
  have := flatHints_price P (by includes) w.batchingHints tail (by omega)
  have := flatDaMatrix_price P (by includes) w.daMatrix (flatHints w.batchingHints tail)
    (by omega)
  have := flatSphincsRaws_price P (by includes) w.sphincsSignatures
    (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail))
  have := flatXmssRaws_price P (by includes) w.xmssSignatures (w.sphincsSignatures.length ::
    flatSphincsRaws w.sphincsSignatures (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)))
  have := flatChildren_price P (by includes) w.children (w.xmssSignatures.length ::
    flatXmssRaws w.xmssSignatures (w.sphincsSignatures.length :: flatSphincsRaws
      w.sphincsSignatures (flatDaMatrix w.daMatrix (flatHints w.batchingHints tail)))) hcs
  omega

/-- **Flattening a decoding** costs at most `46` per number of its encoding. -/
theorem flatDecodingC_price (hP : Includes P flatDecodingC.costDeps) (d : Decoding)
    (hd : (Machine.encode d).length < 2 ^ 64) :
    machineCost P flatDecodingC.costIdx [encodeValue d] ≤ 46 * (Machine.encode d).length := by
  have hl : (Machine.encode d).length =
      4 + (Machine.encode d.statement).length + (Machine.encode d.witness).length := by
    change (Machine.encode d.seed ++ Machine.encode d.statement ++
      Machine.encode d.witness).length = _
    simp only [List.length_append, len_digest]
  rw [hl] at hd ⊢
  rw [flatDecodingC.costEq P hP, flatDigestC.costEq P (by includes)]
  have := flatWitness_price P (by includes) d.witness [] (by omega)
  have := flatStatement_price P (by includes) d.statement (flatWitness d.witness []) (by omega)
  omega

end

end LeanVM.Cost.Flat
