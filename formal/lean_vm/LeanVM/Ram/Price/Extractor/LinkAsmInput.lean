module

public import LeanVM.Ram.Price.Extractor.LinkAsmRead
public import LeanVM.Ram.Extractor.CompiledEntry
import LeanVM.Facts.Encode

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4)

/-!
# Compiled prices: the extractor's input read

The extractor's own readers (`ram_compile`d in `CompiledEntry.lean`), on honest inputs as the
shared ones (`LinkAsmRead.lean`): words, Keccak states and digests, the queries, the openings and
the proof. **`readExtractorInput_price_le`**: reading the extractor's whole input costs at most a
constant per number.
-/

namespace LeanVM.Ram.Price.Ext

open LeanVM.Ram.Price LeanVM.Ram.Auto.LeanVM.Ram.Lang.Flat
open LeanVM.Ram.Lang (PrimitiveOperation)
open LeanVM.Ram.Lang.Flat LeanVM.Ram.Lang.Parse LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol LeanVM.Protocol.Compile Common
open LeanVM.CostMachine (Op limbs)

@[expose] public section

variable {A : Array ℕ}

/-! ## Words -/

theorem readU64_price {i : ℕ} {x : UInt64} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readU64.c0.price A i ≤ 320 := by
  have hs := at_le_size h
  have hx := x.toNat_lt
  change At A i [x.toNat] at h
  simp only [len_u64] at hs
  rw [readU64.c0.price_eq, get_at h]
  simp only [show i < A.size by omega, ↓reduceIte]
  ops3
  kit_omega [read_atoms]

theorem readU64s_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List UInt64) i, At A i (l.flatMap CostMachine.encode) →
      readU64s.c0.price A l.length i ≤ 900 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readU64s.c0.price A n i) 900 200
    (fun i ↦ by rw [readU64s.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : UInt64 ↦ by simp) xs
      rw [At.append, len_u64] at h
      simp only [List.length_append, len_u64] at hs
      rw [readU64s.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readU64_at h.1, len_u64, readU64s_at h.2]
      have := readU64_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-! ## Vectors -/

theorem readState_price {i : ℕ} {x : State} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readState.c0.price A i ≤ 23800 := by
  have hl : ((List.ofFn x.get).flatMap CostMachine.encode).length = 25 := by
    rw [← CostMachine.encode_fun]; exact len_state x
  rw [show CostMachine.encode x = CostMachine.encode x.get from rfl, CostMachine.encode_fun] at h
  have hs := at_le_size h
  have hr := readU64s_at h
  have hc := readU64s_price hA _ _ h
  rw [List.length_ofFn] at hr hc
  rw [readState.c0.price_eq, hr]
  simp only [List.size_toArray, List.length_ofFn, ↓reduceDIte]
  ops3
  kit_omega [read_atoms]

theorem readDigest_price {i : ℕ} {x : Lanes4} (h : At A i (CostMachine.encode x))
    (hA : A.size < 2 ^ 190) : readDigest.c0.price A i ≤ 4400 := by
  have hs := at_le_size h
  have hr := readU64s_at (l := [x.w0, x.w1, x.w2, x.w3]) h
  have hc := readU64s_price hA [x.w0, x.w1, x.w2, x.w3] i h
  have hd : (List.flatMap CostMachine.encode [x.w0, x.w1, x.w2, x.w3]).length = 4 := rfl
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd] at hr hc
  rw [readDigest.c0.price_eq, hr]
  dsimp only
  kit_omega [read_atoms]

theorem readDigests_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List Lanes4) i, At A i (l.flatMap CostMachine.encode) →
      readDigests.c0.price A l.length i ≤ 1300 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readDigests.c0.price A n i) 1300 200
    (fun i ↦ by rw [readDigests.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : Lanes4 ↦ by simp) xs
      rw [At.append, len_digest] at h
      simp only [List.length_append, len_digest] at hs
      rw [readDigests.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readDigest_at h.1, len_digest, readDigests_at h.2]
      have := readDigest_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-! ## The extractor's input -/

theorem len_query (q : (State ⊕ State) × State) :
    (CostMachine.encode q).length = 51 := by
  obtain ⟨q, y⟩ := q
  cases q <;> simp [CostMachine.encode]

theorem readQuery_price {i : ℕ} {q : (State ⊕ State) × State}
    (h : At A i (CostMachine.encode q)) (hA : A.size < 2 ^ 190) :
    readQuery.c0.price A i ≤ 48500 := by
  have hs := at_le_size h
  rw [len_query] at hs
  rw [readQuery.c0.price_eq]
  simp only [show i < A.size by omega, ↓reduceIte]
  obtain ⟨q, y⟩ := q
  cases q with
  | inl x =>
    change At A i ((0 :: CostMachine.encode x) ++ CostMachine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    have := readState_price h.1.2 hA
    have := readState_price h.2 hA
    simp only [h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    tags
    ops3
    kit_omega [read_atoms]
  | inr x =>
    change At A i ((1 :: CostMachine.encode x) ++ CostMachine.encode y) at h
    simp only [At.append, At.cons, List.length_cons, len_state, Nat.reduceAdd] at h
    have := readState_price h.1.2 hA
    have := readState_price h.2 hA
    simp only [h.1.1, readState_at h.1.2, len_state, Nat.add_assoc, Nat.reduceAdd,
      readState_at h.2]
    tags
    ops3
    kit_omega [read_atoms]

theorem readQueries_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List ((State ⊕ State) × State)) i, At A i (l.flatMap CostMachine.encode) →
      readQueries.c0.price A l.length i ≤ 1000 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readQueries.c0.price A n i) 1000 200
    (fun i ↦ by rw [readQueries.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : (State ⊕ State) × State ↦ by
        rw [len_query]; omega) xs
      rw [At.append, len_query] at h
      simp only [List.length_append, len_query] at hs
      rw [readQueries.c0.price_eq, len_query]
      simp only [Nat.lt_add_one, ↓reduceIte, readQuery_at h.1, len_query, readQueries_at h.2]
      have := readQuery_price h.1 hA
      ops3
      kit_omega [read_atoms]

/-! ## Openings and proofs -/

theorem len_opening (o : Opening) : (CostMachine.encode o).length =
    3 + (o.leaf.flatMap CostMachine.encode).length + (o.path.flatMap CostMachine.encode).length := by
  change (o.leafIndex :: (o.leaf.length :: o.leaf.flatMap CostMachine.encode ++
    (o.path.length :: o.path.flatMap CostMachine.encode))).length = _
  simp only [List.length_cons, List.length_append]
  omega

theorem readOpening_price {i : ℕ} {o : Opening} (h : At A i (CostMachine.encode o))
    (hA : A.size < 2 ^ 190) :
    readOpening.c0.price A i ≤ 1500 * (CostMachine.encode o).length := by
  have hs := at_le_size h
  rw [len_opening] at hs ⊢
  obtain ⟨idx, leaf, path⟩ := o
  dsimp only at hs ⊢
  change At A i (idx :: (leaf.length :: leaf.flatMap CostMachine.encode ++
    (path.length :: path.flatMap CostMachine.encode))) at h
  rw [At.cons, At.append, At.cons, At.cons] at h
  obtain ⟨h0, ⟨h1, h2⟩, h3, h4⟩ := h
  simp only [List.length_cons] at h3 h4
  have hl := length_le_flatMap (fun x : K ↦ by simp) leaf
  have hp := length_le_flatMap (fun x : Lanes4 ↦ by simp) path
  have h2' : At A (i + 2) (leaf.flatMap CostMachine.encode) := by simpa [Nat.add_assoc] using h2
  have h3' : A[i + 2 + (leaf.flatMap CostMachine.encode).length]? = some path.length := by
    rw [show i + 2 + (leaf.flatMap CostMachine.encode).length =
      i + 1 + ((leaf.flatMap CostMachine.encode).length + 1) by omega]
    exact h3
  have h4' : At A (i + 2 + (leaf.flatMap CostMachine.encode).length + 1)
      (path.flatMap CostMachine.encode) := by
    rw [show i + 2 + (leaf.flatMap CostMachine.encode).length + 1 =
      i + 1 + ((leaf.flatMap CostMachine.encode).length + 1) + 1 by omega]
    exact h4
  have c1 := readKs_price hA _ _ h2'
  have c2 := readDigests_price hA _ _ h4'
  rw [readOpening.c0.price_eq]
  simp only [show i < A.size by omega, show i + 1 < A.size by omega,
    show i + 2 + (leaf.flatMap CostMachine.encode).length < A.size by omega, ↓reduceIte, h0, h1,
    readKs_at h2', h3', readDigests_at h4']
  ops3
  kit_omega [read_atoms]

theorem readOpenings_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List Opening) i, At A i (l.flatMap CostMachine.encode) →
      readOpenings.c0.price A l.length i ≤ 1700 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readOpenings.c0.price A n i) 1700 200
    (fun i ↦ by rw [readOpenings.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : Opening ↦ by rw [len_opening]; omega) xs
      have h3 : 3 ≤ (CostMachine.encode x).length := by rw [len_opening]; omega
      rw [At.append] at h
      simp only [List.length_append] at hs
      rw [readOpenings.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, readOpening_at h.1, readOpenings_at h.2]
      have := readOpening_price h.1 hA
      ops3
      kit_omega [read_atoms]

theorem readPhases_price (hA : A.size < 2 ^ 190) :
    ∀ (l : List (List Opening)) i, At A i (l.flatMap CostMachine.encode) →
      readPhases.c0.price A l.length i ≤ 1800 * (l.flatMap CostMachine.encode).length + 200 :=
  loop_price (fun n i ↦ readPhases.c0.price A n i) 1800 200
    (fun i ↦ by rw [readPhases.c0.price_eq]; loop_zero) fun x xs i h ↦ by
      have hs := at_le_size h
      have hl := length_le_flatMap (fun x : List Opening ↦ by
        change 1 ≤ (x.length :: x.flatMap CostMachine.encode).length; simp) xs
      rw [At.append] at h
      simp only [List.length_append] at hs
      obtain ⟨hx, hxs⟩ := h
      change At A i (x.length :: x.flatMap CostMachine.encode) at hx
      change i + ((x.length :: x.flatMap CostMachine.encode).length + _) ≤ A.size at hs
      change At A (i + (x.length :: x.flatMap CostMachine.encode).length) _ at hxs
      change _ ≤ 1800 * (x.length :: x.flatMap CostMachine.encode).length +
        readPhases.c0.price A xs.length (i + (x.length :: x.flatMap CostMachine.encode).length)
      rw [At.cons] at hx
      simp only [List.length_cons] at hs hxs ⊢
      have c := readOpenings_price hA _ _ hx.2
      rw [readPhases.c0.price_eq]
      simp only [Nat.lt_add_one, ↓reduceIte, show i < A.size by omega, hx.1,
        readOpenings_at hx.2]
      rw [show i + 1 + (x.flatMap CostMachine.encode).length =
        i + ((x.flatMap CostMachine.encode).length + 1) by omega, readPhases_at hxs]
      dsimp only
      ops3
      kit_omega [read_atoms]

theorem readProof_price {i : ℕ} {π : Proof} (h : At A i (CostMachine.encode π))
    (hA : A.size < 2 ^ 190) : readProof.c0.price A i ≤ 1800 * (CostMachine.encode π).length := by
  have hs := at_le_size h
  obtain ⟨st, op⟩ := π
  change At A i ((st.length :: st.flatMap CostMachine.encode) ++
    (op.length :: op.flatMap CostMachine.encode)) at h
  change _ ≤ 1800 * ((st.length :: st.flatMap CostMachine.encode) ++
    (op.length :: op.flatMap CostMachine.encode)).length
  change i + ((st.length :: st.flatMap CostMachine.encode) ++
    (op.length :: op.flatMap CostMachine.encode)).length ≤ A.size at hs
  simp only [List.length_append, List.length_cons] at hs ⊢
  rw [At.append, At.cons, At.cons] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  simp only [List.length_cons] at h2 h3
  have hl := length_le_flatMap (fun x : E ↦ by simp) st
  have hp := length_le_flatMap (fun x : List Opening ↦ by
    change 1 ≤ (x.length :: x.flatMap CostMachine.encode).length; simp) op
  have h2' : A[i + 1 + (st.flatMap CostMachine.encode).length]? = some op.length := by
    rw [show i + 1 + (st.flatMap CostMachine.encode).length =
      i + ((st.flatMap CostMachine.encode).length + 1) by omega]
    exact h2
  have h3' : At A (i + 1 + (st.flatMap CostMachine.encode).length + 1)
      (op.flatMap CostMachine.encode) := by
    rw [show i + 1 + (st.flatMap CostMachine.encode).length + 1 =
      i + ((st.flatMap CostMachine.encode).length + 1) + 1 by omega]
    exact h3
  have c1 := readEs_price hA _ _ h1
  have c2 := readPhases_price hA _ _ h3'
  rw [readProof.c0.price_eq]
  simp only [show i < A.size by omega, show i + 1 + (st.flatMap CostMachine.encode).length < A.size
    by omega, ↓reduceIte, h0, readEs_at h1, h2', readPhases_at h3']
  ops3
  kit_omega [read_atoms]

/-- **Reading the extractor's input**: at most `1100` per number of the program, `1000` of the
queries, `1800` of the proof. -/
theorem readExtractorInput_price_le (prog : LeanIsaProgram) (input : PublicInput)
    (T : OracleQueryLog) (π : Proof)
    (hA : (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).length < 2 ^ 190) :
    LeanVM.Ram.Extractor.readExtractorInputC.price
        (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray ≤
      1100 * (CostMachine.encode prog).length +
        1000 * ((permutationQueries T).flatMap CostMachine.encode).length +
        1800 * (CostMachine.encode π).length + 7000 := by
  have h := at_whole (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π)
  have hA' : (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray.size <
      2 ^ 190 := by simpa using hA
  change At _ 0 (CostMachine.encode prog ++ CostMachine.encode input.lanes ++
    ((permutationQueries T).length :: (permutationQueries T).flatMap CostMachine.encode) ++
    CostMachine.encode π) at h
  simp only [At.append, At.cons, Nat.zero_add, List.length_append, List.length_cons,
    len_k4] at h
  obtain ⟨⟨⟨h0, h1⟩, h2, h3⟩, h4⟩ := h
  have h4' : At (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray
      ((CostMachine.encode prog).length + 4 + 1 +
      ((permutationQueries T).flatMap CostMachine.encode).length) (CostMachine.encode π) := by
    rw [show ∀ a b : ℕ, a + 4 + 1 + b = a + 4 + (b + 1) from fun _ _ ↦ by omega]
    exact h4
  have hs := at_le_size h4'
  have hq := length_le_flatMap (fun x : (State ⊕ State) × State ↦ by
    rw [len_query]; omega) (permutationQueries T)
  have c1 := readProgram_price h0 hA'
  have c2 := readK4_price h1 hA'
  have c3 := readQueries_price hA' _ _ h3
  have c4 := readProof_price h4' hA'
  have hlt : (CostMachine.encode prog).length + 4 <
      (CostMachine.encodeLeanVmKnowledgeExtractorInput prog input T π).toArray.size := by omega
  rw [LeanVM.Ram.Extractor.readExtractorInputC.price_eq]
  simp only [readProgram_at h0, Nat.zero_add, readK4_at h1, len_k4, hlt, ↓reduceIte, h2,
    readQueries_at h3, readProof_at h4']
  ops3
  kit_omega [read_atoms]

end

end LeanVM.Ram.Price.Ext
