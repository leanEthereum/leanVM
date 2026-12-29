/-
  LeanVM.Protocol.Whir.Complete.Levels

  The honest WHIR levels follow the verifier's: the fold rounds, a non-final level's commitment,
  out-of-domain value, queries and glue, and the final level's check and tail sumcheck.
-/

module

public import LeanVM.Protocol.Whir.Complete.Rounds
public import LeanVM.Protocol.Whir.Complete.Script
public import LeanVM.Protocol.Whir.Complete.Encoding
public import LeanVM.Prover.WhirTables
import LeanVM.Protocol.Whir.SubspaceAt
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Prover.Mle
import LeanVM.Prover.Ntt
import Mathlib.Algebra.CharP.Two

/-!
# The honest levels

A level's fold rounds and the final level's tail are the same prover, a sumcheck on the product of
the weight table and the polynomial's table, each round folding both at the low coordinate
(`follows_prodSumcheck`). A level starts from `LevelInv`: the running claim is the tables' pairing,
the verifier's weight is the weight table's extension, and every opened row holds the polynomial
table's lanes at its point. The fold rounds fold the rows as they fold the table
(`foldRow_laneVal`), so a folded row is the folded polynomial at its point; the glued claims are
the out-of-domain table and the query table (`levelInv_next`); `follows_levelsA` walks the levels.
-/

namespace LeanVM.Protocol.Whir.Complete

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
  LeanVM.Protocol.Whir LeanVM.Prover LeanVM.Prover.Enc Finset

@[expose] public section

/-! ## The product sumcheck -/

/-- A table folded at each challenge in turn. -/
def foldAllA (rs : List E) (t : Array E) : Array E := rs.foldl (fun t r ↦ foldPairsA r t) t

theorem toList_foldAllA : ∀ (rs : List E) (t : Array E), (foldAllA rs t).toList = foldAll t.toList rs
  | [], _ => rfl
  | r :: rs, t => by
    rw [foldAllA, List.foldl_cons, ← foldAllA, toList_foldAllA rs, toList_foldPairsA, foldAll_cons]

theorem size_foldAllA : ∀ (rs : List E) (t : Array E) (M : ℕ), t.size = 2 ^ rs.length * M →
    (foldAllA rs t).size = M
  | [], t, M, h => by simpa [foldAllA] using h
  | r :: rs, t, M, h => by
    rw [foldAllA, List.foldl_cons, ← foldAllA]
    refine size_foldAllA rs _ M ?_
    simp only [foldPairsA, Array.size_ofFn, h, List.length_cons, pow_succ]
    rw [mul_comm (2 ^ rs.length) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]

/-- **The product sumcheck follows the verifier's**: from the claim `⟨w, g⟩` on tables of
`2^n · M` entries, `n` rounds end at the tables folded at the challenges, the claim their
pairing. -/
theorem follows_prodSumcheck (cs : Commits) : ∀ (n M : ℕ) (w g : Array E), w.size = 2 ^ n * M →
    g.size = 2 ^ n * M →
    Follows (fun cs' (a : List E × (Array E × Array E)) (b : List E × E) ↦ cs' = cs ∧ a.1 = b.1 ∧
        b.1.length = n ∧ a.2 = (foldAllA b.1 w, foldAllA b.1 g) ∧
        b.2 = dot (foldAllA b.1 w).toList (foldAllA b.1 g).toList)
      (sumcheckBy prodRound prodFold (List.replicate n none) (w, g))
      (sumcheck (dot w.toList g.toList) 3 (List.replicate n none)) cs
  | 0, M, w, g, _, _ => by
    simp [sumcheckBy, sumcheck, Follows, foldAllA]
  | n + 1, M, w, g, hw, hg => by
    simp only [List.replicate_succ, sumcheckBy]
    rw [prodRound_eq w g (by rw [hw, hg])]
    simp only [sumcheck, wire, List.headD_cons, List.drop_succ_cons, List.drop_zero,
      sumcheckRoundPoly, VerifierProgram.bind_eq, VerifierProgram.pure_eq, Script.sendList,
      Script.sampleE, VerifierProgram.readScalar, VerifierProgram.readScalars,
      VerifierProgram.sampleChallenge, Script.bind, VerifierProgram.bind]
    intro c
    have hW : w.toList.length = g.toList.length := by simp [hw, hg]
    have hE : Even w.toList.length := by
      simp only [Array.length_toList, hw, pow_succ]
      exact ⟨2 ^ n * M, by ring⟩
    have hpoly := polyEval_roundQuad c w.toList g.toList hW hE
    simp only [roundQuad] at hpoly
    beta_reduce
    rw [hpoly, ← toList_foldPairsA, ← toList_foldPairsA]
    simp only [prodFold]
    have hs : ∀ t : Array E, t.size = 2 ^ (n + 1) * M → (foldPairsA c t).size = 2 ^ n * M :=
      fun t ht ↦ by
        simp only [foldPairsA, Array.size_ofFn, ht, pow_succ]
        rw [mul_comm (2 ^ n) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    refine Follows.bind (fun cs₂ a b h ↦ ?_) _ _ _
      (follows_prodSumcheck cs n M (foldPairsA c w) (foldPairsA c g) (hs w hw) (hs g hg))
    obtain ⟨rfl, ha, hl, hab, hb⟩ := h
    refine ⟨rfl, by simp [ha], by simp [hl], ?_, ?_⟩
    all_goals simp only [hab, hb, foldAllA, List.foldl_cons]

/-! ## The invariant of a level -/

/-- The verifier's weight at the remaining point `x`, the terminal check's `weight` at
`point = alphas ++ x`. -/
def runW (B : List E → E) (lf : ℕ) (sv : WhirState) (x : List E) : E :=
  sv.glued.foldl (fun weight glued ↦ weight + glued.scalar * glued.weightAt
      ((sv.alphas ++ x).drop glued.foldStart))
    (B ((sv.alphas ++ x).drop lf ++ (sv.alphas ++ x).take lf))

theorem runW_append (B : List E → E) (lf : ℕ) (sv : WhirState) (c : E) (αs x : List E) :
    runW B lf { sv with claim := c, alphas := sv.alphas ++ αs } x = runW B lf sv (αs ++ x) := by
  simp [runW]

/-- **The invariant at a level's start**, `κ` coefficient bits and `m` lane bits: the tables'
shapes, the running claim their pairing, the verifier's weight the weight table's extension, and
every opened row (`rowOf q`, `q < P`) the polynomial table's lanes at its point. -/
def LevelInv (μ lf : ℕ) (B : List E → E) (κ m P : ℕ) (rowOf : ℕ → List E) (sv : WhirState)
    (w p : Array E) : Prop :=
  w.size = 2 ^ m * 2 ^ κ ∧ p.size = 2 ^ m * 2 ^ κ ∧ sv.claim = dot w.toList p.toList ∧ sv.alphas.length + κ + m = μ ∧
  (∀ x, x.length = κ + m → runW B lf sv x = multilinearEval w.toList x) ∧
  ∀ q < P, (rowOf q).length = 2 ^ m ∧ ∀ l < 2 ^ m, (rowOf q).getD l 0 = laneVal p m l (K.ofBits q)

/-- **Folding a row as the table**: a row holding the table's `2^m` lanes at `x`, folded by `m`
challenges, is the folded table's one lane there. -/
theorem foldRow_laneVal (x : K) : ∀ (αs : List E) (t : Array E) (v : List E) (cols : ℕ),
    t.size = cols * 2 ^ αs.length → v.length = 2 ^ αs.length →
    (∀ l < 2 ^ αs.length, v.getD l 0 = laneVal t αs.length l x) →
    foldRow v αs = laneVal (foldAllA αs t) 0 0 x
  | [], t, v, cols, _, hv, h => by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hv)
    simpa [foldRow, multilinearEval, foldAllA] using h 0 (by simp)
  | α :: αs, t, v, cols, ht, hv, h => by
    have hfold : foldRow v (α :: αs) = foldRow (foldPairs α v) αs := rfl
    rw [hfold, foldAllA, List.foldl_cons, ← foldAllA]
    have ht' : t.size = cols * 2 ^ (αs.length + 1) := by simpa using ht
    refine foldRow_laneVal x αs (foldPairsA α t) _ cols ?_ ?_ fun l hl ↦ ?_
    · simp only [foldPairsA, Array.size_ofFn, ht', pow_succ]
      rw [← mul_assoc, Nat.mul_div_cancel _ (by norm_num)]
    · rw [length_foldPairs, hv, List.length_cons, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    · have hv' : v.length = 2 ^ (αs.length + 1) := by simpa using hv
      have h2 : 2 * l + 1 < 2 ^ (αs.length + 1) := by rw [pow_succ]; omega
      rw [getD_foldPairs _ _ _ (by omega), laneVal_fold t ht' α hl,
        h (2 * l) (by simp; omega), h (2 * l + 1) (by simpa using h2)]
      simp only [List.length_cons]
      ring

/-! ## The queries -/

/-- The query sampler only samples, each position below `2^depth`. -/
private theorem samplesOnly_sampleQueriesAux (depth : ℕ) : ∀ (fuel rem : ℕ),
    Follows.SamplesOnly (fun b : List ℕ ↦ ∀ q ∈ b, q < 2 ^ depth)
      (sampleQueriesAux depth fuel rem)
  | 0, rem => by simp [sampleQueriesAux, Follows.SamplesOnly]
  | fuel + 1, rem => by
    by_cases h0 : rem = 0
    · simp [sampleQueriesAux, h0, Follows.SamplesOnly]
    · simp only [sampleQueriesAux, h0, ite_false, VerifierProgram.bind_eq,
        VerifierProgram.pure_eq, VerifierProgram.sampleChallenge, VerifierProgram.bind]
      intro c
      refine Follows.samplesOnly_bind (fun b hb ↦ ?_) _
        (samplesOnly_sampleQueriesAux depth fuel _)
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hq
        exact Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact hb q hq

/-- **The query positions**: the script receives the verifier's, each below `2^depth`. -/
theorem follows_sampleQueries (depth count : ℕ) (cs : Commits) :
    Follows (fun cs' (a b : List ℕ) ↦ cs' = cs ∧ a = b ∧ ∀ q ∈ b, q < 2 ^ depth)
      (Script.follow (sampleQueries depth count)) (sampleQueries depth count) cs :=
  Follows.follow_follows cs _ (samplesOnly_sampleQueriesAux depth count count)

/-! ## Reading the honest words -/

/-- `X_(2^i)(x) = Ŵ_i(x)`. -/
theorem novelAt_two_pow {i : ℕ} (hi : i < 64) (x : K) : novelAt (2 ^ i) x = normVanishingAt i x := by
  have h := novelAt_two_pow_sub i (i + 1) (by omega) (by omega) x
  rw [show 2 ^ (i + 1) - 2 ^ i = 2 ^ i by rw [pow_succ]; omega, Nat.Ico_succ_singleton,
    prod_singleton] at h
  exact h

/-- `X_(2^i + c)(x) = X_c(x) Ŵ_i(x)` for `c < 2^i`. -/
theorem novelAt_two_pow_add {i c : ℕ} (hi : i < 64) (hc : c < 2 ^ i) (x : K) :
    novelAt (2 ^ i + c) x = novelAt c x * normVanishingAt i x := by
  have h := novelAt_two_pow_mul_add i 1 c hc x
  rw [mul_one, novelAt_two_pow hi] at h
  rw [h, mul_comm]

private theorem foldl_stop (count : ℕ) : ∀ (vals : List K) (b : List K), count ≤ b.length →
    vals.foldl (fun basis value ↦
      if count ≤ basis.length then basis else basis ++ basis.map (· * value)) b = b
  | [], _, _ => rfl
  | v :: vals, b, h => by
    rw [List.foldl_cons]
    simp only [h, ↓reduceIte]
    exact foldl_stop count vals b h

private theorem novelBasis_aux (x : K) (count : ℕ) : ∀ (n i : ℕ), i + n ≤ 64 →
    count ≤ 2 ^ (i + n) →
    (((List.range' i n).map fun t ↦ normVanishingAt t x).foldl (fun basis value ↦
      if count ≤ basis.length then basis else basis ++ basis.map (· * value))
        ((List.range (2 ^ i)).map fun c ↦ novelAt c x)).take count =
      (List.range count).map fun c ↦ novelAt c x
  | 0, i, _, hc => by
    rw [List.range'_zero, List.map_nil, List.foldl_nil, ← List.map_take, List.take_range,
      min_eq_left (by simpa using hc)]
  | n + 1, i, hin, hc => by
    rw [List.range'_succ, List.map_cons, List.foldl_cons]
    by_cases hstop : count ≤ ((List.range (2 ^ i)).map fun c ↦ novelAt c x).length
    · simp only [hstop, ↓reduceIte]
      rw [foldl_stop _ _ _ hstop, ← List.map_take, List.take_range,
        min_eq_left (by simpa using hstop)]
    · simp only [hstop, ↓reduceIte]
      have hb : ((List.range (2 ^ i)).map fun c ↦ novelAt c x) ++
          ((List.range (2 ^ i)).map fun c ↦ novelAt c x).map (· * normVanishingAt i x) =
          (List.range (2 ^ (i + 1))).map fun c ↦ novelAt c x := by
        rw [pow_succ, mul_two, List.range_add, List.map_append, List.map_map, List.map_map]
        refine congrArg (_ ++ ·) (List.map_congr_left fun c hc ↦ ?_)
        simp only [Function.comp_apply]
        rw [novelAt_two_pow_add (by omega) (List.mem_range.mp hc)]
      rw [hb]
      exact novelBasis_aux x count n (i + 1) (by omega) (by rwa [show i + 1 + n = i + (n + 1) by ring])

/-- **The verifier's novel basis**: `novelBasis (subspaceAt κ x) L` is `X_0(x), …, X_(L-1)(x)` for
`L ≤ 2^(κ+1)`. -/
theorem novelBasis_subspaceAt {κ L : ℕ} (hκ : κ < 64) (hL : L ≤ 2 ^ (κ + 1)) (x : K) :
    novelBasis (subspaceAt κ x) L = (List.range L).map fun c ↦ novelAt c x := by
  have h1 : ((List.range (2 ^ 0)).map fun c ↦ novelAt c x) = [1] := by simp [novelAt]
  have := novelBasis_aux x L (κ + 1) 0 (by omega) (by simpa using hL)
  rw [h1] at this
  rw [novelBasis, subspaceAt_eq, List.range_eq_range']
  exact this

/-- **`novelEval`** is `Σ_c p_c X_c(x)`. -/
theorem novelEval_subspaceAt {κ : ℕ} (hκ : κ < 64) (p : List E) (hp : p.length ≤ 2 ^ (κ + 1))
    (x : K) :
    novelEval p (subspaceAt κ x) = ∑ c ∈ range p.length, p.getD c 0 * ofK (novelAt c x) := by
  rw [novelEval, novelBasis_subspaceAt hκ hp, sumE_eq]
  have : ∀ (q : List E) (k : ℕ),
      (List.zipWith (fun p b ↦ p * ofK b) q ((List.range' k q.length).map fun c ↦ novelAt c x)).sum =
        ∑ c ∈ range q.length, q.getD c 0 * ofK (novelAt (k + c) x) := by
    intro q
    induction q with
    | nil => simp
    | cons a q ih =>
      intro k
      rw [List.length_cons, List.range'_succ, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
        ih (k + 1), sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
      rw [add_comm]
      exact congrArg₂ (· + ·) (sum_congr rfl fun c _ ↦ by rw [show k + 1 + c = k + (c + 1) by ring])
        rfl
  rw [List.range_eq_range', this p 0]
  simp

/-- `laneVal` of one lane. -/
theorem laneVal_zero (t : Array E) (x : K) :
    laneVal t 0 0 x = ∑ c ∈ range t.size, t.getD c 0 * ofK (novelAt c x) := by
  simp [laneVal]

/-- An encoded lane at a position. -/
theorem encAt_laneMsg (κ k : ℕ) (t : List E) (j p : ℕ) :
    encAt κ (laneMsg κ k t j) p =
      ∑ c ∈ range (2 ^ κ), t.getD (j + 2 ^ k * c) 0 * ofK (novelAt c (K.ofBits p)) := by
  rw [encAt, sum_cube]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [laneMsg, bitsToNat_testBit (mem_range.mp hc)]

/-- **The lanes' codeword entries** are the table's lanes at the point. -/
theorem laneCodes_eq (κ k : ℕ) (t : List E) (ht : t.length = 2 ^ κ * 2 ^ k) (p : ℕ) :
    (laneCodes κ k t p).length = 2 ^ k ∧ ∀ l < 2 ^ k,
      (laneCodes κ k t p).getD l 0 = laneVal t.toArray k l (K.ofBits p) := by
  refine ⟨by simp [laneCodes], fun l hl ↦ ?_⟩
  rw [laneCodes, List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
    List.getElem_range, encAt_laneMsg, laneVal]
  simp only [List.size_toArray, ht, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, ← List.getD_eq_getElem?_getD,
    add_comm, mul_comm c]

/-! ## Gluing a level's claims -/

theorem glueLevel_eq (sv : WhirState) (lam : E) (mu : ℕ) (z : List E) (y : E)
    (qs : List ℕ) (ws : List E) (b : E) :
    glueLevel sv lam mu z y qs ws b =
      { claim := sv.claim + lam * y + lam * lam * b,
        alphas := sv.alphas,
        glued := sv.glued ++ [⟨lam, sv.alphas.length, fun x ↦ eqEval z x⟩,
          ⟨lam * lam, sv.alphas.length, Verifier.inducedWeight mu qs ws⟩] } := rfl

theorem runW_glue (B : List E → E) (lf : ℕ) (sv : WhirState) (lam : E) (mu : ℕ) (z : List E)
    (y : E) (qs : List ℕ) (ws : List E) (b : E) (x : List E) :
    runW B lf (glueLevel sv lam mu z y qs ws b) x =
      runW B lf sv x + lam * eqEval z x + lam * lam * Verifier.inducedWeight mu qs ws x := by
  rw [glueLevel_eq]
  unfold runW
  rw [List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  dsimp only
  rw [List.drop_left]

theorem toList_glued (lam : E) (W T₁ T₂ : Array E) :
    (glueTablesA lam W [T₁, T₂]).toList =
      axpy (1 * lam * lam) (axpy (1 * lam) W.toList T₁.toList) T₂.toList := by
  rw [toList_glueTablesA]
  simp [glueTables]

theorem mle_glued (lam : E) (W T₁ T₂ : Array E) (h₁ : W.size = T₁.size)
    (h₂ : W.size = T₂.size) (x : List E) :
    multilinearEval (glueTablesA lam W [T₁, T₂]).toList x =
      multilinearEval W.toList x + lam * multilinearEval T₁.toList x +
        lam * lam * multilinearEval T₂.toList x := by
  rw [toList_glued, multilinearEval_axpy _ _ _ _ (by
      rw [length_axpy _ _ _ (by simpa using h₁)]; simpa using h₂),
    multilinearEval_axpy _ _ _ _ (by simpa using h₁)]
  simp only [one_mul]

theorem dot_glued (lam : E) (W T₁ T₂ : Array E) (h₁ : W.size = T₁.size)
    (h₂ : W.size = T₂.size) (g : List E) :
    dot (glueTablesA lam W [T₁, T₂]).toList g =
      dot W.toList g + lam * dot T₁.toList g + lam * lam * dot T₂.toList g := by
  rw [toList_glued, dot_axpy _ _ _ _ (by
      rw [length_axpy _ _ _ (by simpa using h₁)]; simpa using h₂),
    dot_axpy _ _ _ _ (by simpa using h₁)]
  simp only [one_mul]

theorem size_glued (lam : E) (W T₁ T₂ : Array E) (h₁ : W.size = T₁.size)
    (h₂ : W.size = T₂.size) :
    (glueTablesA lam W [T₁, T₂]).size = W.size := by
  rw [← Array.length_toList, toList_glued,
    length_axpy _ _ _ (by rw [length_axpy _ _ _ (by simpa using h₁)]; simpa using h₂),
    length_axpy _ _ _ (by simpa using h₁)]
  simp

/-- The extension of an equality table. -/
theorem mle_eqTable (z x : List E) (hx : x.length = z.length) :
    multilinearEval (eqTable z).toList x = eqEval z x := by
  rw [toList_eqTable, eqKernel_eq_tableOf z rfl,
    multilinearEval_tableOf (isMultilinearFn_eqEval z) x hx]

/-- The extension of a query table. -/
theorem mle_queryTableA {κ : ℕ} (hκ : κ ≤ 64) (qs : List ℕ) (ws : List E) (x : List E)
    (hx : x.length = κ) :
    multilinearEval (queryTableA κ qs ws).toList x = Verifier.inducedWeight κ qs ws x := by
  rw [toList_queryTableA hκ, queryTable_eq hκ,
    multilinearEval_tableOf (isMultilinearFn_inducedWeight κ qs ws) x hx]


/-! ## A level's query batch -/

private theorem list_sum_finset_sum {α : Type} (L : List α) (s : Finset ℕ) (f : α → ℕ → E) :
    (L.map fun a ↦ ∑ i ∈ s, f a i).sum = ∑ i ∈ s, (L.map fun a ↦ f a i).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, sum_add_distrib]

/-- The verifier's batch over the opened rows as a sum over the queries. -/
theorem sumE_zipWith_rows {β : Type} (word : ℕ → β) (G : β → E) :
    ∀ (qs : List ℕ) (ws : List E),
    sumE (List.zipWith (fun (row : β) (a : E) ↦ a * G row) (qs.map word) ws) =
      ((List.zip ws qs).map fun wq ↦ wq.1 * G (word wq.2)).sum
  | [], _ => by simp [sumE]
  | _ :: _, [] => by simp [sumE]
  | q :: qs, a :: ws => by
    have ih := sumE_zipWith_rows word G qs ws
    rw [sumE_eq] at ih ⊢
    simp only [List.map_cons, List.zip_cons_cons, List.zipWith_cons_cons, List.sum_cons, ih]

/-- **The level's query batch** is the query table paired with the folded polynomial. -/
theorem batched_eq (L : List K → List E) (word : Word) (αs : List E) (p : Array E) {κ : ℕ}
    (hp : p.size = 2 ^ κ) (hκ : κ ≤ 64) (qs : List ℕ) (ws : List E)
    (hrow : ∀ q ∈ qs, foldRow (L (word q)) αs = laneVal p 0 0 (K.ofBits q)) :
    sumE (List.zipWith (fun row a ↦ a * foldRow (L row) αs) (qs.map word) ws) =
      dot (queryTableA κ qs ws).toList p.toList := by
  rw [sumE_zipWith_rows word (fun row ↦ foldRow (L row) αs)]
  rw [toList_queryTableA hκ, dot_eq_sum _ _ (by simp [queryTable, hp])]
  simp only [queryTable, List.length_map, List.length_range]
  rw [sum_congr rfl fun i hi ↦ by
    rw [List.getD_eq_getElem _ _ (by simpa using mem_range.mp hi), List.getElem_map,
      List.getElem_range, ← List.sum_map_mul_right]]
  rw [← list_sum_finset_sum]
  refine congrArg List.sum (List.map_congr_left fun wq hwq ↦ ?_)
  have hq := (List.of_mem_zip hwq).2
  rw [hrow _ hq, laneVal_zero, hp, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Enc.array_getD_toList]
  ring

/-- Pairing two tables of `2^n` entries folded at `n` challenges is the product of their
extensions there. -/
theorem dot_foldAllA (rs : List E) (t u : Array E) (ht : t.size = 2 ^ rs.length)
    (hu : u.size = 2 ^ rs.length) :
    dot (foldAllA rs t).toList (foldAllA rs u).toList =
      multilinearEval t.toList rs * multilinearEval u.toList rs := by
  have h1 : (foldAllA rs t).toList.length = 1 := by
    simp [size_foldAllA rs t 1 (by simpa using ht)]
  have h2 : (foldAllA rs u).toList.length = 1 := by
    simp [size_foldAllA rs u 1 (by simpa using hu)]
  rw [multilinearEval_eq_foldAll, multilinearEval_eq_foldAll, ← toList_foldAllA,
    ← toList_foldAllA]
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h1
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp h2
  rw [ha, hb]
  simp [dot]

/-! ## The levels -/

/-- The ladder's arithmetic the honest levels use: each level folds at most its variables, on
stacks of at most `Whir.maxLogStack` variables. -/
def ladderOK : ℕ → List Whir.Level → Bool
  | _, [] => false
  | mu, [level] => decide (level.fold ≤ mu) && decide (mu ≤ Whir.maxLogStack)
  | mu, level :: next :: rest => decide (level.fold ≤ mu) && decide (mu ≤ Whir.maxLogStack) &&
      ladderOK (mu - level.fold) (next :: rest)

theorem ladderOK_of_ladder {μ R : ℕ} (h : Whir.Admissible μ R) {levels : List Whir.Level}
    (hl : Whir.ladder μ R = some levels) : ladderOK μ levels = true := by
  have key : ∀ μ < Whir.maxLogStack + 1, ∀ r < 5, Whir.Admissible μ r →
      ∀ levels, Whir.ladder μ r = some levels → ladderOK μ levels = true := by decide +kernel
  exact key μ (Nat.lt_succ_of_le h.2.1) R (Nat.lt_succ_of_le h.2.2.2) h levels hl

theorem require_bind_of {α : Type} {c : Prop} [Decidable c] (hc : c) (G : Unit → VerifierProgram α) :
    (VerifierProgram.require c).bind G = G () := by
  simp [VerifierProgram.require, hc]

/-- The rows the verifier reads at level `index`. -/
def lanesOfV (index : ℕ) (row : List K) : List E :=
  if index = 0 then row.reverse.map ofK else extRow row

theorem ladderOK_cons {mu : ℕ} {l : Whir.Level} {r : List Whir.Level} (h : ladderOK mu (l :: r) = true) :
    l.fold ≤ mu ∧ mu ≤ Whir.maxLogStack := by
  cases r with
  | nil => simp only [ladderOK, Bool.and_eq_true, decide_eq_true_eq] at h; exact h
  | cons n r =>
    simp only [ladderOK, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

theorem size_queryTableA {κ : ℕ} (hκ : κ ≤ 64) (qs : List ℕ) (ws : List E) :
    (queryTableA κ qs ws).size = 2 ^ κ := by
  rw [← Array.length_toList, toList_queryTableA hκ]; simp [queryTable]


/-- **The next level's invariant** after gluing the level's claims. -/
theorem levelInv_next {μ lf : ℕ} {B : List E → E} {κ ℓ' R' : ℕ} (hℓ' : ℓ' ≤ κ)
    (hκ : κ ≤ Whir.maxLogStack)
    {sv' : WhirState} {p w' : Array E} (hp' : p.size = 2 ^ κ) (hw' : w'.size = 2 ^ κ)
    (hclaim : sv'.claim = dot w'.toList p.toList) (hlen : sv'.alphas.length + κ = μ)
    (hW : ∀ x, x.length = κ → runW B lf sv' x = multilinearEval w'.toList x)
    (z : List E) (hz : z.length = κ) (lam : E) (qs : List ℕ) (b : E)
    (hb : b = dot (queryTableA κ qs (powers lam qs.length)).toList p.toList)
    (rowOf : ℕ → List E)
    (hrow : ∀ q < 2 ^ (κ - ℓ' + R'), rowOf q = laneCodes (κ - ℓ') ℓ' p.toList q) :
    LevelInv μ lf B (κ - ℓ') ℓ' (2 ^ (κ - ℓ' + R')) rowOf
      (glueLevel sv' lam κ z (dotA p (eqTable z)) qs (powers lam qs.length) b)
      (glueTablesA lam w' [eqTable z, queryTableA κ qs (powers lam qs.length)]) p := by
  have hκ64 : κ ≤ 64 := hκ.trans (by decide)
  have hsplit : 2 ^ κ = 2 ^ ℓ' * 2 ^ (κ - ℓ') := by rw [← pow_add, Nat.add_sub_cancel' hℓ']
  have he₁ : (eqTable z).size = 2 ^ κ := by rw [size_eqTable, hz]
  have hT := size_queryTableA (by omega : κ ≤ 64) qs (powers lam qs.length)
  have hgsz := size_glued lam w' (eqTable z) (queryTableA κ qs (powers lam qs.length))
    (by rw [hw', he₁]) (by rw [hw', hT])
  refine ⟨by rw [hgsz, hw', hsplit], by rw [hp', hsplit], ?_, ?_, ?_, ?_⟩
  · have hy : dotA p (eqTable z) = dot (eqTable z).toList p.toList := by
      rw [dotA, sumRange_eq, dot_eq_sum _ _ (by simp [he₁, hp']), hp', he₁, min_self]
      simp only [Array.length_toList, he₁]
      exact sum_congr rfl fun i _ ↦ by rw [Enc.array_getD_toList, Enc.array_getD_toList, mul_comm]
    rw [glueLevel_eq, dot_glued lam w' _ _ (by rw [hw', he₁]) (by rw [hw', hT]), hclaim, hb, hy]
  · rw [glueLevel_eq]; simp only; omega
  · intro x hx
    rw [runW_glue, hW x (by omega), mle_glued lam w' _ _ (by rw [hw', he₁]) (by rw [hw', hT]),
      mle_eqTable z x (by omega), mle_queryTableA (by omega) qs _ x (by omega)]
  · intro q hq
    rw [hrow q hq]
    have h := laneCodes_eq (κ - ℓ') ℓ' p.toList (by simp [hp', hsplit, mul_comm]) q
    refine ⟨h.1, fun l hl ↦ ?_⟩
    rw [h.2 l hl, Array.toArray_toList]

/-- **The honest levels follow the verifier's.** -/
theorem follows_levelsA (μ lf : ℕ) (B : List E → E) :
    ∀ (levels : List Whir.Level) (index mu : ℕ) (w p : Array E) (sv : WhirState) (cs : Commits)
      (word : Word) (width : ℕ), ladderOK mu levels = true → cs.length = index + 1 →
      (∀ level ∈ levels.head?, cs[index]? = some (mu - level.fold + level.logInvRate, width, word) ∧
        LevelInv μ lf B (mu - level.fold) level.fold (2 ^ (mu - level.fold + level.logInvRate))
          (fun q ↦ lanesOfV index (word q)) sv w p) →
      Follows (fun _ _ _ ↦ True) (levelsA mu levels w p) (whirLevels μ lf B index levels sv) cs
  | [], _, _, _, _, _, _, _, _, hok, _, _ => by simp [ladderOK] at hok
  | level :: rest, index, mu, w, p, sv, cs, word, width, hok, hcs, hpre => by
    obtain ⟨hcsi, hI⟩ := hpre level rfl
    obtain ⟨hw, hp, hclaim, hlen, hW, hrows⟩ := hI
    obtain ⟨h1, hmax⟩ := ladderOK_cons hok
    have hmax64 : mu < 64 := lt_of_le_of_lt hmax (by decide)
    set κ := mu - level.fold with hκ
    unfold levelsA whirLevels
    simp only [Script.bind_eq, VerifierProgram.bind_eq, foldRoundsA, Script.bind_assoc,
      Script.ret_bind]
    rw [hclaim]
    refine Follows.bind (fun cs₁ ⟨αs, tables⟩ ⟨αs', claim'⟩ h ↦ ?_) _ _ _
      (follows_prodSumcheck cs level.fold (2 ^ κ) w p hw hp)
    simp only at h
    obtain ⟨hc, rfl, hl, rfl, rfl⟩ := h
    subst cs₁
    set w' := foldAllA αs w with hw'def
    set p' := foldAllA αs p with hp'def
    have hw' : w'.size = 2 ^ κ := size_foldAllA αs w _ (by rw [hl]; exact hw)
    have hp' : p'.size = 2 ^ κ := size_foldAllA αs p _ (by rw [hl]; exact hp)
    have hmu : μ - (sv.alphas ++ αs).length = κ := by simp only [List.length_append]; omega
    simp only [hmu]
    have hW' : ∀ x, x.length = κ →
        runW B lf { sv with claim := dot w'.toList p'.toList, alphas := sv.alphas ++ αs } x =
          multilinearEval w'.toList x := fun x hx ↦ by
      rw [runW_append, hW (αs ++ x) (by simp [hl, hx]; omega), multilinearEval_eq_foldAll,
        multilinearEval_eq_foldAll, foldAll_append, hw'def, toList_foldAllA]
    have hrow0 : ∀ q < 2 ^ (κ + level.logInvRate),
        foldRow (lanesOfV index (word q)) αs = laneVal p' 0 0 (K.ofBits q) := by
      intro q hq
      obtain ⟨hl1, hv⟩ := hrows q hq
      exact foldRow_laneVal _ αs p _ (2 ^ κ) (by rw [hp, hl, mul_comm]) (by rw [hl1, hl])
        (by rw [hl]; exact hv)
    have hans : ∀ qs : List ℕ, (∀ q ∈ qs, q < 2 ^ (κ + level.logInvRate)) →
        answerOf cs index qs = some (qs.map word) := by
      intro qs hqs
      rw [answerOf, hcsi, Option.map_some]
      exact congrArg some (List.map_congr_left fun q hq ↦ by
        simp only; rw [Nat.mod_eq_of_lt (hqs q hq)])
    cases rest with
    | nil =>
      dsimp only
      have hplen : p'.toList.length = 2 ^ κ := by simp [hp']
      rw [← hplen]
      refine Follows.bind (fun cs₂ _ folded h ↦ ?_) _ _ _ (Follows.sendList_readN cs p'.toList)
      obtain ⟨rfl, rfl⟩ := h
      refine Follows.bind (fun cs₃ _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP _ cs₂)
      subst h
      refine Follows.bind (fun cs₄ _ queries h ↦ ?_) _ _ _ (follows_sampleQueries _ _ cs₃)
      obtain ⟨rfl, rfl, hq⟩ := h
      refine Follows.bind (fun cs₅ _ words h ↦ ?_) _ _ _ (Follows.queryS_queryP (hans _ hq)
        fun c hc ↦ by rw [hcsi] at hc; obtain rfl := Option.some.inj hc; exact hq)
      obtain ⟨rfl, -, rfl⟩ := h
      rw [require_bind_of]
      · refine Follows.bind (fun cs₆ _ b h ↦ ?_) _ _ _
          (follows_prodSumcheck cs₅ κ 1 w' p' (by simp [hw']) (by simp [hp']))
        obtain ⟨-, -, hbl, -, hb⟩ := h
        refine Follows.ret_require ?_ trivial
        change runW B lf { sv with claim := dot w'.toList p'.toList, alphas := sv.alphas ++ αs }
          b.1 * _ = _
        rw [hW' b.1 hbl, hb, dot_foldAllA b.1 w' p' (by rw [hw', hbl]) (by rw [hp', hbl])]
      · simp only [lanesOfV] at hrow0
        rw [← List.map_prod_left_eq_zip, List.all_eq_true]
        intro x hx
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hx
        refine decide_eq_true ?_
        rw [hrow0 q (hq q hq'), novelEval_subspaceAt (by omega) _ (by
            rw [hplen, pow_succ]; omega), laneVal_zero]
        simp only [hplen, Enc.array_getD_toList, hp']
    | cons next rest' =>
      dsimp only
      simp only [levelHeight]
      have hok' : ladderOK κ (next :: rest') = true := by
        rw [ladderOK] at hok
        simp only [Bool.and_eq_true] at hok
        exact hok.2
      obtain ⟨hn1, -⟩ := ladderOK_cons hok'
      have hwf := levelWordFast_eq (κ := κ - next.fold) (by omega) next.fold next.logInvRate p'
      refine Follows.bind (fun cs₂ _ _ h ↦ ?_) _ _ _
        (Follows.commitS_commitP (rowShaped_self.mpr (by rw [hwf]; exact wellShaped_levelWord _ _ _ _)) cs)
      subst h
      refine Follows.bind (fun cs₄ z z' h ↦ ?_) _ _ _ (Follows.sampleN_sampleN _ κ)
      obtain ⟨rfl, rfl, hz⟩ := h
      refine Follows.bind (fun cs₆ _ y h ↦ ?_) _ _ _ (Follows.sendE_readE (dotA p' (eqTable z)) _)
      obtain ⟨rfl, rfl⟩ := h
      refine Follows.bind (fun cs₇ _ _ h ↦ ?_) _ _ _ (Follows.grindBits_grindP _ _)
      subst h
      refine Follows.bind (fun cs₈ queries queries' h ↦ ?_) _ _ _ (follows_sampleQueries _ _ _)
      obtain ⟨rfl, rfl, hq⟩ := h
      refine Follows.bind (fun cs₁₀ lam lam' h ↦ ?_) _ _ _ (Follows.sampleE_sampleE _)
      obtain ⟨rfl, rfl⟩ := h
      have hans' : answerOf (cs ++ [(κ - next.fold + next.logInvRate, 3 * 2 ^ next.fold,
          levelWordFast (κ - next.fold) next.fold next.logInvRate p')]) index queries =
            some (queries.map word) := by
        rw [answerOf, List.getElem?_append_left (by omega), hcsi, Option.map_some]
        exact congrArg some (List.map_congr_left fun q hq' ↦ by
          simp only; rw [Nat.mod_eq_of_lt (hq q hq')])
      refine Follows.bind (fun cs₁₁ _ words h ↦ ?_) _ _ _ (Follows.queryS_queryP hans'
        fun c hc ↦ by
          rw [List.getElem?_append_left (by omega), hcsi] at hc
          obtain rfl := Option.some.inj hc
          exact hq)
      obtain ⟨rfl, -, rfl⟩ := h
      refine follows_levelsA μ lf B (next :: rest') (index + 1) κ _ p' _ _
        (levelWordFast (κ - next.fold) next.fold next.logInvRate p') (3 * 2 ^ next.fold) hok'
        (by simp [hcs]) ?_
      intro level' hl'
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl'
      subst hl'
      refine ⟨by rw [List.getElem?_append_right (by omega)]; simp [hcs]; rfl, ?_⟩
      refine levelInv_next hn1 (by omega) hp' hw' rfl (by simp only [List.length_append]; omega)
        hW' z hz lam queries _ ?_ _ ?_
      · exact batched_eq (lanesOfV index) word αs p' hp' (by omega) queries _
          fun q hq' ↦ hrow0 q (hq q hq')
      · intro q hq'
        simp only [lanesOfV, Nat.add_one_ne_zero, ite_false]
        rw [hwf, extRow_levelWord _ _ _ _ hq']

end
end LeanVM.Protocol.Whir.Complete
