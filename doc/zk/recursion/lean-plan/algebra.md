# Algebra layer in Lean: design (sections 20, 21, 30 to 36, 50 of the paper)

Working file. Paths relative to `formal/`; `Privacy/X.lean` is `formal/Proofs/lean_vm/LeanVM/Privacy/X.lean`. Line numbers are those of branch `zk-for-free-ALMOST-practical` on 2026-12-17. Items marked **[unchecked]** were not verified against the code for lack of time.

## 0. Target, reduced to one per-list statement

The native design (`native-lean-design.md`) consumes, for the fast route, `heq`, `herr`, `hpass` on `fastK g N w i` and a child-free `L i`, and for the low route `LowQueries.Retention (passMass) (passTape) (lowK g N w) L` (`Privacy/LowQueries.lean:342`). Both follow from ONE per-eligible-list statement (paper Theorem 50.1, items 2 to 4):

```lean
-- Privacy/Algebra/Core.lean
structure ListComparison (tape : Law T) (pass : T → Bool) (K L : T → Law A) (rej cost : ℝ) : Prop where
  reject_le : mean tape (fun τ ↦ if pass τ then 0 else 1) ≤ rej
  cost_le   : mean tape (fun τ ↦ if pass τ then tv (K τ) (L τ) else 0) ≤ cost

def gate (pass : T → Bool) (K : T → Law A) (τ : T) : Law (Option (T × A))   -- some (τ, ·) or none
def fastKOf (tape : Positions → Law T) pass K i := step (tape i) (gate pass K)

theorem fast_of_lists   -- gives heq, herr, hpass of `fastCore` (FastSelection.lean:173)
  (hoff : ∀ i, ¬ Mixed.eligible crit i → ∀ τ, (tape i).mass τ ≠ 0 → pass τ = false)
  (h : ∀ w i, Mixed.eligible crit i →
     ListComparison (tape i) pass (K w) L (1/125) (4/5 * (1/2)^137)) : …
theorem retention_of_lists   -- gives Retention with row i := step (tape i) (some/none by pass)
  (h : ∀ w i, LowQueries.eligible i →
     ListComparison (tape i) pass (K w) L LowQueries.other LowQueries.algebra) : ∀ w, Retention …
```

`heq` is structural (both kernels gate the same tape with the same `pass`), `herr` off eligible lists is `0` because eligibility is inside `pass`. Exhaustion mass is lifted by the native layer's 30-line lemma. `LowQueries.algebra ≤ (4/5)·2^-137` is already kernel-checked (`LowQueries.lean:332`); `other` (`:304`) must count test G3 (`494 + 6 + 3` sets, paper 50 §6): a statement change in `Privacy/`, decided by the user.

## 1. The abstractions

### 1a. Data model and reconstruction (proved once, data processing)

Every comparison is done on retained data `D`, the transcript being a public function of it:

```lean
-- Privacy/Algebra/Hybrid.lean
structure Reparam (Ω R D A : Type) where
  data : Ω → R → D            -- the child is fixed
  read : Ω → D → A            -- public: no child, no coins
  read_data : ∀ ω, good ω → ∀ r, read ω (data ω r) = alg ω r
theorem Reparam.tv_le : tv (law of alg ω ·) (step ref (fixed ∘ read ω)) ≤ tv (law of data ω ·) ref
  -- tv_postprocess, Contraction.lean:176
theorem tv_replace (p : Law Z) (K L : Z → Law M) :
  tv (joint p K) (joint p L) = mean p fun z ↦ tv (K z) (L z)        -- tv_joint, Reduction.lean:34
theorem hybrid_chain (H : Fin (n+1) → Ω → Law A) :
  mean p (1_pass · tv (H 0) (H n)) ≤ ∑ k, mean p (1_pass · tv (H k) (H (k+1)))   -- tv_triangle, Reduction.lean:43
```

The hybrids `H_0 … H_5` of section 30 Definition 13.1, with `H_4` and `H_5` swapped as in 21 Proposition 9.2, are laws on `D = Passive × Arith × Count × Calls`. Each `H_k → H_{k+1}` replaces one component conditionally on the rest (`tv_replace`).

### 1b. The affine-quadratic switch form (the call switches, `H_3 → H_5`)

```lean
-- Privacy/Algebra/SwitchForm.lean
structure SwitchForm (Ω X C Y Z A W : Type) [F2-modules X C Y] [Fintype …] where
  lin   : Ω → X →ₗ[𝔽] C                   -- m_ω, declared readings Ψ (20 Def 1.9 + fresh columns); child-free
  base  : Ω → W → C                       -- R_0: value at x = 0 (child, fresh analysis pairs)
  ret   : Ω → W → X → Y                   -- Ret ∈ E^921 (21 Def 3.2)
  polar : Ω → X →ₗ[𝔽] X →ₗ[𝔽] Y          -- child-free (21 Prop 9.3)
  isPolar : ∀ ω w, IsPolar (ret ω w) (polar ω)          -- Fourier.lean:101 (21 Lemma 4.2)
  rest  : Ω → Law Z                       -- coins independent of x after H_3
  read  : Ω → C → Y → Z → A               -- Rec_τ (21 Prop 3.5) and the rest of the transcript
theorem SwitchForm.tv_le (F) (T : Ω → Submodule 𝔽 C)
  (honto : ∀ ω, good ω → range (F.lin ω) = T ω)                        -- 20 Theorem 5.1
  (hbase : ∀ ω, good ω → ∀ w w', F.base ω w - F.base ω w' ∈ T ω) :   -- 20 Lemma 5.1a
  mean p (1_good · tv (real ω w) (ref ω)) ≤
    mean p (1_good · tv (sample fun x ↦ (F.lin ω x, F.ret ω w x))
                        (joint (sample (F.lin ω)) fun _ ↦ uniform Y))
```

`ref ω` uses `base ω w₀` for a fixed public reference (21 Corollary 7.1), so it does not depend on the child. The right side is exactly the left side of `tv_certificate_tests` (`Earlier.lean:156`), up to a translation by `base`, which preserves `tv` (a 20-line `tv_map_equiv`). Ω is `Tape × FreshPairs`: a fresh input is `U_{x_c}` with the analysis pair `(U_0, U_1)` in Ω (21 §1.3). A lemma `fresh_as_switch` shows that the mixture over pairs and `x` is the honest hint law.

The Spec prover is shown to be an instance once (stages Q2, Q3, B1 to B7). The probability argument never unfolds the prover.

### 1c. Degree calculus (avoids explicit polynomials)

```lean
-- Privacy/Algebra/Degree.lean
def Affine (f : X → M) : Prop := ∀ x h, f (x + h) - f x = f h - f 0
def Quad (f : X → M) : Prop := ∀ h, Affine fun x ↦ f (x + h) - f x
theorem affine_of_bit (c) (a b : M) : Affine fun x : ι → ZMod 2 ↦ if x c = 0 then a else b
theorem quad_mul [CommRing M] (hf : Affine f) (hg : Affine g) : Quad fun x ↦ f x * g x
theorem Affine.add/.sum/.map (φ : M →+ N), Quad.add/.sum/.map, Affine.quad
theorem Quad.isPolar [Module 𝔽 M] (h : Quad q) : IsPolar q (polarOf q)
```

A call's input depends on one bit (Hypothesis A1), so every bit of the call, whatever the Keccak rounds, is `affine_of_bit`, and the injection `ZMod 2 →+* E` keeps it affine. Folds, `shatAt`, `eqTable` sums are affine; `chiCoeffs`, `gCoeffs` and `clmul` products are quadratic. No Keccak algebra is needed.

## 2. Stages (dependency order; each ends with no `sorry`)

Lines and agent-days (ad) are estimates.

### Phase 0, skeleton (about 1.8k lines, 6 ad)

| # | module | content | paper | existing used |
|---|---|---|---|---|
| A0 | `Algebra/Core.lean` | `ListComparison`, `fast_of_lists`, `retention_of_lists` | 50 Thm 50.1 (2)-(4) | `fastCore` (FastSelection:173), `Retention` (LowQueries:342), `pass_bounds` |
| A1 | `Algebra/Hybrid.lean` | `Reparam`, `tv_replace`, `hybrid_chain`, `tv_map_equiv` | 30 Prop 13.2(b), 21 Cor 3.6 | `tv_postprocess`, `tv_joint`, `tv_triangle`, `tv_completion` (Reduction:49) |
| A2 | `Algebra/Trace.lean` | `TraceCalls g` (T1, T3 to T5, T8, T9, T12: `kind`, `callInput`, `switch_call`, `fresh_call`, `private_call`, `coins : R ≃ …` uniform product, `qkeccak_eq` the column of `Columns.lean:51`) and `TraceCells g` (T6, T7, T10) | 40 §4.6 | `Wrapper` (Experiment:39), `witness?` (Columns:130) |
| A3 | `Algebra/Transcript.lean` | `algOf : List FsTree.Event → Alg` (absorbs, query rows), `G` from `openingFast`; finite `Alg` like `Querier.Transcript` | 10 I-A, 30 Def 2.8 | `FsTree.feed` (FsTree:203), `honestTree` (:168), `Event` (:188) |
| A4 | `Algebra/Charges.lean` | `algebra = c30 + c20 + c21 + cex + crare` and `other = …` as ℚ identities and bounds, `decide +kernel` | 50 §4(g) | `LowQueries.algebra`, `other` |
| A5 | `Algebra/Hyps.lean` | named Props, one per paper step: `PassiveStep` (30 Prop 11.3), `ArithStep` (Props 10.2 to 10.7), `OrderStep` (Prop 8.7), `QuadStep` (Thm Q), `LinStep` (Cor 7.1 outside `U`), `Rejection` (Prop 6.2 + 20 §6); `algebra_lists : Hyps → ∀ w i, ListComparison …` | 50 Thm 50.1 | A0, A1, A4 |

After A5 the native layer's algebra inputs exist as one theorem conditional on named Props.

### Phase 1, quadratic layer `H_3 → H_4` (about 4.5k lines, 14 ad)

| # | module | content | paper | existing |
|---|---|---|---|---|
| Q1 | `Algebra/Degree.lean` | §1c | 21 Lemmas 4.1, 4.2 | `IsPolar`, `isPolar_affine` (Fourier:101,105) |
| Q2 | `Algebra/LayerDegree.lean` | for `col = colOf (callInput x)`: `y` and `proj g` of `measure` are `Affine`, `R` and `values` are `Quad` (through `packMasks`, `shatAt`, `packFold`, `posStart`, `posFold`, `gCoeffs`, `chiProduct`) | 21 Lemma 4.1 | `measure` (LayerView:73), KeccakLayer.lean:33-206, `projE_bilin` (Rmfe:323) |
| Q3 | `Algebra/LayerPolar.lean` | explicit polar: `B(e_c,e_c') = [same group]·eq·W_c W_c'·N_l(Δ_c, Δ_c')`; top part `β_l(A_l h, A_l x)`; cross-half zero | 34 Lemmas 2.1, 2.2; 33 Lemma 2.2; 21 Remark 4.3 | Q2 |
| Q4 | `Algebra/Embedding.lean` | `W = ker proj`, rank 31, `G = Σ π_i e_i² + R`, in the kernel on 47-bit `Nat`s | 21 Lemma 3.1; 36 Lemma 3.1 | pattern of `rmfeOk_lit` (Rmfe:119) |
| Q5 | `Algebra/Retained.lean` | `LayerView ≃ (π, Y) × (R, values)`; `retOf`, `linOf`; the `SwitchForm` instance for the Keccak layers, `read := readAll` | 21 Def 3.2, Prop 3.5 | `twelve` (Twelve:72), `read_emits` (LayerView:121), `Tape.Good` (:52) |
| Q6 | `Algebra/ReadMaps.lean` | `y_l`, `b_l` on `Fin 376 → E`; data module of the 376 pairs (`list.rs common()`, ~380 KB generated); Lemma 7.3 abstractly; `hr` from `ResponseRanks` (named) and Lemma 7.5 (transfer, `sz_escape` LayerSum:325 + a `PolyIn` degree calculus, ~600 lines) | 21 §7 | `onto_of_readout`, `response_rank`, `sixteen_responses` (Responses:28,63,76) |
| Q7 | `Algebra/QuadStep.lean` | `tv_certificate_tests` instantiated: Ω = tape × pairs, `X` switches, `C` Ψ, `Y = Fin 921 → E`, `L = Fin 12`, `V l` top parts (`E^11`, `E^8`), `base` the inclusion of `E^792` (`hspan` by construction), `read := id`, `hj := HReal`, `ht := HEnd`, `hc := HProdCover`, `G := graphClasses … ` (GraphMoment:104) from `HProdMoment`; then `SwitchForm.tv_le` | 21 Thm 6.1, Thm Q, Prop 9.2 | `tv_certificate_tests`, `mean_tv_fourier` (RankBudget:168) |

`HReal`, `HEnd`, `HProdCover`, `HProdMoment`, `ResponseRanks` are named Props in Q7, discharged in Phases 3 and 4.

### Phase 2, linear layer `H_4 → H_5` and section 20's tests (about 5k lines, 15 ad)

| # | module | content | paper |
|---|---|---|---|
| L1 | `Algebra/Characters.lean` | surjectivity by characters, uniform image and fibers; elimination on a set with classes (trace forms over `K`, `E`: Mathlib `traceForm_nondegenerate`) | 20 Lemmas 3.1, 3.3 |
| L2 | `Algebra/Sites.lean` | placement abstraction (`Plan::joint`: sites, sets, labels, profiles `w_l(c) = eq(a^l, P c) μ^l_i`), families of Def 1.9, merges | 20 Defs 1.2 to 1.9, Lemmas 3.2, 3.4 |
| L3 | `Algebra/LinearImage.lean` | Theorem 5.1, steps 1 to 8, with the tests (W1, S, P, G1 to G3) and `U` as Props of the tape; generic in the layer data maps (Remark 5.4); Cor 5.3; Prop 7.3 | 20 §5, §7 |
| L4 | `Algebra/LinearCerts.lean` | Props 4.1 to 4.5 from the certificate facts C1 to C5 + Lemma 3.9 | 20 §4 |
| L5 | `Algebra/LinStep.lean` | `honto`, `hbase` of `SwitchForm.tv_le`; `Pr[U]` charge | 20 Cor 7.1, X1, X2 |
| L6 | `Algebra/SetTests.lean` | Lemmas 3.5 to 3.8 (Mathlib `MvPolynomial.schwartz_zippel_*`), the per-set bound, the sum `< 0.00764` | 20 §6 (grid G1/G2: paper GAP 3, stays named) |
| L7 | `Algebra/Readings.lean` | the reading list is complete: after `H_3` every transcript item is a function of (Ψ, Ret, independent data) | 50 §3 (needs B1 to B7) |

### Phase 3, H-real and H-read (about 1.5k lines, 5 ad)

- R1 `Algebra/Realization.lean`: 33 Prop 3.2 (Θ onto ⇒ `hj`), Cor 2.5 (from Q3), Lemma 4.2 (from H-read), Thm 4.3 (L3 with enlarged maps). Discharges `HReal`.

### Phase 4, H-end and H-prod (about 10k lines, 40 ad, highest uncertainty) [plan less detailed]

- E1 to E5 `Algebra/Endpoint*.lean`: 34 §3 (Lemma 3.1, Props 3.2, 3.3), §4 (block 17, last-rectangle minor C6), §5 (Lemmas 5.1 to 5.8, Thm 5.9: Markov over the pairs), §6 (Thm E; `X_end` probability `2^-139.57` as `crare`). Discharges `HEnd` (`EndpointTests`, EndpointCount:110, with `endpointBounds` unchanged).
- P1 `Algebra/Miss.lean`: 36 Lemmas 2.1 to 2.3, Thm 2.4 (shifting lemma; `M_n` table in the kernel), Thm 2.6.
- P2 `Algebra/Descriptions.lean`: 36 Lemma 3.2, Def 3.3, Thm 3.4 (`LabelPrices`, GraphPrices:23), Lemma 3.6, Thm 3.7 (the hit table: port `hits` of `shared.py`, `decide +kernel`).
- P3 `Algebra/Rows.lean`: 36 Thm 4.3: `graphRows` (GraphTable:38) recomputed from `min_weights`, `envelope`, `score` in the kernel.
- P4 `Algebra/ProductProof.lean`: 34 Lemma 7.2, Props 7.1, 7.3; 36 Prop 5.2, Thm 5.3. Discharges `HProdCover`, `HProdMoment` via `graphClasses`.

### Phase 5, bridge to the Spec prover (about 4k lines, 15 ad)

What exists: the twelve layers only. `twelve` (Twelve:72) gives `Emits (layersProve col 18 (range' 0 12) c) draws (readAll …)`, the 1452 layer scalars and the next claim as a public function `readAll` of the tapes and `measureAll` (per label `LayerView = (g : 47 coefficients, values : 43/46, y : Fin 200 → E)`), under `Ready c 0` and `validTapes` (21 Def 3.3, the tape set `N`). Underneath: `read_emits` (LayerView:121), `readLayer_emits` (LayerScript:79), `recover_layer` (LayerTrace:76), `recover_pack` (PackTrace:66), `recover_pos` (PositionTrace:45), `Coordinates.lean` (`pack_eval`, `first_wire`, `firstPower_root`), `Tracks.expand_live` (Live:120), `Emits.unique`/`bind` (Emits:35,49). What is missing, each an `Emits phase draws (read τ (data W τ)) out` lemma:

| # | phase (Spec) | paper | size |
|---|---|---|---|
| B1 | `keccakProve` head: segment samples, `c_st`, first claim (Keccak.lean:101) | 20 Def 1.8 `λ_0` | 200 |
| B2 | `openProve` (Keccak.lean:75): 4 instance rounds, 18 pack rounds through the hybrids (`a_h ≠ z_h`), 6 slot rounds, 64 slices | 50 §3 item 9b | 500 |
| B3 | `busFast`/`gkrA` (Bus:130, Gkr:105): `F_s`, products, free values | 30 Lemma 7.2, Cor 7.3 | 1200 |
| B4 | `tableFast` (Table:164): shares, `T_j`, `Q_j`, 204 terminals | 30 Lemma 9.2 | 700 |
| B5 | `openingFast` (Whir:206), `foldRoundsA` (:170), `levelsA` (:178): 11 lane scalars, later levels functions of `G` | 30 Lemma 12.1, Prop 4.2 | 700 |
| B6 | composition along `honestScript` (Prove.lean:45) and `feed (honestTree …)` = the `Emits` outputs | 10 I-A | 400 |
| B7 | `TraceCalls` ⇒ Hypothesis A (A1, A2) and the q_keccak column of the calls | 21 §4, 40 T3 to T5 | 300 |

### Phase 6, tables and openings `H_0 → H_3` (sections 30, 31, 32, 35) [statements now, proofs later]

- T0 `Algebra/TableHyps.lean` (1.5k, 5 ad): the data types (passive, arithmetic, count) and the three step Props stated on B3 to B5's data; the `WeilDirichlet` Prop (30 Lemma 3.5(4)) as an explicit hypothesis.
- T1 to Tn: elementary lemmas first: 30 Lemmas 3.3, 3.6 (Gauss sums: Mathlib `GaussSum`), 3.8, 3.10, Cor 3.7; then section 31 (passive), 32 (ten blocks, energy recursion), 35. Estimate 15k to 25k lines, 60 to 100 ad. Not planned in detail.

## 3. Certificates

| fact | where | route | kernel cost |
|---|---|---|---|
| embedding algebra (rank 31, 47, 16) | 21 Lemma 3.1, 36 Lemma 3.1 | `decide +kernel` on 47-bit `Nat`s, as `rmfeOk_lit` | seconds |
| `graphRows`, `endpointBounds`, `rankBands` | GraphTable:99 (`graph_checked`), EndpointBounds | already kernel | done |
| `M_n`, hit table, `min_weights` rows | 36 Thms 2.4, 3.7, 4.3 | port to raw `Nat.*`, `decide +kernel` (KernelLit.lean rules) | minutes [unchecked] |
| C1: 50 word vectors a `K`-basis, 64 `T_x` projections | 20 Prop 4.1 | check the abstract statement: Keccak 12 rounds on 100 inputs (`keccakFD`, Extraction/AS/Fast/Keccak.lean), `K`-rank 50 | minutes [Keccak kernel speed unmeasured] |
| C2 rank 66, C3 rank 77, C4 rank 8 | 20 Props 4.2 to 4.4 | Rust exports minor indices and the inverse; the kernel computes the matrix at θ₀ and checks `A·X = I` | minutes (C3 needs the opening per call) |
| C5: twelve ranks `200 + 16m` on 376 pairs; C6 minors of order 58 | 21 §7, 20 Prop 4.5, 34 §4 | Tier A: named `ResponseRanks` with the Rust run as evidence. Tier B: packed `Nat` arithmetic for `E` (Kronecker substitution: one `Nat.mul` per scalar times row, parity mask, shift reduction), exported minor and inverse, kernel recomputes `y_l`, `b_l` at θ₀ | about 1e8 `E` products, roughly 1 to 3 h in 12 modules [estimate]; choosing θ₀ with Boolean fold coordinates may cut this a hundredfold [needs a Rust search] |
| section 30 to 32 witnesses (`rank.py`, `early.py`, `wide.py`, M9, M10) | 30 Prop 6.2 | Tier A | |
| Schwartz-Zippel transfers (Lemma 3.9 / 7.5) | | needs entries as polynomials of bounded degree in the tape: a `PolyIn` calculus (600 lines) or Tier A | |

The tests in `pass` read only the tape and are run by the prover, never in the kernel. Real Keccak evaluations are needed only for C1 to C3, C5, C6 (the public pairs). Packed `E` arithmetic needs a soundness proof (about 800 lines) and the 1 MiB file rule means generated data are gitignored and built before use.

## 4. Decisions needed

1. `LowQueries.other` must count G3 (`494 + 6 + 3`); a statement change.
2. Weil's bound for Dirichlet characters as an explicit hypothesis (not in Mathlib).
3. Certificates: Tier A now, Tier B for C1 to C4 and the tables, C5 later or never.
4. `pass` abstract (`pass τ → Tests τ`, failure bounded as a hypothesis) until the wrapper program and keep rule exist in Lean.
5. Ω = tape × fresh pairs (21 §1.3) for both sections 20 and 21.
6. Prove message formulas on the Spec `Script` directly (preferred), not on a parallel "paper prover".

## 5. Risks and fallbacks

1. **Spec bridge (Q2, Q3, B1 to B7).** Unfolding `Array.ofFn`, `sumcheckBy`, `foldl` with the degree calculus is long and kernel-heavy. Fallback: `SpecReparam` and `SwitchForm` instances as named hypotheses on the Spec prover except the twelve layers (already done). The weaker theorem "the Keccak reduction's view is within `2^-181` of `Rec(Lin, U)`" stays fully provable modulo H-end, H-prod, H-read.
2. **Probability estimates of 30 to 32, 34, 36** (Weil, energies, Markov over pairs). Fallback: one named Prop per paper statement (A5, T0). The assembly, constants, Fourier core and reconstruction are still kernel-checked.
3. **C5 certificate cost.** Fallback: `ResponseRanks` named with the Rust evidence, or a split check (the kernel checks the rank of an exported matrix; matrix equals the abstract map stays named).
4. The paper is not final (grid GAP 3, sections 33, 36 unreviewed, `Ω'`): keep the named Props keyed to paper statement numbers so that changes stay local.

## 6. Estimate

- Conditional version (Phases 0, 1, 2, 3, plus B1 and B2): about 13k lines, about 40 agent-days. It ends at the native inputs, conditional on the A5 and Phase 4 and 6 Props and Tier A certificates.
- Full version: about 45k to 60k lines, 200 to 250 agent-days, Weil assumed.
