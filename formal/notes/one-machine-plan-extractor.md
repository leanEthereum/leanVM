# The knowledge extractor on the RAM: budget, optimal shape, plan

Design study for rewriting the extractor's efficiency proof directly on the statement's RAM (`Statement/CostMachine.lean`). The extractor's function stays `transcriptExtractor = transcriptExtractorL` (`Protocol/KnowledgeSoundness.lean:35`, `Protocol/Extraction/AS/Lite.lean:304`), so `knowledgeSoundness_holds` is reused unchanged: every new algorithm below is proved equal to the definition it replaces, never a new extractor. Paths are under `formal/lean_vm/LeanVM/` unless they start with `Statement/`. "Today" prices are the compiler machine's (`asBudget`, `Cost/AS/Within.lean:26`), which the statement multiplies by `2^7` (`asBudget_le_statement`, `:32`).

## Summary

* Today: `2^65 + 2^(2μ+16) + (N + 2^30)·L²·(2^22 + 256L)` (`Statement/CostMachine.lean:213`). The `2^(2μ)` is **level 0's Newton one-error decoding** (interpolation `O(d²)` and evaluation on every column `O(d·n)` per lane, `d ≈ 2^(μ−6)`, `n = 2^(μ−6+R)`), not the final polynomial. The `2^65` is `2^7·2^58`: the candidate run capped at `2^35` steps of `2^18.6`, `hatAt` rebuilding the `64×64` table of `Ŵ_c(e_m)` on every call (`2^24.3`, paid per column in every step up and in the final polynomial), the seed's `2^30` sponge blocks. The `N·L²` is the **sorted maps** of the transcript index: `O(log² N)` comparisons per lookup, each comparing keys of up to `512` bytes **byte by byte**, plus byte lists of `648` bytes copied per query.
* Optimal: the extractor must read the `N` queries (`51` numbers each), the program, and write `2^(κ+1)` words; decoding the committed word needs `Ω(2^(μ+R))`, and the best known is `O(n log n)` per lane by the additive FFT. With direct-address tables in the RAM's memory (keys of `25` limbs cost `25` an access) every transcript operation is `O(1)` in `N`.
* Target: **`2^32 + μ²·2^(μ+12) + 2^13·N`**, linear in `N`, quasi-linear in `2^μ`. At `μ = 30, N = 2^40`: `2^53.5` vs `2^76.2` today; at `μ = 16, N = 2^20`: `2^36.2` vs `2^65.1`.
* Main algorithms: direct-address dictionaries for the forward index, the sponge replay (paths as parent pointers, not byte lists) and the preimage index; erasure decoding in the novel basis (the existing additive NTT and its inverse, a novel-basis derivative, product-tree locators) on at most `4` subsets of the agreement set instead of Newton on a window; folds memoized across rounds; `Ŵ_c` on the domain by additivity, the table built once; direct-address tables for the runner's addresses; every program-dependent cost folded into `2^μ` by a layout lemma (bytecode, memory and tables all sit in the stack).

## 1. Today's budget, decomposed

`asPrice_le` (`Cost/AS/Within.lean:112`) bounds `headPrice + finishPrice + 14` (`Cost/AS/Bounds/Top.lean:122`, `Finish.lean:128`) by `asBudget μ N = 2^max(58, 2μ+9) + (N + 2^30)(D + 2)²(2^15 + 2D)`, `D = log₂(N+2) + 1`. The first term is `traceBound_ok` (`Cost/AS/Bounds/Budget.lean:92`, by `decide +kernel` over the `60` shapes): the descent's worst trace (`traceBound`, `:50`), level 0's stack and `2^55` for everything independent of `N`. The second is `queryPart_le` and `fixedPart_le` (`Within.lean:80`, `:87`).

### The `2^(2μ+9)` term: level 0's Newton decoding

`descRevC` (`Protocol/Whir/Sound/DescentC.lean:148`) decodes, at each round of a level, `2^(m+1)` lanes with `newtonDecC` (`:91`): per lane `decode1K` (`NewtonK.lean:93`) builds the Newton form on the first `d + 3` columns of the agreement set (`nFormK`, `O(d²)`), locates the error from the top two coefficients, rebuilds on `d + 2` points (`O(d²)` again), then `valsOf` (`DescentC.lean:67`) evaluates the Newton form on all `n` columns (`nEvalK`, `O(d)` each). Priced by `newtonDecC_cost` (`Cost/AS/Bounds/Descent.lean:342`) as `stepF n d = 600(d+3)² + 8200(d+3) + 10200 + (206(d+3) + 144)·n` per lane (`:366`), summed over the rounds as `stepF·2^(1+r)` (`descPrice`, `Trace.lean:82`). Level 0 has `κ₀ = μ − 6`, `d = 2^κ₀ + 5`, `n = 2^(κ₀+R)`, `r = 6`, so `206·d·n·2^7 ≈ 2^(2μ+R+2.7)`.

Evaluated from the fold table (`AffineCombinerDeployedTable.lean`) with the bound's own formulas:

| shape | level 0 descent | of which `d·n` eval / `d²` interp | step ups (`upPrice`) | final polynomial | `asBudget` first term |
| --- | --- | --- | --- | --- | --- |
| `μ = 30, R = 4` | `2^66.9` | `2^66.7` / `2^64.2` | `2^61.0` (level 0) | `2^57.6` | `2^69` |
| `μ = 30, R = 1` | `2^65.0` | `2^63.7` / `2^64.2` | `2^58.0` | `2^54.6` | `2^69` |
| `μ = 24, R = 4` | `2^54.9` | `2^54.7` / `2^52.2` | `2^55.0` | `2^51.3` | `2^58` |
| `μ = 16, R = 1` | `2^37.0` | | `2^43.9` | `2^42.3` | `2^58` |

So the hypothesis "final polynomial × domain" is not the quadratic term: the final polynomial has `2^κ_last + ℓ ≤ 36` coefficients (`residualMaxLog = 5`), and `polyPrice L = (64·hatPrice + 15L + 4100)·L + 40` (`Cost/AS/Bounds/StepUp.lean:159`) is dominated by `64·hatPrice·L`, not `15L²`. It and the step ups sit under the `2^58` floor.

### The `2^58` floor (statement `2^65`)

* **`hatAt` rebuilds its table per call**: `hatPrice = 20714600 ≈ 2^24.3` (`StepUp.lean:116`; `Statement/Prover/Ntt.lean:45`, `:48`). The step up pays `(κ·(hatPrice + 300) + hatPrice + polyPrice L + 400)` per column of `2^(κ+R)` (`upPrice`, `:449`), the final polynomial `polyPrice` per column (`traceCostB`, `Trace.lean:85`). Up to `2^61` at `μ = 30`.
* **The candidate run**: `stepCapLite ≤ 2^35` (`Cost/Bounds/Runner.lean:186`) steps at `runnerStepPrice = 366200 + 36ℓ + 936κ ≈ 2^18.6` (`Cost/Prices.lean:34`; the `κ`, `ℓ` terms are binary searches in `powTable`, `Protocol/Extraction/Fast/Address.lean:34`), `≈ 2^53.6` (`runnerPrice_le`, `Within.lean:96`), independent of `μ`.
* **The seed**: `(2^30 + 2)` sponge blocks at `430004` plus a forward lookup each (`headPrice`), `≈ 2^48.7`; the bytecode's words `5712·2^ℓ` (`bytecodeWordsPrice`, `Prices.lean:62`), `2^42.5`.
* **The words**: `6·wordConst ≈ 2^48.5` (`Budget.lean:100`): `(45w + 68)·2^34` lane rows and `2^28` leaves per root.
* Level 0's stack `stackPrice = μ(174·2^μ + 186944) + …` (`Finish.lean:93`), already `O(μ2^μ)`; the replay and decoders `≈ 2^31.5` (constants in `headPrice`).

### The `(N + 2^30)·L²·(2^22 + 256L)` term: sorted maps

`SortedMap` (`Protocol/Extraction/Fast/SortedMap.lean`) is a binary counter of sorted arrays: a lookup is `D` binary searches of `D` steps. Keys are compared lexicographically, `26` per byte (`firstAnswersStepPrice`, `Prices.lean:45`). Per query (`idxPerQuery`, `Within.lean:63`; `transcriptIndexPrice`, `Prices.lean:55`):

* the first answers of evaluations keyed by their message of up to `L = 512` bytes, a lookup and an insertion, twice in the bound: `≈ 2·13360·D²`;
* the replay `ReplayFast.step` (`Protocol/Extraction/Fast/Replay.lean:109`): `25`-word keys (`fwd`, `inv`), `8`-word capacities, three insertions, `≈ 1630·D²`, and each path's bytes `bs ++ blockBytes s x` copied as a byte list, `19·648 + 120·648 ≈ 2^16.4` flat;
* the forward index `fwdIndex` (`Protocol/Extraction/AS/TopC.lean:46`): `690·D²` (`fwdStepPrice`, `Cost/AS/Bounds/Replay.lean:60`); the preimage index `162·D²`.

Total `≈ 2^14.8·D² + 2^16.4` per query: `2^24` at `N = 2^20`, `2^25.5` at `N = 2^40`. The `2^30` multiplies the same lookups for the seed's blocks (forward lookups, `690·D²` each), the `6·2^28` leaves (two preimage lookups each, `StepUp.lean:668`) and the `80016` replay operations.

## 2. Lower bounds

On the RAM, any program computing `transcriptExtractor`:

* **Input**: `input` reads one number per step, in order: program, public input, transcript, proof (`encodeLeanVmKnowledgeExtractorInput`, `Statement/CostMachine.lean:190`). The queries the extraction depends on can be anywhere, so `Ω(51·N)`; the seed hashes the whole bytecode, so `Ω(2^ℓ)`. The proof is read only as far as the replay's skeleton, a constant.
* **Output**: `2^(κ+1) + 2` numbers (`decodeExecution`, `:196`), `κ ≤ μ`.
* **Decoding**: the descent reconstructs level 0's tuple, `2^(μ+R)` field elements, so `Ω(2^(μ+R))` for any extractor of this design. No better lower bound is known; the best upper bound for Reed-Solomon decoding is `O(n log n)` per word (additive FFT), `O(n log² n)` for an arbitrary erasure pattern's locator. Note `2^μ` is not bounded by `N`: a constant word commits with `O(h)` distinct queries, so the `2^μ` term stays.

Best possible shape: `Θ(N + 2^μ)` up to the FFT's `log` factors; the target reaches `O(N + μ²2^μ)`, optimal in `N`.

## 3. Algorithms

Each item: the new cost (RAM limb-steps), the obligation, the difficulty. Memory discipline for all: addresses `8·k + t` with a region tag `t < 8`, so dictionaries keyed by large numbers never meet the working arrays; arrays indexed by query number live in their own region (their addresses grow with `N`, `≤ 3` limbs below `2^128` queries), the descent's in another (`< 2^40`, one limb).

### A. Transcript: direct-address dictionaries (per query `≈ 2^10.6`, today `2^14.8·D² + 2^16.4`)

* Pack a state's `25` lanes into one number (balanced shifts and xors, `≈ 250`). `m[8·x + FWD] := y + 2^1600` if empty gives `fwdIndex`'s `insertIfNew` (load and store `26` limbs).
* `ReplayFast.step` on the same keys: `fwd`, `inv` keyed by packed states, `caps` keyed by `x >>> 1088` (`8` limbs). A path is a node `(state, parent, block start, length)` in the query region, not a byte list: `bs ++ blockBytes s x` is one node, `cut B` a length test.
* `keccakEvaluationsFast` (`Replay.lean:130`): per path unpad its last block (`keccakUnpaddedFast` on `≤ 2` blocks), then the preimage index keyed by `(digest, len)` (`5` limbs) holding the first path and `Hits.many`; a second hit compares messages by walking both chains, `O(len/8) ≤ 81` words.
* Obligations: a region lemma (a tagged region refines a functional map: `get?` after `insert` as `SortedMap.get?_insert`), then by induction on the queries `fwdF` and `preimageIn (transcriptIndex qs L)` (`Fast/Transcript.lean:76`) equal the RAM lookups. Paths: a simulation `node ↦ Option Bytes` with `ReplayFast` (as `ReplayFast.Sim` does with the statement's replay). Packing lemmas (lanes ↔ number, `xor` and shifts lane-wise), shared with B and H. **Medium.**

### B. Seed, skeleton replay, sizes and trace (`≈ 2^9·2^ℓ + 2^25`, today `2^48.7 + 2^42.5 + 2^31.5`)

`bytecodeWords` at `≈ 20` a word; each `136`-byte block: pack `17` lanes, `xor` into the packed state, one forward lookup (`≈ 250`). `skelReplayP` (`Protocol/EndToEnd/Sound/SkelPairs.lean:38`) as today, its lookups `O(1)`. Obligation: the sponge on packed states equals `seedWithHash` with `fwdF` (`Protocol/RunWithHash.lean:210`); the rest is today's code on the RAM. **Medium** (volume, not depth).

### C. The descent's decoder: erasure decoding in the novel basis (`≈ 2^10·μ²·2^μ`, today `2^(2μ+R+2.7)`)

The decoder must return what `newtonDecC` returns. Both are determined: with `|S| ≥ d + 3`, `newtonDecC` returns the values of the unique near tuple on `S` (`nearT_unique`, `Protocol/Whir/Sound/Descent.lean:167`) or `none`, because `decode1K` is sound and complete on its window and `checkStage` keeps only near tuples. So any sound and complete decoder on arrays equals it: prove both meet the `NearDecoder` contract (`Descent.lean:194`) on arrays, conclude by uniqueness. Knowledge soundness is untouched.

The new decoder, per round (the agreement set `S` shared by the `2^(m+1)` lanes), `D` the domain of `n` columns, `s = |S|`:

1. Pick `k = ⌈s/(s − d − 1)⌉` subsets `T_i ⊆ S` of `d + 1` columns whose complements in `S` cover `S` (cyclic blocks). The threshold guard of `descRevC` gives `s ≥ A^(i,j)`; over the deployed table `k ≤ 4` (level 0 at `R = 1`), `k = 2` elsewhere (a `decide +kernel` check).
2. Per subset, shared by the lanes: the locator `π_i = ∏_{e ∉ T_i}(X − e)` in the novel basis by a product tree, each product by the NTT (evaluate on `V_j`, multiply, inverse); `π_i'` by the novel-basis derivative and the NTT; `1/π_i'(e)` on the erasures by batch inversion. `O(n log² n)`.
3. Per lane and subset: `H = invNTT(w·π_i)` on `D`; then `f = H/π_i` has degree `≤ d` and interpolates `w` on `T_i` (`π_i | H` since `H` vanishes off `T_i`); its values off `T_i` are `H'(e)/π_i'(e)` (from `H' = f'π_i + fπ_i'`), `H'` by the derivative and one NTT. `≈ 2.5` transforms, `O(n log n)`.
4. Keep the first `i` whose tuple disagrees with `w` on at most one column of `S`, jointly over the lanes. The near tuple's bad column misses some `T_i`, which then yields it; any accepted candidate is near, hence equal.

The novel-basis derivative is cheap: `X_j = ∏_{b ∈ bits j} Ŵ_b`, each `Ŵ_b` additive so `Ŵ_b'` is a constant `c_b`, hence `X_j' = Σ_{b ∈ bits j} c_b X_{j − 2^b}` and `H'_k = Σ_{b ∉ bits k} c_b H_{k+2^b}`, `O(n log n)`.

What Lean has: the forward transform and its correctness (`ntt`, `Statement/Prover/Ntt.lean:84`; `ntt_getD`, `Prover/Ntt.lean:318`), the inverse (`novelInv`, `novelInv_eval`, `Protocol/Extraction/Novel.lean:126`; `novelInvE`, `Whir/Sound/DescentV.lean:76`), the subspace polynomials and their additivity (`Protocol/Whir/Subspace.lean`: `vanishing_comp_add`, `normVanishing`), the novel basis and its injectivity (`Protocol/Whir/NovelBasis.lean`: `novel`, `range_msgPoly`, `msgPoly_injective`). Missing: products via the transform, the derivative formula (`derivative (normVanishing b) = C c_b`), the product tree, erasure interpolation, the `k`-subset argument. **Hard** (the largest piece), but every step is textbook and the equality with `newtonDecC` needs no new protocol reasoning.

Constants (per butterfly `≈ 80`: two `K` products, a carry-less multiply of price `2` and `≈ 25` for the reduction, `xor`s, loads and stores): level 0 dominates; summed over the table, `≤ 2^10·μ²·2^μ` at every shape (`2^49.8` at `μ = 30, R = 4`, `2^30.8` at `μ = 16, R = 1`). An `O(n log n)` locator (log-domain Walsh-Hadamard over the domain's discrete logs, `Fast/DiscreteLog.lean`) would drop one `μ`, at an exponentiation per point; not worth it for `μ ≤ 30`.

Also in the descent:

* **Memoize the folds**: `descRevC` recomputes `foldsAC n rrev.reverse OA` from the level's word at every round (`stepG`, `Descent.lean:369`, `R` folds per round). Store the prefix folds once per level (`foldsCA` is a left fold, `DescentT.lean:275`): `O(n·2^ℓ)` per level. **Easy.**
* **`Ŵ_c` on the domain by additivity**: the table `hatTable` built once (`2^17`), `Ŵ_c(x_{p ⊕ 2^b}) = Ŵ_c(x_p) + Ŵ_c(e_b)` along the domain, one `xor` a point. The step up's per-column `hatAt` and high part, and the final polynomial (`≤ 36` coefficients, by the NTT or by the basis' values), become `O(n)`; `upAtA`'s two NTTs (`DescentT.lean:602`) stay. Obligation: `hatAt_eq` (`Prover/Ntt.lean`) and additivity. **Easy.**
* `stackA` (`Whir/Sound/StackA.lean:30`), `msgA`: already `O(κ2^κ)`, transcribed.

### D. The words (`≈ 2^6` a field element, `≤ 2^(μ+11)`, today `2^48.5`)

`leavesAt` (`Lite.lean:211`): per root `2^(h+1)` preimage lookups in the index of A (`5` limbs) and chain walks of `8` or `w` words; `laneRows` as arrays. Obligation: via A's lookup equality. **Easy** once A is done.

### E. The candidate run (`≈ 2^13·2^(μ+1)`, today `2^53.6`)

`candidateRunner` (`Fast/RunVec.lean:219`): replace `powTable` and `findLane`'s binary search by a direct-address table `lane(g^i) ↦ i` (`2^κ + 2^ℓ` entries, one `K` product each); a step decodes the instruction, reads by one load, and a `KECCAK` step runs Keccak-f on packed or lane-wise words (`≈ 2^13`, the worst step). Obligations: the table answers as `gLogTable` (`Address.lean:49`, already `gLogTable_eq` to `powIndex`), Keccak-f on the RAM equals `keccakF1600` (one round proved generically), and the **layout lemma**: `columnKappas` (`Statement/Verifier/Layout.lean:564`) holds `logMemory`, `logBytecode` and every table's height as stacked columns (`placementsOf`, `stackOffsets`), so `stepCapLite ≤ 2^(μ+1)` and `ℓ ≤ μ` whenever `decSizesL` succeeds. Then every program-dependent cost (seed, bytecode words, address tables, run) is `O(2^μ)` and no `2^30` constant is left. **Medium.**

### F. Input and output

Parse the program, public input and the `N` queries once (`51` numbers each, stored in the query region); read the proof's stream as the replay consumes it; write `κ`, `2·2^κ` limbs, the step count. **Easy.**

## 4. The target budget

Per part, estimated RAM limb-steps (the direct RAM program has no compilation factor, so no `2^7`):

| part | today (statement) | target estimate |
| --- | --- | --- |
| per query (A, F) | `2^7(D+2)²(2^15 + 2D)` | `≈ 2^10.6`, `≤ 2^13` with index addresses of `3` limbs |
| descent (C) | `2^(2μ+16)` | `≤ 2^10·μ²·2^μ` |
| step ups, final polynomial, stack (C) | in `2^65` | `≤ 2^9·μ·2^μ` |
| words (D) | in `2^65` and `2^30·L²·2^22` | `≤ 2^(μ+11)` |
| run, address tables (E) | in `2^65` | `≤ 2^(μ+14)` |
| seed, bytecode words (B) | in `2^65` and `2^30·L²·2^22` | `≤ 2^(μ+9.5)` (with `ℓ ≤ μ`) |
| replay, decoders, tables, proof (B) | in `2^65` | `≈ 2^25` to `2^28` |

The `2^μ` parts sum to `≤ 2^10.3·μ²·2^μ` for `μ ≥ 16`. With a factor `4` of slack on each estimate:

**`leanVmKnowledgeExtractorBudget μ N = 2^32 + μ²·2^(μ+12) + 2^13·N`**, proved for `N ≤ 2^128` as today.

| | `μ = 16, N = 2^20` | `μ = 24, N = 2^30` | `μ = 30, N = 2^40` |
| --- | --- | --- | --- |
| today | `2^65.1` | `2^65.8` | `2^76.2` |
| target | `2^36.2` | `2^45.5` | `2^53.5` |

Without the layout lemma, add `2^47` (a `2^35`-step run of `2^13` and the `2^30`-instruction seed). If the RAM proofs come in under the estimates, the constants can drop by the slack before the statement is changed; the shape should not change. The size bound `leanVmKnowledgeExtractorSizeBound` is re-measured (the fold table and `hatTable` are its static data).

## 5. Tasks

Parallel after T0; T3 and T9 need nothing but Lean as it is.

* **T0 RAM kit** (blocks all but T3, T9): structured RAM programs with correctness and price lemmas (sequencing, loops, arrays), the tagged memory map, the region-as-map lemma, packing lemmas for lanes and big numbers. Coordinate with `one-machine-plan-compiler.md` and `one-machine-plan-decoder.md`, which need the same kit.
* **T1 Field kernels** (T0): `K` product (carry-less multiply and reduction), `E` operations, inversion, batch inversion, each equal to `Statement`'s field.
* **T2 Transforms** (T1): the NTT and its inverse on RAM arrays, equal to `ntt` and `novelInv`, priced `O(κ2^(κ+R))`; the derivative; products via the transform; the product tree.
* **T3 Decoder mathematics** (none): the `k`-subset erasure decoder over arrays as a pure Lean function, sound and complete, equal to `newtonDecC` by `nearT_unique`; the derivative formula; erasure interpolation; the table check `k ≤ 4`. Pure algebra, no RAM.
* **T4 Descent on the RAM** (T2, T3): memoized folds, agreement sets, the decoder, step ups and final polynomial with `Ŵ` by additivity, `stackA`; equal to `descendTraceC`, priced per level; the bound over the table by `decide +kernel` as `traceBound_ok`.
* **T5 Transcript** (T0): input parse, forward index, replay with path nodes, unpadding, preimage index with `Hits`; equal to `fwdIndex`, `transcriptIndex`; priced per query.
* **T6 Seed and replay** (T1, T5): `bytecodeWords`, the sponge on packed states, `skelReplayP`, `decSizesL`, `decBodyL`.
* **T7 Words** (T5): `leavesAt`, `laneRows`, `wordsGo`.
* **T8 Runner** (T1): address tables, step interpreter, Keccak-f, halting loop; equal to `candidateRunner`.
* **T9 Layout lemma** (none): `stepCapLite ≤ 2^(μ+1)` and `logBytecode ≤ stackLog` from `buildLayout`, `placementsOf`, `stackOffsets`.
* **T10 Assembly** (all): the program, `outputWithin … = transcriptExtractor …` (encoded), the price within the budget, the size; then the statement change (budget, size bound, `statement.tex`), asked for first.

Risks: T3's derivative and product-tree proofs are the critical path; the `Hits` and `cut` semantics of T5 must match `ReplayFast` exactly (simulation, not reimplementation from the statement); Keccak-f on the RAM is the only bit-level proof of size.
