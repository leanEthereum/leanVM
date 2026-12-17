# ALG-2c. The graph moment for the common placement

**Status.** Closes GAP 3a, 3b and 3c of [section 34](34-endpoint-product-ranks.md) (its Section 7.3), and with them hypothesis H-prod of [section 21](21-hash-quadratic.md) for the common placement, with the Lean constants unchanged. Section 2 proves the extremal miss probabilities of colorings (`profiles`, `miss_bound` of `compressed.py`), Section 3 the label prices `LabelPrices` and the hit table `hits` of `shared.py`, Section 4 the integer rows `graphRows` of `GraphTable.lean`, and Section 5 assembles `GraphEstimate` and `ProductCover`. One change to section 34's reduction is needed: the codes are descriptions of the product masks that the tape decodes, not the masks themselves, because the graph of one parity depends on the tape (Section 3.4). One tape condition is added, `r^0_1 ≠ 1`, of probability `2^-192`. The checks are [scripts/graph_moment.py](scripts/graph_moment.py) with the helper [scripts/graph_miss.c](scripts/graph_miss.c), run on h3 in `/data/zkr-0c8e-graph`. Not yet reviewed independently.

## 0. What this section proves

**Theorem G (H-prod).** Let `good` be the good event of section 34, Theorem E (which contains the public tests `position_check` and the old-point products of `short_ranks`, and the untested exceptions `X_end`), intersected with `r^0_1 ≠ 1`. There are, for each label `l`, a finite set `D_l` of descriptions with a price `c_l : D_l → Fin 97` (Definition 3.3), a decoding `emit_ω` from `Π_l D_l` to product masks that depends on the tape, and a rank `r(ω, x)` (Definition 5.1) such that

1. `LabelPrices c` holds: at most `2^{64i+5}` descriptions of label `l` have price index `i` (Theorem 3.4);
2. on every `ω ∈ good`, `ProductCover` of `Earlier.lean` holds for the classes of `graphClasses` and `emit_ω` (Proposition 5.2);
3. for every code `x` of positive total price `T` and the row `g` of `graphRows` with `g.lo ≤ T ≤ g.hi`, `GraphEstimate(mean_ω 2^{−r(ω, x)}, g)` holds (Theorem 5.3).

Hence `graphClasses` of `GraphMoment.lean` applies, `earlierCount_of_tests` receives its product hypothesis, and section 21, Theorem 6.1 holds with `2^-181` unchanged. The untested exceptions of section 34, 6.2 are unchanged (`2^-139.52`), plus `2^-192` for `r^0_1 = 1`.

| gap | content | state |
| --- | --- | --- |
| 3a | `p_n(e)` is the largest miss probability over graphs with `e` edges and equals `profiles`; `miss_bound` bounds every non-star graph | proved (Theorems 2.4, 2.6), checked exhaustively for `n ≤ 8` |
| 3b | `LabelPrices`, the costs, the stars, the deletion ranks 30 and 21, `hits` a lower bound | proved with descriptions as codes (Theorems 3.4, 3.7), rank facts recomputed over `F2` |
| 3c | `graphRows` implied by `min_weights` and `score` | proved (Theorem 4.3); all 33 rows equal the derived minima |

## 1. Setting

**1.1 Imports.** We use section 34's notation and results: the left half `L = L_0 ∪ L_1` (`P_17 = 1`), nine fresh slots `PROTECTED = {2,3,5,7,8,10,11,13,14}` in every pack of `L_0`, sixteen in every pack of `L_1`; Proposition 3.3 (`leftRank(t) ≥ Σ_p rank D_p(t) − 576` for a product-only character), Lemma 7.2 (the edge field test) and Proposition 7.3 (sign means with the old pack weight envelopes `w_15`, `w_16`). From section 21: Lemma 4.5 (`e_i(s) ≠ 0` for every `i` and every challenge) and Definition 3.3 (`N`).

**1.2 Product part of one label.** Write `e_0, …, e_15 ∈ F2[X]` for the embedding polynomials (`RMFE_EMBED`, degree at most 23) and `W ⊆ F2[X]_{≤46}` for the span of the 120 products `e_i e_k`, `i < k` (dimension 31, section 21, Lemma 3.1). The product part of label `l` is `(R^l, a^l_1) ∈ W_E × E`. A binary character of `W_E = W ⊗ E` is `w ⊗ z ↦ Tr(λ(w) z)` for a unique `F2`-linear `λ : W → E`, so a product mask restricted to label `l` is a pair `(λ_l, α_l)` with `λ_l ∈ Hom_{F2}(W, E)` and `α_l ∈ E`, and these pairs are independent of the tape.

**Lemma 1.1 (edge values).** Let `c = (i, p)`, `c' = (k, p)` be two fresh calls of one left pack, `i ≠ k`. The entry of `D_p` at `(c, c')` is `Σ_l Tr(A_l(p) · λ_{l,P}(e_i e_k) · N_l(Δ_c, Δ_{c'}))`, where `P = P_0(p)` is the parity, `A_l(p) = eq(r^l_{2..18}, (P_1, …, P_17)(p))` the old pack weight above bit `P_0`, and the **parity maps** are

`λ_{l,odd} = r^l_1 λ_l`,   `λ_{l,even} = (1 + r^l_1) λ_l + α_l ev_{s^l}`,

with `ev_s : W → E` the evaluation of a binary polynomial at `s^l = layer_point(t^l)`.

*Proof.* `G^l` carries the weight `eq(r^l, (p, m))`, whose factor at `P_0` is `r^l_1` or `1 + r^l_1`; its polar between the two calls is `(e_i e_k) ⊗ eq(r^l, p) N_l(Δ_c, Δ_{c'})` (section 21, Lemma 4.2), and subtracting `Σ_i π_i e_i²` changes no polar (`proj(e_i e_k) = 0` for `i ≠ k`). The endpoint `a^l_1 = h^l_1(0)` reads only packs with `P_0 = 0`, with polar `μ'_i μ'_k eq(r^l_{2..18}, ·) N_l` and `μ'_i μ'_k = e_i(s) e_k(s) = ev_s(e_i e_k)` (section 34, Lemma 2.1 with `j = 0`). ∎

Both maps are `F2`-linear `W → E`. The odd map depends on the tape only through the nonzero scalar `r^l_1`; the even map depends on `r^l_1` and `s^l`. For `l ≥ 1`, `r^l_1 = ρ^{l−1}_1 ∉ {0, 1}` on `N`; for `l = 0`, `N` gives `r^0_1 ≠ 0` and we add `r^0_1 ≠ 1` (Section 6). Then `(λ_l, α_l)` is recovered from either parity map and `α_l`: `λ_l = λ_{l,odd}/r^l_1 = (λ_{l,even} + α_l ev_s)/(1 + r^l_1)`.

**Definition 1.2 (graphs).** For a slot set `S` (the nine slots of `PROTECTED`, or all sixteen) the **graph** of a map `μ : W → E` on `S` has the edges `{i, k} ⊆ S` with `μ(e_i e_k) ≠ 0`. Write `e` for the number of edges of the graph on the nine slots (the **restricted graph**, at most 36 edges) and `f` for the number on the sixteen (the **full graph**, at most 120). The restricted graph is the subgraph of the full graph induced on the nine slots, so `e ≤ f`. A graph is a **star** if it has an edge and one vertex meets every edge.

**Definition 1.3 (miss).** A **coloring** of `S` gives each slot `i` an independent uniform pair `(x_i, y_i) ∈ F2^2`, its color; `0 = (0,0)`. An edge `{i, k}` **contributes** when `x_i y_k + x_k y_i = 1`, that is, when the two colors are distinct and nonzero. The coloring **misses** a graph when no edge of the graph contributes. For a binary alternating matrix `D` on `S`, `x^T D y = Σ_{i<k} (x_i y_k + x_k y_i) D_{ik}` (section 34, Lemma 5.1, Proposition 7.3).

## 2. GAP 3a: miss probabilities

Fix `n` vertices `{1, …, n}`. Write `miss(G)` for the number of the `4^n` colorings that miss `G`, and `p_n(e) = max{miss(G) : G has e edges} / 4^n`.

**Lemma 2.1 (miss count).** `miss(G) = Σ_{T ⊆ V} 3^{comp(G[T])}`, where `T` is the set of nonzero vertices and `comp` the number of connected components of the induced graph. *Proof.* Given `T`, the coloring misses `G` exactly when every edge inside `T` joins two vertices of equal color, that is, when the color is constant on each component of `G[T]`; edges with an end outside `T` never contribute. ∎

**Lemma 2.2 (shifting).** For vertices `a ≠ b` let `G'` be obtained from `G` by replacing every edge `{b, i}` with `i ≠ a` and `{a, i} ∉ G` by the edge `{a, i}`. Then `G'` has as many edges as `G`, and `miss(G') ≥ miss(G)`.

*Proof.* Each moved edge goes to a pair that was absent, so the count is kept. Edges inside `V' = V ∖ {a, b}` and the edge `{a, b}` are unchanged. With `N(v)` the neighbours of `v` in `V'`: after the shift `N'(a) = N(a) ∪ N(b)` and `N'(b) = N(a) ∩ N(b)`. Fix a coloring `κ` of `V'` that misses `G[V']` (the others count for neither graph). For a vertex `v ∈ {a, b}` with neighbour set `M ⊆ V'`, the nonzero colors `v` may take without a contributing edge to `M` form the **palette** `{c ∈ {1,2,3} : κ(i) ∈ {0, c} for all i ∈ M}`. It is all three colors when no vertex of `M` is nonzero, the singleton `{k}` when all nonzero vertices of `M` have color `k`, and empty otherwise. Let `P, Q` be the palettes of `a, b` in `G` and `P', Q'` in `G'`. A color is allowed for a union of neighbour sets exactly when it is allowed for each, so `P' = P ∩ Q`; and `Q' ⊇ P ∪ Q`, since a color allowed for `N(a)` or for `N(b)` is allowed for their intersection. The number of colorings of `{a, b}` extending `κ` without a contributing edge is `(1 + |P|)(1 + |Q|)` without the edge `{a, b}`, and `1 + |P| + |Q| + |P ∩ Q|` with it (remove the `|P||Q| − |P ∩ Q|` pairs of distinct nonzero colors).

*With the edge `{a, b}`:* after the shift the count is `1 + |P ∩ Q| + |Q'| + |P ∩ Q ∩ Q'| = 1 + 2|P ∩ Q| + |Q'| ≥ 1 + 2|P ∩ Q| + |P ∪ Q| = 1 + |P| + |Q| + |P ∩ Q|`.

*Without it:* we need `(1 + |P ∩ Q|)(1 + |Q'|) ≥ (1 + |P|)(1 + |Q|)`. If `P ⊆ Q` or `Q ⊆ P`, then `|P ∩ Q| = min`, `|Q'| ≥ |P ∪ Q| = max`, and the left side is at least the right. Otherwise, since palettes are empty, singletons or full, `P = {k}` and `Q = {k'}` with `k ≠ k'`: the right side is 4, `P' = ∅`, and `|Q'| ≥ |P ∪ Q| = 2` forces `Q'` full, so the left side is `1 · 4 = 4`.

Summing over `κ` gives `miss(G') ≥ miss(G)`. ∎

**Lemma 2.3 (stable graphs).** Call `G` **stable** if for all `a < b`, every neighbour `i ≠ a` of `b` is a neighbour of `a`. Repeated shifts from `b` to `a < b` reach a stable graph with the same number of edges, and in a stable graph on `{1, …, n}`, `n ≥ 2`, either `n` is isolated or `1` is adjacent to all other vertices. An induced subgraph of a stable graph on an interval of the order is stable.

*Proof.* A nontrivial shift from `b` to `a < b` replaces an edge `{b, i}` by `{a, i}` and so lowers `Σ_{edges {u,v}} (u + v)`, a nonnegative integer: the process stops, and it stops exactly at a stable graph. Let `G` be stable and `n` have a neighbour `i`. If `i ≠ 1`, stability for `(1, n)` gives `{1, i} ∈ G`, then stability for `(1, i)` and the neighbour `n ≠ 1` of `i` gives `{1, n} ∈ G`; if `i = 1` this edge is given. For every `j ∉ {1, n}`, stability for `(j, n)` and the neighbour `1 ≠ j` of `n` gives `{1, j} ∈ G`. So `1` is universal. The condition for a pair of remaining vertices involves only remaining vertices. ∎

**Theorem 2.4 (extremal miss counts).** Let `M_0 = [1]` and, for `j = 1, …, n`, `M_j[e] = max(4 M_{j−1}[e], M_{j−1}[e − (j−1)] + 3 · 2^{j−1})` over the terms defined. Then `4^n p_n(e) = M_n[e]` for every `0 ≤ e ≤ binom(n,2)`, and `p_n` is nonincreasing in `e`. `M_n` is `profiles(n)` of `compressed.py` times `4^n`.

*Proof.* By Lemmas 2.2 and 2.3 some stable graph with `e` edges attains the maximum. Peeling Lemma 2.3 repeatedly (remove `n` if isolated, else remove the universal vertex `1`, and relabel the rest in order) shows that a stable graph is obtained from one vertex by adding, at step `j`, a vertex that is isolated from or joined to all of the `j − 1` vertices present. Adding an isolated vertex multiplies `miss` by 4. Adding a vertex `v` joined to all `j − 1` others adds `3 · 2^{j−1}` (Lemma 2.1: with `v ∈ T`, `G[T]` is connected, contributing 3 for each of the `2^{j−1}` sets `T ∖ {v}`; with `v ∉ T` the old sum). Both are increasing in the old count, so the recursion computes the maximum over all such sequences; every sequence is a graph, so the maximum is attained. Every `e ≤ binom(n, 2)` occurs, by induction (`binom(j−1, 2) + 1 ≥ j − 1`). Monotonicity: deleting an edge from a graph attaining `p_n(e + 1)` does not decrease `miss`. ∎

**Corollary 2.5.** The complete graph has `miss = 3 · 2^n − 2` (the nonzero vertices share one color). For every graph with at least `e` edges, `Pr[miss] ≤ p_n(e)`.

**Theorem 2.6 (centre and matching).** Let `G` on `n` vertices have exactly `e ≥ 2` edges and not be a star, with largest degree `d`. Then `1 ≤ d ≤ min(n, e) − 1` and

`Pr[miss G] ≤ min( (1/4) p_n(e − d) + (3/4) 2^{−d} p_n(max(0, e − d²)),  (5/8)^{⌈e/(2d−1)⌉} )`.

Hence `Pr[miss G] ≤ min(p_n(e), max_{1 ≤ d < min(n, e)} of the right side)`, which is `miss_bound(n, e, False)`; for a star, or `e = 0`, `miss_bound(n, e, True) = p_n(e)` (Theorem 2.4).

*Proof.* `d ≤ n − 1`, and `d < e` because otherwise one vertex meets all edges. Let `v` have degree `d`. *Centre.* If `v` has color 0 (probability `1/4`), the coloring misses `G` exactly when it misses `G − v`, which has `e − d` edges and does not involve the color of `v`: probability at most `p_n(e − d)`. If `v` has a nonzero color `c` (probability `3/4`), missing `G` requires all `d` neighbours to have a color in `{0, c}` (probability `2^{−d}`) and the coloring to miss the graph `H` on `V ∖ N[v]`, which is independent of the colors on `N[v]`. At most `d + d(d−1) = d²` edges meet `N[v]` (each neighbour has at most `d − 1` further edges), so `H` has at least `e − d²` edges and `Pr[miss H] ≤ p_n(max(0, e − d²))` by Corollary 2.5. *Matching.* A greedy matching removes at most `2d − 1` edges per chosen edge, so it has at least `⌈e/(2d−1)⌉` edges, on disjoint vertices. A single edge is missed by `16 − 6 = 10` of the 16 color pairs, and disjoint edges are independent, so missing `G` has probability at most `(5/8)^{⌈e/(2d−1)⌉}`. The maximum over `d` covers the unknown largest degree. ∎

**Checks (graph_moment.py, graph_miss.c).**

- `M_n` from the recursion equals `profiles(n)` for `n = 9, 16`, is nonincreasing, and ends at `3 · 2^n − 2`.
- An implementation of Theorem 2.6 equals `miss_bound(n, e, star)` of `compressed.py` for `n = 9, 16` and every `(e, star)` that `stars` allows.
- Exhaustive: for each `n = 2, …, 8`, all `2^{binom(n,2)}` labeled graphs (for `n = 8`, `2^28` graphs), each `miss` computed exactly by Lemma 2.1. For every edge count the maximum over all graphs equals `M_n[e]`, and the maximum over non-star graphs is at most `4^n` times the bound of Theorem 2.6.
- Sampled: 20000 graphs on 9 vertices and 400 on 16 (edge density the cube of a uniform number, covering edge counts 0 to 36 and 0 to 119), `miss` exact, all within `miss_bound`.

The proofs above are for all `n` and `e`; the computations only confirm them.

## 3. GAP 3b: label prices and the hit table

### 3.1 Rank facts

**Lemma 3.1 (embedding products, finite).** Over `F2`, with the products `e_i e_k ∈ F2[X]_{≤46}` read as binary vectors of 47 coefficients:

1. the 120 products are nonzero and span 31 dimensions;
2. the 36 products on the nine slots of `PROTECTED` are distinct, nonzero, and span 24 dimensions;
3. for each of the nine slots `c`, the 28 products among the other eight span at least 21 dimensions (21 for `c = 5`, 23 for the others);
4. for each of the sixteen slots `c`, the 105 products among the other fifteen span 30 dimensions.

*Proof.* Computation: `graph_moment.py` reads `RMFE_EMBED` from `crates/verifier/src/keccak.rs` and `PROTECTED` from `prototype/src/plan.rs`, multiplies carry-less and eliminates over `F2`; `compressed.py` (its asserts after `dimension`) and `quadratic.py` (rank 31) compute the same from their own copy of the constants. The 120 products take 110 distinct values; the 36 restricted ones are distinct. ∎

**Lemma 3.2 (independent zeros).** If a map `μ : W → E` vanishes on `m ≥ 1` of the 36 restricted products, it vanishes on an `F2`-space of dimension at least `r(e) = bitlength(m)`, where `e = 36 − m`, spanned by `r(e)` of those products. *Proof.* The `m` products are distinct and nonzero (Lemma 3.1); a space of dimension `δ` has `2^δ − 1` nonzero vectors, so `δ ≥ log2(m + 1)`, and `bitlength(m) = ⌈log2(m + 1)⌉`. Any spanning set contains a basis. ∎

All maps here are `F2`-linear maps `W → E`: a map that vanishes on a subspace `U` is determined by its values on a fixed complement of `U` (`31 − dim U` elements of `E`), and no extension of scalars is involved.

### 3.2 Descriptions

Write `small(N, k) = 192k + ⌈log2 Σ_{j≤k} binom(N, j)⌉` and `⌈log2⌉` as `ceil_log` of `compressed.py`.

**Definition 3.3 (descriptions and their price).** A **description** of label `l` is a parity `P ∈ {odd, even}`, an endpoint flag (`α = 0` or `α ≠ 0`, with `α ∈ E ∖ {0}` in the second case), and a map description from one of six families, with the cost:

| family | data | cost (bits) |
| --- | --- | --- |
| `full` | the values on a fixed basis of `W` | `31·192` |
| `lift(e)`, `0 ≤ e ≤ 36` | a set of at most `e` restricted edges, a value in `E` on each (zero elsewhere on the 36), and 7 values on a fixed complement of the 24-dimensional restricted span | `7·192 + small(36, e)` |
| `zeros(r)`, `0 ≤ r ≤ 6` | `r` restricted edges, and `31 − r` values on a fixed complement of their span (when they are independent) | `(31 − r)·192 + ⌈log2 binom(36, r)⌉` |
| `all(f)`, `0 ≤ f ≤ 120` | a set of at most `f` of the 120 edges and a value on each (zero on the rest) | `small(120, f)` |
| `rstar` | a center among the nine slots, 10 values on a fixed complement of the span of the products avoiding it | `10·192 + 4` |
| `fstar` | a center among the sixteen, 1 value on a fixed complement | `192 + 4` |

The cost of the description is the family's cost plus 192 if `α ≠ 0`, and its **price index** is `c(x) = ⌈cost/64⌉`. `D_l` is the set of descriptions with `c(x) ≤ 96`.

A map description determines at most one map `μ : W → E`: `full` directly; `lift` by its values on the restricted span (all 36 restricted values are given) and on the complement; `zeros` because `μ` vanishes on the span of the chosen products; `all` because the 120 products span `W` (Lemma 3.1); the stars because the edges avoiding the center are zero and span at least 21, respectively 30, dimensions (Lemma 3.1, items 3 and 4). Data inconsistent with a map (values contradicting a relation among the products, dependent chosen products) decode to the zero map; such descriptions are never valid below.

**Configuration price.** For a parity map with `e` restricted edges, `f` full edges and star flags `x` (restricted graph a star) and `y` (full graph a star), put

`cfg(e, f, x, y) = min(31·192, 7·192 + small(36, e), (31 − r(e))·192 + ⌈log2 binom(36, r(e))⌉, small(120, f), [x] 10·192 + 4, [y] 192 + 4)`,

the terms in brackets present only when the flag is set. This is `min(core_cost(e) − 192, small(120, f))`, lowered by the star prices, in `hits` and `same` of the notes (checked equal for all configurations). Each term is the cost of a family that describes the map: `lift(e)` and `all(f)` with its exact support, `zeros(r(e))` by Lemma 3.2, and the stars by their flags. `cfg = 0` exactly when `f = 0`, that is, when the map is zero (the products span `W`); otherwise `cfg ≥ 196`.

**Theorem 3.4 (`LabelPrices`).** For every `i ≤ 96`, at most `2^{64i+5}` descriptions have price index `i`.

*Proof.* Fix the parity (two choices), the endpoint flag (two) and the family (six). Within one family the number of descriptions with parameter `k` is at most `2^{cost(k)}`: `lift(e)` has `Σ_{j≤e} binom(36, j) 2^{192j} · 2^{7·192}` descriptions, `zeros(r)` has `binom(36, r) 2^{192(31−r)}`, `all(f)` has `Σ_{j≤f} binom(120, j) 2^{192j}`, the stars `9 · 2^{10·192}` and `16 · 2^{192}`, `full` `2^{31·192}`, and a nonzero `α` multiplies by `2^192 − 1` while adding 192 to the cost. Consecutive parameters of one family differ in cost by more than 64 (by at least `192 − 6`), so at most one parameter of a family has index `i`, and its descriptions number at most `2^{64i}`. Summing, at most `24 · 2^{64i} < 2^{64i+5}`. The script counts the exact numbers per index: the largest is below `2^{64i+3}` (at `i = 93`), and index 0 holds two descriptions (`all(0)` at each parity with `α = 0`). ∎

The zero label is the description `all(0)` with `α = 0`, of index 0. A nonzero label pair `(λ, α)` has positive price at every parity: `α ≠ 0` adds 192, and `λ ≠ 0` gives `f ≥ 1` at both parities.

### 3.3 Prices on a tape and validity

**Definition 3.5 (label price on a tape).** For a tape `τ` and a label pair `(λ, α)`, let `(e_P, f_P, x_P, y_P)` be the configuration of the parity map `λ_P` of Lemma 1.1 and `π_P(τ) = cfg(e_P, f_P, x_P, y_P) + 192 [α ≠ 0]`. The **label price** is `π(τ) = min(π_odd(τ), π_even(τ))` and its index `⌈π(τ)/64⌉`. A description `x` of label `l` is **valid at `τ`** if the pair `(λ, α)` it decodes to at `τ` (Lemma 1.1, with the stated parity map) has label price index `c(x)`. A code `x = (x_l)_l` is valid at `τ` if every `x_l` is.

Since `cfg ≤ 31·192`, `π(τ) ≤ 32·192 = 96·64`: every label price index is at most 96.

**Lemma 3.6 (existence).** On a tape with `r^l_1 ∉ {0, 1}` for all `l`, every label pair `(λ, α)` has a description of index `⌈π(τ)/64⌉` that decodes to it at `τ`, hence a valid one. *Proof.* Take the parity `P` attaining `π(τ)`, the family attaining `cfg` at `P` with the data of `λ_P`, and the flag and value of `α`. Its cost is `π(τ)`. It decodes `λ_P` (Definition 3.3), and `(λ, α)` is recovered from `λ_P` and `α` (Lemma 1.1, which needs `r^l_1 ≠ 0` for the odd parity and `r^l_1 ≠ 1` for the even one). ∎

**Theorem 3.7 (the hit table).** Let `low[i]` and `full[i]` be the tables returned by `hits` of `shared.py`, scaled by `2^{20}`. On every tape with `r^l_1 ∉ {0, 1}`, for every valid description of label `l` with index `i` and the pair `(λ, α)` it decodes to, the mean over the two parities of the probability that a uniform coloring of the nine restricted slots hits the restricted graph of `λ_P` is at least `low[i]/2^{20}`, and the same with the sixteen slots, the full graph and `full[i]`.

*Proof.* `hits` sets, for every configuration `(e, f, x, y)` that can occur (`e ≤ f`, `x` and `y` as `stars` allows, a full star with a nonempty restricted graph forcing a restricted star) and each endpoint flag, the entry at the index `j = ⌈(cfg + 192[α ≠ 0])/64⌉` to at most `⌊2^{20} h⌋` with `h = 1 − miss_bound(9, e, x)` (restricted) or `1 − miss_bound(16, f, y)` (full), replaced by `max(h, (1 − p_n(binom(n,2)))/2)` when `α ≠ 0`; then it takes suffix minima, so `table[i] = min` over configurations of index at least `i`. Let `x` be valid with index `i`. Both parity prices are at least `π(τ)`, so both parity configurations have index at least `i`. By Theorem 2.6 (or Theorem 2.4 for a star or the empty graph) the hit probability at parity `P` is at least the configuration's `h_P`, so the mean is at least `min(h_odd, h_even)`. If `α ≠ 0`, every edge is in the graph of `λ_odd` or of `λ_even`: if `λ(e_i e_k) = 0` then `λ_even(e_i e_k) = α e_i(s) e_k(s) ≠ 0` by Lemma 4.5 of section 21. With one coloring, a contributing edge of the complete graph contributes to one of the two graphs, so the two hit probabilities sum to at least the hit probability of the complete graph, and the mean is at least `max(min(h_odd, h_even), (1 − p_n(binom(n,2)))/2) ≥ min_P max(h_P, (1 − p_n(binom(n,2)))/2) ≥ table[i]/2^{20}`. ∎

An independent implementation (`hit_tables`, from Definition 3.3 and Theorem 2.6) equals `hits` entry by entry; both tables are nondecreasing in the index. Neither parity's graph needs to be the one the description names: only the indices of both parities enter.

### 3.4 Why the codes are descriptions

Section 34 proposed the product masks as codes. `LabelPrices c` needs `c` to be a fixed function on the codes, but the graph of the even parity map depends on `r^l_1` and `s^l`, so the minimum over the two parities is a function of the tape. Descriptions have a price independent of the tape, and `Earlier.lean` allows the map from codes to masks to depend on the tape (`emit : Ω → D → Dual 𝔽 Y`, "The map from codes to masks may vary with the tape"). The rank of a code that is not valid is set to a constant above every rank (Definition 5.1), so it costs nothing in the moments and is never counted as a low code.

## 4. GAP 3c: integer rows

**Lemma 4.1 (`min_weights`).** For a table `h` (nondecreasing, scaled by `2^{20}`) and an envelope `w` (`envelope(15)` or `envelope(16)`: nondecreasing, concave, `w(0) = 0`), `min_weights(h, w)[T]` is the floor, after division by `2^{20}`, of the least value of `Σ_{k=1}^{12} (w(k) − w(k−1)) h[i_k]` over `96 ≥ i_1 ≥ … ≥ i_12 ≥ 0` with `Σ_k i_k = T`. *Proof.* In round `k` the array `current[i][t]` is the least cost of a list of length `k` with last element at least `i` and sum `t`: appending `i` to a list of length `k − 1` whose elements are at least `i` (`prev[i][t − i]`), then suffix minima over `i`. ∎ `graph_moment.py` recomputes the three tables with a different recursion (indices taken by value from 96 down to 0 with multiplicities) and obtains the same values for all `T ≤ 1152`.

**Lemma 4.2 (normalization).** `score(w, 16)` rounds the per-pack mean `1 − 2(511/512) w / 2^16` to the numerator `2^24 − 511 w = signNumerator(w)`, and `score(w, 15)` rounds `1 − 2(511/512) w / 2^15` to `2^24 − 511 · 2w = signNumerator(2w)`, both exactly (`2^24 · 2w · 511 / (512 · 2^n)` is the integer `511w · 2^{16−n}`). So the factor `signFactor(a) = 1 − 2(511/512) a / 65536` of `GraphMoment.lean` is the per-pack mean at length `2^16` for `a = w` and at length `2^15` for `a = 2w`. Checked for every `T` and the three tables.

**Theorem 4.3 (rows).** Let `wide = min_weights(low, envelope(16))`, `first = min_weights(low, envelope(15))`, `second = min_weights(full, envelope(15))`. For every row `g` of `graphRows` and every `T` with `g.lo ≤ T ≤ g.hi`, either `g.first = g.second ≤ wide[T]` (the **whole** form), or `g.first ≤ 2 first[T]` and `g.second ≤ 2 second[T]` (the **split** form). *Proof.* Computation over the 33 rows and all `T ≤ 1152`, reading the rows from `GraphTable.lean`. Every row equals the minimum of the relevant derived weights over its interval: ∎

| `lo` | `hi` | `first` | `second` | min `wide` | min `2 first` | min `2 second` | form |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 7 | 0 | 3540 | 0 | 0 | 3540 | split |
| 8 | 27 | 0 | 5752 | 0 | 0 | 5752 | split |
| 28 | 48 | 0 | 7552 | 0 | 0 | 7552 | split |
| 49 | 73 | 0 | 7964 | 0 | 0 | 7964 | split |
| 74 | 88 | 0 | 8842 | 0 | 0 | 8842 | split |
| 89 | 97 | 0 | 9264 | 0 | 0 | 9264 | split |
| 98 | 105 | 0 | 11548 | 0 | 0 | 11548 | split |
| 106 | 125 | 0 | 12274 | 0 | 0 | 12274 | split |
| 126 | 168 | 0 | 12862 | 0 | 0 | 12862 | split |
| 169 | 192 | 0 | 14162 | 0 | 0 | 14162 | split |
| 193 | 212 | 0 | 14986 | 0 | 0 | 14986 | split |
| 213 | 228 | 0 | 15482 | 0 | 0 | 15482 | split |
| 229 | 229 | 0 | 15488 | 0 | 0 | 15488 | split |
| 230 | 254 | 0 | 15872 | 0 | 0 | 15872 | split |
| 255 | 258 | 3540 | 16336 | 3540 | 3540 | 16336 | split |
| 259 | 271 | 4692 | 16336 | 4692 | 4692 | 16336 | split |
| 272 | 325 | 7552 | 16716 | 7743 | 7552 | 16716 | split |
| 326 | 327 | 9384 | 16868 | 9384 | 9384 | 16868 | split |
| 328 | 367 | 10012 | 16868 | 11641 | 10012 | 16868 | split |
| 368 | 431 | 11328 | 16934 | 13174 | 11328 | 16934 | split |
| 432 | 443 | 16464 | 16464 | 16464 | 14162 | 16980 | whole |
| 444 | 444 | 16467 | 16467 | 16467 | 14162 | 16980 | whole |
| 445 | 601 | 17352 | 17352 | 17352 | 15046 | 16982 | whole |
| 602 | 623 | 19691 | 19691 | 19691 | 16934 | 16994 | whole |
| 624 | 624 | 19692 | 19692 | 19692 | 16934 | 16994 | whole |
| 625 | 725 | 20135 | 20135 | 20135 | 17378 | 16994 | whole |
| 726 | 857 | 21614 | 21614 | 21614 | 18588 | 18628 | whole |
| 858 | 890 | 22398 | 22398 | 22398 | 19266 | 18862 | whole |
| 891 | 968 | 22670 | 22670 | 22670 | 19502 | 18870 | whole |
| 969 | 1021 | 22849 | 22849 | 22849 | 19650 | 18880 | whole |
| 1022 | 1069 | 23012 | 23012 | 23012 | 19808 | 18882 | whole |
| 1070 | 1146 | 23263 | 23263 | 23263 | 20010 | 19598 | whole |
| 1147 | 1152 | 23283 | 23283 | 23283 | 20024 | 19818 | whole |

The rows' `saving` needs no certificate: `GraphRow.check` compares it with the row's own weights (the power inequality and the bands), by `decide +kernel`. The notes' `limit` and `certificate` margins play no role in the Lean statement.

## 5. Assembly

**Definition 5.1 (codes and ranks).** A code is `x = (x_l)_l ∈ Π_l D_l`, with price `c_l(x_l)` and total `totalPrice c x = Σ_l c_l(x_l)`. `emit_ω(x)` is the product mask whose label `l` part is the pair that `x_l` decodes to at the tape of `ω`. Put `r(ω, x) = Σ_p rank D_p(emit_ω(x))`, the sum over the left packs of section 34, Proposition 3.3, if `ω ∈ good` and `x` is valid at the tape of `ω`, and `r(ω, x) = 2^{40}` otherwise.

**Proposition 5.2 (`ProductCover`).** For `ω ∈ good`, every nonzero product-only mask `t` with zero label coefficients equals `emit_ω(x)` for a code `x` of positive total with `r(ω, x) ≤ leftRank(t) + 576`. *Proof.* Lemma 3.6 label by label gives a valid code decoding to `t`; its total is positive since some label pair is nonzero (Section 3.2) and at most `12 · 96 = 1152`, so `x ∈ priceCodes c j` for `j = total − 1`. Validity and `good` give `r(ω, x) = Σ_p rank D_p(t) ≤ leftRank(t) + 576` (section 34, Proposition 3.3). ∎

**Theorem 5.3 (`GraphEstimate`).** For every code `x` with total `T ≥ 1` and the row `g` of `graphRows` containing `T`, `GraphEstimate(mean_ω 2^{−r(ω, x)}, g)` holds.

*Proof.* Fix a tape `τ`. If `τ` is not in the tape part of `good`, or `x` is not valid at `τ`, then `2^{−r} = 2^{−2^{40}}` for all pairs. Otherwise `1_good 2^{−r} ≤ 2^{−Σ_p rank D_p(emit(x))}` pointwise (on bad pairs `2^{−2^{40}}` is below any `2^{−rank}`), and the right side has, by independence of the pairs across packs and from the tape (Import I2), the conditional mean `Π_p E[2^{−rank D_p} | τ]`. A submatrix has rank at most the whole, so `E[2^{−rank D_p}] ≤ E[2^{−rank D_p|_S}]` for the restricted slots `S`.

Order the labels by decreasing index `i_1 ≥ … ≥ i_12` (labels of index 0 last). For one parity `P` of one cube of `2^n` packs on one slot set, section 34, Proposition 7.3 gives `mean_p E[2^{−rank D_p}] ≤ 1 − 2(511/512) A_P / 2^n` with `A_P = Σ_k (w_n(k) − w_n(k−1)) p_{k,P}` for any fixed order of the labels, `p_{k,P}` the hit probability of the `k`-th label's graph at parity `P`; AM-GM over the `2^n` packs bounds their product by this mean to the power `2^n`. For the two parities, `(1 − c A_odd)(1 − c A_even) ≤ (1 − c (A_odd + A_even)/2)^2` (AM-GM; both factors are nonnegative, being bounds on nonnegative means), and with the same order at both parities `(A_odd + A_even)/2 = Σ_k (w_n(k) − w_n(k−1)) (p_{k,odd} + p_{k,even})/2 ≥ Σ_k (w_n(k) − w_n(k−1)) table[i_k]/2^{20}` by Theorem 3.7 and `w_n(k) ≥ w_n(k−1)`. The last sum is at least `min_weights(table, w_n)[T]` (Lemma 4.1). Two ways to cover the left:

- *Whole.* One cube of `2^16` packs per parity over `L_0 ∪ L_1` (bits `P_1, …, P_16`), restricted slots, `w_16`: `E[2^{−r} | τ] ≤ signFactor(wide[T])^{131072}` (Lemma 4.2).
- *Split.* `L_0` with the restricted slots and `L_1` with all sixteen, each `2^15` packs per parity, `w_15`: `E[2^{−r} | τ] ≤ signFactor(2 first[T])^{65536} · signFactor(2 second[T])^{65536}`.

`signFactor` is decreasing and nonnegative on the weights that occur (`511 · 23421 < 2^24`), so Theorem 4.3 bounds both by `signFactor(g.first)^{131072}` (whole, `g.first = g.second`) or `signFactor(g.first)^{65536} signFactor(g.second)^{65536}` (split). The invalid case `2^{−2^{40}}` is below these bounds (each factor exceeds `1/4`). Averaging over tapes keeps the bound. `GraphEstimate` follows with constant factors `f_i = signFactor(g.first)` and `h_i = signFactor(g.second)`, for which `SignMean` holds with equality. ∎

**Corollary 5.4.** `graphClasses p hc hl r hr` of `GraphMoment.lean` is defined with `D_l` of Definition 3.3, `c` of Theorem 3.4, `r` of Definition 5.1 and `hr` from Theorem 5.3, and `earlierCount_of_tests` receives `ProductCover` from Proposition 5.2 on `good` with `emit_ω` of Definition 5.1. With section 34, Theorem E for `EndpointTests`, the hypothesis `hc` of `tv_certificate_tests` holds, and section 21, Theorem 6.1 gives `E[1_good Σ_{t≠0} 2^{−r(t)}] < 2^-375` and `2^-181` in distance, unchanged.

## 6. Exceptions and numbers

**Public tests used.** Only those of section 34, 6.2 and section 20: `position_check` (128 independent position weights per label, for section 34, Lemma 7.2) and the old-point products on windows of seven coordinates in `short_ranks` (for the envelope at support one, Proposition 7.3). No new test.

**Untested exceptions.** Those of section 34, 6.2 that H-prod uses: the old pack weight envelopes on the three cubes (`2^-144.35`), the edge field test's segment draws (`2^-151.42`), and the coupling of the old pack ratios (inside `2^-171.98`). New here: `r^0_1 = 1`, probability `2^-192`. The cleanest place for it is section 21, Definition 3.3, which then has `12·39 + 4` conditions and still `Pr[τ ∉ N] ≤ 944/q < 2^-182`. The total of section 34, 6.2 stays `2^-139.52`; `rare` of section 21, Remark 8.1 and the per-list algebra charge are unchanged.

**Interface remark.** Section 34, Proposition 7.3 uses the old pack ratios `r^l_k/(1 + r^l_k)` of bits `P_1, …, P_16` and the nonzero constants `eq(r^l_{17,18}, ·)` for every label; for `l = 0` these are coordinates of `τ_pack`, which `N` does not constrain. They are covered by the allowance `(2^20 + 2^14)/(q − 2)` of section 34's `endpoint_ranks.py` (at most `12 · 18 · 2` excluded values are needed), so nothing changes, but section 34 should say so.

| quantity | value |
| --- | --- |
| `profiles(n)` vs all graphs | equal for `n ≤ 8` (exhaustive), proved for all `n` |
| `miss_bound` vs non-star graphs | bound holds for `n ≤ 8` (exhaustive), sampled `n = 9, 16`, proved |
| ranks of products over `F2` | 31 (all), 24 (restricted), deletions 21 and 30 |
| descriptions per index | at most `2^{64i+3}` (Lean allows `2^{64i+5}`) |
| `hits` | equal to an independent implementation |
| `graphRows` | all 33 rows equal the minima derived from the certificate |
| new untested exception | `2^-192` |
| section 34, 6.2 total | `2^-139.52`, unchanged |
| section 21, Theorem 6.1 | `2^-181`, unchanged |

Run: `cc -O2 -fopenmp -o graph_miss graph_miss.c && python3 -I graph_moment.py --eight` in `paper/scripts` (about 15 seconds on h3, 64 cores; the `n = 8` enumeration takes 12 CPU minutes).

## 7. Edits required elsewhere

**Section 34.**

1. Status and Proposition P: "reduces hypothesis H-prod (its GAP 3) to three finite lemmas" becomes "and, with section 36, proves H-prod"; in Proposition P replace "with the codes equal to the product masks and the rank equal to the uncorrected left rank" by "with the codes the label descriptions of section 36, Definition 3.3, decoded by the tape, and the rank of section 36, Definition 5.1", and "follows from three lemmas ... GAP 3a to 3c below" by "is proved in section 36, Theorem 5.3".
2. Table of Section 0, row `GraphEstimate`: "reduced to GAP 3a to 3c" becomes "proved (section 36)", charge unchanged plus `2^-192` for `r^0_1 = 1` if not placed in section 21.
3. Proposition 7.1: replace by section 36, Definition 5.1 and Proposition 5.2 (codes are descriptions; `r = Σ_p rank D_p(emit_ω(x))` on good `ω` when `x` is valid, `2^40` otherwise). The old statement needs a price that does not depend on the tape, which the even parity does not give.
4. Section 7.3: each of GAP 3a, 3b, 3c is "closed in section 36 (Theorems 2.4 and 2.6; Theorems 3.4 and 3.7; Theorem 4.3)".
5. Section 6.2: state that the ratio coupling allowance covers every old pack coordinate of the left for all twelve labels, `τ_pack` included.
6. Open gaps, item 1: closed by section 36.

**Section 21.**

1. Definition 3.3: add `r^0_1 ≠ 1`: "These are `12·39 + 4 = 472` conditions ... `Pr[τ ∉ N] ≤ 944/q < 2^-182`."
2. H-prod: "*Proved in sections 34 (Section 7) and 36 (Theorem G) on `good`, with codes that the tape decodes.*" Open gap 3: closed.

**Main file.** Gap register, H-prod: "Proved in section 36 (not yet reviewed): extremal miss counts by shifting, label prices with descriptions as codes, rows equal to the certificate's minima. One new tape condition `r^0_1 ≠ 1` (`2^-192`)."

**Lean.** No constant changes: `graphRows`, `signNumerator`, `productPrice`, `productSaving`, `rankBands` stay. The instantiation takes `D l` the descriptions of index at most 96 (Definition 3.3), `c` their price index, `emit` the tape's decoding (already allowed by `ProductCover`) and `ProductClasses.rank` as in Definition 5.1. Docstrings may cite this section: `GraphTable.lean` ("Sufficient sign weights obtained from the price ranges in `doc/zk/recursion/shared.py`": add "equal to the minima over each interval, `doc/zk/recursion/paper/36-graph-moment.md`, Theorem 4.3"), `GraphPrices.lean` ("at most 32 counting methods": the proof uses 24), `GraphMoment.lean` (module docstring: the product and mean estimates are proved in section 36, Theorem 5.3).

## Exports

- **X1 (Theorems 2.4, 2.6).** Extremal miss probabilities of four-colorings of graphs, and the centre and matching bound.
- **X2 (Lemma 3.1).** The four rank facts of the embedding products over `F2`.
- **X3 (Theorems 3.4, 3.7).** `LabelPrices` for descriptions; the hit table bounds every valid description.
- **X4 (Theorem 4.3).** `graphRows` is implied by the certificate, row by row.
- **X5 (Theorem G).** H-prod on `good`, with `r^0_1 ≠ 1` added.

## Imports

- **I1 (section 34).** Proposition 3.3, Lemma 2.1, Lemma 7.2, Proposition 7.3 with the envelopes of `shared.py` and their exceptions; the placement facts of its Section 1.
- **I2 (section 21).** Lemma 4.5 (`e_i(s) ≠ 0`), Lemma 4.2 (polar forms), Definition 3.3.
- **I3 (native layer).** Tape coordinates independent uniform; analysis pairs independent across calls and of the tape.

## Open gaps

None in the three items. Routine: the rank facts of Lemma 3.1 and the tables of Sections 3 and 4 are Python computations without a kernel check; they are small (a 120-vector elimination over `F2`, a table of 97 entries, 33 rows) and could be moved into Lean as `decide` checks if wanted.

## Differences from the notes

- **Shifting written out.** `graph-count.md` asserts the palette comparison; Lemma 2.2 covers both cases with and without the edge `{a, b}` and the forced full palette in the incomparable case, and Lemma 2.3 proves that the stable graphs are threshold graphs.
- **Codes are descriptions.** `shared.md` prices a label by the smaller of its two parity prices and counts masks. The even parity's graph depends on the tape, so that price is not a fixed function of the mask; Section 3.4 makes the codes tape-independent descriptions decoded by the tape, which `Earlier.lean` already allows.
- **A tape condition.** Decoding an even description needs `1 + r^0_1 ≠ 0`; the notes use it implicitly.
- **Methods counted.** `shared.md` says "fewer than 32 methods"; the count is two parities, two endpoint flags and six families, 24, and the exact per-index count is below `2^{64i+3}`.
- **Rows derived.** The notes print margins but never relate `graphRows` to the certificate; every row equals the minimum of the derived weights over its interval.
