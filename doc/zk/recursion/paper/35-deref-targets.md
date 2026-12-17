# 35. Dereference targets, locals and pointers of the order pairs (closing GAP 32.1)

**Status: consolidated draft, not yet independently reviewed.** This section proves import I-H2 of [section 32](32-order-bits.md), which GAP 32.1 left as an interface claim checked "by inspection" in [section 30](30-tables-openings.md) Proposition 13.2(a). Tags as in sections 30 and 32: **[P]** complete here, **[C]** complete modulo a named import. Placement facts are recomputed by [`scripts/deref_targets.py`](scripts/deref_targets.py) from the prototype's placement rules and the verifier's stacking rules (`python3 -I deref_targets.py` on h3, all checks pass). Numbers such as `2.4`, `3.8`, `10.4` without a prefix refer to section 30, `32.x` to section 32.

## 1. Result

1. **GAP 32.1 is closed with no change of the verifier, the proof bytes, the program or the hint law.** The exact statement of I-H2 is Corollary 35.14. It adds one public tape test, of failure `3842/q < 2^-180.09` (Definition 35.7), and makes explicit one replacement step that section 30 uses implicitly, of charge below `15·2^-11243` (Lemma 35.8). Everything else is exact or already charged in section 30.
2. **Where an order bit enters outside the hash sectors** (Lemma 35.2): the pointer column and the pointer cells; the target leaves of the two `DEREF` rows (address and word swap, counts do not); the local column, the local leaves and the local cells, whose words swap whenever the two target words differ, which is always the case in the current placement. Section 30 Lemma 8.2 omits the target leaves and the memory side of the pointer and local cells, and section 40's interface T6 omits the locals; no bound changes.
3. **No per-pair mask is needed, and none exists.** A pair's two target leaves are never alone in a product that reaches the transcript. Below size `2^20` the products of the last table sector reach the transcript only inside the weighted sums `F_s`, which section 30 masks additively from the multiplication table. At size `2^20` the target flush has two entries `T_0, T_1` per side, and each contains complete reserved `DEREF` groups (rows `0..255` and `2^20-256..2^20-1` in `T_0`, thirteen groups in `T_1`), whose four shifted products are independent uniform multipliers (Lemma 35.8). The same holds for the local entries `H_0, H_1`. The pointer entries `Q_0, Q_1` need no mask, since Lemma 32.20 allows them any law.
4. **The targets are vertices of the graph of Proposition 10.6, completed at the top.** At the level where section 30 finally applies Lemma 3.8 (memory quarters of size `M`, last-sector entries of size `M/4`), the eight entries `T_h^σ, H_h^σ` are vertices, each joined to the memory quarter `[0, M)` of sector 0 by the edges of the reserved groups of its half (Proposition 35.9). So after `H_2` every product of the last table sector in the transcript is fresh, and the memory products depend on the order bits only through the hash-sector products, by the one balance.
5. **Order of replacement.** Section 30's order with `H_2` refined (Definition 35.11) and the last two steps swapped as section 00 requires: `H_4` the quadratic coordinates (section 21), `H_5` the linear readings (section 20). Every masking of this section belongs to `H_1` or `H_2`. Proposition 35.12 lists, for every source of randomness used, what it still occurs in when it is used: no step conditions on data carrying the same randomness.

## 2. The objects

All facts below are read off `doc/zk/recursion/prototype/src/wide.rs` (`Advice::order`, `Reads::new`, `Reads::push`, `Calls::interval`, `Large::randomize`), `memory.rs`, `plan/joint.rs`, and the verifier's `crates/verifier/src/layout.rs` (`flushes_deref`, `Flushes::counted`, `Flushes::memory`) and `bus.rs`.

**Definition 35.1 (order pairs, auxiliary pairs, reserved groups).**

1. A *call-order pair* `π = (i, c)` is an even call pair `(2i, 2i+1)` of the `KECCAK` table and an access column `c ∈ {0,…,29} \ {13,…,16}` with bit `c` of `swaps[i]` set (`Plan::joint`; 584768 pairs). Its *targets* are the cells `a_0, a_1` that column `c` of calls `2i` and `2i+1` accesses (`target` in `wide.rs`: input cell `c` if `c < 13`, output cell `c - 17` if `c ≥ 17`). `Advice::order` allocates two pointer cells `p_B, p_A` (`Kind::Supplied`) and two local cells `ℓ_B, ℓ_A` (`Kind::Computed`) and emits `DEREF p_B 0 ℓ_B` (the *before* row, before the two calls in program order) and `DEREF p_A 0 ℓ_A` (the *after* row, after them), both in cell mode. With the fair bit `o`, `Large::randomize` writes `g^(a_o)` into `p_B` and `g^(a_(1-o))` into `p_A`. Write `w_0, w_1` for the words of `a_0, a_1`.
2. An *auxiliary pair* `k < 512` is the pair of `DEREF` rows `256+2k, 257+2k` reading two fresh zero targets `t_0 ≠ t_1` (`Kind::Supplied`, value `0`), with pointer cells and local cells as above, the pointers holding `g^(t_o)` and `g^(t_(1-o))` (`Reads::new`).
3. A *reserved group* `G_k`, `k < 15`, is the aligned block of `DEREF` rows `256 b_k + j`, `j < 256`, with `b_k` the fifteen block indices of `Reads::new`. Row `j` reads, through a pointer holding the public value `g^(τ_k + j)` with `τ_k = ALIGNED + 256(3+2k)`, the target cell `τ_k + j`, which holds a word `X_(k,j)` of `Kind::Uniform(3)`, and its local cell `τ_k + 256 + j` (`Kind::Computed`), which therefore holds `X_(k,j)`.

`DEREF` semantics (section 40, 4.0): the row checks `m[ptr·g^(o2)] = m[o3]` with `o2 = 0`, so the local cell holds the target's word. In `flushes_deref` a row makes three memory accesses: the pointer `(fp·o1, cnt_ptr, (ptr,0,0))`, the target `(ptr·o2, cnt_target, store)` and the local `(fp·o3, cnt_local, v3)`, with `store = (1+f_pc+f_fp)·v3 + f_pc g² pc + f_fp fp` limbwise; the offset columns hold powers `g^offset`. Each access `(addr, cnt, val)` pulls the leaf `β + Σ_l α_l t_l` of the tuple `(SEP_MEM, addr, cnt, val)` and pushes the same tuple with `g·cnt` (`Flushes::counted`). Memory contributes for each cell `x` the push leaf of `(SEP_MEM, g^x, 1, m[x])` and the pull leaf of `(SEP_MEM, g^x, c_x, m[x])`, `c_x` its final count (`bus.rs:176-185`).

**Lemma 35.2 [P] (what one order bit changes, complete).** Fix everything but one bit `o`.

1. For a call-order pair, changing `o` changes exactly: (i) the two access counts of column `c` at calls `2i, 2i+1` and the corresponding hash leaves (section 30 Lemma 8.2); (ii) the `ptr` column at the two rows, `(g^(a_o), g^(a_(1-o)))`; (iii) the `v3` columns at the two rows, `(w_o, w_(1-o))`, which change whenever `w_0 ≠ w_1`; (iv) at the two rows, the pointer leaves (value), the target leaves (address and word; the counts are `1 → g` at the before row and `g → g²` at the after row in both orders) and the local leaves (word); (v) the words of the cells `p_B, p_A` (`g^(a_o)`, `g^(a_(1-o))`) and `ℓ_B, ℓ_A` (`w_o`, `w_(1-o)`), hence their memory push and pull leaves and their entries in the memory limb columns. Nothing else changes: the targets' own memory leaves (`(a_e, 1, w_e)` and `(a_e, g², w_e)`), all `DEREF` counts, all final counters, the addresses of all pointer and local cells, and the bytecode are the same in both orders.
2. For an auxiliary pair, changing `o` changes exactly the `ptr` column at its two rows, the pointer leaves, the addresses of the two target leaves (word `0`, counts `1 → g` in both orders), and the words of its two pointer cells. Its locals hold `0` in both orders.
3. The `DEREF` bus forms are affine in `(ptr, v3_0, v3_1, v3_2)` with public coefficients at every point of the cube and at every interpolated point. So every linear reading of the `DEREF` table (share, running values, terminal values, leaf sums) is, given the cells, an affine function of the bits, and `DEREF` contributes no private term to any quadratic coefficient `Q_j`.

*Proof.* (1) Each pointer and local cell is used by exactly one row: `Memory::run` allocates and marks it, and no other instruction names it. Each target is accessed exactly by its hash row and one `DEREF` row; the row reading it before the calls sees count `1` and the row after sees `g`, whichever cell it is, and both targets end at `g²`. The target address of the before row is `ptr·o2 = ptr = g^(a_o)` since the `o2` column holds `g^0 = 1`, and the local copies the word read. These are all the instructions and memory cells touching `a_0, a_1, p_B, p_A, ℓ_B, ℓ_A`, so the list is exhaustive. (2) Each zero target is read once, at count `1`, by whichever row points at it; both hold `0`. (3) In every `DEREF` row of the program `fp = 1` (Lemma 4.10), `o2 = 0` and `f_pc = f_fp = 0`: `deref` in `wide.rs` builds only cell-mode rows with `o2: 0`, fillers and reserved rows included. The columns `fp`, `o2`, `f_pc`, `f_fp` are constant on the cube, so their multilinear extensions are constants, and the products `prod(fp,o1)`, `prod(ptr,o2)`, `prod(fp,o3)`, `prod(f_pc,·)`, `prod(f_fp,·)` of `flushes_deref` are affine in the other columns. `DEREF` has no constraints. ∎

## 3. Placement facts

**Lemma 35.3 [P, computed] (where the bit-dependent data sit).** `deref_targets.py` reproduces `Plan::joint`'s `swaps`, `Reads::new`, the program order of `Calls::interval` with `Reads::push`, the bus layout and the column stack, and checks:

1. *`DEREF` table.* It has `2^21` rows: the fifteen reserved groups at blocks `0, 4095, 4096, 4097, 4099, 4103, 4111, 4127, 4159, 4223, 4351, 4607, 5119, 6143, 8191`, each an aligned block of 256 rows holding exactly its group's reads; the 1024 auxiliary rows `256..1279`; the `2·584768` call-order rows in `[1280, 1173375]`; and `922752` fillers. No call-order row is a reserved row. The two rows of a pair are at most 271 apart and never in different halves. The half `[0, 2^20)` holds the groups at blocks `0` and `4095` and `1047040` call-order rows; the half `[2^20, 2^21)` holds the other thirteen groups and `122496` call-order rows.
2. *Bus.* In each of the push and pull trees the last table sector is sector 17, and its sixteen entries of size `2^20 = M/4` are `State, State, Code, Code | Q_0, Q_1, T_0, T_1 | H_0, H_1, State', Code' | A, B, C, D`, where `Q_h, T_h, H_h` are the halves `h ∈ {0,1}` (rows `[h 2^20, (h+1) 2^20)`) of the `DEREF` pointer, target and local flushes, `A, B, C` the multiplication operand and result flushes, and `D` the rest. Memory occupies sectors 0 to 7 and the `KECCAK` flushes sectors 9 to 16; no `KECCAK` or memory block lies in sector 17.
3. *Stack.* The `DEREF` columns are `pc, fp` at offsets `3M, 3.5M` of lane 57; `o1, o2, o3, f_pc, f_fp, ptr, v3_0, v3_1` at offsets `0, 0.5M, …, 3.5M` of lane 58; `v3_2, cnt_ptr, cnt_target, cnt_local, cnt_bc` at offsets `0, …, 2M` of lane 59, followed by multiplication columns from `2.5M`. Row `r` of a column sits at the column's offset plus `r`.
4. *Memory.* The reserved targets of `G_k` fill the aligned block `τ_k + [0, 256)` and its locals the block `τ_k + 256 + [0, 256)`, blocks `3, 5, …, 31` and `4, 6, …, 32` from `ALIGNED = M/4 + M/8`, all inside the quarter `[0, M)` of memory sector 0, disjoint from the child region and from every graph group. Every quarter of memory sectors 0, 1, 2 contains a graph group of `memory.rs`. The pointer and local cells of all order and auxiliary pairs, and all call cells, lie in sectors 0, 1, 2 (`Memory::slots` has length `3L`), in cells that `Memory::mark` found free: never a reserved block, a cell read by the multiplication graph, an unused graph cell, the half block `640..767` of Proposition 10.3, or a prefix `[vL, vL + 2^20)`, `v = 1, 2`.

*Proof.* Items 1 to 3 are the script's checks, which also reproduce the counts `ROWS` of `wide.rs` and `bus_layout`, `stack` of the verifier. Item 4: `Memory::new` marks the `ALIGNED` blocks, the prefixes and the whole multiplication graph (including `640..767` and eight unused cells per block) before any call of `run`, and `mark` asserts that no cell is assigned twice. ∎

## 4. Inventory

**Proposition 35.4 [P] (every transcript item that sees Lemma 35.2's data outside the hash sectors).** By section 30 Proposition 4.2, Corollary 7.3 and Lemma 9.2, the algebraic transcript is a function of the tape and of: the bus data (for every tree, sector and size `s < L/4` the four `F_s`, all products of size at least `L/4`, the free values of Lemma 7.2); the memory claims; the table shares, the running values `T_j`, the quadratic coefficients `Q_j` and the 204 terminal values; the Keccak boundary and reduction; the eleven lane scalars, `G` and `v_ood`; the 57 opened level-0 rows. Of these, the data of Lemma 35.2 items 1(ii) to 1(v) and 2 enter exactly the following, and no other:

| # | Item | Enters through |
| --- | --- | --- |
| R1 | sector 17: `F_1` (four residues per side, push minus pull public), `F_s` for `s = 4,…,2^18`, the eight sums at `s = 2^20`, the size-`2^22` products | pointer, target, local leaves |
| R2 | memory sectors 0, 1, 2: `F_1`, `F_s` for `4 ≤ s ≤ 2^20`, the four quarter products | memory leaves of pointer and local cells |
| R3 | the free values of Lemma 7.2 at every step | all leaves, additively |
| R4 | the `DEREF` share and `T_1,…,T_20`; `T_21` only through the shares | `ptr`, `v3` |
| R5 | the terminal values of `ptr, v3_0, v3_1, v3_2` at `χ` | `ptr`, `v3` |
| R6 | the opened symbols of lanes 58 and 59 | `ptr`, `v3` |
| R7 | the opened symbols of the memory limb lanes `16+v, 24+v, 32+v`, `v = 0, 1, 2` | pointer and local words |
| R8 | the memory claims `m_0, m_1, m_2` at `ζ[0..27]` | pointer and local words |
| R9 | `v_ood`, `G`, the eleven lane scalars and everything WHIR computes from `G` | all committed words |

The count tree, the bytecode, the `Q_j`, the Keccak reduction, the ring switch and the `KECCAK` table's own columns do not see them.

*Proof.* Bus: the pointer, target and local leaves are in the `DEREF` flushes, in sector 17 (Lemma 35.3(2)); the memory leaves of the cells of Lemma 35.2 1(v) and 2 lie in the memory sector of the cell, 0, 1 or 2 (Lemma 35.3(4)). The `DEREF` count columns are unchanged (Lemma 35.2), so the count tree is too. Table sumcheck: `DEREF` has height 21, so its form enters the cofactor `G_j` for `j ≤ 20` and the term `c_21` through its share (section 30 Definition 9.1); by Lemma 9.2 the messages are a function of the shares, `T_1,…,T_21` and `Q_j`, and `T_21` is a function of the `KECCAK` cofactor and the shares of the shorter tables. `Q_j`: Lemma 35.2(3). Terminal values: of the fifteen `DEREF` columns only `ptr` and `v3_*` vary. Opened rows: Lemma 35.3(3) and the memory lane assignment of section 30 Definition 2.6. The memory claims, `v_ood`, `G` and the WHIR data are linear in the committed words (Proposition 4.2). ∎

## 5. The masks

### 5.1 Linear readings and opened symbols

**Proposition 35.5 [C] (linear readings; imports section 30 Propositions 10.3, 10.4, 11.3).** On a tape passing section 30 Definition 6.1, at every eligible list, items R3 to R9 and the `F_1` parts of R1 and R2 are replaced, conditionally on every word and bit not used as a mask, by their comparison law (uniform with the stated linear determinations), in these steps:

| Item | Mask | Step |
| --- | --- | --- |
| R3, R9, the two free coordinates of R8 | passive words of sectors 3 to 7 and the prefixes of sectors 1, 2 | `H_1` (Proposition 11.3) |
| R7 and R2's `F_1` for `v = 1, 2` | the prefix `[vL, vL+2^20)` | `H_1` (Proposition 11.3, Proposition 7.4) |
| R7 and R2's `F_1` for `v = 0` (with the passive sectors this fixes R8's fingerprint `a(M)`) | the unused half block `640..767` of sector 0 | `H_2.b` (Proposition 10.3) |
| R1's `F_1`, R4, R5 for `v3`, R6 | the words `X_(k,j)` of the reserved groups | `H_2.c` (Proposition 10.4) |
| R5 for `ptr` | the auxiliary bits | `H_2.g` (Lemma 35.10) |

In every query range the masks are visible wherever the masked data are:

| Lane | Bit-dependent entries | Visible at `x_t` | Mask entries | Visible at `x_t` | Rank |
| --- | --- | --- | --- | --- | --- |
| 58 | `ptr`, `v3_0`, `v3_1` of rows `256..1173375`, at offsets `2.5M + r`, `3M + r`, `3.5M + r` | iff `x_t ≥ 2^23` | `v3_0, v3_1` of `G_0` (rows `0..255`), at `3M + j`, `3.5M + j` | iff `x_t ≥ 2^23` | `K`-rank `#{t : x_t ≥ 2^23}` |
| 59 | `v3_2` of rows `1280..1173375`, at offset `r` | iff `r < 2^(ℓ_t+1)` | `v3_2` of `G_0`, at `j < 256` | always | `K`-rank 57 |
| `16, 24, 32` (sector 0) | words of pointer and local cells, at their offsets | iff offset `< 2^(ℓ_t+1)` | cells `640..767` | always | `K`-rank 57 per limb |
| `17, 18, 25, 26, 33, 34` (sectors 1, 2) | same | same | prefix entries below `2^18` | always | `K`-rank 57 per limb |

On the low route (`x_t < 2^20`) lane 58's upper half is invisible at every query and carries no private data there.

*Proof.* Each listed reading is, given everything but the mask words, the sum of a fixed vector, which contains every contribution of Lemma 35.2, and a `K`- or `E`-linear image of the mask words. The cited propositions prove that the image is onto, jointly for all readings of the step, and compare conditionally on all other words and bits, so the fixed vector is absorbed whatever its value. Visibility is Lemma 2.4: an entry at lane offset `c` is visible at `x_t` iff `c < 2^(ℓ_t+1)`; every offset in `[2^23, 2^24)` gives the condition `ℓ_t ≥ 23`, so in lane 58 masks and masked data have identical visibility. Rank: `φ_(c_0 + j) = φ_(c_0) φ_j` for `j < 256` and `c_0 ∈ {0, 3M, 3.5M}` (disjoint bits), with `φ_(c_0)(x_t) ≠ 0` at the visible queries, and Lemma 2.5(a) on 57 consecutive positions; for memory the same with `c_0 = 640` and `c_0 = 0` (section 30 Propositions 10.3 and 12.3). The joint rank of Proposition 10.4, its 132-row list per local limb with the witness on the 75 designated sites, is imported as section 30 states it. ∎

### 5.2 The four shifted products of a reserved group

**Definition 35.6 (shifts).** For row `j` of group `G_k` write `F_j = β + α_0 SEP_MEM + α_1 g^(τ_k+j) + α_2 + a(X_(k,j))` for its target pull leaf, with `a(X) = α_3 X_0 + α_4 X_1 + α_5 X_2`. The row's four distinct leaf values are `F_j` (target pull, equal to the target cell's memory push leaf), `F_j + d` (target push, equal to its memory pull leaf), `F_j + u_j` (local pull, equal to the local cell's memory push leaf) and `F_j + u_j + d` (local push, equal to its memory pull leaf), with `d = α_2 (1+g)` and `u_j = α_1 (g^(τ_k+j) + g^(τ_k+256+j))`. The group's *four products* are `w_1 = Π_j F_j`, `w_2 = Π_j (F_j + d)`, `w_3 = Π_j (F_j + u_j)`, `w_4 = Π_j (F_j + u_j + d)`, zero factors replaced by one (Lemma 3.10).

**Definition 35.7 (the shift test `T_sh`).** `α_2 ≠ 0`, `α_1 ≠ 0`, and `u_j ≠ d` for each of the 3840 reserved rows. These make the four shifts `0, d, u_j, u_j + d` distinct. On the independent tape `T_sh` fails with probability at most `(2 + 3840)/q < 2^-180.09`: `α_1, α_2` are independent uniform, the two addresses of a row differ and `g` has order `2^64 - 1`, so given `α_2` each equation `u_j = d` fixes `α_1`. It is a predicate of the tape alone. Section 30 Proposition 10.4 uses this fact ("four distinct public shifts") without listing it in Definition 6.1.

**Lemma 35.8 [C] (four products; imports the four-factor estimate of section 30 Proposition 10.4).** On a tape where `α_3, α_4, α_5` are `K`-independent (`T_mem`) and `T_sh` passes, the four products of one group are within `2^-11243` of four independent uniform elements of `E*`, conditionally on every datum that does not depend on the words `X_(k,·)`. Distinct groups are independent of each other and of every other word, bit and cell.

*Proof.* `X_(k,j)` has three uniform limbs (`Uniform(3)`), so `F_j` is uniform on `E` and independent across `j`. For a nontrivial character `χ = (χ_1,…,χ_4)` of `(E*)^4`, independence over rows gives `𝔼 χ(w_1,…,w_4) = Π_j 𝔼 Π_i χ_i(F_j + s_i)` with the shifts `s = (0, d, u_j, u_j + d)`, distinct under `T_sh`. Proposition 10.4 bounds each factor by `6 q^(-1/4)` in modulus (its estimate allows any additive twist, here the trivial one; Weil's bound for a polynomial with four distinct roots gives the stronger `(3√q + 4)/q`). Lemma 3.1 on `(E*)^4` gives distance at most `(1/2)(q^4 (6q^(-1/4))^512)^(1/2) < 2^-11243.2` (`deref_targets.py`). The leaves of row `j` involve no other randomness, and distinct groups use distinct words. ∎

### 5.3 The products of the last table sector

**Proposition 35.9 [C] (the targets and locals are vertices with their own multipliers; imports section 30 Proposition 10.6 and Lemma 3.8).** After the step of Lemma 35.8 and section 30's steps through Proposition 10.6, the products that remain in the hybrid are: the four quarter products of each memory sector `v ∈ {0,1,2}` on each side, the sixteen entries of size `M/4` of sector 17 on each side, and the quarter products of the other sectors. Take the bipartite multigraph of Proposition 10.6 at this level and add, for each reserved group `G_k` in half `h` (`h = 0` for blocks `0, 4095`, `h = 1` otherwise), four edges with the weights `w_1, …, w_4` of Definition 35.6:

`(Mem_0^push, T_h^pull)`, `(T_h^push, Mem_0^pull)`, `(Mem_0^push, H_h^pull)`, `(H_h^push, Mem_0^pull)`,

where `Mem_0^σ` is the product of the quarter `[0, M)` of memory sector 0 on side `σ`. Then:

1. Each entry `T_h^σ`, `H_h^σ` equals `c · Π w`, where `c` is the product of its other leaves (call-order targets or locals, auxiliary targets, fillers, all fixed nonzero factors given the cells and bits) and `Π w` is the product of the corresponding weight over the groups of half `h`, of which there is at least one (Lemma 35.3(1)). No other entry of sector 17 contains these weights.
2. Conditionally on all cells, all bits, the pointer entries `Q_h^σ`, the quarter products outside sectors 0, 1, 2, 17 and all fixed factors, the products of the vertices of the completed graph are uniform on the coset of the one balance. Hence the eight values `T_0^σ, T_1^σ, H_0^σ, H_1^σ` (`σ ∈ {push, pull}`), together with the multiplication entries of Proposition 10.6, are independent uniform on `E*`, independent of `Q`, of the pointer terminal, of the cells and of the bits; and, given all other data, the twenty-four memory quarter products of sectors 0, 1, 2 are uniform on the coset `{Π_push Mem / Π_pull Mem = ρ}`, where `ρ` is the pull-over-push ratio of the quarter products of all other sectors (3 to 16 and 17).
3. Once the variable quarter products of sector 17 are fresh (after `H_2.f`), `ρ` depends on the cells and the bits only through the quarter products of the `KECCAK` sectors 9 to 16.

*Proof.* (1) By Lemma 35.3(1) each group is an aligned block of 256 rows inside one half, so its target and local pull and push leaves are exactly the factors `w_1, …, w_4` inside `T_h^pull, T_h^push, H_h^pull, H_h^push`. By Lemma 35.3(4) the group's target and local cells form two aligned blocks inside `[0, M)` of sector 0, so `w_1, w_3` are factors of `Mem_0^push` and `w_2, w_4` of `Mem_0^pull` (Definition 35.6). Every other leaf of these entries belongs to a row of Definition 35.1 items 1, 2 or to a filler. (2) Each added edge joins a push-tree vertex and a pull-tree vertex. `Mem_0^push` and `Mem_0^pull` belong to the connected graph of Proposition 10.6 (every quarter of sectors 0 to 2 holds a graph group, Lemma 35.3(4)), so the completed graph is connected. Its weights are independent uniform on `E*`: the added ones by Lemma 35.8, the others by section 30. Lemma 3.8 with the fixed factors gives the uniform law on the translate `c·H`. A coset of a subgroup defined by one equation projects onto any proper subset of coordinates uniformly, and conditioning on some coordinates leaves the others uniform on a coset of the same form; since the bus balances in every honest run (and under the zero convention, Lemma 3.10), the coset of the memory quarters given everything else is the one displayed. (3) After `H_2.f` the variable quarter products of sector 17 are fresh (Theorem 35.13), those of sectors 3 to 7 are fresh after `H_1`, and those of sector 8 are public. ∎

*Remark (what the balance carries).* For one call-order pair, write `Φ` for the target cell's leaf without its count term. The fixed factors of the graph contain, from this cell, the `DEREF` target leaves and the cell's memory leaves; their push-over-pull ratio is `(Φ+t_1)/(Φ+t_2)` if the cell is read before the calls and `(Φ+t_0)/(Φ+t_1)` if after, and this is exactly the pull-over-push ratio of the cell's hash leaves. So the coset of the memory products carries the hash products and nothing else of the pair. This is the precise form of "target product times hash product is fixed" (section 30 Lemma 8.3): it is harmless because after `H_2` the target side is fresh and only the hash side remains, which section 32 retains.

**Lemma 35.10 [P] (the pointer terminal).** On `T_ptr`, after `H_2.f`, the pointer terminal `τ_ptr = Σ_r e(χ[0..21], r) ptr(r)` is uniform on `E` and independent of every other datum of the hybrid.

*Proof.* `τ_ptr = A_aux o_aux + A_call o_call + c` with `A_aux` the `GF(2)`-linear map of Lemma 32.21(1), onto `E` on `T_ptr`, and `c` public. After `H_2.f` the auxiliary bits occur in no other datum: by Lemma 35.2(2) they occur only in the `ptr` column (lane 58, share, running values, `F_1`: fresh after `H_2.c`), in the pointer and target leaves of rows `256..1279` (sums of sector 17: fresh after `H_2.a, e, f`; the entries `Q_0` and `T_0`: no longer in the hybrid after `H_2.f`, Theorem 35.13) and in the words of their pointer cells (memory data: fresh after `H_1, H_2.b, e`, memory quarters drawn on the coset of Proposition 35.9(2)). The auxiliary bits are uniform and independent of `o_call` and of everything else, so `τ_ptr` is uniform and independent. ∎

## 6. The order of replacement

**Definition 35.11 (refined hybrids).** Section 30 Definition 13.1 with `H_2` split as follows and the last two steps swapped.

1. `H_1` (unused sectors): Proposition 11.3.
2. `H_2` (arithmetic and extra reads), in this order:
   - `H_2.a`: the three low sizes `s = 4, 16, 64` of sector 17 and the active memory sectors (Proposition 10.2), keeping all products of size 256;
   - `H_2.b`: the sector-0 memory readings (Proposition 10.3);
   - `H_2.c`: the `DEREF` readings (Proposition 10.4), keeping the four products of every reserved group;
   - `H_2.c'`: the four products of every reserved group by independent uniform elements of `(E*)^4` (Lemma 35.8);
   - `H_2.d`: the addition, multiplication and jump readings (Proposition 10.5), with section 30's product steps for the copies and the addition group;
   - `H_2.e`: the graph and the heights `256 ≤ s < M/4` in every active sector, in increasing order, conditioning on the parents (Proposition 10.6);
   - `H_2.f`: the eight sums and six roots of sector 17 (Lemma 32.20, its hypotheses supplied by Proposition 35.9(2) and `δ ≤ 3073/q` by Lemma 32.21); the memory quarter products are then drawn from the coset of Proposition 35.9(2), by the same kernel in both hybrids;
   - `H_2.g`: the pointer terminal (Lemma 35.10, exact).
3. `H_3` (order bits): section 30 Proposition 8.7 with section 32.
4. `H_4` (call switches, quadratic coordinates): section 21, conditionally on the linear readings.
5. `H_5` (call switches, linear readings): section 20. `H_5` is the comparison law `L`.

**Proposition 35.12 [P] (no step conditions on data still carrying its randomness).** For each source of randomness that a step of `H_1` or `H_2` uses for the data of this section, the data in which it still occurs at that moment are the data the step replaces and data the step keeps jointly with them; every other occurrence was replaced earlier.

| Randomness | Used in | Still occurs, at that moment, in |
| --- | --- | --- |
| passive words, prefixes of sectors 1, 2 | `H_1` | passive data only (Definition 11.1); the comparison holds for every value of all other data |
| words `640..767` of sector 0 | `H_2.b` | sector-0 readings (replaced) and sector-0 products of size at least 256 (kept; the cells are never accessed, so their leaves are equal on both sides and form one graph edge) |
| words `X_(k,j)` | `H_2.c` | `DEREF` readings R1's `F_1`, R4 to R6 (replaced); the four products (kept). Their sector-0 readings are fresh after `H_2.b`, `G`, `v_ood` and the memory claims after `H_1`, all sums of size below 256 after `H_2.a` |
| the four products `w_1, …, w_4` | `H_2.c'`, then as edges in `H_2.f` | only as factors of products of size at least 256; `H_2.e` conditions on them and does not use them |
| multiplication words, graph edges | `H_2.a, d, e, f` | section 30 |
| auxiliary bits | `H_2.f` (collision bound), `H_2.g` | `Q`, the fixed factor of `T_0`, and the pointer terminal (conditioned on in `H_2.f`, used in `H_2.g`) |
| call-order bits, call cells | no step of `H_1, H_2` | conditioned on throughout; every bound of `H_1, H_2` holds for every value of them |

*Proof.* Rows one, two and five are section 30's statements. Row three: by Lemma 35.3(1) and (4) the words `X_(k,·)` occur only in sector 17's group rows and in the two `ALIGNED` blocks of sector 0, so only in the readings R1 to R9 and in the bus products of those rows and cells; the earlier steps listed replaced every such reading other than R1's `F_1` and R4 to R6, and every sum below size 256. Row four: after `H_2.c` every datum depending on `X_(k,·)` is a function of the products of the two `DEREF` blocks and the two memory blocks of size 256, which are `w_1, …, w_4` (Definition 35.6); `H_2.e` compares the sums `F_s` conditionally on them and uses only multiplication parents. Row six: Lemma 35.2(2) and the proof of Lemma 35.10. Row seven: every step of `H_1, H_2` replaces data conditionally on all bits and cells and bounds the error for every value of them, and none uses a bit of a call-order pair or a call cell as a mask. ∎

## 7. The theorem and the import

**Theorem 35.13 [C] (the order pairs outside the hash sectors).** Fix an eligible list and a tape passing section 30 Definition 6.1 and `T_sh`. In the hybrid `H_2` of Definition 35.11, let `o` be the call-order bits, `ξ` the call cells (every `KECCAK` input and output cell), and `D_K` the *hash-sector data*: (i) the push and pull bus data of sectors 9 to 16 (every `F_s` for `s < L/4` and every quarter product); (ii) the count tree's data on the `KECCAK` count blocks; (iii) the `KECCAK` columns at the queries (lanes 0 to 15 and 49 to 57), their terminal values, the `KECCAK` share and its parts of `T_21, Q_20, Q_21`; (iv) the Keccak boundary and reduction. Then there are a random variable `U`, independent of `(o, ξ)`, and a deterministic map `Φ` such that the `H_2` transcript is `Φ(D_K, U)`, and every item outside `D_K` depends on `D_K` only through the ratio `ρ` of Proposition 35.9. In particular every target, local and pointer product of sector 17 that the transcript contains (the sums `F_s` at every size, the roots, the GKR messages built from them) and every opened symbol of lanes 57 to 59 and of the memory lanes is independent of `o` and `ξ`.

*Proof.* By Proposition 35.4 the data of Lemma 35.2 outside `D_K` enter exactly R1 to R9. Proposition 35.5 replaces R3 to R9 and the `F_1` parts by fresh values in `H_1` and `H_2.b, c, g`. The steps `H_2.a` and `H_2.e` replace the sums `F_s`, `4 ≤ s < M/4`, of sector 17 and of memory sectors 0 to 2 by fresh values given the parents, for every value of the other data, so the leaves of Lemma 35.2 inside these intervals enter only as fixed terms. `H_2.f` replaces the eight sums of sector 17 by fresh values given the roots, under the hypotheses supplied by Proposition 35.9(2): the eight entries `T, H` independent uniform, independent of `Q` and across sides. The roots `Q_0 Q_1 T_0 T_1`, `H_0 H_1 · State' · Code'` and `ABCD` are then independent uniform and independent of `Q`, so after `H_2.f` no datum depends on `Q`, on `T_h`, on `H_h` or on any fixed factor of them. The memory quarters are drawn from the coset of `ρ`, which Proposition 35.9(3) describes. `H_2.g` makes the pointer terminal fresh. Collect the fresh values and the randomness of the coset draw in `U`. Section 30's steps for the other tables do not involve `o` or `ξ`: the call cells and order rows are touched only by `KECCAK` and `DEREF` rows (Lemma 35.2(1)). ∎

**Corollary 35.14 [C] (import I-H2 of section 32, exact form).** Under the hypotheses of Theorem 35.13, let `S` be one group of order bits of section 32 (the ten blocks of a first selected column, Definition 32.13, or a group of Proposition 32.19). Conditionally on `ξ`, the tape and the bits outside `S`, the `H_2` transcript depends on `o_S` only through the group's retained data: its block product pairs, the weighted sums of its sector, and its affine count data (lane symbols at the visible queries, terminal, residue sums). The charge is the `H_1 → H_2` charge of section 30 Proposition 14.1 plus `15·2^-11243 < 2^-11239` (Lemma 35.8), still below `2^-150`. The rejection grows by `3842/q` (`T_sh`).

*Proof.* By Theorem 35.13 the transcript is `Φ(D_K, U)` with `U` independent of `o` and `ξ`, so it remains to see that `D_K` depends on `o_S`, given `ξ` and the other bits, only through the retained data. By Lemma 35.2(1)(i) the bits change only the counts of the hash accesses at the pair rows. (i) In the hash sectors' push and pull trees a count enters one leaf; the products of intervals of size at least `2^16` are functions of the block product pairs, and the sums `F_s` at `s ≤ 16384` are the sector's sums, retained (Definition 32.13, Proposition 32.19). (ii) The count tree's products of aligned intervals of size at least two are fixed and its leaves enter only its `F_1`, affinely (section 30 Lemma 8.2). (iii) Count columns enter the lane symbols, the terminal and the `KECCAK` forms affinely, the forms having no quadratic count term at the rounds where counts vary (section 30 Propositions 8.6 and 9.3); input lanes and words do not depend on the bits. (iv) The reduction sees only words. ∎

*Hypotheses, collected.* Tests: `T_nz`, `T_mem` (in particular the fingerprint basis), `T_ar` (including the joint rank of Proposition 10.4), `T_ptr`, `T_sh`, and the tests of Proposition 11.3. Placement: Lemma 35.3 (computed). Section 30: Lemmas 3.8, 3.10, Propositions 8.6, 9.3, 10.2, 10.3, 10.4, 10.6, 11.3. Section 32: Lemmas 32.20, 32.21.

## 8. Remarks

*Why the danger named in GAP 32.1 does not arise.* For one pair the `DEREF` target pull product of its two rows is `P_(1-o)` when the hash pull product is `P_o` (Lemma 8.3), so a visible target product of the pair would reveal the hash product. It would be visible only if an interval of sector 17 containing both rows and no independent multiplier had its product in the transcript. Below size `2^20` interval products of sector 17 are in the transcript only inside the sums `F_s`, fresh given the parents; at size `2^20` each target entry contains a complete reserved group. During `H_2` the products of such intervals are conditioned on, never revealed, and every bound holds for each of their values.

*Placement margin.* Lemma 32.20 as stated needs a reserved group in each half of the target and local flushes. The first half has two (blocks `0` and `4095`), the second thirteen.

*Switches and the child.* Sections 5 to 7 never use what the fixed factors are, so the same argument shows that the memory and `DEREF` data of `H_2` do not depend on the switch windows or on the child's memory, which is part of section 30 Proposition 13.3.

## Tests and charges

| Item | Content | Failure or charge | Where |
| --- | --- | --- | --- |
| `T_sh` | `α_1, α_2 ≠ 0` and `u_j ≠ d` on the 3840 reserved rows | `3842/q < 2^-180.09` rejection | new, Definition 35.7 |
| Lemma 35.8 | four products of the 15 reserved groups | `15·2^-11243` distance | new step `H_2.c'` |
| Proposition 35.9 | completed graph | exact | Lemma 3.8 |
| Lemma 35.10 | pointer terminal | exact | `T_ptr` |
| everything else | | already in section 30 Proposition 14.1 and section 32 | |

## Exports

- **X35.1 (to section 32, I-H2).** Corollary 35.14 with Theorem 35.13.
- **X35.2 (to section 30, Definition 13.1 and Proposition 13.2(a)).** Definition 35.11 and Proposition 35.12, replacing "by inspection".
- **X35.3 (to section 30 Proposition 10.7 and section 32 Lemma 32.20).** Proposition 35.9(2): `T_0, T_1, H_0, H_1` independent uniform on each side, independent of `Q` and across sides.
- **X35.4 (to section 32 Lemma 32.21).** Lemma 35.2(2) and Lemma 35.10: at `H_2.f` the auxiliary bits have no retained reading other than the pointer terminal.

## Imports

- **Section 30.** Lemmas 2.4, 2.5, 3.1, 3.8, 3.10; Propositions 4.2, 7.3, 8.6, 9.3, 10.2, 10.3, 10.4 (joint rank and four-factor estimate), 10.6 (graph, complete parents in sectors 0 to 2 and 17), 11.3; Definition 6.1.
- **Section 32.** Lemmas 32.20, 32.21; Definition 32.13; Proposition 32.19.
- **Section 40.** Lemma 4.10 (`fp = 1`), Definitions 4.6 and 4.7.
- **Placement.** Lemma 35.3, computed by `deref_targets.py` from the prototype's rules, not from a run of the prototype.

## Open gaps

None new. The result inherits the status of its imports: section 30's GAP 1 (Proposition 11.3), GAP 4 (the joint rank of Proposition 10.4) and GAP 5 (placement facts of Propositions 10.2 and 10.6, including two complete parents per side in sector 17 at every height `256 ≤ s ≤ 2^18`, which `deref_targets.py` does not check). Lemma 35.3 replays the placement rules in Python; a check against the prototype's own run (`--wide-layout 376`) would remove that step.

## Differences from the notes

1. `wide-active.md` says "the four-factor products on the extra reads supply the target and local pairs in the two halves separately". Here this is a distance step, Lemma 35.8, followed by Lemma 3.8 on the graph completed with sixty edges (Proposition 35.9).
2. `paired-reads.md` describes the pointer as `1` or `g^d` with target offset `a`; the program uses the pointer `g^a` or `g^b` with offset zero. Section 30 Definition 8.1 still states the former.
3. Section 30 Lemma 8.2 omits the address and word of the target leaves and the memory leaves of the pointer and local cells; section 40's T6 and Lemma 4.12(5) omit the locals. No bound changes.

## Edits needed in sections 30 and 32

**Section 30.**

1. Definition 8.1: replace "the pointer cell holds `1` or `g^(b-a)` accordingly (fixed frame `0`)" by "the two pointer cells hold `g^a` and `g^b` in the chosen order, with middle offset zero".
2. Lemma 8.2: after "the pointer values of the two `DEREF` rows" add "the addresses and words of their two target leaves (counts unchanged), and the words of the two pointer cells and of the two local cells, hence their memory leaves and limb entries (section 35, Lemma 35.2)".
3. Definition 6.1, `T_ar`: add `T_sh` (section 35, Definition 35.7), failure `3842/q`.
4. Proposition 10.4: state that the lane-58 readings are the symbols at the queries `x_t ≥ 2^23` (section 35, Proposition 35.5); after "keeping the four products per group" add "which section 35, Lemma 35.8, then replaces by independent uniform elements of `(E*)^4`".
5. Proposition 10.6: add "At the top level the graph is completed by the four edges of every reserved `DEREF` group (section 35, Proposition 35.9), which makes `T_0, T_1, H_0, H_1` vertices on each side."
6. Proposition 10.7: cite section 35, Proposition 35.9(2), for the hypothesis that the `T` and `H` entries are independent uniform, and add "the pointer terminal is then uniform and independent (section 35, Lemma 35.10)".
7. Definition 13.1: replace the list of `H_2` by section 35's Definition 35.11, and swap `H_4` and `H_5` (quadratic coordinates, section 21, before linear readings, section 20).
8. Proposition 13.2(a): replace "by inspection" by "section 35, Proposition 35.12 and Theorem 35.13".
9. Proposition 14.1, row `H_1 → H_2`: add `15·2^-11243` for the reserved groups' four products.

**Section 32.**

1. Imports, I-H2: replace the paragraph by "Section 35, Corollary 35.14: under `T_sh`, `T_ptr` and section 30's tests, conditionally on the call cells, the tape and the bits outside a group, the `H_2` transcript depends on the group's bits only through its retained data; the memory products depend on the bits only through the hash-sector products, by the one balance (Theorem 35.13, Proposition 35.9)."
2. Open gaps: mark GAP 32.1 closed by section 35, with no change of placement.
3. Lemma 32.21: replace "(import I-H2: the lane-58 symbols, the sector's lower sums and the memory products were replaced before)" by "(section 35, Lemma 35.2(2) and Proposition 35.12)".
4. Corollary 32.17a: replace "Assume I-H2" by "By section 35, Corollary 35.14".

**Section 40 (for the record).** T6 and Lemma 4.12(5) should list as order-dependent the local cells, the `v3` columns of the order rows and the target addresses of the `DEREF` rows.
