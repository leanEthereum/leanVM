# 4. The guest layer

This section defines the wrapper program, its witness and hint streams and the private keep rule, and proves what the other layers use about the trace of one wrapper execution. It also gives the deterministic readout of an accepted child from any valid execution. Every statement is checked against the pinned sources: the native verifier `crates/verifier/src/{lib.rs,transcript.rs,whir.rs,hash.rs,merkle.rs,bytecode.rs,layout.rs}`, the Lean semantics `formal/Spec/LeanIsa.lean`, the prototype `doc/zk/recursion/prototype/` (`build.rs`, `src/{emit.rs,field.rs,transcript.rs,opening.rs,wide.rs,memory.rs,plan.rs,plan/joint.rs,retain.rs,tape.rs,files.rs,profiles/joint.rs,filter.rs}`) and the Lean modules in `formal/Proofs/lean_vm/LeanVM/Privacy/`.

Labels. A claim marked **(proved)** has a complete proof here. **(computed)** means the claim is an evaluation of a public deterministic function, done by running code whose relevant lines are cited, with the run recorded in 4.9. **(Lean)** names a kernel-checked theorem. **GAP n** marks a missing step, ranked in 4.12.

## 4.0 Conventions

`K = GF(2)[x]/(x^64+x^4+x^3+x+1)` and `E = K[y]/(y^3+y+1)`. An element of `E` is written `c0 + c1 y + c2 y^2` with limbs `ci ∈ K`, each a 64-bit word. `g = x` generates the addresses: instruction `i` is at `g^i`, memory cell `a` at `g^a`. Write `M = 2^22`, `L = 4M = 2^24`, `QUARTER = M/4`, `PRIVATE = M/4 + 1024 = 1049600`, `ALIGNED = M/4 + M/8 = 1572864`, `ZERO = 2`, `ONE = 4` (`memory.rs`). The opcode order is `XOR, MUL, SET, DEREF, JUMP, KECCAK` (`layout.rs`, `OP_*`).

The machine semantics is `executeWith` in `formal/Spec/LeanIsa.lean`. Memory is a total image fixed before the run. Every instruction only reads: `XOR` and `MUL` check `m[c] = m[a] ∘ m[b]`, `SET` checks `m[o] = k`, `JUMP` checks that the condition, destination and frame cells are in `K` and jumps iff the condition is nonzero, `DEREF` checks `m[ptr·g^o2] = source(m[o3])` with `ptr ∈ K`, `KECCAK` reads seventeen cells, rejects any nonzero limb 2 and any nonzero value slot without `val`, applies the concrete `keccakF1600` and checks the written cells. A valid execution (`Semantics.ValidExecution`, `formal/Security/LeanVmSoundness.lean`) holds the public input at cells 0 and 1 and runs from `(pc, fp) = (g^0, 1)` to `(g^(2^logSize − 1), 1)` in exactly `stepCount` steps, halting there and nowhere earlier.

## 4.1 Child statements and the specializer

**Definition 4.1 (child statement).** A child statement `s = (P, x, σ)` is a leanISA program `P`, a 32-byte public input `x` and eight size words `σ = (κ, r_0, …, r_5, ρ) ∈ K^8`: memory log, the six exact row counts in opcode order and the log inverse rate. This is `ChildStatement` in `Privacy/Native.lean`. A child for `s` is a byte string `w` with `s.Accepts w`: the Lean verifier `leanVmVerifier keccakF1600 P x w` accepts and the first eight scalars of `w` are `σ` embedded as `E(σ_i, 0, 0)`. The Rust file statement (`files.rs`) carries the same data, with `P` given by its stacked bytecode.

**Definition 4.2 (gadgets).** The specializer works over a symbolic field type (`prototype/src/field.rs`) whose values are either public constants of `E` or memory cells. Every operation on two cells allocates a fresh cell and emits one instruction. Constants fold. The following gadgets are all the emitted instruction patterns of the child check.

1. `add(a,b)`: `XOR a b c` with fresh `c`. `mul(a,b)`: `MUL a b c`. Results are memoized on the unordered pair, which is sound since `m[c]` is then determined by `m[a], m[b]`.
2. `equal(a,b)`: `XOR a b ZERO`. With `m[ZERO] = 0` it forces `m[a] = m[b]`.
3. `nonzero(a)`: a hint writes `a^{-1}` at fresh `d`, then `MUL a d ONE`.
4. `boolean(b)`: `MUL b b b`, forcing `b ∈ {0,1}`.
5. `in_k(a,b)`: `JUMP ZERO a b`, an untaken jump forcing `m[a], m[b] ∈ K`.
6. `bits(a, n)`: a hint writes `n` cells `b_i`, then `boolean(b_i)` for each and `equal(a, Σ b_i e_i)` where `e_i` is the monomial `x^(i mod 64)` in limb `⌊i/64⌋`. This forces the unique binary expansion and, for `n ≤ 64`, `m[a] ∈ K` of degree below `n`.
7. `limbs(a)`: a hint writes three cells. No constraint is emitted. Every use of a limb is pinned separately, see Theorem 4.19, step 1 (limb pins).
8. `perm(s_0, …, s_12)`: one `KECCAK` with flag `state`, even layout, value slots at `ZERO` (so cells 2 and 3 are read as the two zero slot cells), message cells `s_0..s_8`, capacity cells `s_9..s_12`, fresh output run of 13 cells. Runs that are not already consecutive are copied by `MUL s ONE c`.
9. `advice(name, n)`: a witness hint writes the next entry of stream `name` into `n` fresh cells.

**Definition 4.3 (the specializer `Compile`).** `Compile(s)` runs the native verifier walk `walk` of `crates/verifier/src/lib.rs`, with every module it calls (`bus.rs`, `keccak.rs`, `whir.rs`, `multilinear.rs`, `ring_switch.rs`, `bytecode.rs`, `layout.rs`), instantiated at the symbolic field. `build.rs` makes exactly these source substitutions, each required to match once, so a drift in the verifier fails the build.

1. Every field equality `u == v` of a check becomes `equal(u,v)`, and `count_root != 0` becomes `nonzero(count_root)`. The symbolic type has no `PartialEq`, so no other comparison of cell values can compile. The only `.c0` reads of field values in the compiled sources are on public constants (`lib.rs` lines 275 to 280 and 334, the announcement and the public input) or in `#[cfg(test)]` code.
2. The announcement `next_scalars(8)` becomes the constants `E(σ_i,0,0)`, observed with tag 1.
3. The bytecode check `layout.bytecode.evaluate(&bus.bytecode_point)? == bus.bytecode_value` becomes `equal` of the symbolic evaluation of the public stacked bytecode of `P` at the symbolic point. The point is never published.
4. The transcript is `prototype/src/transcript.rs`. The sponge state is thirteen cells, cell `c < 8` holding lanes `2c, 2c+1` in limbs 0 and 1, cell 8 lane 16, cells 9 to 12 lanes 17 to 24. The initial state has the IV halves and the public input halves (both constants) in cells 0 to 3, then one `perm`. `duplex` writes the waiting rate cells over cells 0 to 7, zero-filled, and applies `perm`. A challenge is `s_0 + y^2 s_1`. A scalar read is `advice("field",1) = v`, `t = limbs(v)[2]`, `in_k(t,t)`, observe the pair `(v + t y^2, t + 1·y)`. A digest is two reads `h_0, h_1`, each observed as `(h_i, y)`. The nonce of a grind is a scalar read with tag 4, then `duplex`, then `(lo, hi, ·) = limbs(s_1)`, `in_k(lo,hi)`, `equal(s_1, lo + y hi)`, and the low 17 entries of `bits(hi, 64)` are each `equal` to 0. The next challenge is that permutation's output. Every grind of the pinned verifier has `QUERY_GRINDING_BITS = 17` (`whir.rs`), so the guest asserts 17 at build time.
5. Query sampling is `opening.rs::sample_queries`: each challenge is expanded by `bits(·,192)` and cut into `⌊192/d⌋` windows of `d` bits, `d = μ + rate` the level depth, exactly as `whir.rs::sample_queries`. The `n` keys are padded to `n' = 2^⌈log n⌉` with the sentinel `2^d`, routed through the bitonic network `network(n')` by hinted switch bits (`advice("route",1)`, `boolean`, swap by `u + b(u+v)`), the outputs at positions `n..n'` are each `equal` to the sentinel, and each remaining key is expanded by `bits(·, d)`. The batching powers `λ^i` are routed by the same switches (`Transcript::route`).
6. The Merkle opening is `opening.rs::Transcript::merkle`: one full path per routed key. For each path, `advice("leaf", row)` cells, `in_k` on consecutive pairs of them, the public zero prefix of `width − row` words, the leaf hash `hash_row` (Keccak-256 of the little-endian words with padding `0x01…0x80`, absorbing seventeen words per block as eight two-lane cells plus lane 16), then `d` steps each taking `advice("sibling",2)`, ordering the pair by the path digit and hashing it with `hash_pair` (one `perm` on four digest cells, `0x01` in lane 8 and `0x80` in lane 16). The final digest is `equal` to the root. For consecutive paths `a, b` the gadget emits, with `same` the product of `1 + a_j + b_j` over the digits above the current level, `equal(same·(p_a + p_b), 0)` on all four cells of the ordered pairs at every level, `equal(same·a_j·(1+b_j), 0)` on every digit, and after the last digit `equal(same·(ℓ_a + ℓ_b), 0)` on every leaf word.
7. The rest of the walk (bus GKR, table sumcheck, public input binding, Keccak reduction, ring switch, WHIR folds, OOD claims, terminal check) is the native code at the symbolic field.

The output of `Compile(s)` is a list of rows `(hints, instruction)` in emission order, a cell count `C(s)` and the counts `n(s) = (n_0, …, n_5)` per opcode. Its first five instructions are `SET 0 x_lo`, `SET 1 x_hi`, `SET 2 0`, `SET 3 0`, `SET 4 1` (`emit.rs::Builder::init`).

**Definition 4.4 (supported statement).** `s` is supported iff `Compile(s)` completes and its counts fit the reserved region: `n_3 = 0`, `n_0 + 256 ≤ 131072`, `n_1 + 64 ≤ 655404`, `n_2 ≤ 2048`, `16⌈n_4/16⌉ + 96 < 8192`, `n_5 ≤ 4096` and `C(s) − 4 < ALIGNED − PRIVATE = 523264` (the extra cell is the halt literal). The file driver additionally requires `C(s) ≤ 260000` (`files.rs::compile`). These are the assertions of `wide::place`, `memory.rs::Memory::new` and `files.rs`. The number 655404 is the count of multiplication rows not reserved by the multiplication graph of `memory.rs` (computed, 4.9).

**Proposition 4.5 (which children are supported) (computed).** At log inverse rate 4, using the one-instruction-pair child `bit_child` of `main.rs` and varying only the announced sizes, the specialized check has the following sizes.

| Announced `σ` | Child stack log | `n_0` XOR | `n_1` MUL | `n_4` JUMP | `n_5` KECCAK | Cells | Layout fit | File driver fit |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | --- | --- |
| `[2,0,1,0,0,0,0,4]` | 16 | 94647 | 86723 | 4510 | 2500 | 216868 | yes | yes |
| `[16,0,1,0,0,0,0,4]` | 19 | 100521 | 96298 | 4360 | 2888 | 236799 | yes | yes |
| `[20,0,1,0,0,0,0,4]` | 23 | 121205 | 119600 | 4803 | 3787 | 291001 | yes | no |
| `[2,2^16,2^18,2^10,2^12,2^10,2^14,4]` | 23 | 127374 | 121901 | 5510 | 3873 | 301400 | yes | no |
| `[20,2^16,2^18,2^10,2^12,2^10,2^14,4]` | 24 | 136017 | 131080 | 5543 | 4303 | 323687 | no | no |
| `[26,2^22,2^24,2^16,2^18,2^16,2^20,4]` | 30 | 171349 | 169219 | 6425 | 5789 | 415162 | no | no |

The binding limits are the 4096 reserved calls and the 130816 free addition rows. The Merkle paths alone need `Σ_levels q_l (⌈(w_l + 1)/17⌉ + d_l)` calls (`w_0 = 64`, `w_l = 48` above level 0), which is 1850 at stack log 16, 3020 at 23 and 4702 at 30 (`paper/scripts/guest_counts.py`). The bytecode evaluation adds about one addition per nonzero entry of the stacked child bytecode and `2^min(b,14)` products for `b` bytecode variables, so a child with a large program also fails the addition budget. **Consequence:** the construction supports only small children, roughly child stack log at most 23 at rate 16 for the layout, at most about 19 for the file driver, and small child bytecode. A proof of this wrapper (stack log 30) is never a supported child. Every statement in this section is about supported statements.

## 4.2 The wrapper program

**Definition 4.6 (`wrapperProgram(s)`).** For a supported `s`, `wrapperProgram(s)` is the leanISA program of log size 24 produced by `wide::place(Compile(s), 376)`, a deterministic function of `s` alone (`files.rs::Statement::compile`). The verifier recomputes it from the trusted statement file. It is assembled as follows.

1. Relocation. Cells `0..5` of `Compile(s)` stay. Cell `c ≥ 5` moves to `PRIVATE + c − 5`. The halt literal `g^(L−1)` is one more child cell.
2. Call plan. `Plan::joint` (`plan/joint.rs`) assigns to each of the `M` call rows a site: `Fresh`, `Switch(k)` for one of the 376 public pairs of `protocol/src/list.rs`, `Private` (local packs 1792 to 2047 of quarter `R₁`, rows `1077248` to `1081343`) or `Empty`. It assigns an output mode per pack of 16 rows (`full`) and a set of order columns per even row (`swaps`). Quarters are physically ordered `R₀, R₁, L₀, L₁`.
3. Memory plan. `memory.rs` and the allocator in `wide.rs` assign disjoint cells below `3L` to every input, output, pointer and target. The child occupies `[0,5) ∪ [PRIVATE, PRIVATE + C(s) − 4)`. The multiplication graph reserves 393172 of the `M/4` multiplication rows at fixed rows.
4. Instruction order. The program is: the five initial `SET`s; 256 `XOR (ALIGNED+j) (ALIGNED+256+j) (ALIGNED+512+j)`; the dummy calls of rows `0..1077248`; the relocated child rows, where before each child `MUL` all reserved multiplication rows up to the next free row are inserted; the dummy calls of rows `1077248 + n_5 .. M`; the remaining reserved `DEREF`s with filler `DEREF` reading and writing `ZERO`; the remaining multiplication rows (reserved rows, then 64 copies `MUL u ONE c` of fresh words, then `MUL ZERO ZERO ZERO`); `XOR ZERO ZERO ZERO` up to 131072 rows; `SET ZERO 0` up to 2048 rows; `JUMP ZERO ONE ONE` up to 8191 rows, except 96 rows starting at `16⌈n_4/16⌉` which are `JUMP ZERO u v` on fresh base-field words; the final `JUMP ONE halt ONE`; then `SET ZERO 0` up to `2^24` slots, never executed. Every dummy call that carries order columns is preceded by one `DEREF` per column and followed by its partner (`Calls::interval`), and these `DEREF`s skip the reserved `DEREF` rows (`Reads::push`).
5. Dummy calls. A `Fresh` row reads fresh cells: cells 0 to 7 and 9 to 12 with two random limbs, cell 8 with one, and writes 13 cells or 2 by `full`. A `Switch(k)` row reads the background input of pair `k` (cells whose values agree on both ends) except one window of 1, 4 or 13 consecutive fresh cells (`pair_call`). `Empty` and unused `Private` rows repeat one of two fixed calls on an all-zero input with a fixed output run.

**Definition 4.7 (streams and the hint law).** The execution consumes the child streams and one coin stream.

1. Child streams `W(w)`, deterministic in the child `w` (`opening.rs::witness`), from the native read of `w`: `field`, the scalars of `w` after the eight announced sizes, in read order, digests as their two halves `E(w0,w1,0), E(w2,w3,0)`; `route`, the switch bits that sort each level's query indices with the bitonic network, comparing indices and putting the sentinel last; `leaf`, the trailing `row` words of each full path in sorted order; `sibling`, its sibling digests bottom-up as half pairs. Hints computed from memory (`bits`, `limbs`, inverses) are deterministic.
2. Coins `r ∈ R`, all independent: one fair bit per `Switch` row choosing the end of its pair (1909344 bits); one fair bit per order pair choosing the order of its two reads (585280 bits, of which 512 are on the auxiliary zero targets of `Reads::new`); and one word for every cell of kind `Uniform(k)`, uniform with limbs `0..k` uniform in `K` and the others zero. `Uniform(2)`: fresh call cells 0 to 7 and 9 to 12. `Uniform(1)`: fresh call cell 8 and both operands of the 96 fresh jumps. `Uniform(3)`: the two 256-cell addition input blocks at `ALIGNED`, the fifteen source blocks of the reserved `DEREF`s, the cells read by the multiplication graph and the 64 copies, eight unused cells per graph block, offsets 128 to 255 of one block, the intervals `[L, L+2^20)` and `[2L, 2L+2^20)`, and every cell of `[3L, 8L)`.
3. Supplied cells: pair backgrounds hold `pair_k[0]`; the window of a `Switch(k)` row holds the window of `pair_k[b]`; the two pointer cells of an order pair hold `g^(t_b)`, `g^(t_{1−b})` for its two public targets `t_0 ≠ t_1`; reserved-`DEREF` pointers and the filler pointer hold fixed constants; all other supplied cells hold 0. Cells below `3L` of no kind are never written and hold 0.

The prototype reads one byte per fair bit (its low bit) and eight bytes per random limb from `/dev/urandom` or `WRAPPER_COINS` (`wide.rs::randomize`). With independent uniform bytes this is exactly the law above.

**Definition 4.8 (`execute`).** `execute(w, r)` is the execution with `logMemorySize = 27`, `stepCount = 7481344` and the memory image obtained by writing the public input at cells 0 and 1, the child streams and coin values at their cells, and then, in program order, the value each instruction determines at its fresh output cell (the sum, product, constant, Keccak output, copy). It is defined for every byte string `w`; it is a valid execution when `w` is a child (Theorem 4.17).

The wrapper of `Experiment.lean` is `Wrapper s R` with `program = wrapperProgram(s)`, `execute` as above with `R` the finite coin type, and `keep` from Definition 4.24.

**Table 4.9 (prototype versus required construction).**

| Item | Required here | Prototype | Status |
| --- | --- | --- | --- |
| Program | `wrapperProgram(s)`, one program for both routes | `wide::place(g, 376)`, same `schedule.program` for both routes (`retain.rs`) | same |
| Public pairs | the 376 certified pairs | `plan::joint::edges()` from `protocol/src/list.rs` at 376; `example_pair` unused | same |
| Coin law | independent uniform | host random device | not certified |
| Supported statements | Definition 4.4 | file driver also caps `C(s) ≤ 260000` | stricter |
| Prover | `Prover.prove` of `formal/Spec/Prover` with nonce limit `2^25` | experimental prover, low-memory mode, bounded nonce search returning the sentinel `2^25` (`bounded.py`) | equivalence not proved (GAP 6) |
| Verdict | `leanVmVerifier` | `verifier::verify_execution` | pinned by vectors only |
| Verifier failure | discard and retry | `GrindingNonce` discarded, any other error aborts the run (`retain.rs`) | differs only if completeness fails |
| Route choice | independent of the coins of attempts | `fast_route` reads the same stream before the attempts | same law |
| Caps | `2^26` fast, `2^480` slow | `counter[0] = 2^26`, 15 words of 32 bits | same |
| Simulator | required by the theorem | not implemented | absent |
| Keep rule | Definition 4.24 with test G3 | all items except G3 (`profiles/joint.rs`) | G3 missing |

Timings. The runs at 48.1 s and 48.9 s and the twelve runs averaging 56.7 s predate the prefix check of 4.24 and the slow route. The record of 48 retained proofs at 58.3 s (`checks.md`, "Average over 48 retained proofs") runs the bounded sampler with the prefix check and both caps, but every route choice was fast, the low route has never produced an accepted proof, the child is the stack-16 test child, and the prover is the experimental Rust prover. It measures the fast route of this construction for that one statement, under the implementation caveats in the table. It does not measure the slow route, a larger supported child, or the Lean prover.

## 4.3 Fixed shape

**Lemma 4.10 (straight-line control) (proved).** Let `s` be supported and `e` any valid execution of `wrapperProgram(s)` on any public input, at any memory size. Then the run executes the program slots `0, 1, …, N−1` in order with `fp = 1`, where `N = 7481344`, and halts after slot `N − 1`. In particular the number of rows of each opcode is the number of its occurrences among these slots.

*Proof.* Slots 2 and 4 are `SET 2 0` and `SET 4 1`. Memory is fixed, so every step that succeeds at those slots forces `m[2] = 0` and `m[4] = 1` for the whole run. Every `JUMP` among slots `0..N−2` has condition cell `ZERO = 2`: the child's `in_k`, the filler and the fresh dummy jumps all use `oc = ZERO` (gadget 5 and Definition 4.6 item 4). Its condition is 0, so it falls through to `g·pc` and leaves `fp`. No other instruction changes `pc` other than to `g·pc` or `fp` at all. Hence by induction the registers before slot `i < N` are `(g^i, 1)`, and they differ from the final state `(g^(2^24−1), 1)` since `i < 2^24 − 1` and the addresses `g^i`, `i < 2^30`, are distinct (the ISA's address encoding, `addressOfIndex`). Slot `N − 1` is `JUMP ONE halt ONE`: condition `m[4] = 1 ≠ 0`, destination `m[halt]` and frame `m[4] = 1`. The halt cell is written by a `SET` among the child rows with the constant `g^(L−1)`, so the next registers are the final state. A valid execution must stop there with `stepCount = N`, since `run` fails if the final state is reached before the step count is used up. ∎

**Proposition 4.11 (counts) (proved from the code, computed for stack and lanes).** For every supported `s`, the occurrences among slots `0..N−1` are `[131072, 1048576, 2048, 2097152, 8192, 4194304]`, with `N = 7481344 < 2^24 − 1`, and the program has log size 24.

*Proof.* `wide::place` asserts the vector equals `ROWS = [M/32, M/4, 2048, M/2, 8192, M]` after construction, and the composition is as follows. `XOR`: 256 dummies, `n_0` child rows, `131072 − 256 − n_0` fillers. `MUL`: every multiplication row index in `0..M/4` receives exactly one instruction (reserved, child in the free rows in order, 64 copies, then zero products), which needs `n_1 + 64 ≤ 655404`. `SET`: `n_2` child rows (including the five initial ones and the halt literal), then fillers. `DEREF`: `2·584768` call-order rows, `2·512` auxiliary order rows in rows 256 to 1279, `15·256 = 3840` reserved rows, and `922752` fillers, total `2097152`. `JUMP`: `n_4` child rows, `8191 − n_4` fillers of which 96 fresh, and the final jump. `KECCAK`: one instruction per site of the `M` sites. The sum is 7481344. The program has `L = 2^24` slots. `paper/scripts/guest_counts.py` re-adds these numbers. The layout for memory log 27 and these rows has stack log 30 and 61 lanes (computed: `build_layout` in `wide-layout`, 4.9). ∎

**Lemma 4.12 (what depends on what) (proved from the construction).** For a supported `s`, over all children `w` and coins `r`, in `execute(w, r)`:

1. The bytecode, program counters, frame, table heights, memory size, every instruction's operand offsets and flags, and hence every address column except `DEREF.ptr`, are functions of `s` alone.
2. `DEREF.ptr` on the two rows of an order pair takes the values `g^(t_b), g^(t_{1−b})` for the pair's fair bit `b`. On all other `DEREF` rows it is a constant.
3. The memory access counters are functions of `s` and the order bits. An order pair targets two cells, inputs or outputs, of the two calls of one even `Fresh` row pair (`target` in `wide.rs`), never a child cell (`plan/joint.rs` asserts every row with order columns is `Fresh`), and its bit decides whether each target is read before or after the call.
4. Child-dependent values occur exactly in: child memory cells (`[PRIVATE, PRIVATE + C(s) − 4)`), the operand value columns of the child's rows (`XOR` rows 256 to `255 + n_0`, the `n_1` child `MUL` rows, `JUMP` rows `0..n_4` whose `v_pc` and `v_fp` columns hold the `in_k` operands, `KECCAK` rows `1077248..1077248+n_5`). They are deterministic functions of `W(w)` and `s`, and use no coin.
5. Coin-dependent values occur exactly in the cells of Definition 4.7 items 2 and 3, in the value columns of rows reading them, in `DEREF.ptr` and the counters of item 3. They are deterministic functions of `r` and `s` and use no child data.

*Proof.* Item 1 holds since the program is a function of `s` (Definition 4.6) and the control flow is fixed (Lemma 4.10). Items 2 and 3 are read off `Advice::order`, `Calls::interval` and `randomize`. Item 4: the child rows read only cells `0..5` and child cells, which hold public inputs, the child streams and values computed from them; no dummy instruction writes a child cell, since all dummy outputs are fresh runs or `ZERO`, and `ZERO` holds 0. Item 5 is the converse. ∎

**Theorem 4.13 (`Wrapper.FixedShape`) (proved, given GAP 1 and GAP 2).** For supported `s`, every child `w` and every `r`, `Prover.witness? (wrapperProgram s) s.input (execute w r)` is `some t` with `t.layout.logMemory = 27`, `stackLog = 30`, `stackLanes = 61` and rows `[131072, 1048576, 2048, 2097152, 8192, 4194304]`.

*Proof.* By Theorem 4.17, `execute w r` is a valid execution. The boundary holds by construction, `runSteps` succeeds with the counts of Proposition 4.11, the committed size is `2^30`, and `buildLayout` returns the computed layout. ∎

## 4.4 Completeness

**Lemma 4.14 (gadget completeness) (proved).** For a child `w` of a supported `s`, the honest values satisfy every emitted constraint.

*Proof.* Walk through Definition 4.3. (a) The announcement constants are what `w` carries, since `s.Accepts w`. (b) A scalar `v` is any element of `E` (24 bytes). With `t = c2(v) ∈ K`, `in_k(t,t)` holds and the observed cells are `c0 + c1 y` and `c2 + tag·y`, which have zero limb 2, as `KECCAK` requires, and carry lanes `(c0, c1, c2, tag)` as `Sponge::absorb` writes. (c) A digest half is `E(w0,w1,0)` and its tag cell is `y`, lanes `(w0, w1, 0, 1)` as in `Transcript::next_digest`. (d) A nonce is any scalar with tag 4. Its permutation output cell 1 is `lane_2 + y·lane_3`, so `lo, hi` exist in `K`; the native check `lane_3 & (2^17 − 1) = 0` is exactly the vanishing of the low 17 bits of `hi`. The ground challenge is used next, as `Sponge::sample` does. (e) Challenges: `s_0 + y^2 s_1 = Σ_{i<4} lane_i y^i`, equal to `Sponge::challenge`. (f) Query windows: `bits(·,192)` is the 192-bit integer of `whir.rs` and the windows coincide. (g) Routing: the witness uses the same bitonic network and compares indices, with the sentinel larger than every index. A bitonic network with these directions sorts any input, so the outputs are nondecreasing with the `n' − n` sentinels last; equal indices may be routed either way. Each sorted key is below `2^d`, so `bits(·, d)` exists. (h) Paths: `read.openings` of the native verifier contains one full path per query, built from the same `levels`, so duplicate indices carry identical leaves and siblings and two paths meeting at a node carry the same ordered pair below it, by induction on the level from the leaves (the guest's digest at level `l` on path `q` equals the native node `q >> l`). The gates then hold. Leaf words are 64-bit words, so `in_k` holds, and the zero prefix is zero (asserted by `witness`). Keccak-256 of the words is the native `hash_leaf`, and `hash_pair` is the native pair hash, by the padding rule of `hash.rs::keccak_hash` (a whole number of 8-byte words, so `0x01` starts a word). (i) The batched opening `Σ λ^i fold(row_i)` and the induced weight are sums over the query occurrences, invariant under the routing permutation, so the routed sums equal the native values (`Paths.batch_eq`). (j) `count_root ≠ 0` in an accepted child. (k) The bytecode value equals the evaluation, the last check of `walk`. (l) Every other check is a native check at the same values. ∎

**Lemma 4.15 (dummy completeness) (proved).** For every `r`, every dummy instruction's check holds: fresh call inputs have zero limb 2 and zero value slots; pair ends are valid call inputs; outputs are fresh cells holding the computed values; repeated fixed calls rewrite the same values; `MUL u ZERO ZERO`, `MUL ZERO ONE ZERO`, copies and the 256 additions hold; untaken jumps read `K` values; `DEREF` in cell mode copies a word to a fresh cell or rewrites `ZERO`.

*Proof.* Inspection of Definition 4.6 item 5, `memory.rs::read` and `wide.rs`, using `m[ZERO] = 0`, `m[ONE] = 1`. ∎

**Proposition 4.16 (no accepted child is excluded) (proved, given GAP 1).** For a supported `s` the schedule handles every child. Specifically: repeated query positions are handled by full paths and the duplicate gates; pruned openings are expanded to the full paths of `read.openings`; any nonce in `E` passing the 17-bit test is accepted, not only nonces below `2^25` (that limit concerns the outer prover only); trailing unread bytes cannot occur since the verifier rejects them (`ProofNotConsumed`); the number of scalars and of opening levels depends only on `s` (the walk has no data-dependent branch, and `main.rs`/`files.rs` assert both counts against the native read).

**Theorem 4.17 (completeness) (proved, given GAP 1 and GAP 2).** For a supported `s`, a child `w` and any `r`, `execute(w, r)` is a valid execution of `wrapperProgram(s)` on `s.input` with `stepCount = 7481344`.

*Proof.* Lemmas 4.10, 4.14 and 4.15: every instruction's guard holds on the constructed image and the registers follow Lemma 4.10. ∎

GAP 1 is the statement that the symbolic lowering is faithful: running `walk` on the symbolic type emits a set of constraints satisfied by the honest values exactly when the native checks pass. Lemma 4.14 argues it gadget by gadget. It rests on reading `build.rs` and the symbolic type, with no machine check. GAP 2 is the hint semantics of the Rust executor versus the image of Definition 4.8.

## 4.5 Readout

**Definition 4.18 (decoder).** For an execution `e` of `wrapperProgram(s)`, `decode(e)` reads memory at the fixed cells of the child streams: the `field` cells in order, the `route` cells, the `leaf` and `sibling` cells. It forms the scalar list `xs = σ ++ field`, routes each level's query positions (recomputed from the challenge cells) to obtain the sorted full paths, restores query order with `Paths.restore`, and outputs the bytes `ys ++ suffix`, where `ys` is the concatenation of the scalar encodings (24 bytes per scalar, 32 bytes per digest from its two halves, whose limb 2 is zero) and `suffix` is the reversed list of pruned tokens of `Paths.tokens` for each phase, as built by `PathReplay.decode`. `decode` reads only cells below `ALIGNED`.

**Theorem 4.19 (extraction from every valid execution) (proved on paper, given GAP 1 and GAP 3).** Let `s` be supported. For every valid execution `e` of `wrapperProgram(s)` on `s.input`, at any memory size (the step count and rows are forced by Lemma 4.10), `s.Accepts(decode(e))`. No collision resistance and no property of the coins is used.

*Proof.* By Lemma 4.10 every slot `0..N−1` is executed, so every emitted check of `Compile(s)` holds on `m = e.memory` (the check semantics of 4.0). The steps are as follows.

1. Limb pins. For a scalar read `v`, the observed cell `v + t y^2` is a message cell of some `KECCAK` (the guest asserts at the end of the walk that no rate is left waiting), so its limb 2, `c2(v) + c0(t)`, is zero; `in_k(t,t)` gives `t ∈ K`; so `t = c2(v)` and the tag cell carries `(c2(v), tag)`. A digest half and a sibling half are message cells, so their limb 2 is zero and they are 16-byte values. Leaf words are in `K` by `in_k`. The nonce test reads `lo, hi ∈ K` with `s_1 = lo + y hi`, so `hi` is lane 3 and its low 17 bits vanish. Hence the sponge inputs of the guest equal those of `Sponge` on the decoded scalars, and every challenge cell holds the native challenge.
2. Paths. `bits(·, d)` pins each routed key below `2^d` with unique digits. The routed list is a permutation of the input keys padded with sentinels (`Paths.route_perm`); the checked tail and the bound remove the sentinels (`Paths.route_unpad`). The gate equations are the `Gates` of `Privacy/PathGates.lean`, equivalent to `Adjacent` (`Paths.gates_iff`). With the hash climb these give `Checked keccak256 root d width row paths` and, with the routing, `Routed keccak256 phase` for the restored phase.
3. Typed replay. The emitted equations are the checks of the walk on the decoded values, so the typed run of `verifyExecution computedBytecodeValue` on `xs` and the restored phases succeeds: `Replays s xs os` of `Privacy/ChildPaths.lean`.
4. `xs.take 8 = σ` by construction.
5. `Paths.accepts_of_replay` (Lean) turns steps 2 to 4 into `s.Accepts(σ-bytes ++ suffix)`. The suffix is the one of `PathReplay.decode`, which also shows that no byte is left unread (`endState.proof = []`), and `Paths.openWith_restore` shows that the pruned tokens are in the order of `Transcript::merkle`: distinct leaf rows ascending, then missing siblings bottom-up. ∎

**What is in Lean and what is not.** Proved in Lean, all with axioms `[propext, Classical.choice, Quot.sound]` or fewer (`checks.md`, "Handoff check"): `Paths.gates_iff`, `Paths.Checked.sorted`, `Paths.Checked.unique`, `Paths.Checked.restore_perm`, `Paths.openWith_restore`, `Paths.openWith_iff`, `Paths.checked_of_openWithHash` (the converse, used for completeness), `Paths.route_perm`, `Paths.route_map`, `Paths.route_unpad`, `Paths.restore_tagged`, `Paths.batch_eq`, `Paths.decode`, `Paths.announcement_prefix`, `Paths.accepts_of_replay`. Not in Lean (GAP 3): (a) a Lean definition of `wrapperProgram`; (b) that the emitted hash gadget computes `keccak256` of the leaf bytes under `KECCAK` semantics (`climb` of `Checked`); (c) that the bitonic switches are a `Network` and the tail and bit checks give the premises of `route_unpad`; (d) the premise `Replays`: the emitted equations imply each check of the Lean `verifyExecution`. Item (d) is the real work: the prototype generates its equations from the Rust verifier, while `s.Accepts` uses the Lean verifier, which agrees with the Rust one only on test vectors. A clean route is to generate the wrapper's child check from the Lean `VerifierProgram` and prove `Replays` by induction on that program, as `PathReplay.decode` does for bytes.

**Definition 4.20 (`Wrapper.Extracts`).** In Lean:

```lean
def Wrapper.Extracts (s : ChildStatement) (program : LeanIsaProgram)
    (decode : Execution program → Proof) : Prop :=
  ∀ e : Execution program, ValidExecution program s.input e → s.Accepts (decode e)
```

Theorem 4.19 is `Wrapper.Extracts s (wrapperProgram s) decode` for supported `s`. It composes with `LeanVM.KnowledgeSoundness ext` of `formal/Security/LeanVmSoundness.lean`: for an adversary outputting `(wrapperProgram s, s.input, p)`, except with probability `knowledgeSoundnessBound Q`, acceptance yields `ext … = some e` with `ValidExecution`, hence `s.Accepts (decode e)`. To state this one needs `wrapperProgram : ChildStatement → Option LeanIsaProgram` (none when unsupported), `decode` as a total function on executions, and, for an efficient extractor in the style of `GuestKnowledgeSoundness`, `decode` as a `CostMachine` program with a budget. The conclusion concerns the concrete `keccakF1600` inside the child; inferring what the child attests uses the recursion assumption of `formal/LIMITATIONS.md`. The privacy observer's `2^32` query budget plays no role here, and the slow cap's `2^480` attempts are outside the regime of the soundness bound.

## 4.6 The trace interface

The algebra and native layers may assume the following of `execute(w, r)` for supported `s`, a child `w` and coins `r` with the law of Definition 4.7.

| # | Property | Established |
| --- | --- | --- |
| T1 | The bytecode, its IV, the public input cells, `pc`, `fp`, flags, opcode per row, operand offsets and all address columns except `DEREF.ptr` are functions of `s`. On every `KECCAK` row the head columns `part_b`, `part_a` and the columns `fill`, `fill_b`, `fill_a` are 0, and the flags `in_odd`, `out_odd`, `val` and the placed-write flag are 0; only `state` and `two` vary, per pack. So every head slot `σ ≥ 50` of `q_keccak` (`pc, fp, F, part_b, part_a`, the offsets) is public on all calls, private ones included | Lemmas 4.10, 4.12.1; the zero columns: see the paragraph after this table |
| T2 | Memory log 27, stack log 30, 61 lanes, rate 16, rows `[131072, 1048576, 2048, 2097152, 8192, 4194304]` | Proposition 4.11, Theorem 4.13 |
| T3 | Each `KECCAK` row is `Fresh`, `Switch(k)`, `Private` or `Empty` as in `Plan::joint`; output mode per pack fixed; `R₀` holds no private row; the real calls occupy rows `1077248..1077248+n_5` of `R₁` in order of use, the rest of the private interval repeats a fixed zero call | Definition 4.6, `plan/joint.rs` |
| T4 | `Fresh` inputs: independent uniform lanes (two per cell, one in cell 8), zero limb 2 | Definition 4.7 |
| T5 | `Switch(k)` input: `pair_k[b]` with an independent fair `b`; ends differ only in the window; 1909344 such rows | Definition 4.7, `pair_call` |
| T6 | `DEREF.ptr` and the counters of the two target cells of an order pair are the swap of two public values by an independent fair bit; 585280 pairs, none touching a child cell | Lemma 4.12.2-3 |
| T7 | Uniform cells: the list of Definition 4.7 item 2, including all of `[3L, 8L)` and `[L, L+2^20)`, `[2L, 2L+2^20)`; the 96 jump operands in `K` | Definition 4.7 |
| T8 | Child-dependent values only at the cells and rows of Lemma 4.12.4, as functions of `W(w)` | Lemma 4.12.4 |
| T9 | Coins are independent of `w`; coin-dependent values only as in Lemma 4.12.5 | Lemma 4.12.5 |
| T10 | Every cell below `3L` not listed holds a public constant (mostly 0); the cells below `3L` of no kind (about 8.1 million) are never accessed by any instruction, so their push and pull leaves are equal and public; unread hinted cells of `limbs` lie in the child region | Definition 4.7 item 3; section 50, Section 4(d) |
| T11 | All guest hashes are concrete `KECCAK` instructions, none programmed; the native permutation enters only the outer proof and the keep rule | Definitions 4.3, 4.8 |
| T12 | The honest execution is valid for every `r` | Theorem 4.17 |

*The zero columns of T1.* `wide.rs::operand` builds every dummy `KECCAK` with `KeccakFlags { state, two: !state, ..Default::default() }`, and the child's `perm` (gadget 8) uses `state` with even layout, so `in_odd`, `out_odd`, `val` and `place` are false on every row. The executor sets `part_b, part_a, fill_b, fill_a` to 0 unless the row is a placed write (`execute.rs`, `place_value` only under `fl.place`; `layout.rs` witness). `fill` is the limb of a message cell that holds no lane (`isa::keccak_input`: limb 1 of cell 8 in even layout), which is 0 on every row: a fresh cell 8 is `Uniform(1)`, a pair input has 25 lanes with cell 8 holding lane 16 alone, and the child's cell 8 is a sponge cell holding one lane or a `K` word (section 50, Section 2, imports of section 30, item (iv)).

The labels and reconstructions of `Privacy/{Twelve,Coordinates,Recover,LayerScript,LayerTrace,LayerView,PackTrace,PositionTrace,Live,Emits}.lean` concern the outer prover's Keccak reduction on this trace and belong to the algebra layer.

## 4.7 One program for both routes

**Proposition 4.21 (current construction).** There is one program `wrapperProgram(s)` and one hint law for both routes. The route bit never enters the guest. It selects only the cap and the query eligibility test of the keep rule. Evidence: `retain::sample` builds a single `schedule`, calls `schedule.randomize` and `P::prove(&schedule.program, …)` identically on both routes, and passes `!fast` only to `profiles::joint::check`; `single.md` and `mixed.md` say the same; `Wrapper.execute` in `Experiment.lean` receives no route. The "Fixed program" paragraph of `routes.md` (a hinted branch, one extra `SET` and `JUMP`, two paths of 7481344 slots each) and the per-route placements of `routes.md` ("The two paths have different dummy placements") and `low.md` are superseded and not implemented.

**List 4.22 (low-route numbers computed for another placement).** The common placement is `low.md`'s with the changes of `single.md` and `mixed.md`. Quantities recomputed by `single.py` for the common placement: the 192-index grid charge (`previous.grid_loss + extra`), the 494 coefficient sets plus six (`new_tests`), the right-hand room and imbalance, the memory cells, the order pairs `584768`, the rejection bound `other < 0.008`, `previous.given·(1 − other) > 1/4` and `(budget.algebra + extra_rank)·5/4 < 2^-137`. Quantities still computed only for a different placement:

1. `low.py`, `selection` and `12 Σ_b bound(b)/(1 − selection) < 2^-144`: the folded-rank exceptions over 179 lists (`61 + 57 + 61`), whereas the common placement has 376 pairs (`61 + 61 + 57 + 197`, with the last 197 in `R₁` on 2320 positions). Not recomputed.
2. `low.py`, `sets < 6200` and `sets·charge < 1/10` with growth sets of size 208 in `R₁`; superseded by `new_tests` in `single.py`, which charges 500 sets but does not remove the low-placement `selection` of item 1.
3. `budget.py --narrow` (`budget.cost`, `budget.algebra`, `p0`) belongs to the combined and narrow layout; `single.py` deletes five charges and adds the new tests. Whether each deleted charge is fully covered for the common placement on the low route is not checked by a script.
4. `routes.md`'s fast-route figures (`2^-136` tape exhaustion, `2^-134` comparison) come from `narrow.md` on the earlier range at cutoff `2^21`; `mixed.md` lowers the cutoff to `2^17` and `single.py` rechecks only the selection inequalities and means.
5. `light.md`'s prefix count (1013 duplex steps through the last point draw) is for the outer shape and the same on both routes; the tape reader asserts 1024 stored entries on passing runs, all on the fast route.

These are algebra-layer items. They are listed here because the route question is about the guest.

## 4.8 The private keep rule

**Definition 4.23 (route choice).** `fast_route` draws up to 1024 synthetic lists. For each it reads up to 256 eight-byte words, keeps the low 28 bits `u`, accepts `u` if `u ≥ 2^17` and `⌊u/16⌋` is new, and stops at 57 accepted values. A shortfall chooses the slow route. A list passes if it is `eligible` (below) and its 4096-column base rank equals `57·64 = 3648` (`weights::early_test`). The 64th pass chooses the fast route; otherwise slow. With uniform bytes the accepted list has the law of 57 uniform 28-bit positions conditioned on `C`: all at least `2^17` with distinct quotients by 16.

**Definition 4.24 (`keep fast π p`).** For a candidate outer proof `p`, the paper construction's rule is the following. The prototype implements every item except test G3 in item 5.

1. Native verdict: `verify_execution(wrapperProgram(s), x, p)` with the concrete permutation. Rejection discards. (In the experiment the verdict is `leanVmVerifier π`; the prototype aborts on any error other than `GrindingNonce`.)
2. Tape replay (`tape::read`) from the verified scalars, flag `ordinary`:
   1. the 512-bit capacity (lanes 17 to 24) after the IV permutation, after every duplex forced by a fifth waiting scalar, after every draw, and after the successful nonce permutation counted once with the first query draw, through the tenth query draw, is nonzero and pairwise distinct (1023 values plus the zero sentinel);
   2. every drawn challenge is neither 0 nor 1;
   3. on the bus rounds `1 + x + y ≠ 0` for each new and old coordinate pair;
   4. at each of the twelve Keccak layers the 128 position weights `w[0..64] ∪ w[320..384]` are independent over `GF(2)`;
   5. `filter::ood`: a rank test on the global and first folded evaluations;
   6. each of the six nonces is `E(c0, 0, 0)` with `c0 < 2^25`.
3. Queries. Slow route: `eligible_low`: 57 positions in `[2^17, 2^20)` with distinct quotients by 16, at most 14 below `2^18`, between 25 and 40 below `2^19`. Fast route: `eligible`: all at least `2^17`, distinct quotients, at most 14 below `2^18`, at most 40 below `2^19`, at most 32 in `[2^19, 2^20)`; and base rank 3648.
4. Each layer's segment challenge passes `full`.
5. `profiles::joint::check`: short ranks, the count test (`early_count` on the slow route, `counts` otherwise), the two secondary ranks, the projected base test on positions at least `2^20`, the 494 coefficient sets (in kernel mode when some position is below `2^20`), the grid test (a subset first, then all positions), and test G3 of section 20 (for each instance `i ∈ {1,2,3}`, binary rank 2688 of the fourteen label weights `eq(a^l, P)`, `l = 0,…,13`, on the grid sites of instance `i`). G3 is required by section 20's Theorem 5.1 (its Step 5; without it the cost would be about `2^-58`). **The prototype does not run G3** (`profiles/joint.rs`, `grid_part` tests only instances 0 and 4); with it the rejection is `0.0079224 < 0.008` (section 50, Section 4(e)), and `LowQueries.other` must count its three sets.
6. `filter::large`: high profiles, passive memory, endpoints and the arithmetic tests (orbits, pointer, unused, locals, additions, products and jumps, forty sets).

Retry: fresh coins each attempt; at most `2^26` attempts on the fast route and `2^480` on the slow route; on exhaustion publish failure.

**Required by the notes.** Items 2.1 and 2.6 are the check of `light.md` ("Check" and "Finite implementation"). Item 3 is `mixed.md` and `low.md`. Items 2.2 to 2.5, 4, 5 and 6 are the nonvanishing, rank and weight tests of `single.md`, `certificate.md`, `low.md` and the earlier pages they cite. The correspondence of each implemented test with its statement in the algebra sections is an import (I4 below); this section does not re-derive the rank tests. Differences found: (a) the abort on non-nonce verifier errors (harmless under Theorem 4.17 and an honest prover, but the experiment discards); (b) the experiment's `Prover.prove … nonceLimit` versus the bounded Rust search returning a sentinel that the keep rule rejects through item 2.6 (equivalent if `Prover.prove` returns the smallest nonce below `2^25` or fails); (c) `tape::read` contains consistency `assert`s that cannot fail on a verified proof; (d) every test reads only `p`, the route and the permutation, as `Wrapper.keep` requires.

**Tests of the prototype that no section claimed.** Section 50 (Section 2) found four tests of the implemented rule that no algebra section claimed. With sections 32 to 34 the state is:

| test | where | claimed by | needed by the paper construction |
| --- | --- | --- | --- |
| item 2.4, `position_check`: the 128 position weights `w[0..64] ∪ w[320..384]` of each Keccak layer independent over `GF(2)` (`tape.rs`) | inside `ordinary` | section 34, Lemma 7.2 and 6.2 (H-prod's edge field test) | yes |
| the window and step tests of `short_ranks`: the `2^7` old-point products on each of the 12 windows of seven pack coordinates, the 144 products of nine slots and four ratios, the 128 products of sixteen slots and three ratios (`profiles/joint.rs`) | item 5 | section 34, 6.2 (Lemma 5.5 for one label, Proposition 7.3) | yes |
| item 4, `full(segment)`: each layer's segment challenge lies in neither `GF(2^64)` nor `GF(2^96)` (`profiles.rs`) | item 4 | none | **open item**: no written proof uses it (section 34 treats the old segment coordinate by specialization and charges its exceptions in distance). Keeping it costs a rejection of at most `12·(2^64 + 2^96)/q` per attempt, negligible, which `LowQueries.other` must count or which must be shown to be counted |
| `secondary`: rank 384 of the label-0 and bus profiles at 400 even rows, for each parity (`profiles.rs`) | item 5 | presumably section 30, Proposition 8.7 step 2 (the parity-separated `E²` span tests of the second selected columns), not stated there | **open item**: likely needed; the match of its rows with the second columns' block 0 of `L₁` and its failure probability are not written (section 30, open item 7) |

Removing a test that no proof needs does not change the distance bounds, since every test reads only the tape and the list; it only lowers the rejection. Until the two open items are settled the rule keeps all four.

## 4.9 Runs on h3

In `/data/zkr-0c8e-guest` on h3, from the sources of this branch, release build of the prototype with a private measuring mode added to the copy only:

- `--wide-layout 376`: for both test children, child shape `[2,0,1,0,0,0,0,4]`, rows `[94647, 86723, 264, 0, 4510, 2500]`, 216868 cells; 494 public sets, spare calls `[188416, 118416, 312232, 0]`; layout rows `[131072, 1048576, 2048, 2097152, 8192, 4194304]`, 1909344 choices, 585280 orders, stack log 30, 61 lanes, equal bytecode digests; synthetic filter controls as expected (one deliberate endpoint failure). 29 s, 6.2 GB.
- Private `--fit`: the table of Proposition 4.5 (all walks completed, no pending hints). Private `--mulfree`: 1048576 multiplication rows, 393172 reserved, 655404 free.
- `python3 -I paper/scripts/guest_counts.py`: all assertions pass.

## Exports

- **E1** Definition 4.6 `wrapperProgram(s)` and Definition 4.4 of supported statements, with Proposition 4.5 on their size.
- **E2** Definition 4.7, the exact hint law; Definition 4.8 `execute`.
- **E3** Lemma 4.10 and Proposition 4.11: forced control flow and the fixed shape `T2`.
- **E4** Lemma 4.12 and the trace interface T1 to T12.
- **E5** Theorem 4.17 (completeness) and Theorem 4.13 (`FixedShape`), conditional on GAP 1, GAP 2.
- **E6** Theorem 4.19 and Definition 4.20 (`Wrapper.Extracts`), conditional on GAP 1, GAP 3.
- **E7** Definitions 4.23 and 4.24, the route choice and keep rule including test G3 (not run by the prototype); Proposition 4.21, one program for both routes; the table of tests after Definition 4.24 saying which section claims each test.
- **E8** T1 with the zero columns and flags, and T10 with the never-accessed cells (section 50, Sections 2 and 4(d)).

## Imports

- **I1** Semantics of leanISA (`formal/Spec/LeanIsa.lean`) and `ValidExecution`; `LeanVM.KnowledgeSoundness` for composition.
- **I2** The Lean path and replay theorems listed in 4.5.
- **I3** Rust and Lean verifier agreement, currently only `formal/check-all.sh vectors`.
- **I4** From the algebra layer: that the tests of Definition 4.24 items 2.2 to 6 are the tests the comparison needs, and List 4.22. The comparison needs G3, now in item 5; the tests that no algebra section claims are listed after Definition 4.24.
- **I5** From the native layer: the use of item 2.1 and the nonce limit (`light.md`, `attempts.md`).

## Open gaps

1. **GAP 3, the readout premise `Replays` for the emitted instructions.** Needs real work. It needs a Lean definition of the child-check segment, ideally compiled from the Lean `VerifierProgram`, and a proof that its constraints imply the typed run, plus the hash-gadget lemma and the network lemma. Likely true: every check of the walk is emitted, as argued in 4.5.
2. **GAP 1, faithfulness of the symbolic lowering.** Needs real work to mechanize; likely true. It covers memoization, constant folding, the source substitutions of `build.rs` and that every value relation the verifier checks becomes a constraint.
3. **Supported class is small (finding, not a gap in the proof).** Proposition 4.5: children of stack log at least 24 at rate 16, or with a large bytecode, do not fit. The privacy claim covers only small children. Enlarging the private interval changes the placement and every algebra count.
4. **GAP 2, executor hint semantics.** Routine: the Lean `execute` of Definition 4.8 must be written; the Rust executor is evidence only.
5. **List 4.22 item 1, the low-route `selection` bound for 376 lists.** Likely true and routine, a script change; it must be redone because the third list changed.
6. **GAP 6, prover equivalence.** The timings and retained proofs use the experimental prover; the experiment uses `Prover.prove`. Stable and experimental give identical bytes by test, and no proof relates them to the Lean prover. Out of scope for the paper proof, relevant to any implementation claim.
7. **List 4.22 items 2 to 4.** Needs a careful check by the algebra sections; doubtful only in that no script currently covers it.
8. **G3 not implemented (routine).** The prototype's `profiles::joint::check` must add the three G3 ranks, and the measured timings do not include them.
9. **Two keep-rule tests without an owner (routine).** `full(segment)` (item 4) and `secondary` (item 5): see the table after Definition 4.24. Either a section states what it needs them for, or they are dropped; either way their rejection must be counted in `LowQueries.other`.
10. **Stack offsets of the lanes (routine).** The run of 4.9 computed `build_layout`; the offsets that section 30 uses (count column `i` at `(200+i)M`, lanes 58 to 60) are taken from `wide.py` there and should be exported from this run.

## Differences from the notes

- `routes.md`, "Fixed program": a hinted branch with two 7481344-slot paths and per-route placements. Superseded: one program, no branch (Proposition 4.21).
- `schedule.md`: "check the low 17 bits of `z₃`" and "nonce limit": the guest checks the low 17 bits of lane 3 and accepts any nonce; the limit `2^25` is only in the outer prover and the keep rule.
- `schedule.md` speaks of a child of "the fixed shape" without stating which shapes fit. Proposition 4.5 shows the fit fails at child stack log 24 and above (rate 16), and at about 20 under the file driver's 260000-cell cap.
- The notes describe the hint law as uniform words, switches and order bits. In addition the prototype leaves about 8.1 million active cells unwritten, so they are public zeros (T10); no note says whether the algebra needs them uniform. Section 50 (Section 4(d)) checked that no step does: they are never accessed, and sections 20 and 21 never use memory.
- `status.md` describes the 48-proof timing as the measured mean. It covers the fast route only, a stack-16 child and the Rust prover (Table 4.9).
- `checks.md` records both 563392 and 585280 order bits; the former is the placement before `mixed.md`, the latter is current.
