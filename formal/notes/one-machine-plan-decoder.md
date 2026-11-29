# The guest decoder on the RAM: budget, optimal shape, plan

Design study for rewriting the guest witness decoder's efficiency proof directly on the statement's RAM (`Statement/CostMachine.lean`). The decoder's output stays `encode (End.decode t.memory)` (`Guest/EndFinal.lean:78`), so `guest_knowledge` and `encode_decode_length_le` (`Cost/Flat/DecodeLength.lean:457`) are reused unchanged. Paths below are under `formal/lean_vm/LeanVM/` unless they start with `Statement/`. Prices: "functional" is the compiler's machine (`Cost/Machine.lean`), "RAM" the statement's.

## Summary

* Today: `(S + 2^κ + 2^22)·(2^31 + 2^22·log₂(S+1))`, `S` the steps, size `787241`. Per step the replay **re-checks every instruction** (a `KECCAK` step pays a full Keccak-f, `335259` of the step's `366200`), every memory read is a **binary search** over a sorted address table (`1271`), and each step files its state into an array that is **merge-sorted** once (the `log S`); frame lookups are binary searches (again `log S`). Then `×2^7` for the RAM compilation (factor `76`) and rounding.
* Optimal for `decode`: `Θ(S + 2^κ + 2^22)` (read the input, replay once, write the output), no log. With direct-address tables in sparse RAM memory, an **unchecked** replay (on a valid execution every step succeeds, so only `JUMP` reads memory), and a **trie** keyed by 64-bit limbs for the entry table, every operation is `O(1)` or `O(key)`.
* Target: **`(S + 2^κ + 2^22)·2^18`**, about `2^13` below today at `S = 2^κ` (`2^43.2` vs `2^56.2` at `κ = 24`). Size: **measured + 430**, expected `≤ 60k` limbs instead of `787241`, by dropping the frame-cell literal (`379812` limbs) in favour of the few hundred to few thousand offsets the readers actually use, fused into their tables.

## 1. Today's budget, decomposed

The statement: `Statement/LeanVmGuest.lean:418` (budget), `:404` (size). It is `2^7·Cost.decoderBudget` (`Cost/Machine.lean:442`, `(S + 2^κ + 2^22)(2^24 + 2^15 log₂(S+1))`), the `2^7` covering the RAM factor `priceFactor 3 = 76` (`Ram/Defs.lean:227`), the parse (`212` a number) and the flattening (`Guest/DecoderProgram.lean:44`, `:123`). `decoderBudget` bounds `guestDecoderPriceAt (2^κ) κ 19 S` (`Cost/Prices.lean:180`, proved in `Cost/Bounds/Guest/Budget.lean:268`, `:329`).

What the decoder does (`Guest/EndFinal.lean:78`, compiled as `decTop`, `Cost/Decoder/Top.lean:96`):

1. Builds the address tables: lanes of `g^i`, `i < 2^κ` and `i < 2^19`, **merge-sorted** (`powTable`, `Protocol/Extraction/Fast/Address.lean:34`).
2. Replays the run from `(g^0, 1)` with fuel `2^128` (`replayStatesOf`, `Cost/Decoder/Replay.lean:60`), each step the extractor's checked `stepVec`: fetch by binary search over the code table (`stepTable`, `Address.lean:187`), `executeWith` with all its guards, every read a binary search (`findLane`, `Address.lean:37`; `readTable`, `Guest/Located/ReplayFast.lean:55`). Materializes the list of states.
3. Files each state at a function entry (`pcTableT`, a `SortedMap`; at most two functions a pc): precondition test (`Guest/Fast/PreTest.lean`, `preTestAt`), the call key (args and rets words, up to `66`), the pair `(key, fp)`; then **one stable merge sort** of all pairs and a dedup keeping each key's first (`entryArrayT`, `Cost/Decoder/EntryTable.lean:150`). This is `firstEntered`'s semantics (`Guest/Located/Replay.lean:312`).
4. Reads the witness: `main`'s valuation, then each callee's frame by **binary search** of its key (`frameAtA`, `frameFpA`, `EntryTable.lean:155`, `:178`), each word through the frame-cell literal (`locAt`, `Cost/Decoder/Lanes.lean:56`) and a memory read. Counts and positions by discrete log, Pohlig-Hellman with sorted baby tables (`gLogD`, `Cost/Decoder/Log.lean:50`; `Protocol/Extraction/Fast/DiscreteLog.lean:62`, `:102`).

| term (functional prices, `Cost/Prices.lean`) | value | where the log comes from |
| --- | --- | --- |
| replay step `runnerStepPrice κ ℓ` (`:34`) | `366200 + 36ℓ + 936κ ≈ 2^18.5` | Keccak-f re-checked (`335259`, `Cost/Bounds/Step.lean:13`); `κ`, `ℓ`: binary searches |
| filing a state `guestDecoderStateFilingPrice e` (`:151`) | `≈ 2^20.1 + 2·4400·e` | `e = log₂(2(S+1)) + 1` (`:134`): the merge sort's share |
| of which precondition (`:144`) | `436638`: `269` reads at `1271`, `99` bounds at `706` | reads by binary search; bounds by a linear `twoPowScan` (`PreTest.lean:43`) |
| address tables (`:164`) | `(74κ+121)2^κ + (74ℓ+121)2^ℓ` | merge sort of lanes |
| witness `guestDecoderWitnessPriceAt M` (`:172`) | `2946849400 + 6414234·M`, `M = 2^κ` | per count `2^22.6`: leanSPHINCS (`4609882`, ~1500 frame words) and leanXMSS (`784328`, 184 words), each word `1271` + `locAt` |
| frame lookups (`:175`, `:158`) | `(3525073 + 8M)·≈1100·(e+2)` | binary search in the entry array: second `log S` |

The per-count witness price (`2^22.6`) and the per-step price (`2^20.6`) set the coefficient `2^24`; the `log S` terms set `2^15·log`. Size (`statement.tex` *The decoder's size bound*): `786811 + 430`, of which the frame-cell literal is `189906` numbers, `379812` limbs (`Ram/DecoderSize.lean:13`, `Cost/DecoderSize.lean:90`); everything else `399119` (`Ram/DecoderSize.lean:37`), compiled closures and tables.

## 2. The best possible shape

Lower bounds on the RAM, for a program computing `encode (decode t.memory)`:

* **Input**: the RAM reads its input in order (`input`), so it pays for all of it: `≤ 6291459 + 2·2^κ + 3` numbers (`Guest/DecoderProgram.lean:104`), the program's `2^19` instructions included. `Ω(2^κ + 2^22.6)`.
* **Output**: `≤ 2189305 + 697·2^κ` numbers (`Flat.outBound`, `Cost/Flat/DecodeLength.lean:46`). `Ω` of that.
* **Steps**: `decode`'s frame map picks, per call key, the first state of the run entering the callee with its precondition holding (`firstEntered`). Which frame is first depends on the whole run's order, and nothing short of the replay determines it: `Ω(S)` in general for `decode` exactly.

So the optimum for `decode` is `Θ(S + 2^κ + 2^22)` with small constants: no `κ` or `log S` factor. A steps-free `O(2^κ + 2^22)` decoder would need another frame map (the callee's `fp` read off the caller's frame cell `of` of the call's `JUMP`, a walk of the call tree), with B2 re-proved for it; out of scope, noted in Section 6.

**The model's part.** The `O(1)` lookups below use addresses up to `2^122` at a price of `2` (`limbs`), which the statement declares an idealization (`Statement/CostMachine.lean` module doc). They are honest relative to it; `statement.tex` should say the no-log budget uses it. With dense memory only, a deterministic decoder keeps a `log` (or `log log`) per online lookup.

## 3. Algorithms on the RAM

**Memory map.** Regions by the high limb: dense scratch below `2^40` (registers, the memory's words `MEM + 2i`, `MEM + 2i + 1`, the instruction table, the output's staging); sparse tables at `R·2^64 + x`, `R` a small region number, `x < 2^64`, so every load and store costs `2`. Memory starts at `0`, so tables need no initialization (store `index + 1`, read `0` as absent).

| | algorithm | RAM cost | replaces |
| --- | --- | --- | --- |
| A | lane table `LT[lane(g^i)] = i + 1`, `i < 2^max(κ, 19)` (one table serves memory and code: `pc = g^slot`, `slot < 2^19`) | `~20` per entry (one `K` product by `g`, a store); a read at `fp·g^o`: `~30` | `powTable` + `findLane` (`Address.lean:34`, `:37`), `1271` a read |
| B | unchecked fused replay: track `(slot, fp)`; non-`JUMP`: `slot + 1`; `JUMP`: read `c`, `d`, `f`, `slot := LT[lane d] − 1`, `fp := f`; loop exactly `S` times (input) | `~10` a step, `~100` a `JUMP` | `replayStatesOf`, checked `stepVec`, fuel `2^128`, the states list |
| C | entry table as a trie on the key's 64-bit limbs (`(canonIndex j, args, rets)`, `≤ 133` limbs), node `n`'s child on limb `x` at `(TRIE + n)·2^64 + x`, nodes from a counter; leaf holds `fp + 1`, **insert if absent** | `~9` a limb: `≤ 1.2k` an entry, `≤ 300` a 16-word lookup | `entryArrayT` merge sort + dedup, `frameAtA` binary search |
| D | precondition at an entry, tested only when the key is absent: env checks by equality, bounds `n ≤ 34` (`scanBound`, `PreTest.lean:53`) as `limb₁ = 0 ∧ lane & (lane−1) = 0 ∧ lane < 2^n` | `~30` a check, `≤ 9.5k` a function | `twoPowScan` and the logarithm in `powBelow` (`PreTest.lean:59`) |
| E | frame cells: no table; each reader's `(j, v)` resolved to its offset when the program is generated, dynamic reads through reader tables pre-composed with `(certOf j).locs` | `~2` saved a word | the `locAt` literal, `379812` limbs |
| F | `gLog`: `LT` first (`i < 2^κ`, covers every count by `valid_counts`), else Pohlig-Hellman with direct-address baby tables (`70555` entries) | `O(1)`; `~15k` worst | sorted baby tables (`DiscreteLog.lean:62`) |
| G | parse the input program into per-slot `kind` and `JUMP` operands while reading it | `~4` a number, `2^24.6` once | parse at `212` a number, `pcTableT` |
| H | output streamed in `encode` order, lengths from the counts read first | `~3` a number | `decoderOutput` + flattening (`46` a number) |

Per algorithm, the proof obligations, size and difficulty:

* **A.** Invariant `m[LT·2^64 + x] = i + 1 ↔ x = lane(g^i) ∧ i < N`, else `0`. From lane injectivity below `2^64 − 1` (`K.lane_injective`, as `gLogTable_eq` uses it, `Address.lean:182`). The read equals `readIn (powIndex κ) L` (`Statement/Prover/Witness.lean:70`), which `Located.readIn_powIndex` equates to `L.read`. Size: tens of instructions. **Low.**
* **B.** On `ValidExecution`, `run … S initial = some final` (`Statement/LeanIsa.lean:368`) makes every step succeed and no intermediate state final, so (i) each step's `executeWith` result is its unchecked next registers, (ii) `statesIn … replayFuel ⟨g^0, 1⟩` is exactly the `S + 1` states (reuse `safe_of_validExecution`, `Guest/Logic.lean:311`, `mem_statesIn`, `steps_lt_replayFuel`, `Guest/Located/Replay.lean:81`, `:156`, as `Guest/Located/ReplayUnfolds.lean:30` does). The decoder is only specified on valid executions (`DecoderProgramSpec`, `Guest/DecoderProgram.lean:62`), so skipping the guards is sound. Removes Keccak-f and `E` arithmetic from the decoder entirely. Size: `~50` instructions. **Low to medium.**
* **C.** Trie invariant: the region represents the finite map `key ↦ firstEntered (states.take i) rd key` after `i` states (fresh nodes above the counter are zero, so the walk never aliases). Insert-if-absent in run order and in `pcTableT`'s order within a state reproduces `entryTableT` (`EntryTable.lean`, the spec `frameAt` is proved against, `EntryTableEq.lean`). Optional: canonicalize each word value to the index of its first memory cell (one pass of `2^κ` over a value trie), halving the walk; a looked-up value absent from memory has no entry, so it is sound. Size: `~60` instructions. **Medium.**
* **D.** Equality with `preTestAt` / `preTest` (`Guest/Located/Replay.lean:213`) per check kind, using `lane(g^k) = 2^k`, `k < 64` (`lane_gpow`). Testing only when the key is absent is the same map. The table `FnPre` stays a small literal (`Guest/Fast/PreTable.lean`). **Low.**
* **E.** Inventory the read sites (`val%` constants in `Guest/B1/Main/Interface.lean`, `Guest/Fast/*`; dynamic indices via `Guest/Fast/XmssTables.lean`, `SpWotsTables.lean`, `WhirTables.lean`); emit offsets from `scripts/decoder-tables` (which already reads `(certOf j).locs`). Each fused entry is proved `= (certOf j).locs[v]` by `decide` over a few thousand numbers, not `190k`. Removes `Cost/DecoderSize/Rows*.lean`, `Cost/Decoder/Lanes*.lean`, most of `GuestTables*.lean`. Size: `−379812`. It also closes the honesty gap `statement.tex` lists (*a decoder computing the frame-cell table … room for about 1250 hard-coded signatures*). **Medium** (inventory), low proofs.
* **F.** `DiscreteLogSpec` for the combined log; `decode_eq_numbered` (`Guest/Fast/Decode.lean:42`) already takes any `dl` with that spec. **Low to medium.**
* **G, H.** The input's shape from `encode` (`Statement/CostMachine.lean`, `encode_instruction_length_le`, `Guest/DecoderProgram.lean:86`); the output equals `encode decoding` by structural recursion over `Encode` instances. **Low**, but H touches every reader's output order.

**The readers.** The bulk of the code is the readers that `decode_eq_numbered` names: `decSeed`, `decStmt` (`Guest/B1/Main/Interface.lean:222`, `:226`), `decWitN` with `xmssSigOfA`, `sphincsSigOfA`, `dvWitND`, `vsPiOfA`, `aggHints` (`Guest/Fast/*.lean`, about 1900 lines). Two ways to put them on the RAM:

1. **Direct RAM routines**, each proved equal to its Lean reader. Tightest constant (`~30` a frame word), most proof text.
2. **A read-plan interpreter**: a small RAM interpreter of a plan language (read frame word at offset, look up a frame by a key built from slots, loop over a count, `gLog`, emit), the readers as plan data. One interpreter proof plus `interp plan = reader` per reader; program size smaller; constant about `×3`.

Recommendation: direct routines for statement, seed, XMSS, SPHINCS, DA and hints; a one-day spike on the WHIR proof reader (`vsPiOfA`, the `3.5M` frame lookups) to choose between the two there.

## 4. Target budget and size

Estimated RAM prices (to be replaced by the proved ones):

| unit | worst price | dominated by |
| --- | --- | --- |
| a step | `≤ 2^14.6` (two functions entered at a pc, each: `66` key words `~2k`, trie `~1.2k`, precondition `~9.5k`); `~10` for most steps | entries |
| a memory word (`2^κ`) | `~2^16` (witness at counts `M = 2^κ`: SPHINCS `~1500` words `·30` + 4 lookups, XMSS `~2^12.7`, claims, slots; `≤ 2` Pohlig-Hellman logs; `697` output numbers; `LT` entry and input) | the leanSPHINCS reader |
| constant | `~2^31.5`: frame lookups `3525073·~770 ≈ 2^31.3`, input program `2^24.6`, children's streams and openings `~2^25`, DA `2^24`, baby tables `2^20.4` | the WHIR frame lookups |

**Budget**: `guestWitnessDecoderBudget t = (t.stepCount + 2^κ + 2^22) · 2^18`, margins about `2^3.4` a step, `2^2` a word, `2^8` on the constant. Same style as today, one product, no log. Values (today in brackets): `κ = 20, S = 2^20`: `2^40.58` (`2^53.64`); `κ = 24, S = 2^24`: `2^43.17` (`2^56.24`); `κ = 28`: `2^47.01` (`2^60.09`); `κ = 30`: `2^49.00` (`2^62.08`); `κ = 30, S = 2^49`: `2^67.00` (`2^80.13`). If the measured per-word price lands under `2^16`, keep `2^18` for margin rather than tightening.

**Size**: `guestWitnessDecoderSizeBound` = the measured size + `430` (the existing rule: one leanXMSS signature of slack, not two). Estimate: core (A to D, F to H) `~1.5k` instructions, `~4.5k` limbs; literals as `const` pairs at `2` limbs each: entries and arg/ret counts `3·1346`, `FnPre`, fused reader tables `~9k` numbers, `~26k` limbs; readers `10k` to `25k` limbs. Total `40k` to `60k`.

## 5. Proof architecture

* **Top**: `GuestKnowledgeSoundness P` directly: on a valid execution, `outputWithin P sizeBound budget (encodeGuestWitnessDecoderInput guest t) = some (encode (decode t.memory))`, then `guest_knowledge` (`Guest/EndFinal.lean:103`). This replaces `guestKnowledge_of_spec` / `_of_decode` (`Guest/DecoderProgram.lean:173`, `:197`), `Ram.compile`, the `2^7` and the 3-limb heap argument (`heapBound_lt`).
* **Middle**: a Lean function `decodeR` stating the RAM algorithm on abstract maps (`LT` as `addressIndex?`, the trie as the map of `firstEntered` over the replayed states, the unchecked step), with `decodeR t = decode t.memory` on valid executions via `decode_eq_numbered` (B, C, D, F lemmas).
* **Bottom**: each RAM routine refines its `decodeR` piece under a memory invariant (regions disjoint by high limb; tables as in A, C). Price: per routine, a closed bound summed into the budget with `ring` / `omega`, no kernel evaluation of runs.
* **Build speed**: the program as a generated `Array Instruction` built from a structured DSL (sequence, `if`, `while`, call) by a compiler proved once (correctness and price additivity); routine proofs are compositional Hoare triples with cost, never a `simp` over long straight-line code. Size by one `decide` in a firewall module, as `Ram/DecoderSize.lean` does today, now over `~50k` limbs, not `190k` cells. Literal checks (`FnPre`, fused offsets, entries) by `decide +kernel` over small lists.
* **Removed** once done: `Cost/Decoder/`, `Cost/Bounds/Guest/`, `Cost/Bounds/Decoder/`, `Cost/DecoderSize*`, `Cost/Flat*` parts used only by the decoder, `Ram/DecoderSize.lean`, the decoder's guest-specific `decide` tables. `Cost/Prices.lean`'s decoder half becomes the new closed-form prices.

## 6. Tasks

Dependencies in brackets. T0 is the only blocker; T4 and T5 start at once.

| task | content | needs | difficulty |
| --- | --- | --- | --- |
| T0 | structured RAM DSL, its compiler to `Machine.Program`, Hoare-with-cost rules, region and sparse-table invariant library, `input`/`output` helpers (share with the extractor's RAM plan if it has one) | | high |
| T1 | A + F: `LT` build and read, combined `gLog`, `DiscreteLogSpec` | T0 | low |
| T2 | G + B: program parse, unchecked replay, the lemma "states = the `S + 1` trace states" on valid executions | T0, T1 | medium |
| T3 | C + D: trie, filing, precondition, refinement of `entryTableT` / `frameVFastN` | T0, T1 | medium |
| T4 | E: inventory of the readers' `(j, v)`, generator changes in `scripts/decoder-tables`, fused tables and their `decide` checks | | medium |
| T5 | `decodeR` and `decodeR_eq : decodeR t = decode t.memory` (pure Lean, no RAM) | | medium |
| T6 | readers: seed, statement, `main`'s valuation, coverage slots | T0, T4, T5 | medium |
| T7 | readers: leanXMSS and leanSPHINCS | T0, T4, T5 | medium |
| T8 | readers: DA matrix and batching hints | T0, T4, T5 | low |
| T9 | reader: children's proofs (`vsPiOfA`, WHIR tables); the spike choosing direct code or the plan interpreter first | T0, T4, T5 | high |
| T10 | H: output order, prices with `encode_decode_length_le` | T6 to T9 | low |
| T11 | assembly: top theorem, price sum, measured size; statement change (`Statement/LeanVmGuest.lean:404`, `:418`), `statement.tex` (budget and size paragraphs, the model's sparse-address caveat, the closed honesty gap); delete the old chain | all | medium |

T6 to T9 run in parallel once T0, T4 and T5 land; T1 to T3 in parallel after T0.

Fallback freedoms, if a proof stalls:

* `unfoldsV_replay` (`Guest/Located/ReplayUnfolds.lean:30`) uses "first" only through `List.exists_of_findSome?_eq_some`; generalized to any frame map choosing an entered frame with its precondition, the decoder may keep the last entry (a plain overwrite). This changes the decoding, so it is a statement-side decision, not needed for C.
* The steps-free decoder (Section 2): only if B2 can locate each call at the frame its caller's `JUMP` cell names.
