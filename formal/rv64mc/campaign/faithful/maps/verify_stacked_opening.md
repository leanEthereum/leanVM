# Map: `verifier::verify_stacked_opening` on the faithful image (wave W1, track W)

The template is `Rv64mc/GenF/Tmpl/Verifier/VerifyStackedOpening.lean` (2,127 instructions, entry `0x800056a8` in `out/genF.elf`, `GenF.Idx` 54, `hashes.tsv` `a4bffefbf3398b80`, `GenF.Needs` 2432, frame `0x380`). `verify_whir` (with `derive_config`'s caller side, `Digest::from_halves`, `Transcript::sample`, `Transcript::checked`, every `E` product but two, and the drops of every local) is inlined into it. Label `N` is the instruction at `0x800056a8 + 4N` and the executor's state `⟨i, 2N, ret, top⟩` (the body interleaves one `Llabel` and one instruction, as in `Bytecode::new`). The call site `sN` is the `N`-th `Lcall` in template order; its callee is the `Link` field the `Lcall` names. Everything below was read off a listing of the template (`python3 …/scratchpad/asm.py <template>`, then a short annotator marking `sN`, callees and back-edges; immediates in it are hexadecimal), the Rust (`guest/verifier/src/lib.rs` 176 to 192, `guest/verifier/src/whir.rs` 251 to 365), the generated layouts (`Rv64mc/GenF/Layouts.lean`) and the Model (`Rv64mc/Model/Whir.lean`: `verifyStackedOpeningRust`, `verifyWhirRust`, `whirLevelsRust`, `foldRoundsRust`, `batchedRust`, `finalChecksRust`, `terminalWeightRust`). Nothing was run on the machine; the cut predicates below are to be checked by `capture.py`'s pc mode before the W4 proof starts.

Throughout: `sp` is the function's own stack pointer (entry `sp` minus `0x380`); `ALLOC` is `L.d_ALLOCATOR` (`x23` for most of the body, also slot `0x120`), `ALLOC + 8` its `HoleList`; `tr` the transcript (`a0` at entry, `x25`, slot `0x100`); `n` the number of claims; `ℓ` the level, `f = folds[ℓ]` its fold count, `r = log_inv_rates[ℓ]` its rate, `μ = log_n - |alphas|` after its rounds; `L = |folds|` the number of levels.

## 1. Arguments, result, layouts

- Entry: `a0 = tr`, `a1` = pointer to `root` (a `Digest` passed by value: the caller's 32-byte copy, which the callee owns and **overwrites**: `current_root = next_root` is the byte stores at labels 1077 to 1136 into `[a1, a1 + 32)`), `a2 = stack_log` (`log_n`), `a3 = log_inv_rate`, `a4` = the claims' pointer, `a5 = n`.
- Result `Result<(), VerifierError>` in `a0`, `a1` (labels 1449, 1450 from `x9`, `x8`): `Ok` is `a0 = 2^64 - 1` (the same sentinel every callee's `Result<(), _>` uses here: `grind_check`'s `a0` is compared with `x24 = -1`); `Err(e)` is `a0` = the variant's index. Codes produced in this function: 19 `WhirFinalQuery` (1976), 20 `WhirTerminal` (1993), 21 `WhirNoTerminalLevel` (1671, dead), 29 `StackedClaims` (60); every other code is a callee's, carried in `x22` or `x9`.
- `StackClaim = (StackWeight, E)`: 80 bytes, the weight at 0, the value at 64 (`Layouts.StackClaim`); the values are read at `claim + 64`, `+ 72` (labels 44, 45).
- `WhirConfig` (64 bytes): `log_inv_rates` at 0, `folds` at 24, `queries` (`&'static [usize]`, ptr and len) at 48; `Result<WhirConfig, _>`'s `Err` is word 0 `= 2^64 - 1` (label 101).
- `FoldRound` (32): `alpha` at 0, `beta` at 16. `Subspace` (48): `roots` at 0, `inverses` at 24.
- `GluedClaim` (80): `weight` at 0, `scalar` at 56, `fold_start` at 72. `GluedWeight` (56) is niche-encoded: word 0 `= 2^64 - 1` is `Ood(Vec<E>)` with the vector at 8 (cap 8, ptr 16, len 24); otherwise `Queries` with `queries: Vec<u64>` at 0, `query_weights: Vec<E>` at 24, `message_log` at 48.
- `Transcript` (360): the sponge at 0 (its `ground: Option<E>` at 0, tag in bit 0 of word 0, value at 8; `state` at 24), `checked` the byte at 352 (`0x160`, read at 1719 and 1844).
- `Result<Vec<_>, _>` returned through a slot: word 0 `= 2^64 - 1` is `Err`, the code at word 1 (labels 312, 628, 653, 665, 692, 729, 1477, 1704, 1718, 1827).

## 2. The frame (`0x380` bytes)

Slots are reused; "from" and "until" are labels. `cap, ptr, len` triples are `Vec` headers.

| slot | written at | holds |
| --- | --- | --- |
| `0x318` to `0x378` | 1 to 13 | `s11` .. `s0`, `ra` (restored 1451 to 1463) |
| `0xe0` | 17 | `root`'s pointer (`a1`) |
| `0xf8` | 16 | `log_n` (`a2`) |
| `0x110`, `0xf0` | 22, 23 | `n`, `16 n` |
| `0x108` | 39 or 63 | `values`' pointer (8 when `n = 0`); its cap is `n` |
| `0x100`, `0x120` | 145, 144 | `tr`, `ALLOC` |
| `0x1f0`, `0x1f8`, `0x200` | `powers` (80) | `scales` |
| `0x208`, `0x210`, `0x218` | 83 to 85 | `evaluate_basis`' environment (closure 1): claims' pointer, `n`, `&scales` (`sp + 0x1f0`) |
| `0x220` to `0x258` | `derive_config` (96) | the `Result<WhirConfig>`; from 604 the `Subspace` (`roots` `0x220`..`0x230`, `inverses` `0x238`..`0x248`); also callee result slot at 304 |
| `0xa0`, `0xd8` | 124, 103 | `log_inv_rates`' cap, ptr (len not kept: equal to `L`) |
| `0xd0`, `0xb8`, `0xb0` | 119, 125, 146 | `folds`' cap, ptr, len (`L`) |
| `0x98`, `0x80`, `0x90` | 123, 176, 141 | `queries`' ptr, len, len + 1 |
| `0x88`, `0x60` | 122, 138 | `min(|folds|, |log_inv_rates|)` (the zip's length), `L - 1` |
| `0x78` | 171 | `0x7ffffffffffffff8` (the `32 f` capacity check, 1286 to 1299) |
| `0xe8`, `0xc0` | 136/1291, 147 | `ℓ`, `ℓ + 1` |
| `0xa8` | 149 | `r` until 609; from 654 `high`'s cap |
| `0xc8` | 148 | `f` until 633; from 662 the OOD point's ptr; from 1822 `tail`'s ptr |
| `0x260`, `0x268`, `0x270`; `0x170` | 110 to 112; 179, 554 | `alphas`; its length cached |
| `0x278`, `0x280`, `0x288` | 113 to 115, 975, 1071 | `glued` |
| `0x290`, `0x298`, `0x2a0`; `0x178`, `0x1d8` | 172 to 175, 569; 173/560, 568 | `rounds` (cap `f`, exact); its ptr and len cached |
| `0x1d0`, `0x1c8` | 344, 345, 595 | `claim` (`c0`, `c1`); after the final sumcheck `0x1c8`, `0x1d8` (1846, 1831) |
| `0x160`, `0x40` | 191, 192 | `μ`, `8 (μ + 1)` (the inverses' size) |
| `0x300`, `0x308`, `0x310` | `subspace_roots` (188); `Subspace::at` (818); `concat` (1878) | `roots` before 604; then `what` per query; then the rotated point |
| `0x130`, `0x138` | 599, 607 | `inverses`' ptr, cap |
| `0x2c0` to `0x2e0` | every callee | result slot (`next_scalars`, `read_ood`, `sample_queries`, `merkle`, `lanes_of`, `sumcheck`, `multilinear_eval`, `evaluate`) and argument area (`concat`'s two slices) |
| `0x118`, `0x1c0`, `0x1b8`, `0x1e0`, `0x1e8`, `0x190`, `0x188`, `0x180`, `0x1a0` to `0x1b0`, `0x128` to `0x158`, `0x168` | 321 to 580 | fold round temporaries: the 4-scalar table (ptr `0x118`, cap `0x1c0`), rounds left `0x1b8`, `u0` `0x1e0`/`0x1e8`, partial products |
| `0x128`, `0x0` | 632, 642 | non-final: `halves`' cap, ptr; final (1478): `folded`'s cap |
| `0x48`, `0x50`, `0x58`, `0x30` | 637 to 696 | `next_root`'s four words |
| `0xa8`, `0x158`, `0x150` | 654, 650, 652 | `high` |
| `0x70`, `0xc8`, `0x68`; `0x8`, `0x28` | 666, 662, 664; 731, 693 | the OOD point; the OOD value |
| `0x10`, `0x18` | 732, 733 | `lambda` |
| `0x38`, `0x148`, `0x140` | 695, 690, 694 | `queries` (positions) |
| `0x2e8`, `0x2f0`, `0x2f8` | `powers` (714) | `query_weights` |
| `0x20`, `0x118` | 728, 726 | `words`' cap, ptr (len in `x25`) |
| `0x198`, `0x1a0`, `0x1c0`, `0x1a8`, `0x1b0`, `0x1b8`, `0x1e0`, `0x1e8` | 801 to 812 | the batched loop's cursors (queries, words, weights), bytes left, `batched` |
| `0x1e0` | 1686 | final: `2^μ` |
| `0x1b8`, `0x1c0`, `0x1e8` | 1721, 1722, 1717 | final: `checked`, `words`' ptr, cap |
| `0x2a8`, `0x2b0`, `0x2b8` | `from_elem` (1809), `concat` (1861) | `vec![None; μ]`, then `point` |

Callee-saved registers across the level loop (label 147 on): `x23 = ALLOC` (reloaded from `0x120` where clobbered), `x25 = tr` (from `0x100`), `x24 = 2^64 - 1`, `x22`, `x20` the claim (`c0`, `c1`) at the loop's head.

## 3. Regions

Status: **P** proved by the pilot (its Lean names), **new**, **dead** (refuted by a branch, no proof of its body). Instr. counts template instructions; pcs are `2N`.

| # | labels | instr. | Rust construct | loops (head, back-edge) | call sites | status |
| --- | --- | --- | --- | --- | --- | --- |
| R0 | 0 to 13 | 14 | prologue | | | new |
| R1 | 14 to 63 | 50 | `values = claims.map(value).collect()` (`with_capacity(n)`, exact), `require(n <= 512)`; its `Err` path frees `values` and jumps to 1446 | copy 44, 50 | s0 aff 31, s1 dealloc 59 | new |
| R2 | 64 to 102 | 39 | `transcript.sample()` (inlined: `ground.take()`, else `duplex`), `scales = powers(..)`, the closure's environment, `target = dot(&scales, &values)`, `derive_config` (its `Err` to 1427) | | s2 duplex 72, s3 powers 80, s4 dot 89, s5 deriveConfig 96 | new |
| R3 | 103 to 146 | 44 | `verify_whir`'s locals: config fields to slots, `alphas`, `glued` empty, the zip's length (0 to 1636, dead), level 0's `f`, `r`, the `32 f` overflow check (to 1309, dead) | | | new |
| R4 | 147 to 177 | 31 | the level loop's head: `rounds = Vec::with_capacity(f)` | | s6 aff 156 | new |
| R5a | 304 to 367 | 64 | fold round: `next_scalars(4)`, the 4-index bounds checks (to 2054 to 2077, dead), `grind_check(7)`, `alpha`, `beta` (two inlined samples) | round loop: head 304 | s10 nextScalars 308, s11 grindCheck 340, s12 duplex 354, s13 duplex 365 | new |
| R5b | 368 to 447 | 80 | the claim's update, first products (inlined `E` products: 3 `clmul` each plus the reduction) | | s14 to s19 clmul (372, 378, 385, 391, 397, 405) | new |
| R5c | 448 to 545 | 98 | the claim's update, last products | | s20 to s25 clmul (448, 455, 461, 528, 534, 540) | new |
| R5d | 546 to 593, 220 to 303 | 132 | `alphas.push(alpha)`, `rounds.push(..)`, drop of the table, the claim's final reduction, `j += 1` | back-edges 575, 585 (to 220, forward in execution); exit 303 to 181; 589, 593 resume after growth | s26 dealloc 581, s27 growOne<E> 588, s28 growOne<FoldRound> 592 | new |
| R6 | 178 to 219, 594 to 619 | 68 | `mu`, `Subspace::new(mu)` (`subspace_roots`, then `inverses` by `K::inv`), `block_length`, `leaf_words`, the final-level test (to 1466) | inverses 211, 217 | s7 subspaceRoots 188, s8 aff 200, s9 inv 213 | new (178 to 180 dead: `f > 0`) |
| R7 | 620 to 733 | 114 | non-final reads: `next_scalars(2)` (`halves`, bounds checks to 2092, 2098 dead), `high = next_scalars(f)`, `read_ood(μ)`, `grind_check(17)`, `queries[ℓ]` (to 2104, dead), `sample_queries`, `lambda` (inlined sample), `query_weights = powers(..)`, `merkle` | | s29 nextScalars 624, s30 nextScalars 647, s31 readOod 659, s32 grindCheck 672, s33 sampleQueries 687, s34 duplex 705, s35 powers 714, s36 merkle 723 | new |
| R8a | 734 to 744, 799 to 870 | 83 | the batched loop's entry and first half: `what = subspace.at(x)`, `novel_eval(&high, &what)`, `what[μ]` (to 2080, dead), the `K × E` correction (2 `clmul`), `lanes_of(row)`, `fold_row` | batched: head 799 | s37 at 818, s38 novelEval 826, s39 clmul 835, s40 clmul 850, s41 closure0 864, s42 foldRow 870 | new |
| R8b | 871 to 916, 745 to 798 | 100 | second half: `query_weight × (..)` (3 `clmul`), drop of `what`, the product's reduction, `batched +=`, cursors, the exit tests 798 to 800 (to 919) | back-edges 906, 916 (to 745) | s43 to s45 clmul (888, 894, 900), s46 dealloc 912 | new |
| R9a | 917 to 975, 1301 to 1304 | 63 | drop of `words`, `lambda × ood_value`, `glued.push(Ood)` | 1304 resumes at 957 | s47 dealloc 927, s48 to s50 clmul (936, 944, 951), s62 growOne<GluedClaim> 1303 | new |
| R9b | 976 to 1071, 1305 to 1308 | 100 | `lambda2 = lambda × lambda`, `lambda2 × batched`, `glued.push(Queries)` | 1308 resumes at 1048 | s51 to s56 clmul (979, 985, 991, 1031, 1037, 1043), s63 growOne<GluedClaim> 1307 | new |
| R10 | 1072 to 1136 | 65 | `current_root = next_root` (`from_halves`, 32 byte stores at `root`) | | | new |
| R11 | 1137 to 1193 | 57 | end of the level's scope: drops of `high`, `halves`, `roots`, `inverses`, `rounds` | | s57 to s61 dealloc (1145, 1158, 1169, 1179, 1190) | new |
| R12 | 1194 to 1300 | 107 | the claim's last reduction (`claim + lambda ood + lambda2 batched`), next level's `f`, `r`, the `32 f` check (to 1309), back to 147; the zip exhausted (to 1594, dead) | level loop back-edge 1300 to 147 | | new |
| R13 | 1466 to 1487, 1686 to 1718 | 55 | final level: `folded = next_scalars(2^μ + f)`, `grind_check(17)`, `queries[ℓ]` (to 2123, dead), `sample_queries`, `merkle`, `checked()` (to 1804 if unchecked) | | s75 nextScalars 1472, s76 grindCheck 1483, s90 sampleQueries 1698, s91 merkle 1713 | new |
| R14 | 1719 to 1803 | 85 | final checks: per query `fold_row(lanes_of(row), x, &rounds) == novel_eval(&folded, &subspace.at(x))` (mismatch to 1964), then drop of `words` | final checks: head 1736, back-edges 1767, 1778 (to 1731) | s92 closure0 1743, s93 foldRow 1749, s94 at 1756, s95 novelEval 1763, s96 dealloc 1773, s97 dealloc 1800 | new |
| R15 | 1804 to 1898 | 95 | `vec![None; μ]`, `sumcheck(.., 3, ..)`, its drop, `checked()` (to 1961), `point = [alphas, tail].concat()`, the rotation `[point[6..], point[..6]].concat()` (bounds to 2117, dead), `evaluate_basis` (closure 1), its argument's drop | | s98 fromElemGlobal 1809, s99 sumcheck 1819, s100 dealloc 1840, s101 concat 1861, s102 concat 1878, s103 closure1 1884, s104 dealloc 1894 | new |
| R16 | 1899 to 1928 | 30 | `for g in &glued { weight += g.scalar * g.weight.evaluate(&point[g.fold_start..])? }` | glued: head 1905, back-edge 1928 | s105 evaluate 1915, s106 mul 1924 | **P** `eval_ok` (`EHead` at 1905; parts `ebody_ok`, `eloop_ok`); **re-state** |
| R17 | 1929 to 1943, 1981 to 1995 | 30 | `folded[..2^μ]` (to 2110, dead), `multilinear_eval`, `terminal = weight × residual`, the verdict (`Ok` or 20) | | s107 multilinearEvalE 1937, s110 mul 1985 | new |
| R18 | 1944 to 1980, 1996 to 2053 | 95 | the final level's exits: drops of the `None` vector (`sumcheck`'s `Err`), `what` (mismatch: code 19), `point`, `tail`, `words` (unchecked only), `queries`, then `folded` through 1561 or 1569 | 2051, 2053 (to 1569, 1561: shared drop code) | s108, s109, s111 to s114 dealloc (1953, 1971, 2011, 2021, 2035, 2045) | new |
| R19 | 1488 to 1555 | 68 | the non-final level's error exits: drops of `query_weights`, `queries`, the OOD point, `high`, entering at 1508, 1503, 1498, 1494, 1490, 1488 | | s77 to s80 dealloc (1517, 1529, 1540, 1552) | new |
| R20 | 1556 to 1593 | 38 | drops of `halves` (or `folded`), `roots`, `inverses` | 1583, 1593 (to 1326) | s81 to s83 dealloc (1565, 1578, 1589) | **P** `drop_full_ok` (`dropH_ok` 1556, `dropI_ok` 1571, `dropJ_ok` 1582); entries 1561, 1569 **new** |
| R21 | 1309 to 1325 | 17 | `capacity_overflow` (dead); the round's error exits (1311 `next_scalars`, 1313 `grind_check`: drop of the table) | | s64 capacityOverflow 1310, s65 dealloc 1321 | new (1309, 1310 dead) |
| R22 | 1326 to 1448 | 123 | drops of `rounds`, `glued` (elements, then buffer), `alphas`, `log_inv_rates`, `folds`, `scales`, `values` | glued elements: head 1360, back-edges 1373, 1375, 1377, 1379 | s66 to s74 dealloc (1333, 1354, 1368, 1389, 1400, 1411, 1422, 1434, 1445) | **P** `drop_ok` (`dropA_ok` 1326, `region_ok` 1337 to 1380 with `head_ok`, `free_ok`, `next_ok`, `loop_ok`; `dropB_ok` 1380 to `dropG_ok` 1438); entries 1427, 1429, 1446 **new** |
| R23 | 1449 to 1465 | 17 | epilogue: `a0 = x9`, `a1 = x8` | | | new (in the theorem) |
| R24 | 1594 to 1685 | 92 | `Err(WhirNoTerminalLevel)`: a second copy of the glued drop, then `glued`, `alphas`, `log_inv_rates`, `folds`, joining 1429, 1438 | glued copy: head 1614, back-edges 1627, 1629, 1631, 1633; joins 1684, 1685 | s84 to s89 dealloc (1608, 1622, 1645, 1657, 1667, 1679) | dead |
| R25 | 2054 to 2126 | 73 | panic stubs | | s115 to s118, s120, s122 to s124, s127 panicBoundsCheck; s121, s125, s126 sliceIndexFail; s119 halt 2079 | dead but 2078, 2079 (`halt`, from 34, 159, 203: an inlined allocation failed) |

Sum: 2,127. The pilot's share is R16, R20 (from 1556) and R22 (from 1326): 30 + 161 = 191 instructions.

## 4. Loops

Nine loops; the other twenty back-edges (by address) are forward jumps in execution (a loop's exit or a shared tail laid out earlier, or the resume after a `grow_one`).

| loop | head, back-edges | Rust | invariant's Model shape |
| --- | --- | --- | --- |
| values copy | 44; 50 | `claims.iter().map(|(_, v)| *v).collect()` | `j` copied: `x10 = values + 16 j`, `x11 = claims + 80 j + 72`; `EArrayAt values (claims.take j).map (·.2)` |
| inverses | 211; 217 | `roots.iter().map(K::inv).collect()` (in `Subspace::new`) | `x8 = roots + 8 j`, `x18 = inv + 8 j`, `x9 = roots + 8 (μ + 1)`; `KArrayAt inv ((roots.take j).map kInvK)`; at the exit `SubspaceRust.new μ = some ⟨roots, roots.map kInvK⟩` |
| fold rounds | 304; cycle 304 → 575/585 → 220 → 303 → 304 (exit 303 to 181) | `for _ in 0..fold_count` | `FR j`: after `j < f` rounds, with `(c_j, as_j, rs_j)` the Model's: `foldRoundsRust f c₀ as₀ = do (c_j, as_j, rs_j) ← (j rounds); (c, as, rs) ← foldRoundsRust (f - j) c_j as_j; pure (c, as, rs_j ++ rs)` (a `foldRoundsRust_split` lemma, by induction on `j`: the definition is head-first); memory: `alphas = as_j`, `rounds = rs_j` (cap `f`), claim in `x22`, `x20`; `x27 = f - j` |
| levels | 147; 1300 | `for (level, ..) in zip(..).enumerate()` | `Lv ℓ`: `TranscriptAtH` at the state `t_ℓ` and `WhirLocalsAt sp ⟨claim, alphas, glued, root⟩` such that `(verifyWhirRust ..).run t₀ = (whirLevelsRust logN config basis ℓ (zip.drop ℓ) s_ℓ).run t_ℓ` (the levels before `ℓ` were all non-final and returned) |
| batched | 799 (first entry from 744); 906, 916 (to 745, then 798 to 800) | `for ((&q, row), &w) in queries.iter().zip(words).zip(&query_weights)` | `BInv t`: `((qs.zip ws).zip qw).take t).foldlM (batchedStep sub μ (lanesOfRust ℓ) rs high) 0 = some b_t`, `b_t` in `x8`, `x27`; cursors `x30 = qs + 8 t`, `x29 = ws + 16 t`, `x7 = qw + 16 t`; bytes left `x23`, `x12`, `x10`; the live set the level's (each iteration's `what` and row freed) |
| final checks | 1736 (first entry from 1730); 1767, 1778 (to 1731) | `for (&q, row) in queries.iter().zip(words)` | `FC t`: `((qs.zip ws).take t).forM check = some ()` (the `finalChecksRust` prefix); `x25 = qs + 8 t`, `x23 = ws + 16 t`, `x21 = 8 (|qs| - t)`, `x22 = 16 (|ws| - t)` |
| glued (terminal) | 1905; 1928 | `for glued_claim in &glued` | pilot's `EHead k` (`k` claims left, `x21` the cursor, `x23 = 80 k`) **plus** the sum: `x19`, `x20 = (glued.take (|glued| - k)).foldlM step w₀`, the `terminalWeightRust` prefix, `w₀` closure 1's value |
| glued drop | 1360 (entry 1347); 1373, 1375, 1377, 1379 (to 1358, 1348) | `drop_in_place::<[GluedClaim]>` | pilot's `HeapSt` with `elems` (`Region.lean`), unchanged |
| glued drop, copy | 1614; 1627, 1629, 1631, 1633 | the same, on `WhirNoTerminalLevel`'s path | dead |

The non-loop back-edges: 303 (rounds' exit to 181), 589, 593, 1304, 1308 (resume after `grow_one`), 1583, 1593, 1684, 1685, 2051, 2053 (shared drop tails).

## 5. Parts and cut points

Twenty-two proof parts: nineteen new (A1 to A17, A19, A20) and three from the pilot (A18, A21, A22), plus the epilogue in the whole-function theorem and the dead regions. Each new part is one executor run, at most 147 instructions and 8 calls, cut at loop heads and after calls; its exits are cuts or the stops below. `waves.md` planned 18 parts by size; the calls (115 outside the stubs) make it 22.

| part | regions | instr. | calls | entry cut | exit cuts (and error exits) |
| --- | --- | --- | --- | --- | --- |
| A1 | R0 to R3 (0 to 146) | 147 | 6 (s0 to s5) | C0 | C2 `Lv 0` at 147; `XS` at 1446 (`StackedClaims`); `XC` at 1427 (`derive_config`'s `Err`); halt 2078 (allocation failed); 1309, 1636 refuted |
| A2 | R4 (147 to 177) | 31 | 1 (s6) | C2 `Lv ℓ` | C3 `FR 0` at 304; halt; 178 refuted (`f > 0`) |
| A3 | R5a (304 to 367) | 64 | 4 (s10 to s13) | C3 `FR j` | C3a at 368; 1311, 1313 (to A20); 2054 to 2077 refuted |
| A4 | R5b (368 to 447) | 80 | 6 | C3a | C3b at 448 |
| A5 | R5c (448 to 545) | 98 | 6 | C3b | C3c at 546 (or 586) |
| A6 | R5d (546 to 593, 220 to 303) | 132 | 3 (s26 to s28) | C3c | C3 `FR (j + 1)` at 304; C4 at 181 (`j + 1 = f`) |
| A7 | R6 (178 to 219, 594 to 619) | 68 | 3 (s7 to s9) | C4 | C5 at 620 (non-final) or C11 at 1466 (final); halt |
| A8 | R7 (620 to 733) | 114 | 8 (s29 to s36) | C5 | C6 at 734; 1488, 1490, 1494, 1498, 1503, 1508 (to A20); 2092, 2098, 2104 refuted |
| A9 | R8a (734 to 744, 799 to 870) | 83 | 6 (s37 to s42) | C6 (734) or C7 `BInv t` (799) | C7a at 871; 917 (no queries); 2080 refuted |
| A10 | R8b (871 to 916, 745 to 798) | 100 | 4 (s43 to s46) | C7a | C7 `BInv (t + 1)` at 799; C8 at 919 |
| A11 | R9a (917 to 975, 1301 to 1304) | 63 | 5 | C8 (917 or 919) | C9 at 976 |
| A12 | R9b (976 to 1071, 1305 to 1308) | 100 | 7 | C9 | C10 at 1072 |
| A13 | R10, R11 (1072 to 1193) | 122 | 5 (s57 to s61) | C10 | C10a at 1194 |
| A14 | R12 (1194 to 1300) | 107 | 0 | C10a | C2 `Lv (ℓ + 1)` at 147; 1594, 1309 refuted |
| A15 | R13 (1466 to 1487, 1686 to 1718) | 55 | 4 | C11 | C12 at 1719; 1488 (to A20, then 1571), 1485 (to 2050); 1779 and 1783, two four-instruction stubs among R14's labels that belong to this run, to 2049 and 2039; 2123 refuted |
| A16 | R14 (1719 to 1803) | 85 | 6 (s92 to s97) | C12 | C13 `FC t` at 1736 is internal (loop by `Total.loop`); C14 at 1804; 1964 (mismatch, to A19) |
| A17 | R15 (1804 to 1898) | 95 | 7 (s98 to s104) | C14 | C15 at 1899; 1944 (`sumcheck`'s `Err`), 1961 (unchecked), to A19; 2117 refuted |
| A18 | R16 (1899 to 1928) | 30 | 2 | C15 | C16 at 1929; 1996 (`evaluate`'s `Err`); 2086 refuted |
| A19 | R17, R18 (1929 to 2053) | 125 | 8 (s107 to s114) | C16, 1944, 1961, 1964, 1996, 2039, 2049, 2050 | `D1` at 1561 or `D2` at 1569 (into A21); 2110 refuted |
| A20 | R21, R19 (1309 to 1325, 1488 to 1555) | 85 | 6 (s64, s65, s77 to s80) | 1311, 1313; 1488 to 1508 entries | `D0` at 1556, `D3` at 1571, `M` at 1326 |
| A21 | R20 (1556 to 1593) | 38 | 3 | `D0` 1556 (pilot), `D1` 1561, `D2` 1569 (new) | `M` at 1326 |
| A22 | R22 (1326 to 1448) | 123 | 9 | `M` 1326 (pilot), `XC` 1427, 1429, `XS` 1446 (new) | `X` at 1449 |

The whole-function theorem composes A1 to A22 with the epilogue (1449 to 1465, from `X`), the level loop by induction on `L - ℓ`, and the round, batched and final-check loops inside their parts' lemmas. Dead: R24 (from 1594 and 1636: `DeriveConfigC`'s post gives `|folds| = |log_inv_rates| = |queries| ≥ 1`, so the zip has length `L`, level `L - 1` is final, and the tests at 120 and 1197 never take their branch), and R25's stubs (every bounds check is refuted by a callee's post or a Model fact, section 9).

### Cut predicates

Common to every cut from C2 on (`VFr`): `x2 = sp`; the fixed slots `0xe0`, `0xf8`, `0x100`, `0x108`, `0x110`, `0xf0`, `0x120`, `0x1f0` to `0x218`, `0xa0`, `0xd8`, `0xd0`, `0xb8`, `0xb0`, `0x98`, `0x80`, `0x90`, `0x88`, `0x60`, `0x78`, `0xe8`, `0xc0` as in section 2; `WhirConfigAtH` for the config's two vectors at the copied pointers; `scales` and `values` as `EVecAtH`; the claims (`StackClaimAtH`, kept: outside the write set); `TranscriptAtH M tr t` at the cut's Model state `t`; `AllocAt env.alloc M h (own ++ E)` with `own` the function's blocks at that cut (table below) and `E` the caller's live set; `FrameW (WrV env sp E) M0 M` with `WrV` the stack below `sp + 0x318`, the allocator's static, the heap outside `E`, and the 32 bytes at `root` (P1's `WrN` plus the root); `env.Static M`; `M.code = M0.code`. The Model state is a pair: the transcript `t` and the remaining computation, which every cut names as a `TM` term whose run from `t` gives the function's result (as section 4's `Lv ℓ`).

The function's own blocks (`own`) at each cut, by name: `V` values, `S` scales, `R` `log_inv_rates`, `F` folds, `A` alphas (none while its cap is 0), `G` glued's buffer and every element's vectors (`elems`), `Rd` rounds, `T` the round's table, `Ro` roots, `Iv` inverses, `H` halves, `Hi` high, `O` the OOD point, `Q` queries, `W` query weights, `Wd` words, `Wh` what, `Fo` folded, `N` the `None` vector, `Tl` tail, `Pt` point, `Rt` the rotated point.

| cut | label (pc) | registers | slots live beyond `VFr` | `own` | Model state |
| --- | --- | --- | --- | --- | --- |
| C0 | 0 (0) | `a0` to `a5` | | none | `verifyStackedOpeningRust root log_n rate claims` from `t₀` |
| C2 `Lv ℓ` | 147 (294) | `x27 = f`, `x16 = r`, `x10 = ℓ + 1`, `x13 = 32 f`, `x14 = |queries|`, `x9 = 0x7ff..f8`, `x22`, `x20` claim, `x23`, `x24`, `x25` | alphas `0x260` to `0x270`, glued `0x278` to `0x288` | V S R F A G | `whirLevelsRust logN cfg basis ℓ (zip.drop ℓ) s_ℓ` from `t_ℓ` |
| C3 `FR j` | 304 (608) | `x27 = f - j`, `x22`, `x20` claim, `x23`, `x24`, `x25` | `0xa8 = r`, `0xc8 = f`, rounds `0x290` to `0x2a0` (len `j`), `0x178`, `0x1d8`, `0x170` | V S R F A G Rd | `foldRoundsRust (f - j) c_j as_j` then the level's rest |
| C3a | 368 (736) | `alpha` in `x8`, `x27`; `beta` in `x23`, `x9`; table words in `x19`, `x21`, `x26`, `x18` | `0x118`, `0x1c0` (table), `0x1b8 = f - j`, `0x1e0`, `0x1e8` (`u0`), `0x190`, `0x178` (`c1`), `0x1d0`, `0x1c8` (claim) | + T | after `nextScalars 4`, `grindCheck 7`, two `sample`s |
| C3b, C3c | 448, 546 | partial products | the round temporaries `0x128` to `0x1b0` | + T | pure: the claim's formula |
| C4 | 181 (362) | `x22`, `x20` claim | `0x170 = |alphas|` | V S R F A G Rd | `foldRoundsRust` done: `(claim, alphas, rounds)` |
| C5 | 620 (1240) | `x9 = μ`, `x20 = block_length`, `x18 = leaf_words`, `x21` rounds' ptr | `0x160 = μ`, `0x40`, Subspace `0x220` to `0x248`, `0x130`, `0x138` | + Ro Iv | `SubspaceRust.new μ = some sub`; the non-final branch |
| C6 | 734 (1468) | `x19 = |queries|`, `x25 = |words|`, `x28 = ALLOC` | halves `0x128`, `0x0`; root words `0x48`, `0x50`, `0x58`, `0x30`; high `0xa8`, `0x158`, `0x150`; OOD `0x70`, `0xc8`, `0x68`, value `0x8`, `0x28`; `lambda` `0x10`, `0x18`; queries `0x38`, `0x148`, `0x140`; weights `0x2e8` to `0x2f8`; words `0x20`, `0x118` | + H Hi O Q W Wd | after `commit`, `nextScalars f`, `readOodRust μ 15`, `grindCheck 17`, `sampleQueriesRust`, `sample`, `merkle` |
| C7 `BInv t` | 799 (1598) | section 4 | as C6, plus `0x198`, `0x1a0`, `0x1c0`, `0x1a8`, `0x1b0`, `0x1b8` from the first iteration | as C6 | `BInv t` |
| C7a | 871 (1742) | `fold_row`'s value in `x10`, `x11`; correction parts `x19`, `x24`, `x8` and slots `0x190`, `0x188`, `0x180`, `0x168` | as C7 | + Wh (the row consumed by `fold_row`) | `batchedStep`'s first half |
| C8 | 919 (1838) (or 917) | `batched` in `x8`, `x27` | as C6 | as C6 | `batchedRust .. = some b` |
| C9 | 976 (1952) | `x19`, `x21` = `lambda` limbs; `x24` | glued len `0x288` (+1) | − Wd; `O` now in G | `claim + lambda ood`, `glued ++ [ood]` |
| C10 | 1072 (2144) | `x22`, `x21` = `lambda2 batched` partial | | `Q`, `W` now in G | `glued ++ [queries]` |
| C10a | 1194 (2388) | | root bytes at `[root, root + 32)` = `next_root` | V S R F A G | `whirLevelsRust .. (ℓ + 1) rest ⟨claim', alphas, glued', nextRoot⟩` |
| C11 | 1466 (2932) | `x9 = μ`, `x12 = f`, `x20`, `x18` as C5 | as C5 | + Ro Iv | the final branch |
| C12 | 1719 (3438) | `x27`, `x26`, `x9` queries; `x22 = |words|` | `0x128`, `x24`, `x8` folded; `0x1e0 = 2^μ`; `0x1e8`, `0x1c0` words; `0x1b8 = checked` | + Fo Q Wd | after `nextScalars (2^μ + f)`, `grindCheck 17`, `sampleQueriesRust`, `merkle` |
| C13 `FC t` | 1736 (3472) | section 4 | as C12 | as C12 | `FC t` |
| C14 | 1804 (3608) | | as C12 | − Wd if checked | `finalChecksRust .. = some ()` or unchecked |
| C15 | 1899 (3798) | `x9 = point`, `x18 = |point|`, `x19`, `x20` = closure 1's value | tail `x22`, `0xc8`, `0x68`; claim `0x1c8`, `0x1d8`; point `0x2a8` to `0x2b8` | + Tl Pt (N, Rt freed) | after `sumcheck`; `basis (rotate point) = some w₀` |
| C16 | 1929 (3858) | `x19`, `x20` = the terminal weight | as C15 | as C15 | `terminalWeightRust .. = some w` |
| `D0`, `D1`, `D2`, `D3` | 1556, 1561, 1569, 1571 | `x9` the result word, `x8` | pilot's `Mid` (blocks still to free) | the blocks still to free | the result fixed |
| `M` | 1326 (2652) | `x21` rounds' ptr, `x22`, `x9` result | pilot's `Mid` | V S R F A G Rd (rounds may be cap 0) | the result fixed |
| `X` | 1449 (2898) | `x9`, `x8` = `a0`, `a1` | | none (`live' = E`) | the result |

The pilot's `Mid` and `HeapSt` carry `fin = E` (the caller's live set) once `rem` is the function's own blocks, which gives the scoped post (`live' = live`).

## 6. Allocator sites (49)

Every `allocate_first_fit` call is followed by the inlined `used += size` (alloc_site: the load and store through `x23`) and its failure goes to `halt` (2078, `HaltH`; under `Room` refuted by `galloc_none_not_room`); every `deallocate` by the inlined `used -= size` (dealloc_site, `AllocPend.sub`). Sizes are what `a3` holds; alignment 8 everywhere.

| site | label | block | size | update | on the paths |
| --- | --- | --- | --- | --- | --- |
| s0 aff | 31 | `values` | `16 n` (skipped when `n = 0`) | 35 to 41 | entry |
| s6 aff | 156 | `rounds` | `32 f` | 160 to 164 | each level |
| s8 aff | 200 | `inverses` | `8 (μ + 1)` | 204 to 208 | each level |
| s27 growOne<E> | 588 | `alphas` | `GrowOneSpecT env 8 16` (`total_image_e`), header `sp + 0x260` | inside | each round where full |
| s28 growOne<FoldRound> | 592 | `rounds` | `GrowOneSpecT env 8 32` (`total_image_foldRound`), header `sp + 0x290` | inside | never: `rounds` has capacity `f` and takes `f` pushes (557 refutable) |
| s62, s63 growOne<GluedClaim> | 1303, 1307 | `glued` | `GrowOneSpecT env 8 80` (`total_image_gluedClaim`), header `sp + 0x278` | inside | each non-final level where full |
| s1 dealloc | 59 | `values` | `16 n` | 1446 to 1448 | `StackedClaims` |
| s26 dealloc | 581 | the round's table | `16 cap` | 582 to 584 | each round |
| s46 dealloc | 912 | `what` | `8 cap` | 913 to 915 | each query, non-final |
| s47 dealloc | 927 | `words` | `16 cap` | 928 to 930 | each non-final level |
| s57 to s61 dealloc | 1145, 1158, 1169, 1179, 1190 | `high`, `halves`, `roots`, `inverses`, `rounds` | `16 cap`, `16 cap`, `8 cap`, slot `0x40`, `32 cap` | after each | each non-final level |
| s65 dealloc | 1321 | the table | `16 cap` | 1322 to 1324 | `grind_check(7)` failed |
| s66 to s74 dealloc | 1333, 1354, 1368, 1389, 1400, 1411, 1422, 1434, 1445 | `rounds`, an element's second vector, an element's `queries`, `glued`, `alphas`, `log_inv_rates`, `folds`, `scales`, `values` | `32 cap`, `16 cap`, `8 cap`, `80 cap`, `16 cap`, `8 cap`, `8 cap`, `16 cap`, slot `0xf0` | after each | every exit after 1326 (pilot) |
| s77 to s80 dealloc | 1517, 1529, 1540, 1552 | `query_weights`, `queries`, the OOD point, `high` | `16 cap`, `8 cap`, `16 cap`, `16 cap` | after each | non-final errors |
| s81 to s83 dealloc | 1565, 1578, 1589 | `halves` or `folded`, `roots`, `inverses` | `16 cap`, `8 cap`, `x18` (slot `0x40`) | after each | every exit after 1556 (pilot) |
| s84 to s89 dealloc | 1608 to 1679 | the glued copy, `glued`, `alphas`, `log_inv_rates`, `folds` | | | dead |
| s96, s97 dealloc | 1773, 1800 | `what`, `words` | `8 cap`, `16 cap` | after each | final, checked |
| s100, s104 dealloc | 1840, 1894 | `vec![None; μ]`, the rotated point | `24 cap`, `16 cap` | after each | final |
| s108, s109 dealloc | 1953, 1971 | `vec![None; μ]`, `what` | `24 cap`, `8 cap` | after each | `sumcheck` failed; a final check failed |
| s111 to s114 dealloc | 2011, 2021, 2035, 2045 | `point`, `tail`, `words`, `queries` | `16 cap`, `16 cap`, `16 cap`, `8 cap` | after each | every final exit (`words` only unchecked) |

3 `allocate_first_fit`, 42 `deallocate`, 4 `grow_one`, no `do_reserve`: 49. Every other block is allocated inside a callee (`ContractTH` with `FreshH`) and freed here, so the function is **scoped** (`ScopedTH`/`ScopedXTH`: `live' = live`); `waves.md`'s W4 row says `alloc`.

## 7. Call sites and contracts (128)

| callee (`Link` field) | sites | arguments | contract | owner |
| --- | --- | --- | --- | --- |
| `allocateFirstFit` | s0, s6, s8 | `a0` slot (`sp + 0x220`, `0x220`, `0x2c0`), `a1 = ALLOC + 8`, `a2 = 8`, `a3` size | `AffSpecT` (proved) with `alloc_site` | F2 (proved) |
| `deallocate` | 42 sites (section 6) | `a0 = ALLOC + 8`, `a1` ptr, `a2 = 8`, `a3` size | `DeallocSpecTC` (proved) with `dealloc_site` (or the pilot's derived `DeallocSpecT`) | F2 (proved) |
| `rawVecE_GrowOne` | s27 | `a0 = sp + 0x260` | `GrowOneSpecT env 8 16` | proved |
| `rawVecFoldRound_GrowOne` | s28 | `a0 = sp + 0x290` | `GrowOneSpecT env 8 32` | proved |
| `rawVecGluedClaim_GrowOne` | s62, s63 | `a0 = sp + 0x278` | `GrowOneSpecT env 8 80` | proved |
| `duplex` | s2, s12, s13, s34 | `a0 = tr` (the sponge at `tr + 0`) | `DuplexC`, inside an inlined `Transcript::sample` (section 9, item 3) | T2 |
| `powers` | s3, s35 | `a0` slot (`0x1f0`, `0x2e8`), `a1`, `a2` the challenge, `a3` count (`n`, `|queries|`) | `PowersC` | F3 |
| `dot` | s4 | `a0`, `a1` scales; `a2`, `a3` values | `DotC` | F1 |
| `deriveConfig` | s5 | `a0 = sp + 0x220`, `a1 = log_n`, `a2 = rate` | `DeriveConfigC` | W1 |
| `subspaceRoots` | s7 | `a0 = sp + 0x300`, `a1 = μ` | `SubspaceRootsC` | W1 |
| `inv` | s9 | `a0 = roots[j]` | `KInvC` | F2 |
| `nextScalars` | s10, s29, s30, s75 | `a0` slot, `a1 = tr`, `a2` = 4, 2, `f`, `2^μ + f` | `NextScalarsC` | T3 |
| `grindCheck` | s11, s32, s76 | `a0 = tr`, `a1` = 7, 17, 17 | `GrindCheckC` | T2 |
| `clmul` | s14 to s25, s39, s40, s43 to s45, s48 to s56 (26) | `a0`, `a1` | `ClmulC` (with section 9, item 4) | F1 |
| `readOod` | s31 | `a0` slot, `a1 = tr`, `a2 = μ` (`bits = 15` constant-propagated) | `ReadOodC` (W2; not in 2.3) | W2 |
| `sampleQueries` | s33, s90 | `a0` slot, `a1 = tr`, `a2 = 1 << (μ + r)`, `a3 = queries[ℓ]` | `SampleQueriesC` (its `block_length ≠ 0` from `μ + r < 64`) | W1 |
| `merkle` | s36, s91 | `a0` slot, `a1 = tr`, `a2 = root` ptr, `a3` block length, `a4`, `a5` queries, `a6 = leaf_words` | `MerkleC`; returns `Vec<&[K]>` whose buffer this function frees (s47, s97, s113), so it is `alloc` (fresh block), not `scoped` as 2.3 says; its post must give each row `leaf_words` words (for `fold_row`'s assert) | T3 |
| `«at»` (`Subspace::at`) | s37, s94 | `a0` slot (`0x300`, `0x2c0`), `a1 = sp + 0x220`, `a2 = x` | `SubspaceAtC` (its `SubspaceAtH` at the frame's `Subspace`) | W1 |
| `novelEval` | s38, s95 | `a0`, `a1` coefficients (`high` or `folded`); `a2`, `a3` `what` | `NovelEvalC` (W2) | W2 |
| `closure0` (`lanes_of`) | s41, s92 | `a0 = sp + 0x2c0`, `a1 = ℓ`, `a2`, `a3` the row | `LanesOfC` | W1 |
| `foldRow` | s42, s93 | `a0 = sp + 0x2c0` (the lanes' header, consumed), `a1 = x`, `a2`, `a3` rounds | `FoldRowC` (`ContractXTH`; its stop refuted by `MerkleC`'s row length) | W1 |
| `fromElemGlobal` (`from_elem<Option<E>>`) | s98 | `a0 = sp + 0x2a8`, `a1 = sp + 0x300` (`None`), `a2 = μ` | `FromElemOptEC` | T3 |
| `sumcheck` | s99 | `a0 = sp + 0x2c0`, `a1 = tr`, `a2`, `a3` claim, `a4 = 3`, `a5`, `a6` the `None`s | `SumcheckC` | T4 |
| `concat` (`[&[E]]::concat`) | s101, s102 | `a0` out (`0x2a8`, `0x300`), `a1 = sp + 0x2c0` (two slices), `a2 = 2` | `ConcatSliceEC` | T3 |
| `closure1` (`evaluate_basis`) | s103 | `a0 = sp + 0x208` (env), `a1`, `a2` the rotated point | `Closure1C` (W3: `StackWeight::evaluate` per claim, then `dot`; Model: the `basis` of `verifyStackedOpeningRust`); not in 2.3 | W3 |
| `evaluate` (`GluedWeight::evaluate`) | s105 | `a0 = sp + 0x2c0` (`Result<E>`, 24 bytes), `a1` the claim (weight at 0), `a2 = point + 16 fold_start`, `a3 = |point| - fold_start` | `GluedEvalC` (W3); not in 2.3 | W3 |
| `mul` (`E::mul`) | s106, s110 | `a0`, `a1`; `a2`, `a3` | `EMulC` | F1 |
| `multilinearEvalE` | s107 | `a0 = sp + 0x2c0`, `a1` folded, `a2 = 2^μ`, `a3`, `a4` tail | `MultilinearEvalEC`; since F's `f671125ee2` its `Pre` asks the slot apart from both slices (`mle = [] ∨ a0 + ResultE.byteSize ≤ a1 ∨ a1 + 16·|mle| ≤ a0`, and the same for the point): the slot is in the frame, `folded` a heap block and the tail inside `point`, a heap block, so both follow from the stack bound | F4 |
| `capacityOverflow` | s64 | | none: 1309 refuted (`32 f ≤ 192`) | |
| `panicBoundsCheck` | s115 to s118 (table[0..3]), s120 (`what[μ]`), s122, s123 (`halves[0..1]`), s124, s127 (`queries[ℓ]`) | | none: refuted by `NextScalarsC` (lengths 4, 2), `SubspaceAtC` (`μ + 1` values), `DeriveConfigC` (`|queries| = L`) | |
| `sliceIndexFail` | s121 (`fold_start ≤ |point|`), s125 (`2^μ ≤ |folded|`), s126 (`6 ≤ |point|`) | | none: refuted (`fold_start ≤ |alphas|`, `|folded| = 2^μ + f`, `|point| = log_n`) | |
| `halt` | s119 | | `HaltH`: only where an inlined allocation fails (34, 159, 203) | proved |

Count, by row: 3 + 42 + 1 + 1 + 2 + 4 + 2 + 1 + 1 + 1 + 1 + 4 + 3 + 26 + 1 + 2 + 2 + 2 + 2 + 2 + 2 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 9 + 3 + 1 = 128.

## 8. The pilot's regions and what survives

The pilot (`Rv64mcFaithful/ProofF/StackedOpening/`, P0's D7b) proved two regions with local statements:

- **The drop region**, 161 instructions and 12 frees: R22 (1326 to 1448, nine frees `s66` to `s74`, `drop_ok`) and R20 (1556 to 1593, three frees `s81` to `s83`, `drop_full_ok` from 1556 through the back-edges 1583, 1593 into 1326). This is the common tail of every exit after the level loop's first round: A21 and A22 here.
- **The "`evaluate_basis` loop"** (`Eval.lean`, `eval_ok`, 1899 to 1928): it is in fact the glued-claims loop of the terminal weight (`for glued_claim in &glued`, `terminalWeightRust`'s `foldlM`), calling `GluedWeight::evaluate` (s105) and `E::mul` (s106); `evaluate_basis` itself is closure 1 (s103, a call, in A17). A18 here.

What survives:

1. `Defs.lean`: **survives as is.** Its local `DeallocSpecT` is already derived from the proved `DeallocSpecTC` (`deallocSpecT_of_specTC`, P1's R1-5; `Fx` holds `hTC : DeallocSpecTC` and `hae`, and `Fx.hD` derives the local one), so it is a lemma, not a hypothesis. `AllocPend`, `AllocPend.sub`, `vecBlocks`, `size_le_sum` are generic and could move to `Heap/Step.lean`.
2. `Region.lean`, `Loop.lean`, `Chain.lean` (`St`, `HeapSt`, `elemBlocks`, `elems`, `heap_step`, `frame_step`, `head_ok`, `free_ok`, `next_ok`, `loop_ok`, `region_ok`, `dropA_ok` to `dropJ_ok`, `drop_ok`, `drop_full_ok`): **survive with one strengthening and two corrections.**
   - The frame `Wr` covers the whole heap (`bottom ≤ a < top`), so `FrameW (Wr env sp) M0 M` does not keep the caller's blocks (the claims, the proof the transcript reads, the transcript if it is in the heap). Re-state `St` with `WrV`'s heap part (the heap outside the caller's live set `E`), as P1 re-stated its `Wr` as `WrN env sp E`; the proofs already have it (`deallocate`'s write set is `HeapW env live [b]`), so `frame_step` and the `drop_part` macro change, not the runs.
   - The docstrings' "`Vec<StackClaim>`" is `glued: Vec<GluedClaim>` (the claims are borrowed and never dropped here); `elemBlocks` is exactly `GluedWeight`'s two variants (niche `2^64 - 1` at word 0: `Ood`'s vector at 8; else `Queries`' vectors at 0 and 24), and should be proved equal to the blocks `GluedClaimAtH` (`Shared/Repr/Whir.lean`) owns.
   - New entries into the chain, which the pilot's lemmas do not start at: 1427 (`derive_config`'s `Err`: frees `scales`, `values`), 1429 (dead), 1446 (`StackedClaims`: only the `used` update of s1's free), 1561 and 1569 (the final level's exits, with `folded` in `x24` and slot `0x128`, where the non-final exits have `halves`). `dropG_ok` (1438) and `dropI_ok` (1571) already start at an entry.
3. `Eval.lean`: **the statements do not survive; the run shape does.**
   - `MulSpecT` (returns, writes its stack, no value) becomes `EMulC` (F1), whose functional post the sum needs.
   - `EvalSpecT` (allocator kept, `live ⊆ live'`, may abort, no value, abstract `EvalArg`) becomes W3's `GluedEvalC`: the Model's `GluedWeightRust.evaluate (point.drop foldStart)`, `Err` (`InducedBasisDimensions`) exactly where it is `none`, scoped heap (`live' = live`).
   - `EHead`, `EKeep`, `FxE` re-stated: `EOk`, `EvalArg` replaced by `GluedClaimAtH` and the point's `EArrayAt`; `EHead` gains the running sum (section 4); `EKeep`'s `∃ h lv, AllocAt ..` becomes the exact live set; `WrE` gets `WrV`'s heap part.
   - Kept: the proof skeleton (`ebody_ok`, `eloop_ok` by `Total.loop`, `eval_ok`'s symbolic run with exits 1929, 1996 and the refuted 2086), `keepE_eval`, `keepE_mul`, `x23_step`, `cursor_step`.

## 9. What the Model and shared side need (no machine code)

1. `foldRoundsRust_split` (section 4) and the per-level unfolding of `whirLevelsRust` into the parts' fragments (rounds; `SubspaceRust.new`; non-final reads; batched; glue; final reads; checks; sumcheck; terminal), with `TM` bind lemmas, so each cut names "the rest of the run" as P1 named `run` of a prefix.
2. `deriveConfigRust` facts from `ladder_facts`: `|folds| = |logInvRates| = |queries| ≥ 1`, `folds[0] = 6`, every fold in `1..6`, `μ + r < 64`; they refute R24, s124, s127, 1309 and give `|point| = log_n`.
3. **`Transcript::sample` is inlined** at four sites (64 to 74; `alpha` 346 to 359; `beta` 355 to 367; `lambda` 697 to 707): `ground.take()` (bit 0 of word 0, the value at 8), else `duplex` and `state[0..2]` (at 24). No `SampleC` call happens; what is needed is a `TranscriptAtH` lemma, `sample_inline`, from `DuplexC`: owner T2, to be stated in batch I's style before W4.
4. **`E` products are inlined** at eight sites, each three `clmul` calls and the shift-and-xor reduction (the round's four products, s14 to s25; `query_weight × ..`, s43 to s45; `lambda × ood`, s48 to s50; `lambda × lambda`, s51 to s53; `lambda2 × batched`, s54 to s56), and one `K × E` product with two (s39, s40). Only s106 and s110 call `E::mul`. So `EMulC` covers two sites; the others need F1's internal lemma (three `clmul` products and the reduction compute `E`'s product), exported as a shared lemma, not a contract.
5. `checked()` is the byte at `tr + 352`: `TranscriptAtH` must expose it with `TM.checked`.
6. Bounds facts: `|what| = μ + 1` (`subspaceAt_length`), `|folded| = 2^μ + f` (`NextScalarsC`), `fold_start ≤ |alphas| ≤ |point|`.

## 10. Findings

- **Contracts missing from `waves.md` 2.3**: `ReadOodC` (W2, listed among walk's contracts frozen later, but this function consumes it too), `NovelEvalC` (W2), `Closure1C` and `GluedEvalC` (W3); the brief names all four as later waves'. No frozen cross-track contract is missing.
- **`MerkleC`'s heap shape**: 2.3 says `scoped`; `Transcript::merkle` returns `Result<Vec<&[K]>, _>` and this function frees the buffer (s47, s97, s113), so it is `alloc` (one fresh block). Its post must also give each row exactly `leaf_words` words, or `fold_row`'s `assert_eq!` is not refuted.
- **`verify_stacked_opening` is scoped**, not `alloc` as W4's row says: it returns no block and frees every block it holds (section 6).
- **The `root` argument is written**: `current_root = next_root` overwrites the caller's 32-byte copy at `a1`; the contract's `Out` must include `[a1, a1 + 32)`, and `walk`'s caller side must not read that copy after the call.
- **`Transcript::sample` and eight `E` products are inlined** (section 9, items 3 and 4); `SampleC` is not consumed here and `EMulC` only twice.
- **Dead code**: R24 (`WhirNoTerminalLevel`, 92 instructions with a second copy of the glued drop) and the zip-empty branch at 120 die by `DeriveConfigC`'s lengths; `rounds`' `grow_one` (s28) never runs (exact capacity); `capacity_overflow` (s64) never runs.
- **Two error entries are dead by the Model's facts, not by the code** (wave W2's random-state harness visits every other error entry of A8, A16 and A18): 1503 (A8, `sample_queries`' `Err`) needs a domain `2^(μ + r)` that is not a power of two, and section 9 item 2 gives `μ + r < 64` at every level (checked for every `(log_n, rate)` `derive_config` accepts, `log_n < 200`, `rate < 70`); 1996 (A18, `evaluate`'s `Err`, the `Option`'s `none` without a panic) needs, for a glued `queries` weight pushed at level `ℓ`, `|point.drop fold_start| ≠ μ_ℓ` or `SubspaceRust.new μ_ℓ = none`, and both fail: `fold_start = |alphas_ℓ|`, `μ_ℓ = log_n - |alphas_ℓ|`, `|point| = |alphas| + |tail| = log_n` (item 2, `Σ folds ≤ log_n`, checked over the same range), and `SubspaceRust.new μ_ℓ` succeeded at level `ℓ`'s C5; an `ood` weight's `eq_eval` mismatch is `gluedFail`, a stop, not this exit. A8 and A18 may refute these branches from those facts or run them to their drops, as their goals allow; 1964 (A16, a check's mismatch) is live (a cheating prover's Merkle tree over a wrong row reaches it) and the harness's `badrow` kind visits it.
- **The pilot's names**: its "`Vec<StackClaim>`" is `Vec<GluedClaim>` and its "`evaluate_basis` loop" is the terminal weight's glued loop; and its frame `Wr` (the whole heap) is too weak for the function's contract (section 8, item 2).
