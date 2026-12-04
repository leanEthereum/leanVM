# Map: `verifier::walk` on the faithful image (wave E0)

The template is `Rv64mc/GenF/Tmpl/Verifier/Walk.lean` (1,345 instructions, `0x800077e4` in `out/genF.elf`, stack need 36,272 bytes, 81 call sites of which 28 reach the allocator, 18 back-edges of which 4 close loops). `verify_execution` is inlined into `main`, which calls `walk(&mut slot, &bytecode, &public_input, &proof, true)`. `Transcript::new` is inlined (labels 18 to 145). Label `N` is instruction `N`, at pc `0x800077e4 + 4N`. The listing (label, instruction) is `maps/walk_listing.txt`, written by `contract-fuzz/listing.py` from the template; everything below was read off it, `crates/verifier/src/lib.rs` and the Model (`Rv64mc/Model/Walk.lean`: `walkBodyRust`, `announcedRust`, `tablePhaseRust`, `publicInputRust`, `keccakPhaseRust`, `verifyExecutionRust`).

Throughout: `sp` is the function's stack pointer (entry `sp` minus `0x620`); at entry `a0` the result's slot (`Result<Summary, VerifierError>`, 80 bytes), `a1` the `&Bytecode` (64-byte header), `a2` the `&[u8; 32]` public input, `a3` the `&Proof` (48-byte header), `a4 = 1` (`checked`). `ALLOC = L.d_ALLOCATOR`, `ALLOC + 8` its `HoleList`.

## 1. Layouts (read from the code)

- `Transcript` at `sp + 0xf8` (written by the inlined `Transcript::new`): the squeeze cache at `0xf8` (0 at entry), the sponge from `0x100` to `0x1d8` (`keccak_f` of the domain separator, the IV and the public input's four words), the absorb area `0x1d8` (`0x68` bytes, zeroed), the proof pointer at `0x240`, the stream cursor at `0x248`, the openings cursor at `0x250`, `checked` (a byte) at `0x258`. Every callee taking `&mut Transcript` gets `sp + 0xf8`.
- The `Layout` returned by `build_layout` (168 bytes) is copied to `0x4f0`: `tables` (`0x4f0` cap, `0x4f8` ptr, `0x500` len), `push` `0x508`, `pull` `0x520`, `count` `0x538`, `placements` (`0x550` cap, `0x558` ptr, `0x560` len; an `Option<Placement>` 24 bytes, tag at 0, `variable_count` at 8), `table_log_heights` (`0x568`, `0x570`, `0x578`), `log_memory` `0x588`, `stack_log` `0x598`, `keccak` shape `0x5a0`, `0x5a8` (depth).
- `BusResult` (`verify_bus_balance`'s `Ok`): `claims` at `0x280` (cap, ptr, len), the rest copied (`memcpy` 96 bytes, label 289) to `0x298`: `bytecode_point` `0x298`, `point` `0x2b0`, `forms` `0x2c8`, `totals` `0x2e0` (`BusRest`).
- `Result<Summary, VerifierError>` at `a0` (80 bytes, `GenF.Layouts.ResultSummary`): the `Err` niche is the tag `usize::MAX` in word 0 with the code at `+8` (and a forwarded callee's payload at `+16`); `Ok` writes `table_rows` (`Vec<u64>`: cap at `+0` (always 6), ptr `+8`, len `+16` (6)), `bytecode_point` (`+0x18` cap, `+0x20` ptr, `+0x28` len), `log_memory` `+0x30`, `log_inv_rate` `+0x38`, `keccak_scalars` `+0x40`, `+0x48` (labels 1146 to 1164). `SummaryAtH` (`Shared/Repr/Walk.lean`) states it.
- `ColumnClaim` 48 bytes (`column`, `point: Vec<E>`, `value: E`), `StackClaim` (`(StackWeight, E)`) 80 bytes, `E` 16 bytes.

## 2. The frame (`0x620` bytes)

| slot | holds | written at (label) |
| --- | --- | --- |
| `0x5b8` to `0x618` | `s11` .. `s0`, `ra` | 1 to 13, restored on every exit (522 to 536) |
| `0xf8` to `0x258` | the `Transcript` | 110 to 145 |
| `0x418` .. `0x470` | callees' result slot (`next_scalars`, `build_layout`, `read_ood`, `verify_bus_balance`, `table_sumcheck`); the claims loop's `Zip<IntoIter<usize, 6>, ..>` from 614; the public `Zip<IntoIter<usize, 2>, ..>` from 733; `extend_desugared`'s iterator from 962 | |
| `0x4f0` .. `0x5b0` | the `Layout` | 228 to 230 and the `memcpy` at 224 |
| `0xc8`, `0xd0`, `0xd8`, `0xe0` | the public input's four words (`s8`, `s6`, `s4`, `s3` of `Transcript::new`) | 167 to 170 |
| `0x88` | `table_rows`' buffer (`s8` from 186, 48 bytes) | 283 |
| `0x50`, `0x48` | the announced vector's ptr and cap (`s10`, `s11`) | 593, 594 |
| `0x90` | `log_inv_rate` (`s3` from 204) | 245 |
| `0x58`, `0xa8` | `halves` (`next_scalars(2)`): ptr (`s5`), cap (`s0`) | 592, 268 |
| `0x260` .. `0x278` | the root (`digest_from_halves`, 32 bytes; passed to `verify_stacked_opening` at 997, which overwrites it) | 253 to 256 |
| `0xa0`, `0x98`, `0x70`, `0x80`, `0x78` | the OOD point (cap, ptr, len), its value (two limbs) | 266 to 272, 282 |
| `0x280` .. `0x2f0` | the `BusResult` | 289 to 297 |
| `0xf0` | `ALLOC + 8` (`s4`) | 284 |
| `0xe8` | `ALLOC` (`s9`) | 537 |
| `0x2f8`, `0x300`, `0x308` | `xi_powers` (`powers(xi, n_constraints + 3)`) | `powers` 549 |
| `0x68`, `0x40` | `xi_powers`' ptr; the totals' ptr (the copy of `0x2e8`, for the drop) | 576, 591 |
| `0x310`, `0x318`, `0x320` | the table evaluations (`Vec<(Vec<E>, Vec<E>)>`, 48 bytes each) | 599 to 601 |
| `0x30`, `0x38`, `0xb8` | the evaluations' ptr, len, end | 603, 613, 628 |
| `0x328`, `0x330`, `0x338` | `claims: Vec<ColumnClaim>` (cap, ptr, len), moved out of the `BusResult` | 605 to 607, 635, 901 |
| `0xb0` | the slot `a0` (`s7`), from 630 (`s7` is reused at 852) | 630 |
| `0xc0` | the claims loop's table index; from 754 `public_point`'s ptr | 650, 754 |
| `0x340`, `0x348`, `0x350` | `public_point` (`from_elem(0, variables)`) | `from_elem` 724 |
| `0x3c0` .. `0x3f0` | `ring_switch`'s `Ok`: the target, the `RingWeight` (point, coefficients) | 919 to 925 |
| `0x3f0` .. `0x410` | `verify_keccak`'s openings and `keccak_start`, `keccak_end` | 877 to 881 |
| `0x358`, `0x360`, `0x368` | `stack_claims: Vec<StackClaim>` (the box: cap 1, len 1) | 957 to 959, 992 |
| `0x0` .. `0x18` | stack arguments of `table_sumcheck` (`eqp`'s length, the target's limbs, the point) | 572 to 583 |

## 3. Regions, in program order

| labels | Rust | Model step |
| --- | --- | --- |
| 0 to 145 | prologue, `Transcript::new(proof, bytecode.fiat_shamir_iv, public_input, checked)` | `walkT0` |
| 146 to 207 | `let announced = transcript.next_scalars(2 + TABLE_COUNT)?`; `require` the high limbs zero (loop 158 to 164, `Err` `0x1a` at 312); `table_rows` (alloc 48 bytes, 180); `log_inv_rate` in `1..=4` (`Err` `0x1b` at 318) | `announcedRust`, first half |
| 208 to 231 | `build_layout(bytecode, log_memory, &table_rows)` (214); `stack_log` in `16..=30` (`Err` `0x1c` at 327) | `announcedRust`, second half |
| 232 to 256 | `transcript.commit(..)`: `next_scalars(2)` (236), the root from the halves | `TM.commit` |
| 257 to 272 | `read_ood(transcript, stack_log, 15)` (260) | `readOodRust` |
| 273 to 299 | `verify_bus_balance(&layout, transcript)` (277), the result moved to the frame | `verifyBusBalanceRust` |
| 300 to 431 | `n_constraints` (`fold`, closure 2, 300); `grinding_bits(n_constraints + 3)` inlined (346 to 428); `grind_check` (431) | `tablePhaseRust`, grind |
| 537 to 590 | `sample` (541), `powers` (549), `split_at(n_constraints)` (panic 1296), `dot` (562), `table_sumcheck` (585) | `tablePhaseRust`, rest |
| 591 to 708 | the claims loop: per table (outer head 639, six tables), `reserve` (705), per value a cloned point (inner 654 to 699: `alloc` 685, `memcpy` 698) | `tableClaimsRust` |
| 709 to 840 | `sample` (711); `committed(0)` (`Err` `0x1c` at 811); `from_elem` (724); `public_point[0]` (panic 1334 where `variable_count = 0`); the zip over the digest's halves (head 756, `next` 752 and 803): `clone` (763), `multilinear_eval::<K>` (770), `grow_one` (809) | `publicInputRust` |
| 841 to 901 | `evaluations[OP_KECCAK]` (panic 1340), `&values[KECCAK_OUT..][..STATE_LANES]` (panic 1311), `verify_keccak` (862) between two reads of the cursor, the output claim's push (882 to 901, `grow_one` 1268) | `keccakPhaseRust` |
| 902 to 931 | `ring_switch` (907); `committed(QKECCAK)` (`Err` `0x1c` at 1033 with `drop<RingWeight>`) | `ringSwitchRust`, `ofOption (committed 4)` |
| 932 to 997 | `Box::new_uninit` (934): `stack_claims = vec![(PlacedRing, target)]`; `extend_desugared` over `claims.iter().filter_map(on_stack)` (968); the OOD claim's push (972 to 992, `grow_one` 1294); `verify_stacked_opening(transcript, &root, stack_log, log_inv_rate, &stack_claims)` (997) | `verifyStackedOpeningRust` |
| 998 to 1164 | `transcript.finish()` (`Err` 8 and 9 at 1138 to 1145), the `Summary` (1146 to 1164) | `TM.finish` |
| 434 to 536, 1003 to 1137, 1165 to 1295 | the `Err` ladder: each exit writes the tag and code (or forwards the callee's payload) and drops what is live, joining at 437, 477, 479, 488, 498, 501, 511, 522 and, after the opening, 1053, 1068, 1079; the epilogue 522 to 536 is also the `Ok` path's (from 1254, 1264) | `none` |
| 1296 to 1344 | panics (`panic_fmt`, `panic_bounds_check`, `slice_index_fail`) and `halt` (allocation failure) | Rust-only |

## 4. Loops

- **The high limbs** (158 to 164, back-edge 164 to 160): `announced.iter().all(|v| v.limb(1) == 0)`. Model: `List.all` over `announced`; invariant: the prefix's high limbs are zero.
- **The tables** (outer, head 639, increments at 632; back-edges 652 and 673 to 632): the zip of `GLOBAL_COLUMN_BASES` (six constants stored at `0x438`) with the evaluations (`s5` steps 48 bytes); index `a6` saved at `0xc0`. Model: `tableClaimsRust`'s `flatMap`, the claims vector `bus.claims ++ (prefix's claims)`; heap: the claims' buffer at `capTo` of `tableClaimsCap`, one cloned point per value so far.
- **The values** (inner, head 661/662, back-edges 677 to 661 and 699 to 662; the reserve's return 708 to 654): one `ColumnClaim { column: base + j, point: point.clone(), value }` per value. Model: `values.zipIdx.map`.
- **The public claims** (head 756, back-edge 805 to 756; `grow_one`'s return 810 to 784): two iterations, `[(0, low), (1, high)]`. Model: `publicInputRust`'s two claims.
- The other back-edges (829, 839 to 437; 1136, 1137, 1254, 1264, 1290, 1291 to the `Err` ladder; 1270 to 886, 1295 to 972 from `grow_one`'s out-of-line call) are joins, not loops.

## 5. Cut points and parts (11 parts)

Each cut carries: the frame (`sp = R0 .x2 - 0x620`, the write set: the stack below the entry's `sp`, the allocator's static, the heap outside the entry's live blocks, the slot; the callee-saved area); the slot in `s7` (to 851) or at `0xb0` (from 630); the Model's steps so far as run equalities from `walkT0` (each callee's post gives its step's `some`); the transcript at `sp + 0xf8` (`TranscriptAtH`) at the Model's state; the representations of the values the Model's later steps read (in the frame slots of section 2); the heap: the entry's live set and the blocks the cut names, up to order; the budget (for `BoolVerdict` only): `τ ≤ τ0 + spent`, `spent` the own allocations so far plus the drifts of the calls passed (the prefix of `walkCosts`); and `¬` the `walkFail` disjuncts already passed, so that the stop stays exact.

| cut | label | after | carries (beyond the common fields) |
| --- | --- | --- | --- |
| C0 | 0 | entry | `WalkPre` |
| C1 | 151 | `next_scalars(8)` | `announced` (`s10` ptr, `s11` cap, `s5` len), the public input's words in `s3`, `s4`, `s6`, `s8` |
| C2 | 215 | `build_layout` | `table_rows` at `0x88`, `log_inv_rate` in `s3`, the layout's `Ok` in the slot `0x418` |
| C3 | 301 | `verify_bus_balance` and `n_constraints` | the root at `0x260`, the OOD sample, the `BusResult` at `0x280`, `n_constraints` in `s6` |
| C4 | 432 | `grind_check` | as C3 (the grind's bits a pure function of `n_constraints`) |
| C5 | 586 | `table_sumcheck` | `xi_powers` at `0x2f8`, the evaluations' `Ok` in the slot `0x418` |
| C6 | 639 | the tables loop's head | the claims vector at `0x328` (`tableClaimsRust` of the tables so far), the table index `a6`, `s5` the next row |
| C7 | 662 | the values loop's head | C6's, with the value index and `s8` the claims' length |
| C8 | 756 | the public claims loop's head | `public_point` at `0x340`, the zip's state at `0x418`, the claims vector after `k` public claims |
| C9 | 908 | `ring_switch` | the claims vector with the Keccak claim, `keccak_start`, `keccak_end` at `0x400`, `0x408` |
| C10 | 998 | `verify_stacked_opening` | the stack claims at `0x358`, the transcript after the opening; not the root at `0x260`, which the callee overwrites |
| CE | 437, 477, 479, 488, 498, 501, 511, 522, 1053, 1068, 1079 | the `Err` ladder's joins (`E437` to `E522` on the early ladder, `E1053`, `E1068`, `E1079` on the late one, each with `ErrFin`) | the tag and code in the slot, the live set less what the ladder has freed, the Model's step that returned `none` |

Parts: P1 0 to 151, P2 151 to 215, P3 215 to 301 (`commit`, `read_ood`, `verify_bus_balance`, `fold`), P4 301 to 432, P5 432 to 586, P6 586 to 639, P7 639 to 662 and the values loop (C7 to C7), P8 709 to 756 and the public loop (C8 to C8), P9 841 to 908, P10 908 to 998, P11 998 to the return (`finish`, the `Summary`, the frees), with the `Err` ladder split at CE's joins among the parts that reach it.

## 6. Allocator sites (28)

walk's own: `table_rows` (180, 48 bytes; failure `halt` at 1303), the cloned points (685, `16 |point|`; failure `halt` at 1303). Through callees with an allocator contract: `do_reserve` (705), `from_elem` (724), `Vec<E>::clone` (763), `grow_one` (809, 1268, 1294), `Box::new_uninit` (934). The frees (17 `deallocate` sites, 448 to 1259) are on the `Err` ladder and at the end (1023 to 1128, the evaluations, the claims, the forms, the layout's vectors). `walkOwnP` (`Walk/Stages.lean`) charges every own buffer as live until the return; the callees with a heap contract are charged by `walkCosts`.

## 7. The call sites

`Pre` is what walk must show at the call; "post" what it gets. The frozen contract is named with its owner.

| label | callee (owner) | `Pre` at the site | what walk keeps |
| --- | --- | --- | --- |
| 122, 135 | `memset` (T) | the transcript's sponge and absorb area, on this frame | the zeroed range |
| 125 | `keccak_f` (T) | the sponge at `sp + 0x4f0`, on this frame | the permuted state |
| 130, 142, 224, 289, 698 | `memcpy` (T) | source and destination on this frame or in a live block, apart | the copied bytes |
| 150 | `next_scalars` (T, `NextScalarsC`) | `TranscPre` at `sp + 0xf8`, `n = 8`, slot `0x418` | `Ok` with 8 scalars (the length excludes 157, 166, 203's panics) or `Err`; `Fail`: `nextScalarsFail 8 t0` |
| 180 | `allocate_first_fit` (proved) | 48 bytes, align 8 | a fresh block or null (`halt`) |
| 214 | `build_layout` (L, `BuildLayoutC`) | `bytecode` (`BytecodeAtH`), `log_memory`, six `table_rows` | `LayoutAtH` at `0x418` with `buildLayoutRust`'s value, or `Err`; peak `buildLayoutP` |
| 236 | `next_scalars` (T) | `n = 2` | the halves (length 2 excludes 244, 247's panics) |
| 260 | `read_ood` (W) | `vars = stack_log`, `bits = 15` | the OOD point and value; `Fail`: `readOodFail` |
| 277 | `verify_bus_balance` (B, `VerifyBusBalanceC`) | `VerifyBusBalancePre`: the layout at `0x4f0`, the depth conjuncts (`VbbPreObligation`), the bytecode, the transcript | `BusResultAtH`; `Fail`: `VerifyBusBalanceFail l bc t3` |
| 300 | `Iter<Table>::fold` (E, helper) | the tables' slice | `nConstraintsOf l` |
| 431 | `grind_check` (T) | `bits = grinding_bits(nC + 3)` | `Fail`: `grindFail` |
| 541, 711 | `sample` (T) | the transcript | the challenge |
| 549 | `powers` (F, `PowersC`) | `nC + 3` | `xi_powers`, length `nC + 3` (excludes 551's `split_at` panic) |
| 562 | `dot` (F, `DotC`) | `xi_powers[nC..]`, the totals | the target; stop `DotStop` where `dotRust` fails |
| 585 | `table_sumcheck` (B, `TableSumcheckC`) | `TableSumcheckPre`: the tables, `table_log_heights`, the bus forms, `xi_powers` split, the bus point; `TsShapeObligation`'s bounds | `RowsAtH` of the evaluations; `Fail`: `TableSumcheckFail` |
| 685 | `allocate_first_fit` (proved) | `16 |point|` | the clone's buffer |
| 705 | `do_reserve` (proved) | the claims vector, `additional = |values|` | capacity `max(2 cap, len + add, 4)` |
| 724 | `from_elem` (T) | `0`, `variable_count` of `MEMORY_0` | `public_point` |
| 752, 803 | `Zip<IntoIter<usize, 2>, ..>::next` (E, helper) | the zip at `0x418` | the next pair |
| 763 | `Vec<E>::clone` (T) | `public_point` | a copy |
| 770 | `multilinear_eval::<K>` (F, `MultilinearEvalKC`) | the slot, two `K`s and the challenge | `ResultEAtH`, never stops |
| 809, 1268 | `RawVec<ColumnClaim>::grow_one` (proved) | the claims vector | doubled capacity, minimum 4 |
| 862 | `verify_keccak` (K, `VerifyKeccakC`) | `VkPre`: the transcript, `a3 = depth = 12` (`keccak_depth`), the point, `output` 25 long | the openings; `Fail`: `vkFail` |
| 907 | `ring_switch` (T, `RingSwitchC`) | the point `inputs.1` (moved in), `s = inputs.2` (the slices) | the target and `RingWeight`; `Fail`: `grindFail 13`; peak `ringSwitchP`, drift `ringSwitchD` |
| 934 | `Box::new_uninit` (T) | 80 bytes | the stack claims' buffer |
| 968 | `extend_desugared` (F, `ExtendClaimsC`) | `ExtendClaimsPre`: the claims, the layout, every placement within `stack_log` (`PlacementsFitObligation`) | the stack claims, capacity `capTo`; `Fail`: `ExtendClaimsFail` |
| 1294 | `RawVec<GluedClaim>::grow_one` (proved, 80-byte elements) | the stack claims | doubled capacity |
| 997 | `verify_stacked_opening` (W, `VsoC`) | `VsoPre`: `stack_log` in `a2`, `log_inv_rate` in `a3`, the stack claims, `PlacedFits` (`PlacementsFitObligation`) | `VsoPost`; scoped, drift 0; `Fail`: `vsoFail` |
| 440 to 1259 | `drop` glue (B, F, K, L, T) and `deallocate` (proved) | the vectors being freed, live | the live set less them |
| 1302, 1310, 1316, 1322, 1328, 1333, 1339, 1344 | panics | none | the machine stops |

## 8. Stop sites

Every stop is `a0 = 2` through `halt` or a panic. The image's stops in walk and their place in `WalkC`'s stop (`¬ Room τ walkP ∨ walkFail`):

| site | cause | in the stop as |
| --- | --- | --- |
| 1303 (from 183, 687) | own allocation fails | `¬ Room` (the budget field and `stop_le`) |
| callee stops | a callee's `HeapStop` or `ContractXTH` stop | `¬ Room` at the callee's peak, or the callee's `Fail` (a `walkFail` disjunct at the same Model arguments) |
| 1334 (from 727) | `public_point[0]` with no variables | `publicFail` |
| 1340 (from 842) | `evaluations[5]` with five or fewer | `keccakFail`'s first disjunct |
| 1311 (from 851) | `values[40..65]` short | `keccakFail`'s second disjunct |
| 1305, 1042, 1317, 1323, 1329, 1296 | `announced[..]`, `halves[..]`, `split_at` | excluded by `NextScalarsC`'s and `PowersC`'s posts (dead) |

## 9. Obligations

Model lemmas walk (and main) owe for a callee's `Pre` or a Rust-only `Fail`, each tagged by the verdict that needs it. `Safe` items are on the soundness path; `Bool` and `Complete` items are in separate modules so the soundness path never imports them.

| obligation | tag | module | owner |
| --- | --- | --- | --- |
| `VbbPreObligation`: `VerifyBusBalancePre`'s depth conjuncts | Safe | `Bus/Obligations/Defs.lean` | E proves |
| `PlacementsFitObligation`: placements within `stack_log` (`ExtendClaimsPre`, `PlacedFits`) | Safe | `Walk/Obligations/Safe.lean` | E |
| `TsShapeObligation`: `TableSumcheckPre`'s layout bounds | Safe | `Walk/Obligations/Safe.lean` | E |
| `keccak_depth`: `VkPre`'s `a3 = 12` | Safe | `Walk/Obligations/Safe.lean` | proved |
| `TableSumcheckPre`'s eight `Apart` conjuncts (the transcript apart from the layout's blocks, the powers, the point, walk's frame words and stack arguments) and `VerifyBusBalancePre`'s `bc.len < 2^64` (`newRust_len_lt`, in `WalkPre`) | Safe | frame facts of E1's cuts, not Model lemmas | E1 |
| `NewPre` at `main`'s `Bytecode::new` call (label 37) | Safe | `maps/main.md` (frame and window facts, E2) | E2 |
| `WalkNoFailObligation`: `¬ walkFail` on a bytecode `Bytecode::new` made | Bool | `Walk/Obligations/Bool.lean` | E |
| `VbbNoFailObligation`, `EvaluateNewObligation`, `FormsIndexObligation`, `LayoutBlocksObligation` (B's Rust-only `Fail`s, `FormFail`, the index panics) | Bool | `Bus/Obligations/Defs.lean` | E proves |
| `NextScalarsLengthObligation`, `JumpWidthObligation` | Bool | `Bus/Obligations/Defs.lean` | proved (`Bool.lean`: `nextScalarsLength`, `jumpWidth`) |
| `Memory0VarsObligation` (`publicFail`), `EvalsShapeObligation` (`keccakFail`'s Rust-only disjuncts), `ExtendColumnsObligation` (`ExtendClaimsFail`) | Bool | `Walk/Obligations/Bool.lean` | E |
| `vkFail` excluded at depth 12 | Bool | K's `not_vkFail'` with `keccak_depth` | proved by K |
| `vsoFail` excluded at walk's call (a Model lemma: its `levelsFail` beyond the transcript's panics) | Bool | to state in W's tree | owed by W |
| transcript `Fail`s (`nextScalarsFail`, `grindFail`, `readOodFail`) excluded with no ground waiting | Bool | `Shared/Lemmas/TranscriptFail.lean` | T's lemmas; E shows `Ground0` at each call |
| `VbbPLe`, `TsPLe` (B), `VkPLe` (K: `vkP_le`), `RingPLe` (K and T), `VsoPLe` (W) at the proposed allowances | Bool | `Walk/Budget.lean` | owners |
| `WalkOwnPLe`, `WalkShapes` (extend's four shape facts, the opening's) | Bool | `Walk/Budget.lean` | E |
| `walkP_le`: `walkP ≤ verifyBound` from the above | Bool | `Walk/Budget.lean` | proved, conditional |
| `Bytecode::evaluate`'s `k`: a decodable input's bytecode has fewer than `2^24` words (`VbbPLe`'s hypothesis) | Bool | `Walk/Obligations/Bool.lean`: `bytecode_lt` | proved |
| `MainC.toDecodeSpec`: `main`'s stop is `MainDecodeSpecT`'s under the above | Bool | `Walk/Obligations/Bool.lean` | proved, conditional |
| `MainC.reject`, `mainStopC_decodable`: the reject side and no stop on decodable input | Complete | `Walk/Obligations/Complete.lean` | proved, conditional |
