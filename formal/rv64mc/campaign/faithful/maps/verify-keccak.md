# Map: `verifier::keccak::verify_keccak` on the faithful image (wave K3)

The template is `Rv64mc/GenF/Tmpl/Verifier/Keccak/VerifyKeccak.lean` (1,245 instructions, `GenF.Idx.Verifier.Keccak.VerifyKeccak`, entry `0x800223f4`, stack need 34,704), the Rust `crates/verifier/src/keccak.rs` (`fn verify_keccak`), the Model `Model.verifyKeccakRust` (`Rv64mc/Model/KeccakGkr.lean`). Label `N` is the template's `Llabel N`, pc `0x800223f4 + 4N`. The annotated listing was written by K1's `maps/ann.py` and `tidy.py` (scratchpad `run-wk1/maps/`) from the template; the contract is `VerifyKeccakC` (`ProofF/Keccak/VerifyKeccak/Defs.lean`).

## 0. What differs from the plan and from the legacy proof

- **`Transcript::sample`, `samples` and `next_scalar` are inlined** (no call to T's `SampleC`, `NextScalarC`): the segment's sample is a loop (labels 131 to 147, one `duplex` site), the five lanes' samples are unrolled (172 to 251, five `duplex` sites), and both `next_scalar`s (409 to 441, 739 to 785) read the stream, test `absorb`'s assertion (`sponge.ground` at transcript `+ 0`, panic at 1203 and 1210) and its position bound (1235, 1240), and call `duplex` when four values wait. Their parts need `DuplexC` and `TrSpongeT` (K2's `PU.lean` form) rather than T's method contracts; the panic at 1203 and 1210 is `nextScalarFail`, inside `vkFail`.
- **`KeccakShape::segments` is inlined twice** (labels 29 to 49, `log2_ceil(segments())` as a case split on `depth`; 341 to 361 and 682 to 721, `segments() - 1` and `segments() > 1`) and **called once** (844, for `open`'s `count`). At `depth = 12` (`Pre`) every case is decided: one segment bit (45), index 1 (357), two segments (after the layers: 686, 709, 722, 724; 696 to 700 is the entry from 535 at depth at most 2).
- **`E::mul` is called** twice (790, 1185, the two openings' checks); the first claim's value product is three `clmul`s and an inlined reduction (381 to 482).
- **`multilinear_eval::<E>`** (892) is F's `MultilinearEvalEC` (not on the faithful branch: `wf3`); its peak is copied as `Pending.mleP`.
- **Frame**: `0xa50` bytes (`0x7f0 + 0x260`), callee-saved `ra, s0..s11` at `sp + 0xa48` down to `sp + 0x9e8` (after the second adjustment; `s11` at `0x9e8`, just above `open`'s slot `0x5c0 .. 0x9e8`).

## 1. Arguments, result, frame

- `a0` the result (`Result<KeccakOpenings, VerifierError>`, 88 bytes): `Ok` is `inputs.0` (cap, ptr, len) at 0, `inputs.1` at `0x18`, `outputs` at `0x30` (`Vec`, the niche `usize::MAX` in its capacity for `None`) and its word at `0x48`; `Err` is the niche `-1` in word 0, the error in words 1 and 2.
- `a1` the transcript (`s6` = `x22`), `a2`, `a3` `log_steps`, `depth` (`x24` keeps `depth`), `a4`, `a5` `instance` (ptr, len), `a6` `output`'s pointer (`&[E; 25]`). `x23` is `ALLOCATOR` from label 109.

| slot | written at | holds |
| --- | --- | --- |
| `0x90`, `0x98` | 21, 22 | `shape` (`log_steps`, `depth`); `segments()` takes `&shape` at 844 |
| `0x80` | 28 | `output`'s pointer; from 475 the committed value's first limb; from 838 the pack sumcheck's `low` pointer |
| `0x88` | 149 | `instance.len()`; from 860 the inputs' `open` slot's pointer |
| `0x48` | 153 | `pack_bits = log_steps - 4` |
| `0x50`, `0x60`, `0x68`, `0x58`, `0x78` | 252 to 256 | `instance`'s pointer, the result slot, the segment samples' buffer, its byte size `16 sb`, `sb` (segment bits) |
| `0x70` | 289 | the weights' buffer (25,600 bytes) |
| `0xa0 .. 0xb0` | `concat` at 161 | the first point (`instance[4..] ++ segment`) |
| `0xb8 .. 0xc8` | `eq_kernel` at 263 | `lanes` (32 `E`s); `x27`, `x9` its pointer and length |
| `0xd0 .. 0x120` | 487 to 500 | the first claim (`mu` by `eq_kernel` at 487, `point` moved from `0xa0`, `weights` from `0x70`, value at `0x118`) |
| `0x128 .. 0x178` | 523 to 534, 545 to 560 | the current claim (moved out of `verify_layer`'s result) |
| `0x180 .. 0x1b8` | 585 to 592 | the next claim's last eight words, staged while the current one is freed |
| `0x1c0 ..` | `concat` 806; `memcpy` 865 | the outputs' point (`0x1c0 .. 0x1d0`, moved to `0x50`, `0x30`, `0x28` at 807 to 811); then the inputs' row (64 `E`s) |
| `0x5c0 ..` | every callee | the callees' result slots (`verify_layer` 88 bytes, `open` 1,064 to `0x9e8`, `sumcheck`, `next_scalars`, `multilinear_eval`), and the allocator's out-slot |

## 2. Regions

| # | labels | Rust | calls (site) | exits |
| --- | --- | --- | --- | --- |
| V0 | 0 to 49 | prologue; `require` (17 to 23: `instance.len() != log_steps` or `log_steps < 4` to 40, `Err(AnnouncedTableSizes)` at 91); `segment_bits` by `depth` | | 40 to 91 |
| V1 | 50 to 108 | `grinding_bits(segment_bits + 5)` (popcount form), `grind_check`; `Err` stored at 91; epilogue 93 to 108 | `grind_check` 88 | `ret` 108 |
| V2 | 109 to 148 | `samples(segment_bits)`: the buffer (aff 118, `used +=`), the sample loop | aff 118, `duplex` 143 | 121 to 1227 (`halt`) |
| V3 | 149 to 251 | `point = [&instance[4..], &segment].concat()`; `samples(5)`, unrolled | `concat` 161, aff 168, `duplex` 189, 204, 220, 236, 249 | 171 to 1227 |
| V4 | 252 to 293 | `lanes = eq_kernel(..)`, the samples freed, the weights' buffer | `eq_kernel` 263, dealloc 269, aff 279 | 281 to 1227 |
| V5 | 294 to 335 | **weights loop** (1,600 rounds): `lanes[j / 64] * K(1 << (j % 64))`, two `clmul`s and an inlined reduction each | `clmul` 304, 319 | 295 to 1217 (bounds) |
| V6 | 336 to 406 | `eq_kernel(&segment)[segments() - 1] * dot(&lanes[..25], output)` (three `clmul`s, Karatsuba), the kernel freed | `eq_kernel` 340, `dot` 375, `clmul` 381, 387, 393, dealloc 403 | 342 to 1229, 363 to 1231, 365 to 1196 |
| V7 | 407 to 487 | `committed = next_scalar()?` (inlined; `Err` to 637), `first.value = committed + last` (inlined reduction), `mu = eq_kernel(&instance[..4])` | `duplex` 427, `eq_kernel` 487 | 412 to 637; 421 to 1203 (panic); 429 to 1235 |
| V8 | 488 to 540 | `first`; `verify_layer(.., 0, &first)`; the result moved to `0x128`; the loop's entry (`1 >= depth` to 696) | `verify_layer` 509 | 514 to 627 (`Err`) |
| V9 | 541 to 626 | **layer loop** `for step in 1..depth`: head 564 (first entry from 540) and 541 (later), exit test 563 (to 682); `verify_layer`; the old claim's three buffers freed; back-edges 616, 626 | `verify_layer` 571, dealloc 599, 611, 622 | 574 to 670 (`Err`) |
| V10 | 627 to 681 | the layers' `Err` exits: the first layer's (627), `next_scalar`'s (637), a later layer's (670), to the shared drops | dealloc 649, 660 | to 948, 957, 1015, 1023 |
| V11 | 682 to 738 | `segments() > 1` (decided at `depth = 12`: 696, 697, 700); `open(.., &first, 1, segments() - 1, committed)` | `open` 733 | 738 to 917 (`Err`) |
| V12 | 739 to 822 | `word = next_scalar()?` (inlined; `Err` to 925), `checked`: `weights[0] * word == value` (`Err(KeccakOutputOpening)` at 929), `outputs = [instance, &slot].concat()`, the slot freed | `duplex` 768, `E::mul` 790, `concat` 806, dealloc 818 | 742 to 925; 758 to 1210 (panic); 773 to 1240; 793, 795 to 929 |
| V13 | 823 to 859 | `sumcheck(claim.value, 3, &[None; 4])`, `segments()`, `open(.., &claim, 0, segments(), value)` | `sumcheck` 832, `segments` 844, `open` 855 | 837 to 1034; 859 to 1042 |
| V14 | 860 to 901 | the row copied to `0x1c0`; `slices = next_scalars(64)?`; `checked`: `multilinear_eval(&claim.mu, &low)?` | `memcpy` 865, `next_scalars` 875, `multilinear_eval` 892 | 880 to 1051; 884 to 1094 (unchecked); 897 to 1174 (`Ok`); `Err` forwarded at 898 |
| V15 | 1174 to 1195 | `dot(&weights, &slices)`, `E::mul`, the comparison (`Err(KeccakInputOpening)` to 902, else 1096) | `dot` 1179, `E::mul` 1185 | 1192 to 1096; 1193, 1195 to 902 |
| V16 | 1094 to 1173 | `Ok`: `point = [&low, &claim.point[..pack_bits], &slot].concat()` into the result, the slices and outputs stored; `slot`, `low` freed; `claim`, `first` dropped; `lanes` freed; the segment samples freed at 1028; to the epilogue 93 | `concat` 1112, dealloc 1134, 1146, `drop<Claim>` 1152, 1155, dealloc 1163, 1029 | 1098 to 1222 (slice bounds); 1168, 1033 to 93 |
| V17 | 902 to 1093 | the shared `Err` tails: the `Err` stored (902 to 934), then the drops in order: `low` (935), the current claim (948 to 979), `first` (980 to 1012), `lanes` (1013 to 1022), the segment samples (1023 to 1033); 1034 to 1093 the `Err` entries after `sumcheck`, `open`, `next_scalars` (the outputs' point dropped at 1079 to 1090, by the niche test) | dealloc 912, 941, 953, 965, 976, 987, 998, 1008, 1019, 1029, 1064, 1075, 1087 | to 93 |
| V18 | 1196 to 1244 | panics: `slice_index_fail` (1202, 1226), `panic_fmt` (`absorb`'s assertion, 1209, 1216), `panic_bounds_check` (1221, 1234, 1239, 1244), `halt` (1228, an allocation's failure) | 9 | stop |

Back-edges: 140, 147 (sample loop), 335 (weights loop), 616, 626 (layer loop), 708, 712, 716 (the `segments()` split's rejoin to 362, dead at `depth = 12`), 1023 and 1033, 1168 (to the epilogue at 93), 1092, 1093 (to the drops), 1173 (to 1028), 1192, 1193, 1195 (the comparison's joins): 17, as the inventory has. Allocator sites: aff 118, 168, 279; dealloc 25 sites (above).

## 3. Under `Pre`: what each panic needs

| panic (label) | Rust | excluded by |
| --- | --- | --- |
| 1203, 1210 `panic_fmt` | `absorb`'s assertion in the inlined `next_scalar`s | not excluded: `nextScalarFail`, inside `vkFail` (the exact stop) |
| 1235, 1240 `panic_bounds_check` | the pending index `< 4` after a `duplex` | `TranscriptAtH`'s sponge (at most four waiting) |
| 1217 | `lanes[j / 64]`, `j < 1600` | `lanes` has 32 elements |
| 1229, 1231 | `eq_kernel(&segment)[segments() - 1]` | `depth = 12`: index 1 of 2 |
| 1196 | `lanes[..25]` | 32 elements |
| 1222 | `claim.point[..pack_bits]` | the layers keep the point's length `log_steps - 3` (`KeccakSized`) |
| 1228 `halt` | an allocation's failure | `¬ Room` (the stop's first disjunct) |
| callees | `verify_layer`, `open`, `sumcheck`, `next_scalars`, `grind_check` | their `Fail`s, inside `vkFail` in the Model's order; `dot`'s `assert_eq!` (25 and 25; 64 and 64), `multilinear_eval`'s size check (16 and 4) hold on the Model's values |

## 4. Call sites and what each callee's `Pre` needs from this function

| label | callee | contract | from |
| --- | --- | --- | --- |
| 88 | `grind_check` | T's `GrindCheckC` | `TranscPre` at the callee's `sp` |
| 118, 168, 279 | `allocate_first_fit` | `Auto/Site.lean`'s `.site` forms | `HeapPre`; the out-slot `sp + 0x5c0` in the frame |
| 143, 189 .. 249, 427, 768 | `Sponge::duplex` | T's `DuplexC` | the sponge at the transcript (`TranscriptAtH`), on the caller's stack |
| 161, 806, 1112 | `[&[E]]::concat` | T's `ConcatSliceEC` | the slice tables in the frame (`0x5c0`), each slice `SliceEAt`; `instance` `OffFree` (`Pre`), the segment's, the slot's, `low`'s, the claim's point's buffers blocks in use |
| 263, 340, 487 | `eq_kernel` | F's `EqKernelC` (`Pending`) | `SlotH` in the frame; the point's slice `ESliceH`, `KeptH` (`instance`: `Pre`'s `OffFree` and window) |
| 304, 319, 381, 387, 393 | `clmul` | F's `ClmulC` | none |
| 375, 1179 | `dot` | F's `DotC` | `lanes[..25]` and `output` (`Pre`: `ESliceH`); the row and the slices |
| 509, 571 | `verify_layer` | K2's `VerifyLayerC` | result slot `sp + 0x5c0` and the transcript on the caller's stack; the claim at `sp + 0xd0` or `+ 0x128` (`StableAt`: the caller's stack), its blocks in use, 8-aligned, apart from the transcript; `VlArgs`: `depth = 12`, `step < 12`, `4 <= log_steps`, the point's length `log_steps - 3` (at most `0x0555555555555555`, from `instance`'s window), `|mu| = 16`, 1,600 weights (`KeccakSized` plus `|mu| = 16`, kept along the loop by `verifyLayerRust`'s result) |
| 733, 855 | `open` | K2's `OpenC` | the slot `sp + 0x5c0` (1,064 bytes) and the transcript on the caller's stack; the claim's header in the frame (`HdrAtN`); `depth = 12`, `first, count` = `1, 1` and `0, 2`; the claim's lengths as above |
| 790, 1185 | `E::mul` | F's `EMulC` | none |
| 832 | `sumcheck` | T's `SumcheckC` | the four static `None`s (`d_c96_2ea9ab91`, 96 bytes: `&[None; 4]`), as K2's `Ok.hNB` (`Parts.Fx.hNB`) |
| 844 | `KeccakShape::segments` | K1's `SegmentsC` | `&shape` at `sp + 0x90` |
| 865 | `memcpy` | T's `MemcpyGH` | the row, 1,024 bytes, inside the frame |
| 875 | `next_scalars` | T's `NextScalarsC` | as `verify_layer`'s |
| 892 | `multilinear_eval::<E>` | F's `MultilinearEvalEC` (`wf3`, with `f671125ee2`'s slot apartness) | `mu` (16) and `low` (4), blocks in use; the slot `sp + 0x5c0` in this frame, so apart from both (heap blocks), which the cut at 892 states |
| 1152, 1155 | `drop<keccak::Claim>` | K1's `ClaimDropC` | the claims at `sp + 0x128`, `+ 0xd0`, their blocks in use and owned |
| 25 sites | `deallocate` | `DeallocSpecTC` (`.site`) | each block in use with its `alignSize` |

## 5. Cut points (the parts)

Parts of at most about 150 straight-line instructions and 8 calls, cut at loop heads and after calls, with depth-12 branches decided by the cut predicate's `x24 = 12`. The cut predicates are `ProofF/Keccak/VerifyKeccak/Cut.lean` (namespace `Rv64mc.ProofF.Keccak.VerifyKeccak`), each a predicate on the registers and memory at its label over one call (`Ctx`), with its Python twin `vk-<label>` (or `vk-e<label>` for an `Err` entry) in `contract-fuzz/contracts/k3_cuts.py`. Every cut carries `Fr` (the entry's `VkPre` and `sp = top`, `sp = top - 0xa50`, the saved registers at `0xa48` down to `0x9e8`, `FrameW`, the static data, the code), the registers and slots the next part reads (with what each slot holds at that label), and `Heap` (the call's own blocks named, then `live`; the top at most `τ` plus a named partial sum `vkS k` of `vkP`'s charges, `vkS_add_rest` proved). On the `Ok` side: the Model's prefix run to the transcript state `t_k` with the values so far (`Vals`; `Run1` .. `RunN`), the transcript at `t_k` (`Tr`), and the continuation `Cont` (`verifyKeccakRust … .run t = (rest_k values).run t_k` and `vkFail … t ↔ restFail_k values t_k`). At an `Err` entry (`EBase`): the Model's run `none` with `¬ vkFail`, where the error sits, and exactly the blocks left to free.

| part | from | to | calls | Model state at the end | cut predicates (start; ends) |
| --- | --- | --- | --- | --- | --- |
| A | entry | 149 (or the `Err` return) | `grind_check`, aff, `duplex` (loop of one round) | after `grindCheck` and `samples sb`; the segment in its buffer | `C109` (after `grind_check`, `kGrind`); ends `C149` |
| B | 149 | 252 | `concat`, aff, five `duplex` | the first point at `0xa0`; the five lane samples in their buffer | `C149` (`vkS149`, `kSeg`); ends `C252` |
| C | 252 | 294 (loop head) | `eq_kernel`, dealloc, aff | `lanes` at `0xb8`; the weights' buffer | `C252` (`vkS252`, `kLanes`); ends `C294 0` |
| D | 294 (head) | 336 | `clmul` × 2 per round | loop invariant: the first `j` weights written; at exit all 1,600 (`vkWeights`) | `C294 j` (`Wt j`, `vkS294`); ends `C294 (j + 1)`, `C336` (`Wt 1600`) |
| E | 336 | 488 | `eq_kernel`, `dot`, `clmul` × 3, dealloc, `duplex`, `eq_kernel` | `committed`, `first.value`, `first.mu` | `C336`; ends `C488` (`vkS488`, `kBody`), `E637` |
| F | 488 | 564 (loop head) | `verify_layer` (step 0) | the claim after step 0 at `0x128` | `C488`; ends `C564 1`, `E627` |
| G | 564 (head), 541 | 564, 541 or 682 | `verify_layer`, dealloc × 3 | loop invariant: the claim after steps `0 :: 1 .. s - 1` at `0x128` (`layersTo`, the `foldlM` prefix), staged at `0x180` at 541; `Sized` (`KeccakSized` plus `|mu| = 16`) | `C564 s` (`vkSL s`, `kFrom s`), `C541 s` (`s` steps done, `x18 = s - 1`); ends `C541 (s + 1)`, `C564 s`, `C682`, `E670` |
| H | 682 | 823 | `open`, `duplex`, `E::mul`, `concat`, dealloc | the outputs (point at `0x1c0`, copied to `0x30`, `0x28`, capacity in `x19`; word at `0x40`, `0x38`) | `C682` (`vkSL 12`, `kTail`); ends `C823`, `E917`, `E925`, `E929` |
| I | 823 | 892 / 1094 / 1174 / 902 | `sumcheck`, `segments`, `open`, `memcpy`, `next_scalars`, `multilinear_eval` | `low`, the inputs' slot, row, value, the slices; `atLow` | `C823` (`vkS823`, `kInputs`); ends `C892` (checked, the call's arguments and the slot's apartness from `mu` and `low`), `C1094` (unchecked), `C1174`, `E902` (forwarded `multilinear_eval` `Err`, `x12 = 16`: reached by `MultilinearEvalEC`'s two-sided post, whose `none` side gives `MNone` through `ContF`, with no deadness lemma), `E1034`, `E1042`, `E1051` |
| J | 1174 | 1096 / 902 | `dot`, `E::mul` | the inputs' check | `C1174` (`vkS1174`, `kFinish`); ends `C1096`, `E902` |
| K | 1094, 1096 | return | `concat`, dealloc × 4, `drop<Claim>` × 2 | `Ok` with the openings | `C1094` to `C1096`; `C1096` (the Model's `some (opening, t10)`) to the post |
| L1 | 627, 637, 670 | 948 / 957 / 1015 / 1023 | dealloc × 3 (987, 998, 1008 from `E627`) | the layers' and `committed`'s `Err` | `E627`, `E637`, `E670`; end `E948`, `E957`, `E1015`, `E1023` |
| L2 | 902, 917, 925, 929, 1034, 1042, 1051 | 948 / 957 | dealloc × 4 | the tail's `Err`s | `E902`, `E917`, `E925`, `E929` (from 925 with `x12 = 16`, or the check with `x12 = 8`), `E1034`, `E1042`, `E1051`; end `E948`, `E957` |
| L3 | 948 / 957 / 1015 / 1023 | return | dealloc × 8 | the shared drops; `Err` with the live set as at entry | `E948`, `E957`, `E1015`, `E1023` (`EDone`: the niche stored) to the post |

Fourteen parts (the plan's ten split where a range exceeded eight calls). Their goals are frozen in `Keccak/VerifyKeccak/Parts.lean` (16 goals: G split at 564 and 541, K at 1094 and 1096; `C109` and `C892` are cuts inside A and I, not part boundaries), the shared Model facts in `ModelL.lean`. Each predicate is checked at its label by `capture.py --cut vk-…` on the fixtures and by `wk3_verifykeccak.py`'s scenarios for the paths the fixtures never reach (`run_k3.sh`, the cut section).

## 6. Liveness at the cuts (WFcommon rule 17)

`campaign/faithful/contract-fuzz/liveness.py` (L's consolidated tool, wl1b `62ba749f6a`, with the `--cuts` mode) over the template, its output in `contract-fuzz/liveness_vk.out`, run by `run_k3.sh`'s liveness line. Its settings, each from the contract: `--decided` takes the arms `depth = 12` fixes (29, 31 for `segments`; 345, 347 for `log_inv_rate`'s table; 683, 686 for the outputs' row; 535, the loop's first test, `1 < 12`); `--sret` has each call with `a0 = sp + c` write its result slot first, sized by the callee contract's `SlotOut` (`allocate` 24, `concat` 24, `eq_kernel` 24, `verify_layer` 88, `open` 1064, `sumcheck` 40, `multilinear_eval` 24); `--exact-args` counts as a call's arguments the argument registers written since the last call on some path to it (a forward pass), and `--arity` trims them to the callee contract's arguments where a register set earlier would otherwise count: `duplex` 1, `clmul` 2, `concat` 3, `eq_kernel` 3, `verify_layer` 6, and 0 for the panic stubs, whose `AbortsH` holds from any state (without them the pass flags 14 words, all above these arities: `x13`, `x14` at 109 to 336 for `duplex`, `clmul` and `panic_bounds_check` at 1221, `x16`, `x17` at 564 and 541 for `verify_layer`, `x13` at 1094 and 1096 for `concat`). Limits of "0 gaps": a cut that names a word's address (`r .x19 = X.at_ 0x140`) does not count as naming the word, which is why slots are matched only as `getMem (X.at_ c)` or a structural predicate at `X.at_ c`; any textual mention counts, so a word named in a disjunct or under a quantifier passes; reads a callee makes through a pointer into the frame, and every read through a register other than `sp`, are invisible to the pass (the structural predicates carry those). The words still live and not in a cut, each dead on purpose (the tool reads these lines):

```
541 0x140,0x148,0x150,0x158,0x160,0x170,0x178 the staged claim's words, stored through x19 = sp + 0x140 (C541 states x19) at 545 to 560 before any load
627 x9,x25 the Err's payload words, stored at slot + 8, slot + 16: VkPost's none side restates only the first word
670 0x5c8,0x5d0 the same: verify_layer's Err payload, copied to slot + 8, slot + 16
902 x22 the same: the payload word stored at slot + x12
917 x20,x21 the same
1034 x11,x21 the same (x21 is reloaded from 0x58 at 1039)
1042 x8,x12 the same (x8 is reloaded from 0x78 at 1047)
1051 x12,x13 the same
1023 x10,x11 a0, a1 at the return: VkPost does not read the final registers (its r' is unused)
```
