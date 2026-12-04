# Map of `sumcheck` (`Rv64mc.GenF.Verifier.Transcript.Sumcheck`, 542 instructions, 6 back-edges)

Contract `SumcheckC` (`ProofF/Shared/Contracts/Sumcheck.lean`, `ContractXTH`, frozen): `sret` in `a0` (40 bytes, `ResultVecEE`), the transcript in `a1`, the claim's limbs in `a2`, `a3`, `count` in `a4`, the equalities' pointer and length `n` in `a5`, `a6` (24 bytes each, `OptionE`); `Ok` a new `Vec<E>` of the point (capacity `n`, no buffer for `n = 0`) and the final claim, or `Err` (the niche at `sret`, a `VerifierError` discriminant at `sret + 8`, `ErrWordOk`); peak `sumcheckP count n`, drift `allocP (16 n)`, `Fail` `sumcheckFail` (`absorb`'s panic in some round). Model: `Model.TM.sumcheck` (`foldlM` of `sumcheckRound`: `sumcheckRoundPoly`, `sample`, `point.push`, `polyEvalRust`). The template's entry is `0x80012b44` in `out/genF.elf`; label `N` is the instruction at `0x80012b44 + 4 N` (the executor's state at program counter `2 N`); each call's label is its `jalr`, the label before it sets `ra`. Read off `llvm-objdump` of `out/genF.elf` and `crates/verifier/src/transcript.rs:217-267`, checked against the template, and run, by the cut predicates' fuzz. Frame `0x150` bytes: thirteen saves (`ra`, `s0` to `s11`) at `sp + 0xe8 .. 0x148`.

`next_scalar` and `Transcript::sample` are inlined (the sponge's `ground` at `transcript + 0`, its value at `+ 8`, `+ 16`; the state's lanes from `+ 0x18`; the pending slots from `+ 0xe0`, 24 bytes each, `(lo, hi, tag)`; `n_pending` at `+ 0x140`; the proof pointer at `+ 0x148`, the stream offset at `+ 0x150`; the stream's pointer and length at `proof + 8`, `+ 0x10`). `E`'s product (`eq * Σ tail`) is inlined as three `clmul` (Karatsuba) and a reduction by shifts. `grinding_bits` is inlined (a leading-zero count by `or`-smearing and popcount with the four masks).

## Frame slots

| slot | content | from |
| --- | --- | --- |
| `0x0` | `sret` | 16 |
| `0x8`, `0x10`, `0x18`, `0x20` | the masks `0x01010101`, `0x0f0f0f0f`, `0x33333333`, `0x55555555` (each read and widened to 64 bits at 338 to 349) | 55 to 64 |
| `0x28` | `count - 2` | 49 |
| `0x30`, `0x38` | the hole list `A + 8`, the allocator `A = 0xa0002008` | 65, 66 |
| `0x40` | the head's buffer (`Some` only) | 99 |
| `0x48`, `0x50` | `s11`, `s10` spilled across the `Some` round's `clmul`s | 75, 77 |
| `0x58` | the equalities' end `eqs + 24 n` | 46 |
| `0x60`, `0x90` | the point's buffer `Q` (`0x60` rewritten from `0x90` after a grow, 465) | 42, 43 |
| `0x68` | `count - 1` | 67 |
| `0x70` | the round's tag | 73 |
| `0x78`, `0x80` | the claim's limbs | 15, 14; 443, 444 |
| `0x88`, `0x98` | the point's capacity `n` and length | 41, 44; 438 |
| `0xa0 .. 0xb0` | the round polynomial (`concat`'s slot) | 182, 307 |
| `0xb8 .. 0xe0` | `allocate_first_fit`'s and `next_scalars`' slot, then `concat`'s two headers `(1 or 2, head, 1 or 2)`, `(cap, tail, len)` | 31, 83, 93, 255, 265; 173 to 178, 298 to 303 |

## Regions

| labels | what | calls | notes |
| --- | --- | --- | --- |
| 0 to 16 | prologue, thirteen saves, the claim to `0x78`, `0x80`, `sret` to `0x0` | none | |
| 17 | `n = 0` to 467 | none | |
| 18 to 33 | `s0 = n`, `s10 = eqs`, `s5 = count`, `s3 = transcript`, `s1 = 16 n`; `allocate_first_fit(sp + 0xb8, A + 8, 8, 16 n)`, `halt` (535) on `Err` | `allocate_first_fit` | the point's buffer |
| 34 to 68 | `s11 = 0`, `used += size`, the frame's fixed words, `s5 = count - 1`, `s4 = 1`, `s2 = -1`; to the first round's head (72) | none | |
| 69 to 71 | **round latch**: `s10 += 24`, the end (`0x58`) to the `Ok` (471) | none | back-edges 445 to 69, 455 to 69 |
| 72 to 74 | **round head**: the tag to `s0` and `0x70`; not `1` to the `None` round (218) | none | |
| 75 to 104 | `Some`: `s11`, `s10` to `0x48`, `0x50`; the equality's limbs to `s11`, `s4`; `next_scalars(sp + 0xb8, transcript, count - 1)`, its `Err` (niche in `s10`) to 497 with its error word `0xc0` in `s7`; `allocate_first_fit(.., 8, 16)` (the head), `halt` on `Err`, `used += size` | `next_scalars`, `allocate_first_fit` | |
| 105 to 113 | **`Some` sum loop**: the tail's limbs XORed into `s1`, `s0` | none | back-edge 113 to 108 |
| 114 to 171 | `eq * Σ tail` by three `clmul` and the reduction, plus the claim (`0x78`, `0x80`), to the head's element | 3 `clmul` | |
| 172 to 211 | `concat`'s headers at `0xb8`, `concat(sp + 0xa0, sp + 0xb8)`; free the head (16 bytes), the tail (its capacity `16 cap`, none for `cap = 0`); `s10`, `s11`, `s5 = count - 1`, `s2 = -1` restored; the numerator `tag + count - 1` in `a4` (always `≥ 2`) to 333 | `concat`, 2 `deallocate` | |
| 212 to 217 | numerator below `2`: `grind_check(transcript, 0)`; `Ok` (`-1`) to 415, else 483 | `grind_check` | |
| 218 to 250 | `None`: inlined `next_scalar`: the stream exhausted to 496; the scalar read, the offset stored, the ground present to the panic (528); a full pending to `duplex`; `n_pending ≥ 4` to the bounds panic (537, never); the scalar pushed with tag `1` | `duplex` | |
| 251 to 273 | `next_scalars(sp + 0xb8, transcript, count - 2)`, `Err` to 497 with `0xc0` in `s7`; `allocate_first_fit(.., 8, 32)` (the head), `halt` on `Err`, `used += size` | `next_scalars`, `allocate_first_fit` | |
| 274 to 296 | **`None` sum loop** (280 to 285) plus the claim; the head `(constant, claim + Σ tail)` | none | back-edge 285 to 280 |
| 297 to 332 | `concat`; free the head (32 bytes), the tail; `s4 = 1`, `s2 = -1`; the numerator `count - 1` in `a4`, below `2` to 212 | `concat`, 2 `deallocate` | back-edge 332 to 212 |
| 333 to 414 | `grinding_bits(a4)` (378: `a4 - 1 = 0`, dead from `Gd`'s `2 ≤ numer`; 380 to 404, the high half nonzero, dead: `a5 = 0` whenever `a4 ≠ 0`); `grind_check(transcript, bits)`; not `Ok` to 483 | `grind_check` | |
| 415 to 418 | the polynomial `(cap, ptr, len)` from `0xa0` to `s0`, `s7`, `s9`; `cap = -1` to 497 (never: `EVecAtH`'s no-wrap) | none | |
| 419 to 429 | inlined `sample`: the ground taken and cleared, else `duplex` and lanes 0, 1 | `duplex` | |
| 430 to 438 | `point.push`: `s11 = cap` to the grow (456, never: the capacity is `n`); the challenge at `Q + 16 s11`, `s11 += 1`, `0x98 = s11` | none | |
| 439 to 455 | `poly_eval(ptr, len, challenge)` to `0x78`, `0x80`; free the polynomial (none for `cap = 0`); to the latch (69) | `poly_eval`, `deallocate` | |
| 456 to 466 | `grow_one(sp + 0x88)`, `0x60` from `0x90`; to 432 | `grow_one` | back-edge 466 to 432; never reached |
| 467 to 482 | no round: `(0, 8, 0)` to `0x88 .. 0x98`; the `Ok`: `0x88 .. 0x98` to `sret`, the claim to `sret + 24`, `+ 32`; to the epilogue | none | |
| 483 to 495 | `grind_check`'s `Err`: its word `a0` to `s7`, free the polynomial; to 497 | `deallocate` | |
| 496 | the stream exhausted at `next_scalar`: `s7 = 2` (`StreamExhausted`) | none | |
| 497 to 512 | **`Err`**: `-1` at `sret`, `s7` at `sret + 8`, `s9` at `sret + 16` (unspecified padding: the variants stored have no field); free the point's buffer (`16 n`) | `deallocate` | |
| 513 to 527 | epilogue | none | |
| 528 to 534 | `absorb`'s assertion: `panic_fmt` | `panic_fmt` | the stop (`nextScalarFail`) |
| 535, 536 | `halt` (an allocation failed) | `halt` | the stop without `Room` |
| 537 to 541 | `panic_bounds_check` | `panic_bounds_check` | never (`SpongeAt`'s `n_pending ≤ 4`, `0` after `duplex`) |

Calls, in template order: `allocate_first_fit` (31), `next_scalars` (83), `allocate_first_fit` (93), `clmul` (117, 123, 129), `concat` (182), `deallocate` (189, 200), `grind_check` (215), `duplex` (236), `next_scalars` (255), `allocate_first_fit` (265), `concat` (307), `deallocate` (313, 323), `grind_check` (413), `duplex` (427), `poly_eval` (442), `deallocate` (451), `grow_one` (460), `deallocate` (491, 509), `panic_fmt` (534), `halt` (536), `panic_bounds_check` (541).

## Cut plan (seven parts; frozen in `Rv64mcFaithful/ProofF/Transcript/Sumcheck/Defs.lean`)

1. `entry` (0 to 68, 467 to 482, 535, 536; 87 instructions): `allocate_first_fit`, `halt`. Exits: `Rd 0` (72), `Ret` (no round), the stop.
2. `some` (`Rd k` with a `Some` to `Gd k`; 72 to 211, 535, 536; 142 instructions): `next_scalars`, `allocate_first_fit`, three `clmul`, `concat`, two `deallocate` (8 calls), `halt`; the sum loop's invariant inside. Exits: `Gd k` (333), `Er` (from 87), the stop.
3. `none` (`Rd k` with a `None` to `Gd k` or `Gd0 k`; 72 to 74, 218 to 332, 496, 528 to 541; 125 instructions): `duplex`, `next_scalars`, `allocate_first_fit`, `concat`, two `deallocate`, the three no-return calls; the sum loop inside. Exits: `Gd k` (333), `Gd0 k` (212), `Er` (from 496 and 259), the stops (the panic, `halt`).
4. `grind` (`Gd k` or `Gd0 k` to `Smp k`; 212 to 217, 333 to 414, 483 to 495; 101 instructions): `grind_check` (215 from `Gd0`, 413 from `Gd`), `deallocate`. Exits: `Smp k` (415), `Er` (483), the stop (`grind_check`'s).
5. `push` (`Smp k` to `Rd (k + 1)` or `Ret`; 415 to 466, 69 to 71, 471 to 482; 67 instructions): `duplex`, `poly_eval`, `deallocate`, `grow_one` (dead). Exits: `Rd (k + 1)`, `Ret` (`k + 1 = n`).
6. `err` (`Er` to `Ret`; 497 to 512): `deallocate`.
7. `exit` (`Ret` to the return; 513 to 527): the epilogue, once for every exit.

## Cut predicates (frozen, fuzzed with `capture.py --cut sc-*` and `wt4_sumcheck.py`)

`Defs.lean`'s docstrings have them and the dead-on-purpose list; in short: `Fr` (the entry's `Pre`, `sp`, the thirteen saves, `FrameW` of the contract's `HeapW`, `Static`, the code), `Eqs` (every equality's representation in `M`), `Fx` (`0x0`, the four masks, `0x28`, `0x30`, `0x38`, `0x58`, `0x68`), `Rg k` (`s2 = -1`, `s3`, `s4 = 1`, `s5 = count - 1`, `s6 = A`, `s8 = A + 8`, `s10 = eqs + 24 k`, `s11 = k`), `Acc k pt c tk` (the Model's first `k` rounds), `Pt` (`Q` at `0x60`, `0x90`, `n` at `0x88`, the first `k` challenges at `Q`, the block `⟨Q, alignSize (16 n)⟩` in the heap, not an entry block), `Tr t'` (the transcript at `t'`, its proof where it was), `Hp` (the point's and the entry's blocks in use, the top at most `τ + D`), `HpP` (also the polynomial's fresh blocks, the others ending by `τ + D`), `Msg` (the round's polynomial before the grind), `Poly` (`EVecAtH` at `0xa0`).

- `Rd k` (72): `Loop k`, `Hp`, `Tr tk`, the claim `c` at `0x78`, `0x80`.
- `Gd k` (333): `Loop k`, `HpP`, `Msg`, `Tr t2`, `Poly`, `a4` the numerator `usizeAdd (usizeSub count 1) tag`, and `2 ≤` the numerator (so `Gd` and `Gd0` partition, and the branch at 378 is dead from `Gd`).
- `Gd0 k` (212): as `Gd k` but the numerator below `2` instead of `a4`.
- `Smp k` (415): `Loop k`, `HpP`, `sumcheckRoundPoly count c (e k)` gives `(poly, t3)`, `Tr t3`, `Poly`.
- `Er` (497): `Fr`, `Hp` with `Q` at `0x90` and `n` at `0x88`, `0x0`, `s6`, `s8`, the Model `none` and not `sumcheckFail`, `s7` below `errVariants` (31).
- `Ret` (513): `RetS` (`Fr`, `SumcheckC`'s heap post, whose `Err` arm has the niche at `sret` and `ErrWordOk` at `sret + 8`); `Ret` is `RetS` by name (`ErrSlot` dropped in review round 2, R2-2: the contract's `Err` arm implies it). `sret + 16` is unspecified.

The inputs read in later rounds are restated at every cut before a read, not left to the entry's `Pre`: the equalities (`Eqs`, since `Pre` does not keep them apart from the slot), the transcript with its proof and stream (`Tr`, `TranscriptAtH` of the round's state), the claim (`0x78`, `0x80` at `Rd`; inside `Msg`, `Smp`'s Model fact after), the point's and the polynomial's elements (`Pt`, `Poly`).

**The error word, per exit**: only its bound is stated (the Model names no error, so no end theorem reads an exact code): 496 stores `2` (`StreamExhausted`); 87 and 259 forward `next_scalars`' word, which `NextScalarsC` pins to `StreamExhausted`; 483 forwards `grind_check`'s `a0`, `StreamExhausted` or `GrindingNonce` by `GrindCheckC`, below 31 by `GrindCheckC.err_lt`. Each is below `errVariants` by `decide` or that lemma, inside the part that reaches `Er`; no Model lemma is needed.

## Lemmas the parts need (search before writing)

- `Acc (k + 1)` from `Acc k` and the round (`List.take_succ`, `List.foldlM_append`), and at `k + 1 = n` the Model's `some`.
- The sum loops: `Model.sumRust` of a prefix as the XOR of its limbs (`eSum`).
- The inlined product: `eq * s` as three `clmul` and the reduction (`Spec/Field/EMul`'s `EMul.Post` proof, legacy `Proof/Field/EMul*`).
- The inlined `next_scalar`: `Model.TM.nextScalar` against `SpongeRust.observe` with tag `1` (`Proof/Transcript/NextScalar*`, T2's `NextScalar/Push.lean`).
- The inlined `sample`: `SpongeRust.sample` (T2's `Sample.lean`, `SampleC`'s proof).
- `grinding_bits` inlined: `Model.grindingBitsRust` of the numerator against the smear and popcount (legacy `Proof/Transcript/SumcheckRoundPoly*`).
- Allocation sites: A0's `AffSpecT.site` at 31, 93, 265, `DeallocSpecTC.site` at 189, 200, 313, 323, 451, 491, 509; `Canon.hi_le` for `Hp` after the polynomial's free.

## Risks

- Part 2 is at the call limit (8) with the sum loop inside; if a run exceeds 1M heartbeats, split it at 114 (after the sum loop, a cut with the tail at `0xb8` and the head at `0x40`).
- (Resolved in round 2.) `GrindCheckC`'s `Err` arm now pins `a0` to `StreamExhausted` or `GrindingNonce`, which `Er`'s bound needs at 483.
- `grow_one` and the bounds panic are dead only through `Pt`'s capacity and `SpongeAt`'s `n_pending ≤ 4`.
