# Map: `verifier::read_ood` on the faithful image (wave W2, track W)

`Rv64mc.GenF.Verifier.ReadOod` (`Rv64mc/GenF/Tmpl/Verifier/ReadOod.lean`), 154 instructions at `0x80008ce8`, one loop (back-edge 84 to 67), stack need 1024. Labels below are the listing's (`scratchpad/w2parts/readood.lst`, from `w2parts/lst_ro.sh`, the VSO listing tool pointed at this template); a state at label `k` is at program counter `2 k`. Contract `ReadOodC` (`ProofF/Shared/Contracts/Whir.lean`, frozen): `ContractXTH`, exact stop, `Fail` `readOodFail`, the `Err` payload `ErrWordOk`. Model: `Model.readOodRust vars 15` (`Model/Whir.lean`): `TM.grindCheck 15`, `TM.samples vars`, `TM.nextScalar`.

## 1. Arguments, result, layouts

| register | what |
| --- | --- |
| `a0` | the `sret` slot, a `Result<(Vec<E>, E), VerifierError>` (`ResultVecEE`, 40 bytes): `Ok`'s `Vec<E>` header at 0 (cap, ptr, len), the value at 24; `Err` the niche `2^64 - 1` in the first word and the `VerifierError` discriminant at 8 |
| `a1` | `&mut Transcript` (`Transcript`, 360 bytes): the sponge at 0 (its ground's tag at 0, limbs at 8, 16; the state's lanes at 24; the queue at 224, 24 bytes a slot; `n_pending` at 320), the `&Proof` at 328, `stream_offset` at 336 |
| `a2` | `vars`; `bits = 15` is compiled in (both call sites' constant) |

`Transcript::samples` and `next_scalar` are inlined; `grind_check` is called.

## 2. The frame (`0x60` bytes)

| slot (from `sp`) | what |
| --- | --- |
| `0x0`, `0x8`, `0x10` | `allocate_first_fit`'s out-parameter (labels 46 to 54): the pointer, the nonzero flag word, the size added to `used` |
| `0x18` to `0x58` | the saves of `s7`, `s6`, `s5`, `s4`, `s3`, `s2`, `s1`, `s0`, `ra` (labels 1 to 9), restored at 21 to 29 |

`s8` to `s11` are never saved and never written: every callee keeps them, so each cut states them equal to the entry's (`Fr`), as `AbiRegs` at the return needs.

Registers across the body: `s0` the slot, `s1` `vars`, `s2` the transcript, `s3` the buffer's pointer, `s4` its capacity (`vars`, or 0), `s5` the samples' cursor, `s6` the samples left; in R2 `s5`, `s6` the value's limbs, `s7` the constant 4.

## 3. Regions

| labels | what | calls | notes |
| --- | --- | --- | --- |
| 0 to 15 | prologue, the arguments to `s0`, `s1`, `s2`, `grind_check(transcript, 15)` | 1 `grind_check` (`GrindCheckC`) | |
| 16 to 20 | the grind's result: `Ok` (`a0 = 2^64 - 1`) to 32; else the `Err` stored (niche, then `a0`) | | |
| 21 to 31 | epilogue, shared by every return | | reached from 20, 122, 127, 139 |
| 32 to 41 | `16 vars`; `vars >> 60 != 0` or `16 vars > 0x7ffffffffffffff8`: `capacity_overflow` | 1 `capacity_overflow` (`AbortsH`) | |
| 42 to 56 | `16 vars = 0` to 60; else the inlined `GlobalAlloc::alloc`: `allocate_first_fit(ALLOCATOR + 8, sp, 8, 16 vars)`, a zero flag at `sp + 8` to 147, `used += [sp + 0x10]`, `s3` the pointer | 1 `allocate_first_fit` (`AffSpecT`) | static `d_ALLOCATOR` |
| 57 to 59 | `s4 = vars`; `vars != 0` to 63 (59, `vars = 0`, is dead: `16 vars != 0`) | | |
| 60 to 62 | `vars = 0`: `s4 = 0`, `s3 = 8` (the dangling pointer), to 85 (62's fall-through to 63, `vars != 0`, is dead: 60 is reached only from 42 with `16 vars = 0` past the capacity check, so `vars = 0`) | | |
| 63 to 66 | the ground's tag word to `a0`, `s5 = s3 + 8`, `s6 = vars`, to 72 | | |
| 67 to 84 | **the samples loop** (`Sponge::sample` inlined): at 72 the ground's limbs and tag (`a0 & 1`), the ground taken (tag 0 stored at 75, `a0 = 0`); a ground sample to 67, else `duplex(sponge)` and lanes 0, 1 (78 to 84); at 67 the sample stored at `s5 - 8`, `s5`, `s5 += 16`, `s6 -= 1`, to 85 at 0 | 1 `duplex` (`DuplexC`) | back-edge 84 to 67 |
| 85 to 97 | `next_scalar` inlined: the stream exhausted (`stream_offset >= len`) to 123; else the scalar to `s5`, `s6`, `stream_offset += 1` (stored at 96, before the assertion), a ground waiting (`absorb`'s assertion) to 140 | | |
| 98 to 116 | `absorb`: a full queue (`n_pending = 4`) `duplex`ed; `n_pending >= 4` to 149; the scalar and tag 1 stored at `pending[n]`, `n_pending += 1` | 1 `duplex` | 101 to 104 and 149 unreachable on any path through a good grind (section 9); R2 states `n_pending = 0`, so they close at 100 |
| 117 to 122 | `Ok`: the header (`s4`, `s3`, `vars`) and the value stored, to 21 | | |
| 123 to 139 | `Err`: the niche and `StreamExhausted` (2) stored; `s4 = 0` to 21; else the inlined `GlobalAlloc::dealloc`: `deallocate(ALLOCATOR + 8, s3, 8, 16 s4)`, `used -= a1`, to 21 | 1 `deallocate` (`DeallocSpecTC`) | static `d_ALLOCATOR_1` |
| 140 to 146 | `panic_fmt` (the assertion's message `d_c34_99686aef`, location `d_c24_c7057f93`) | 1 `panic_fmt` (`AbortsH`) | the exact stop at `readOodFail` |
| 147, 148 | the allocation failure's `halt` | 1 `halt` (`HaltH`) | the stop without `Room` |
| 149 to 153 | `panic_bounds_check(n_pending, 4)` | 1 `panic_bounds_check` (`AbortsH`) | excluded by `SpongeRust.Inv` |

## 4. Loops

One loop, the samples' (`TM.samples vars`): its head is label 72 (entered from 66 with `a0` the ground's tag word; the back-edge 84 to 67 to 71 to 72). Per iteration: one sample, from the ground (the first, after the grind's `absorb_nonce`) or after a `duplex` (the rest), stored at `ptr + 16 k`. The exit test is at the bottom (71, `s6 = 0`), so the body runs once before it: `vars = 0` is excluded from the loop by 62 (to 85), and every visit of 72 has `k < vars`.

Liveness (`liveness.py` over the template, `--cuts`, options in `contract-fuzz/liveness/read_ood.args`: `--exact-args` and the actual arguments of `panic_fmt`, `panic_bounds_check` (`a0` to `a2`) and `duplex` (`a0`), `--saved 0x18:0x60`): `run_w2ro_live_1.log`.

| label | live registers | live slots | not stated |
| --- | --- | --- | --- |
| 72 (R1) | `sp`, `s0`, `s1`, `a0`, `s2` to `s6`, `s8` to `s11` | `0x18` to `0x58` (the saves) | none |
| 85 (R2) | `sp`, `s0`, `s1`, `s2` to `s4`, `s8` to `s11` | `0x18` to `0x58` | none |

R0 states the whole register file and memory (`r = X.regs ∧ M = X.m`). Nothing is dead on purpose. No free has a constant size: the one free's size is `16 s4`, `s4` stated (`Buf`).

## 5. Parts and cut points

Three parts, each one executor run per call segment:

| part | from | to | labels | calls |
| --- | --- | --- | --- | --- |
| R0 | R0 (0) | R1 at 0 (72), R2 (85), the return (grind's `Err`), the stops | 0 to 66, 21 to 31, 147, 148 | `grind_check`, `capacity_overflow`, `allocate_first_fit`, `halt` |
| R1 | R1 (72) | R1 at `k + 1` (72), R2 (85) | 72 to 84, 67 to 71 | `duplex` |
| R2 | R2 (85) | the return (`Ok`, `Err`), the stops | 85 to 146, 149 to 153, 21 to 31 | `duplex`, `deallocate`, `panic_fmt`, `panic_bounds_check` |

R0 is about 75 instructions on its longest path, R1 19, R2 about 70; none has more than four calls.

### Cut predicates

In `Rv64mcFaithful/ProofF/Whir/ReadOod/Cuts.lean`, over `Ctx` (the entry's `regs`, `m`, the transcript's `t`, `bs`, `live`, `τ`):

- `R0At`: `r = X.regs`, `M = X.m`, `TranscSlotPre` (the contract's `Pre`), `AllocAt` with the top at most `τ`.
- `R1At X k zs t'`: `Fr` (sp, the nine saves, `s8` to `s11`, `FrameW`, `Static`, code), `Kp` (`s0`, `s1`, `s2`), `k < vars`, `|zs| = k`, `s5 = s3 + 16 k + 8`, `s6 = vars - k`, `a0` the ground's tag word, and some `bP` with `Buf` (`s4 = vars`, `BodyE`: `zs` from `s3`, `BufH s3 (16 vars) bP`), `Hp X M bP (readOodP vars)`, `Tr X M t'`, `t'.sponge.nPending = 0`, `Rest X (restK (vars - k) zs) t'`, `PRest X (restFail (vars - k)) t'`.
- `R2At X zs t'`: `Fr`, `Kp`, `|zs| = vars`, and as R1 (with `t'.sponge.nPending = 0`) with `restK 0 zs`, `restFail 0`.

`restK n zs` is the Model's rest after the grind and `vars - n` samples `zs`: `n` samples more, the value, the pair `(zs ++ ys, v)`. `restFail n t'` is `next_scalar`'s panic after the `n` samples left (which never fail).

## 6. Allocator sites (2)

| label | site | size | lemma |
| --- | --- | --- | --- |
| 49 | `allocate_first_fit(ALLOCATOR + 8, sp, 8, 16 vars)`, then `used += size` (56) | `16 vars`, charged `allocP (16 vars) = readOodP vars` | `AffSpecT.site` (`Auto/Site.lean`) |
| 135 | `deallocate(ALLOCATOR + 8, s3, 8, 16 s4)`, then `used -= a1` (138) | the buffer's block | `DeallocSpecTC.site` |

## 7. Call sites and contracts (9)

| label | callee | contract | note |
| --- | --- | --- | --- |
| 16 | `grind_check` | `GrindCheckC` (`Shared/Contracts/Transcript`) | `a1 = 15 < 2^32`; its stop is `grindFail 15`, the first disjunct of `readOodFail` |
| 41 | `capacity_overflow` | `AbortsH` | `16 vars > 0x7ff..f8`: no `Room` at `readOodP vars` |
| 49 | `allocate_first_fit` | `AffSpecT` | |
| 80 | `duplex` | `DuplexC` | the sponge at `a1 + 0` |
| 103 | `duplex` | `DuplexC` | unreachable through a good grind |
| 135 | `deallocate` | `DeallocSpecTC` | |
| 146 | `panic_fmt` | `AbortsH` | `nextScalarFail` after the samples: `readOodFail`'s second disjunct (`PRest`) |
| 148 | `halt` | `HaltH` | no `Room` |
| 153 | `panic_bounds_check` | `AbortsH` | excluded: `n_pending = 0` at R2 |

## 8. What the parts need beyond the executor

- R0: `readOodRust`'s unfolding after a good grind (`Rest X (restK vars []) t₁`) and `PRest X (restFail vars) t₁` from `grindFail_none` (`Shared/Lemmas/TranscriptFail`); both checked in a scratch file (`w2parts/ro_sanity.lean`, `rc=0`).
- R1: one sample moves `Rest` and `PRest` from `restK (n + 1) zs` to `restK n (zs ++ [z])` (checked in the same scratch file); the ground's tag and limbs from `SpongeAt` (`SampleQueries/Sponge.lean`'s `tag_some`, `tag_none`, `lanes01`, `ground_none`, which the part may import or restate).
- R2: `next_scalar`'s inlined steps against `Model.TM.nextScalar` and `SpongeRust.observe` (the queue's slot `n`, `n_pending + 1`; the `duplex` branch for `n = 4` and 149 closed by the cut's `n_pending = 0`).

## 9. Findings

- **The callee-saved `s8` to `s11`** are never saved: a cut that omitted them could not give `AbiRegs` at the return. The first liveness run (without them in `Fr`) found them; `Fr` states them.
- **101 to 104 and 149 are unreachable** on every path that reaches R2 through a good grind: `grind_check` at 15 bits ends with `absorb_nonce`'s `duplex` (`n_pending = 0`), and the samples' `duplex`es keep it 0, so the value's `absorb` never finds a full queue. R1 and R2 state `t'.sponge.nPending = 0`, derived in `Cuts.lean`: `grindCheck_nPending` (from `GrindCheckC`'s `some` arm, R0's exit) and `sample_nPending` (R1's step, the Model's `TM.sample`). R2's part reads `n_pending = 0` at 98 through `SpongeAt` and takes 100's branch to 105; 101 to 104 and 149 close by contradiction.
- **`vars = 0` always panics or errs**: the grind leaves a ground challenge, so the value's `absorb` asserts unless the stream is exhausted. The Model agrees (`readOodFail`'s second disjunct with `samples 0`).
- **`stream_offset` is stored (96) before the assertion (97)**: the panic path leaves it advanced; no post reads it there.
