# Map: the guest's `main` on the faithful image (wave E0)

The template is `Rv64mc/GenF/Tmpl/Main.lean` (581 instructions, `0x8002b7ec` in `out/genF.elf`, stack need 36,688 bytes, 19 call sites of which 15 reach the allocator, 17 back-edges). `verify_execution` is inlined: `main` calls `verifier::walk` with `checked = true`. `Heap::init` and `Input::word` / `Input::words` are inlined. Label `N` is instruction `N`, at pc `0x8002b7ec + 4N`. The listing is `maps/main_listing.txt` (`contract-fuzz/listing.py`); the Rust is `guest/src/main.rs`, the Model `Rv64mc/EndStatement.lean` (`readInput`, `decodeInput`) and `Rv64mc/Model/Walk.lean` (`mainVerdictRust`). The decoding statement this map serves is P0's `Main/DecodeStmt.lean` (`MainDecodeSpecT`, `decodeP`, `MainStopH`); the contract is `Main/Defs.lean`'s `MainC`.

Throughout: `sp` is the entry `sp` minus `0x1a0`; `a0` at entry is the input's word count, the words at `inputBase = 0x10000000` (`MainPreH`); `s4 = ALLOC` from label 16.

## 1. The frame (`0x1a0` bytes)

| slot | holds | written at (label) |
| --- | --- | --- |
| `0x138` to `0x198` | `s11` .. `s0`, `ra` | 1 to 13, restored 100 to 114 |
| `0xe8` .. `0x120` | `Bytecode::new`'s result slot (64 bytes; the `Err` niche in word 0), then allocator results, then walk's result slot (80 bytes) | 37, 86 .., 413 |
| `0x58` .. `0x90` | the `Bytecode` (64 bytes, copied from the slot) | 50 to 58 |
| `0x98` .. `0xb0` | the public input (`[u8; 32]`, four words) | 67 to 70 |
| `0xb8` .. `0xe0` | the `Proof`: `stream` (`0xb8` cap, `0xc0` ptr, `0xc8` len), `openings` (`0xd0` cap, `0xd8` ptr, `0xe0` len) | 401 to 406 |
| `0x20` .. `0x50` | the decoding loops' counters and saved pointers | 172 .. 398 |

## 2. Regions and loops

| labels | Rust | Model |
| --- | --- | --- |
| 0 to 26 | prologue, `Heap::init` (the static at `ALLOC`, the hole header at `0x20000000`, top `0x78000000`) | `MainPreH`; the static written |
| 27 to 37 | `Input::word` (the bytecode's count; `halt` at 579 if none or too few words left); `Bytecode::new(&words[..n])` (37) | `readList readK` |
| 38 to 40, 99 | `Err` from `new`: `return REJECT` (`a0 = 1`, 99) | `newRust = none`, verdict `false` |
| 41 to 71 | the bytecode moved to `0x58`; the public input's four words (`halt` if short) | `readDigest` |
| 72 to 134 | the stream: count, `capacity_overflow` (142), one allocation (86), the loop (head 123, back-edge 134 to 123) reading two words per scalar | `readList readScalar` |
| 136 to 399 | the openings: the outer `Vec` (151), the phases loop (head 173, back-edge 399 to 173), per phase its paths' `Vec` (187), the paths loop (head 202, back-edges 374 to 202, 381 to 200), per path the leaf (217, loop 228 to 232) and the siblings (254, loop 286 to 353) | `readList (readList readOpening)` |
| 400 | words left over: `halt` | `LeftOver` |
| 401 to 413 | the `Proof` assembled; `walk(&mut slot, &bytecode, &public_input, &proof, true)` (413) | `verifyExecutionRust` |
| 414 to 437 | `Ok`: free the summary's two vectors | |
| 438 to 576 | free the stream, the openings (loops 452 and 467), the bytecode's blocks (loops 524 and 537), the outer `Vec` | |
| 577, 578, 100 to 114 | `a0 = (s3 + 1 <u 1)`: 0 on `Ok`, 1 on `Err`; return | `mainVerdictRust` |
| 579, 580 | `halt` (`a0 = 2`): input exhausted, words left over, allocation failure | `MainStopH` |

## 3. Cut points and parts (5 parts)

Each cut carries the frame (`sp = R0 .x2 - 0x1a0`, the write set `HeapW env [] []`: the stack, the static, the heap; the callee-saved area), `MainPreH`'s input words unchanged (the input window is outside the write set), the decoder's invariant `Tracks` (`Model/Extra/MainDecode.lean`: the words read so far are `readInput`'s prefix), the heap (the live set, the budget `τ ≤ bottom + spent` with `spent` the prefix of `mainPeak`, for `BoolVerdict` only).

| cut | label | carries |
| --- | --- | --- |
| M0 | 0 | `MainPreH` |
| M1 | 38 | the allocator initialized, `Bytecode::new`'s post (`newContract_image`): `Err` with `newRust = none`, or `BytecodeAtH` at `0xe8` with `bc.len < 2^64` (`newRust_len_lt`) |
| M2 | 123 | the bytecode at `0x58`, the digest at `0x98`, the stream's buffer and `k` scalars read |
| M3 | 173, 202, 228, 286 | the openings' loops: phases, paths, leaf words and siblings read so far (nested invariants) |
| M4 | 414 | walk's post (`WalkPost`, both sides) or its stop (`WalkStopAt`), the `Proof` at `0xb8` |
| M5 | 452, 467, 524, 537, 577 | the free loops: the live set shrinking, the verdict in `s3` |

Parts: P1 0 to 38, P2 38 to 123 and the stream loop, P3 the openings (173 to 400 with the inner loops' cuts), P4 400 to 414 (the call), P5 414 to the return (the frees, the verdict).

## 4. Call sites

| label | callee (owner) | `Pre` at the site | what main keeps |
| --- | --- | --- | --- |
| 37 | `Bytecode::new` (proved, `newContract_image`) | `NewPre`: `own = []`, `a2 = n`, the slot `sp + 0xe8` 8-aligned in the stack below `0xc0000000`, the words at `a1 = inputBase + 8` 8-aligned, `a1 + 8n + 8 < 2^64`, each word `words[1 + k]` and in a window, none of them in the stack, the slot, the static or the heap (the input window `0x10000000` is below the heap's `0x20000000`) | `Err` (`REJECT`) or the `Bytecode` owning its blocks |
| 86, 151, 187, 217, 254 | `allocate_first_fit` (proved) | the counts' bytes, align 8 | a block or null (`halt`) |
| 142 | `capacity_overflow` | none | the machine stops (`¬ Room`: `mainPeak` is in `Nat`) |
| 413 | `walk` (E, `WalkC`) | `WalkPre`: the slot `sp + 0xe8` (80 bytes), the bytecode `sp + 0x58`, the digest `sp + 0x98`, the proof `sp + 0xb8`, all on this frame and apart; the bytecode's and proof's blocks live and disjoint; `a4 = 1` | `WalkPost` or the stop (`¬ Room τ walkP ∨ walkFail`, which `MainStopC` takes as `HeapStop` where `walkP ≤ verifyBound` and as `WalkStopAt` otherwise) |
| 423 to 573 | `deallocate` (proved) | the blocks, live | the live set less them |
| 580 | `halt` | none | `a0 = 2` |

## 5. Stop sites

`halt` at 580 is reached from 27, 31, 59, 71, 124, 125, 136, 173, 202, 203, 206, 237 (the input runs out: `InputStop`), 400 (`LeftOver`), 88, 153, 189, 219, 256 (allocation: `HeapStop` at `decodeP`), and from `capacity_overflow` (142). Inside `walk`, `WalkC`'s stop. `MainStopC` covers all of them.
