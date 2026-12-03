# Map of `Transcript::merkle` (`Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle`, 376 instructions)

Contract `MerkleC` (`ProofF/Shared/Contracts/Merkle.lean`, `ContractXTH`, frozen and fuzzed in T2): `sret` in `a0` (24 bytes, `ResultVecE`), the transcript in `a1`, `&root` in `a2`, `block_length` in `a3`, the queries' pointer and length in `a4`, `a5`, `leaf_words` in `a6`; `Ok` a new `Vec<&[K]>` of the phase's leaves (each slice the leaf `Vec`'s pointer and length, borrowed from a proof block), or `Err`; peak `merkleP`, drift `merkleD`, `Fail = False`. Model: `Model.TM.merkle`, `MerklePathRust.ofOpening`, `.root`, `rootStep`, `hashLeafRust`, `hashPairRust`. The template's entry is `0x80010aa4` in `out/genF.elf`; label `N` is the instruction at `0x80010aa4 + 4 N` (the executor's state at program counter `2 N`). Read off `llvm-objdump` of `out/genF.elf` and `crates/verifier/src/transcript.rs:184-213`; checked against the template and the image, and run, by the cut predicates' fuzz (section "Corrections after the cuts' freeze"). Frame `0x180` bytes: thirteen saves (`ra`, `s0` to `s11`) at `sp + 0x118 .. 0x178`.

`MerklePath` is 56 bytes (`0x38`): the leaf's `Vec<K>` at `0` (`ptr` at `0x8`, `len` at `0x10`), the siblings' `Vec<Digest>` at `0x18` (`ptr` at `0x20`, `len` at `0x28`), `leaf_index` at `0x30`. A phase is a `Vec<MerklePath>` (24 bytes) in `proof.merkle_openings` (`proof + 0x20` the pointer, `+ 0x28` the length; the proof pointer at `transcript + 0x148`, the opening offset at `transcript + 0x158`, `checked` the byte at `transcript + 0x160`).

## Frame slots

| slot | content | from |
| --- | --- | --- |
| `0x0` | the phase header's address `t4` | 72 (checked, nonempty only) |
| `0x8` | `sret` | 79, or 340 (unchecked) |
| `0x10` | the paths' end `ptr + 56 len` | 75 |
| `0x18` | `&root` | 73 |
| `0x20` | the current path's address | 141 (only before a sibling loop) |
| `0x28` | `1 << 63` (the last rate lane's pad bit) | 78 |
| `0x30 .. 0x48` | the current node digest (four words) | 83 to 86, 300 to 303, 143 to 146 reload |
| `0x50 .. 0x118` | the Keccak state (25 words) for `hash_pair` and the empty leaf; also `allocate_first_fit`'s result (`0x50`, `0x58`, `0x60`) | |

## Regions

| labels | what | calls | notes |
| --- | --- | --- | --- |
| 0 to 13 | prologue, thirteen saves | none | |
| 14 to 18 | `log2_strict`: `a3 & (a3 - 1) ≠ 0` goes to the `Err` with code `1` (322) | none | `a3 ≠ 0` from `Pre` |
| 19 to 34 | the phase: `opening_offset ≥ len` to code `4` (81, 82); `t4 = openings + 24 off`, `s2 = paths`, `t0 = |paths|`, `off + 1` stored (33), `a7 = 56 |paths|` | none | the offset is stored before every later `Err` |
| 35 to 47 | `height = ctz(a3)` by a de Bruijn table (one static word at 37, a byte table at 43 to 45) | none | two `env.data` facts for the image theorem, as `EPow`'s |
| 48 to 54 | **shape loop**: each path's leaf length `= a6` and siblings length `= height`, else code `5` (319) | none | back-edge 54 to 48; skipped for no path (35 to 55) |
| 55 to 68 | `|paths| ≠ |qs|` to code `6` (321); **position loop**: each `leaf_index = qs[k]`, else code `6` | none | back-edge 68 to 60; `qs` read with `ld` (aligned by `Pre`) |
| 69 to 71 | `checked = 0` to the collect (340); no path (checked) to the empty `Vec` (342) | none | |
| 72 to 80 | the frame slots `0x0 .. 0x28`, then the first path (98) | none | |
| 83 to 94 | **check**: the node digest to `0x30 .. 0x48`, `memcmp(sp + 0x30, root, 32)`; nonzero to code `7` (313 to 318, the `Err` stored there) | 1 `memcmp` | reached from the sibling loop's exit (173) |
| 95 to 97 | **path loop head**: next path (`s2 += 56`), the end to the collect (345) | none | back-edges 312 to 95 and 94 to 95 |
| 98 to 136 | `hash_leaf` for a nonempty leaf: `allocate_first_fit(sp + 0x50, HoleList, 1, 8 len)` (align `1`), `halt` (374) on `Err`, `used += size`; `memcpy` of the leaf's words; `keccak_hash(sp + 0x30, buf, 8 len)`; `deallocate(HoleList, buf, 1, 8 len)`, `used -= size` | `allocate_first_fit`, `memcpy`, `keccak_hash`, `deallocate` | the leaf buffer, the `merkleP` first term |
| 279 to 303 | `hash_leaf` of an empty leaf (inlined `keccak_hash` of no byte): `memset(sp + 0xc8, 0, 0x50)`, state word `0x50 = 1`, `memset(sp + 0x58, 0, 0x70)`, `0xd0 = 1 << 63`, `keccak_f(sp + 0x50)`, the first four words to `0x30 .. 0x48` | 2 `memset`, 1 `keccak_f` | |
| 137 to 149, 304 to 305 | siblings length `0` to `memcmp` (306); else `s6 = siblings`, `s8 = s6 + 32 len`, `s5 = 0`, `s7 = leaf_index`, the digest in `s10, s11, s0, s2`, the path at `0x20` | none | |
| 174 to 278, 150 to 173 | **sibling loop** (level `s5`): the sibling's 32 bytes by `lbu` into `s1, s9, s4, s3` (174 to 263); bit `(leaf_index >> (s5 & 63)) & 1` (257, 258); `memset(sp + 0x98, 0, 0x80)` (264 to 269 or 150, 151); `(node, sibling)` (bit `0`, 270 to 278) or `(sibling, node)` (bit `1`, 152 to 159) to `0x50 .. 0x88`; `0x90 = 1`, `0xd0 = 1 << 63`, `keccak_f(sp + 0x50)`, the new node in `s10, s11, s0, s2`; `s6 += 32`, `s5 += 1`; the end to the check (83) | 1 `memset`, 1 `keccak_f` per level | back-edge 278 to 160 (and the fall-through 173 to 174); `hash_pair` inlined as one permutation |
| 306 to 312 | the check without siblings: `memcmp(sp + 0x30, root, 32)`; zero to the next path (95), else code `7` (313) | 1 `memcmp` | |
| 313 to 324 | the `Err`: `-1` (the niche) at `sret + 0`, the code at `sret + 8` | none | |
| 325 to 339 | epilogue | none | |
| 340 to 344 | unchecked (`sret` to `0x8`) to the collect at 348; checked with no path: `s1 = 0`, `a1 = 8` to the header (370) | none | |
| 345 to 366 | **collect**: `|paths| = 0` to 367; `__rust_alloc(16 len, 8)`; **copy loop** (359 to 365): each path's leaf `(ptr, len)` to the slice | 1 `__rust_alloc` | back-edge 365 to 359; `RustAllocSpecT` halts itself without room |
| 367 to 373 | the header `(s1, a1, s1)` at `sret`: `(len, buf, len)` or `(0, 8, 0)`; to the epilogue | none | |
| 374 to 375 | `halt` (leaf buffer allocation failed) | 1 `halt` | the stop without `Room` for `merkleP`'s first term |

Calls (each call's label; the label before it sets `ra`), in template order: `memcmp` (91), `allocate_first_fit` (110), `memcpy` (122), `keccak_hash` (127), `deallocate` (133), `memset` (151), `keccak_f` (166), `memset` (269), `memset` (283), `memset` (290), `keccak_f` (295), `memcmp` (310), `___rust_alloc` (354), `halt` (375).

## Cut plan (six parts; frozen in `Rv64mcFaithful/ProofF/Transcript/Merkle/Defs.lean`)

1. `entry` (0 to 82, 319 to 324, 340 to 344, 370 to 373): `log2_strict`, the phase, the offset store, both validation loops (two loop invariants inside the part), the `Err` codes `1`, `4`, `5`, `6`, the unchecked branch to `Coll`, the checked empty phase's header. Exits: `PathAt 0`, `Coll`, `Ret`. No call.
2. `leaf` (`PathAt k` at 98 to `SibAt k 0` at 174, or `Chk k` at 306; 98 to 149, 279 to 305, 374, 375): `hash_leaf`, both forms, the `halt` stop.
3. `sib` (`SibAt k j` at 174 to `SibAt k (j + 1)` at 174, or `Chk' k` at 83; 150 to 278): one level.
4. `check` (`Chk' k` at 83 or `Chk k` at 306 to `PathAt (k + 1)` at 98, `Coll` at 348 or `Ret` at 325 with code `7`; 83 to 97, 306 to 318, 345 to 347): `memcmp`, the path loop's head, the phase's header reloaded for the collect.
5. `collect` (`Coll` at 348 to `Ret` at 325; 348 to 373): `__rust_alloc`, the copy loop, the header.
6. `exit` (`Ret` at 325 to the return; 325 to 339): the epilogue, once for every exit.

## Cut predicates (frozen, fuzzed with `capture.py --cut mk-*` and `wt3_merkle.py`)

`Defs.lean`'s module docstring has them and the dead-on-purpose list; in short: `Fr` (the entry's `Pre`, `sp`, the thirteen saves (`ra`, `s0` to `s11`), `FrameW` of the contract's `HeapW`, `Static`, the code), `Hp` (the entry's blocks in use, the top at most `τ`), `Tr` (the transcript at `t1`, the opening offset advanced, its proof where it was), `Ph` (the Model's first four tests), `Fx` (`0x0`, `0x8`, `0x10`, `0x18`, `0x28`), `Ck k` (checked, `k < n`, the first `k` roots matched); `Loop` is all of these and the root at `a2` in the cut's memory.

- `PathAt k` (98): `Loop` (`Fr`, `Hp`, `Tr`, `Ph`, `Fx`, `Ck k`, the root); `s2` path `k`.
- `SibAt k j` (174): as `PathAt` but `0x20` path `k` for `s2`; `s5 = j < height`, `s6`, `s8` the sibling and the siblings' end, `s7` the position; the node `climbTo (P k) j` in `s10, s11, s0, s2` (`Digest::words`).
- `Chk' k` (83): `0x20` path `k`, the node `(P k).root` in registers. `Chk k` (306): `s2` path `k`, `(P k).root` at `0x30`.
- `Coll` (348 only): `Fr`, `Hp`, `Tr`, `0x8` the slot, `s2` the paths, `a5` their number, `n = |qs|`, the Model's `Ok` with the leaves and `t1`.
- `Ret` (325): `RetS` (`Fr`, `MerkleC`'s heap post) and `ErrSlot` (where the Model fails, `ErrAt` at `errCode`: the niche at `sret` and the exact code at `sret + 8`). An `Err` exit's part proves `RetS` and `ErrAt X c M` with its literal code, and `ErrSlot` in a lemma of its own (`errSlot_of_errAt` from `errCode X = c`); an `Ok` exit's by `errSlot_of_some` (rule 18).

## Lemmas the parts need (search before writing)

- `hash_pair` inlined: `keccakHashRust (l ++ r)` for 64 bytes is the first four words of `keccakF` of the state `(l, r, 0x01 in word 8, 0, ..., 1 << 63 in word 16, 0, ...)`, the words packed little-endian from bytes (legacy `Proof/Merkle/HashPairP.lean`'s `pk`, `pk_eq`, `left_bytes`; the single-block case of `Hash/KeccakHash`'s proof, T2's `keccakHash_image`).
- The empty leaf: `hashLeafRust [] = keccakHashRust []`, one permutation of `(1, 0, ..., 1 << 63 in word 16, ...)`.
- A nonempty leaf: the bytes of the copied words (`HashLeafP.bytes_of_words`); `KeccakH`'s `out` is `sp + 0x30`, on the stack, and its input the leaf buffer, a fresh heap block.
- The bit test: `rootStep`'s `(leafIndex >>> (j % 64)) &&& 1` against `srl` (which masks by `63`): `RootP.shamt`.
- Allocation sites: A0's `AffSpecT.site` at 110 (align `1`: `alignSize` of `8 len`), `DeallocSpecTC.site` at 133, `RustAllocSpecT.site` at 354.

## Risks

- `KeccakFC`'s call at 166 and 295 on a state in the frame: its `Pre` wants the 200 bytes `DstOk`; the frame is `need`'s.
- Part 3's byte loads (82 `lbu`) of a sibling in a proof block: a window fact per byte (the proof's blocks `InHeapB`, `ReadOk` from `TranscriptAtH`).

## Corrections after the cuts' freeze

- The call labels above were the labels of the `set ra` before each call; corrected to the calls' own labels.
- `Coll` is one label, 348: the checked path's three instructions 345 to 347 (the phase's header reloaded from `0x0`) belong to part 4, so `0x0` is live until then and `Coll` names only `0x8`, `s2`, `a5`.
- The `Err` code `7` (313 to 318) is part 4's, not part 1's; every exit, `Ok` or `Err`, meets at 325, so a sixth part (`exit`, the epilogue) and an exit cut `Ret` replace three copies of the epilogue. `Ret` pins the exact code (`1`, `4`, `5`, `6`, `7`) besides the niche; `MerkleC`'s own `Err` post pins only the niche.
- The draft's `Coll` "checked: every path's root" is the Model's `Ok` with the leaves (`Model.TM.merkle ... = some (leaves, t1)`), for both modes.
- The heap at the loop's cuts is `hi ≤ τ`, not `τ` plus the leaf's charge: with the looser top, the result's buffer could end above `τ + merkleD`, past the contract's drift (the leaf's free restores the hole list).
- The position loop's test at 60 (`a3 = 0`, the queries exhausted, to code `6`) never fires: 55 has made the counts equal.
- Height is computed (36 to 45) only for a nonempty phase; for no path `a3` keeps `block_length`, unread.
- Round 2 (`review-wt4-merkle-cuts.md`): `Loop` restates the root at `a2` in the cut's memory (B1: `Pre` lets the root overlap the slot, which `FrameW` does not keep, and part 4's `memcmp` reads it); `Coll` states `n = |qs|` (m2); `Ret` is `RetS ∧ ErrSlot` with `ErrAt` (m4); thirteen saves, not twelve (m5).
