# Map of `Transcript::merkle` (`Rv64mc.GenF.Verifier.Transcript.Transcript.Merkle`, 376 instructions)

Contract `MerkleC` (`ProofF/Shared/Contracts/Merkle.lean`, `ContractXTH`, frozen and fuzzed in T2): `sret` in `a0` (24 bytes, `ResultVecE`), the transcript in `a1`, `&root` in `a2`, `block_length` in `a3`, the queries' pointer and length in `a4`, `a5`, `leaf_words` in `a6`; `Ok` a new `Vec<&[K]>` of the phase's leaves (each slice the leaf `Vec`'s pointer and length, borrowed from a proof block), or `Err`; peak `merkleP`, drift `merkleD`, `Fail = False`. Model: `Model.TM.merkle`, `MerklePathRust.ofOpening`, `.root`, `rootStep`, `hashLeafRust`, `hashPairRust`. The template's entry is `0x80010aa4` in `out/genF.elf`; label `N` is the instruction at `0x80010aa4 + 4 N` (the executor's state at program counter `2 N`). Read off `llvm-objdump` of `out/genF.elf` and `crates/verifier/src/transcript.rs:184-213`; nothing below was run. Frame `0x180` bytes: twelve saves (`ra`, `s0` to `s11`) at `sp + 0x118 .. 0x178`.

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
| 0 to 13 | prologue, twelve saves | none | |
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

Calls, in template order: `memcmp` (90), `allocate_first_fit` (109), `memcpy` (121), `keccak_hash` (126), `deallocate` (132), `memset` (150), `keccak_f` (165), `memset` (268), `memset` (282), `memset` (289), `keccak_f` (294), `memcmp` (309), `___rust_alloc` (353), `halt` (374).

## Cut plan (five parts)

1. `entry` (0 to 82, 313 to 344, 367 to 373): `log2_strict`, the phase, the offset store, both validation loops (two loop invariants inside the part: a prefix of the paths with the right shape, a prefix whose positions are `qs`'s), the `Err` codes `1`, `4`, `5`, `6` and the epilogue, the unchecked branch to `Coll`, the checked empty phase's header. Exits: `PathAt 0`, `Coll`, a return. About 110 instructions, no call.
2. `leaf` (`PathAt k` at 98 to `SibAt k 0` at 174, or `Chk k` at 306): `hash_leaf`, both forms (98 to 136 with four calls, 279 to 303 with three), the `halt` stop. About 75 instructions, at most four calls.
3. `sib` (`SibAt k j` at 174 to `SibAt k (j + 1)` at 174, or `Chk' k` at 83): one level. About 130 instructions, two calls.
4. `check` (`Chk' k` at 83 or `Chk k` at 306 to `PathAt (k + 1)` at 98, `Coll` at 345, or the `Err` `7` return): `memcmp`, the path loop's head 95 to 97. About 30 instructions, one call.
5. `collect` (`Coll` at 345 or 348 to the return): `__rust_alloc`, the copy loop (an invariant inside the part), the header, the epilogue. About 35 instructions, one call.

## Cut predicates (to freeze and fuzz with `capture.py --cut` before the parts)

Shared by every cut (`Fr`): `sp`, the twelve saves at `sp + 0x118 .. 0x178` and the return address; the entry `Pre`; `TranscriptAtH env M a t' bs` with `t'` the entry state with `openingOffset + 1`; `phase = t.proof.openings[t.openingOffset]`, `paths = phase.map ofOpening`, all of them of the right shape and with `paths.map leafIndex = qs`, `t'.checked`; the frame slots `0x0 .. 0x28`; the live set `live` (the leaf buffer freed before each cut). For the image theorem: the de Bruijn word and table in `env.data`, `KeccakFData env`.

- `PathAt k` (label 98, `k < |paths|`): `s2 = paths.ptr + 56 k`, and `(paths.take k).all (·.root == root)`.
- `SibAt k j` (label 174, `j < height`): `PathAt k`'s facts; `0x20 = paths.ptr + 56 k`; `s5 = j`, `s6 = sibs.ptr + 32 j`, `s8 = sibs.ptr + 32 height`, `s7 = leaf_index`; the node in `s10, s11, s0, s2` as `climbTo P j` (legacy `Proof/Merkle/RootP.lean`'s `climbTo`, `climbTo_zero`, `climbTo_succ`, `climbTo_length`: import them).
- `Chk' k` (label 83) and `Chk k` (label 306): the node `P.root` in `s10, s11, s0, s2` (83, and `0x20` the path) or at `0x30 .. 0x48` (306, `s2` the path).
- `Coll` (label 345 with `0x0 = t4`, or 348 with `s2 = paths.ptr`, `a5 = |paths|`): `0x8 = sret`; checked: every path's root is `root`.

## Lemmas the parts need (search before writing)

- `hash_pair` inlined: `keccakHashRust (l ++ r)` for 64 bytes is the first four words of `keccakF` of the state `(l, r, 0x01 in word 8, 0, ..., 1 << 63 in word 16, 0, ...)`, the words packed little-endian from bytes (legacy `Proof/Merkle/HashPairP.lean`'s `pk`, `pk_eq`, `left_bytes`; the single-block case of `Hash/KeccakHash`'s proof, T2's `keccakHash_image`).
- The empty leaf: `hashLeafRust [] = keccakHashRust []`, one permutation of `(1, 0, ..., 1 << 63 in word 16, ...)`.
- A nonempty leaf: the bytes of the copied words (`HashLeafP.bytes_of_words`); `KeccakH`'s `out` is `sp + 0x30`, on the stack, and its input the leaf buffer, a fresh heap block.
- The bit test: `rootStep`'s `(leafIndex >>> (j % 64)) &&& 1` against `srl` (which masks by `63`): `RootP.shamt`.
- Allocation sites: A0's `AffSpecT.site` at 109 (align `1`: `alignSize` of `8 len`), `DeallocSpecTC.site` at 132, `RustAllocSpecT.site` at 353.

## Risks

- `KeccakFC`'s call at 165 and 294 on a state in the frame: its `Pre` wants the 200 bytes `DstOk`; the frame is `need`'s.
- Part 3's byte loads (82 `lbu`) of a sibling in a proof block: a window fact per byte (the proof's blocks `InHeapB`, `ReadOk` from `TranscriptAtH`).
