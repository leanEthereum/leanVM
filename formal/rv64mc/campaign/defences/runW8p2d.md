# Defence: wave 8, track P2d (Merkle), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2d`. Base `543569aa1`. Head `253ee98ff`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `757524162` feat(formal): hash_pair against its corrected contract HashPair.specS (item 1)
* `8004c17ef` feat(formal): hash_leaf against its corrected contract HashLeaf.specAl (item 2, with two callee contracts corrected)
* `253ee98ff` feat(formal): MerklePath::root's contract with its leaf aligned (Root.specAl) (item 3, statement only)

## Claims common to the batch

* **Existing Lean files changed: only `Proof/Hash/KeccakHashP/{Defs,Entry,Loop,Tail}.lean`** (D3). `git diff 543569aa1 --name-status | grep -v '^A'` prints those four, `README.md` and `notes/status.md`. No exported statement changed: `KeccakHashP.ok` keeps its statement (`KeccakHash.specS env p i (0x180 + needC)`, now `KeccakHash.specS_of_specE (okE …)`). The edited declarations are internal to that proof: `FxK.down` (now `bs.length = 0 ∨ Owned …`) and `data_bytes`'s hypothesis `ho` (the same disjunction). `grep -rln "KeccakHashP\|data_bytes"` outside `KeccakHashP/` hits only `Table/HashP8P2c` and `Table/MerkleP8P2d`, which use `ok` and `okE`.
* **New statements are second contracts**, each with a proof that it implies the first or is implied by it: `KeccakHash.specE` (`specS_of_specE`), `ReserveSpecK` (`reserveSpec_of_specK`), `HashLeaf.specAl` and `Root.specAl` (`specAl_of_specA`, from `specA`). `ReserveSpecK` and `specE` are stronger contracts proved over the templates; `specAl` are weaker ones (an extra precondition conjunct), each defended as a finding (D4, D6).
* **No forbidden constructs.** `grep -rn "sorry\|admit\|native_decide\|bv_decide\|implemented_by"` over the new files and the four edited ones prints only the `#print axioms` lines. No `axiom`.
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms` on `Table/MerkleP8P2d.{hashPairS, keccakHashE, reserveU8K, hashLeafAl}` and on `HashPairP.ok`, `HashLeafP.ok`, `ReserveK.ok`, `KeccakHashP.okE`, `KeccakHashP.ok` (kept).
* **Heartbeats.** One raise: `HashLeafP.ok`, `set_option maxHeartbeats 500000 in`, with the reason as a comment (both paths through five calls in one run, as `HashLeafT.total`, which needs 400000). Measured on a copy with `#count_heartbeats in` (`scratchpad/runW8p2d/HB_HashLeaf.lean`, log `HB_HashLeaf.log`): `Used 328706 heartbeats`, margin 1.52x. Everything else runs at the default; `KeccakHashP`'s existing limits are unchanged and its rebuilt parts (`Loop`, `Tail`, `Tail2`, `Tail3`, `Fin`, `Entry`) pass.
* **Evidence, last build after the final edit**, from `formal/rv64mc`:

  ```
  campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.MerkleP8P2d Rv64mc.Table.HashP8P2c \
    Rv64mc.Spec.Merkle.MerkleAligned
  ```

  gives `Build completed successfully (5226 jobs).` and no warning (the lakefile makes warnings errors). These targets import every new module and every module importing `KeccakHashP`. Lines at most 120 characters and no en-dash or em-dash in the new and edited files (Python check).

## D1. `hash_pair` (121) against `HashPair.specS` (item 1)

* **What.** `Proof/Merkle/HashPairP.lean`: `pk` (the compiler's shift and OR assembly of eight bytes), `pk_eq : pk … = packBytes [b0, …, b7]` (by `XorBlockLanes.asm8` and `DigestWords.fromLeBytes_eq_packBytes`), `extractByte_pk`, `left_bytes` (the four packed doublewords stored at an aligned `sp` read back as the left digest's bytes), `ne_align` (a doubleword below `top - 80` or at or above `top` is none of the frame's slots), `ok (hnC) (hnK) : MemcpySpec … → KeccakHash.specS … → HashPair.specS env p i need`. `Table/MerkleP8P2d.hashPairS (hd) (hnext)`, over `RuntimeP8P1.memcpy` and `HashP8P2c.keccakHashS`.
* **Why no `memcpy_keepsNext`** (the brief suggested it): `HashPair.specS`'s post is byte-level (`DigestPostS`), and both callees' posts are byte keeps apart from the stack (`CopyPost`, `DigestPostS`), so `NEXT` never has to be read. The plain `MemcpySpec` suffices.
* **Why `asm8` applies unchanged.** `rv_auto`'s stored values are exactly `asm8`'s shape for each of the four doublewords (log of the first run: `(b7 <<< 24 ||| b6 <<< 16 ||| (b5 <<< 8 ||| b4)) <<< 32 ||| (…)`), so no new packing lemma was needed beyond naming it (`pk`).
* **How.** `rv_auto … using [hcpy, hkh (l ++ r)]` leaves four goals: the length (`64 = |l ++ r|`), `keccak_hash`'s data `BytesAt m1 sp (l ++ r)` and its no-wrap, and the post's byte keep. Data: bytes `0..31` through `memcpy`'s keep (`hret1_18`, apart from `[sp + 32, sp + 64)`) then `left_bytes`; bytes `32..63` through `memcpy`'s copy (`hret1_17`) then the six stores' `getByte_setMem_ne` (the right digest is `Owned` by `top`, so below `NEXT` or at or above `top`) then `hpre_9`. Keep: `keccak_hash`'s keep (`hret2_17`, OffStack from `sp - 80`), `memcpy`'s keep, the six stores.
* **Pre at the sites** (`python3 campaign/scripts/sites2.py hashPair`): one site, `MerklePath/Root` 28: slot `sp + 0x20`, left `x9` (the sibling, heap) and right `sp` (root's current digest), or swapped by the bit; each `Owned` by root's frame or `Live`. No partial proof of `root` yet.
* **Post users**: `root` (not proved) reads the digest at its `sp + 0x20` and its frame, both kept.

## D2. `keccak_hash` with empty data anywhere (`KeccakHash.specE`), a finding at `hash_leaf`'s tail call

* **Finding.** `KeccakHash.Pre` asks `env.Owned m sp (regs .x11) bs.length` even of empty data, which needs the pointer at or below `NEXT` or at or above `sp`. On an empty leaf `hash_leaf` passes the empty `Vec<u8>`'s dangling pointer `1` (template steps 12 and 22: header `(0, 1, 0)`; `reserve(0)` does nothing), so `Owned` holds only when `NEXT ≥ 1`, which nothing in `hash_leaf`'s contract (nor `Holds.pre`) gives. Not a falsity of `keccak_hash`, a precondition too narrow for its site; by `PROVING.md` rule 7 the callee gets the corrected contract rather than `hash_leaf` an extra conjunct.
* **What.** `Spec/Hash/DigestEmpty.lean`: `PreE` (`bs = [] ∨ Owned …`), `specE`, `specS_of_specE`. `KeccakHashP`: `FxK.down : bs.length = 0 ∨ env.Owned …`; `data_bytes` takes that disjunction (empty data: `BytesAt` keep is vacuous); `Loop.body_ok` takes `Owned` from it by `resolve_left` (there `136 j + 136 ≤ |bs|`); `Tail.tail_ok`'s `hdown` is the disjunction (`F.down.imp_right (·.1)`), and `rv_sym`'s closers discharge `memcpy`'s `CopyApart` with it unchanged; `Entry.okE` is the old `ok` body over `PreE` (its hypotheses shift by one: `hpre_11` is the alignment of `top`); `ok` is `specS_of_specE (okE …)`. `Table/MerkleP8P2d.keccakHashE (hd) (hnext)`.
* **Pre at the sites**: `PreE` is weaker than `Pre`, so `Bytecode::new` 73 and `hash_pair` 106 meet it as before; `hash_leaf` 52 (tail) meets it by D5.
* **Post**: unchanged (`PostS`).

## D3. Why editing `KeccakHashP` rather than copying it

The change is one field of `FxK` and three uses; a copy would duplicate 850 lines. `ok`'s statement is unchanged and derived, as P2c did for `KeccakFP` (its coordinator note: "no statement changes" means no exported statement).

## D4. `reserve` keeping the memory when it does not grow (`ReserveSpecK`), a finding at `hash_leaf`

* **Finding.** `HashLeaf.specA`'s post `DigestPostA` keeps every byte apart from the stack, `NEXT`'s bytes and `[next m, next m')`. `ReservePost` in the no-grow case says only that the header is kept; its `Env.Frame` still allows `NEXT` to move and every doubleword in `[next M, next M')` to be written. A doubleword that straddles the final `NEXT` (when `NEXT` ends unaligned) has bytes at or above `next m'` that `DigestPostA` keeps and `Frame` does not, so `DigestPostA` cannot be derived from `ReserveSpec`. True of the binary: `reserve` returns at once when the spare capacity suffices (template step 5, `bltu` not taken, `ret`).
* **What.** `Spec/Runtime/VecReserveKeep.lean`: `ReservePostK := ReservePost ∧ (fits → m' = m)`, `ReserveSpecK` (same `Pre` and `Out`), `reserveSpec_of_specK`. `Proof/Runtime/ReserveK.lean`: `ok` is `Reserve.ok`'s proof with one more bullet (the new conjunct on the grow path, by the branch condition); on the return path `rv_auto` closes `m = m` itself. `u8_ok`; `Table/MerkleP8P2d.reserveU8K (hnext) (hend)`.
* **Pre at the sites**: `ReservePre` unchanged, so every site of `ReserveSpec` meets it. Used at `hash_leaf` 30 (header at `sp`, `additional = 8 len`, `cap = 8 len` or `0`): the `fits` hypothesis is proved there from the header's stores (`hm1`, `hm6`).
* **Post users**: `hash_leaf` (`hm1`, `hm6`: the memory after `reserve` is the header's stores).

## D5. `hash_leaf` (120) against `HashLeaf.specAl`

* **What.** `Proof/Merkle/HashLeafP.lean`: `flat_getElem` (byte `k` of `ws.flatMap toLeBytes` is `extractByte ws[k / 8] (k % 8)`), `length_flat`, `bytes_of_words` (an aligned `WordsAt` gives its little-endian bytes), `post_of` (the return through the tail call: `hash_leaf`'s frame to the call, `Tactic.F`, then `keccak_hash`'s, and its byte keep composed with a keep to the call), the macro `slot_n`, and `ok (hend : env.heapEnd.toNat < 2 ^ 63) … : AllocSpec → NoReturn → ReserveSpecK env 1 1 → MemcpySpec → KeccakHash.specE → HashLeaf.specAl env p i need`. `Table/MerkleP8P2d.hashLeafAl (hd) (hnext) (hend)` over `Runtime.alloc`, `Runtime.handleError`, `reserveU8K`, `RuntimeP8P1.memcpy`, `keccakHashE`; `hend`'s `toNat < 2^63` by `rw [hend]; decide`.
* **Why `hend`.** `alloc`'s `AllocPre` asks `8 len < 2^63`; the leaf is `Live` (below `NEXT ≤ heapEnd`), so the bound follows from the heap's end, an environment fact at the image.
* **How.** `rv_auto` runs both paths (four calls on each; the two contradictory branches, empty leaf with `memcpy` and nonempty without, close by `absurd`). Then:
  * Empty leaf: `ws = []` from `ofNat |ws| = 0` and the no-wrap; `hm1` (the memory after `reserve` is the stores) gives the saved slots, the length `0`, the data `BytesAt _ 1 []`, `PreE`'s `Or.inl`; the post by `post_of`, the frame from `frame_slot`s.
  * Nonempty: `hp6`, `hl6` (the header's pointer is `alloc`'s result `q`, its length `0`), `hn6` (`NEXT` after `reserve` is `alloc`'s), `hK6` (every byte apart from the stack, `NEXT` and `[next m, next m5)` as at entry: the header's stores, then `alloc`'s `Frame`, whose allocated range ends at `q + 8 len`, a multiple of 8, so a doubleword in it holds no byte at or above it, then the prologue's stores). `alloc`'s bound from `hend`; `memcpy`'s `CopyPre` and `CopyApart` from `q ≥ next m ≥` the leaf's end and `q + 8 len = next m5 ≤ heapEnd`; the data by `memcpy`'s copy, `hK6`, `bytes_of_words` (alignment from `PreAl`); `PreE`'s `Or.inr` from `next m8 ≥ next m5`; the post by `post_of` with the frame `hF8` (`memcpy`'s `CopyOut` inside `[next m, next m8)`).
* **Pre of `specAl` at its site** (`sites2.py hashLeaf`: `MerklePath/Root` 13): slot `sp` (root's frame: `DigestSlot` by `top ≤ a`), `x11 = *(path + 8)`, `x12 = *(path + 16)`: `SliceArgs WordsAt` and `Live` from `PathAt`'s `LiveVecAt`; the alignment from `Root.PreAl` (D6). No partial proof of `root` yet.
* **Post users**: `root` (not proved) reads the leaf's digest at its `sp` and its frame; `DigestPostA` keeps both (frame at or above `hash_leaf`'s `top`; the path and siblings below `NEXT` at entry).

## D6. `HashLeaf.specA` and `Root.specA` are false on an unaligned nonempty leaf (finding, argued)

* **Argument.** `MachineState.getMem` is a map from every address to a doubleword (`riscv-zkvm`'s `getMem s a := s.mem a`), and `getByte b` reads `getMem (alignToDword b)`. `HashLeaf.Pre` gives `WordsAt m a1 ws`, i.e. `getMem (a1 + 8 k) = ws[k]`, with no alignment of `a1`. The code copies the leaf's bytes (`memcpy`, step 37, whose contract speaks of `getByte`) and hashes them, so at an unaligned `a1` the digest depends on doublewords `Pre` does not constrain, while the post fixes it as `hashLeafRust ws`: two states that differ only at the unaligned keys have the same run and different required digests (for `ws` whose hashes differ). This is the pattern of `ring_weight`'s first contract (track P3b, argued there too). A machine-checked refutation would need a run through `keccak_f` and two distinct concrete hashes; not attempted.
* **What.** `Spec/Merkle/MerkleAligned.lean`: `HashLeaf.PreAl := Pre ∧ (ws = [] ∨ a1 % 8 = 0)`, `HashLeaf.specAl`, `Root.PreAl := Pre ∧ (leaf = [] ∨ vecPtr (path + leaf) % 8 = 0)`, `Root.specAl`, both `specAl_of_specA`.
* **Pre of `Root.specAl` at its site** (`Transcript::merkle` 86): argued only: the paths' leaf buffers are allocated by `alloc` (8-aligned) when the proof is decoded; `Merkle.specR`'s `PathAt` does not state it, so the next proof of `Transcript::merkle` must carry the alignment from the decoder (or correct `Merkle.specR` likewise).

## Not done

* **`MerklePath::root` (119) against `Root.specAl`.** Statement written (D6), no proof. Obstacle: size. The body is a loop over the siblings (head at the `goto`'s target, `bnez` on the count) with, per level, a `hash_pair` into `sp + 0x20`, then the 32 result bytes re-packed by the compiler's byte loads and shifts (another `asm8`-shaped assembly, `HashPairP.pk_eq` applies) into four doublewords stored back at `sp`, the side chosen by `leaf_index >> level & 1`; after the loop a `memcpy` of `sp` to the slot. A proof needs a loop invariant (the current digest at `sp` is `climb` of the first `j` siblings, `Model.MerklePathRust.root`'s fold), the siblings' `ArrayAt DigestAt` reads, the bit, and `post_of`-style composition with `hash_leaf`'s `DigestPostA` and `hash_pair`'s `DigestPostS` per iteration. `RootT.total` (301 lines, safety only) is the template to follow.
* **`Transcript::merkle` (78) against `Merkle.specR`.** Not started; depends on `root`, and its `PathAt` lacks the leaf alignment `Root.specAl` needs (D6).

## Where to look hardest

* `KeccakHashP/Defs.FxK.down` and `Tail.lean`'s `hdown`: that the disjunction is all `tail_ok` needs (its `memcpy` `CopyApart` goal was closed by `rv_sym` with it, unchanged), and `Entry.okE`'s shifted hypothesis indices (`hpre_10` the disjunction, `hpre_11` the alignment).
* `HashLeafP.ok`'s `hK6`: the `alloc` frame case where the byte's doubleword is in `[next(saves), next m5)`; it relies on `next m5 = q + 8 len` being a multiple of 8 (`hqa`, `hqn`) and `next(saves) = next m` (`Tactic.next_setMem` on the seven slots).
* `post_of`: that `DigestPostA`'s allocation exclusion with `next m'` (final) covers the keep proved with `next M` (at the call), by `keccak_hash`'s `Frame` (`next M ≤ next m'`).
* `ReserveK.ok`: that the new conjunct on the return path is closed by `rv_auto` (memory unchanged, no store before `ret`), and the extra grow-path bullet is the branch condition.
* The two argued findings (D2 is a narrow precondition, D6 a false contract): whether `Root.specAl`'s alignment is dischargeable at `Transcript::merkle`.
