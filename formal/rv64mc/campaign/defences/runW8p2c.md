# Defence: wave 8, track P2c (hashing), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2c`. Base `894409882`. Head `1fe57ec18`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `b18f0fedc` feat(formal): NEXT-keeping second contracts of xor_block, keccak_f and Input::word (item 1)
* `714abd63f` feat(formal): keccak_hash against its corrected contract KeccakHash.specS (item 2)
* `36a6eb6a3` feat(formal): Input::digest against its corrected contract InputDigestSpecS (item 3)
* `1fe57ec18` feat(formal): hash_leaf and root contracts corrected for allocation (item 4, finding)

## Claims common to the batch

* **Existing Lean files changed: only `Proof/Hash/KeccakFP/{Defs,Entry,R1,R2,R3,R4}.lean`** (decision D2). `git diff 894409882 --name-status -- formal/rv64mc/Rv64mc | grep -v '^A'` prints exactly those six. No statement of an existing theorem changed: `KeccakFP.entry_ok` and `spec_ok` keep their statements (now derived from the new `entry_okNC`); the edited declarations (`MemInvP`, `ContFP`, `MemInvP.call`'s new argument) are internal invariants of that proof, used only in `KeccakFP/`. Outside `Rv64mc/`: `README.md` (`Spec/` and `Proof/` bullets, `Table/` list), `notes/status.md` rows 4, 5, 114, 119, 120, 122, 123.
* **No existing statement changed; new statements are second contracts** (`Spec/Runtime/KeepsNext.lean`, `Spec/Merkle/MerkleAlloc.lean`), each with a proof that it implies (or is implied by) the first, as recorded per decision.
* **No forbidden constructs.** `grep -rn "sorry\|admit\|axiom\|native_decide\|bv_decide\|implemented_by"` over the added files and the six edited ones is empty. `bv_omega` (omega-based) is used in `InputDigestP.ok` for three BitVec facts about the reader's length.
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` on `Table/HashP8P2c.{xorBlockN, keccakFN, keccakHashS}`, `Table/RuntimeP8P2c.{inputWordN, inputDigestS}`, and on `KeepsNext.memcpy_keepsNext`, `XorBlockN.ok`, `InputWordN.ok`, `KeccakFP.spec_okN`, `KeccakHashP.ok`, `InputDigestP.ok`.
* **Heartbeats.** No `maxHeartbeats` raised in new files (the `KeccakHashP` parts and `InputDigestP` run at the default). The existing `R1.r1_ok` limit (2500000) is kept; re-measured after the edit with `#count_heartbeats in` on a copy (`scratchpad/runW8p2c/HBR1.lean`, log `HB_R1.log`): `Used 1618498 heartbeats` (P2b measured 1616918), margin 1.54x. `XorBlockN` keeps `XorBlock`'s `maxRecDepth 2000` (same 136 byte loads).
* **Evidence, last build after the final edit**, from `formal/rv64mc`:

  ```
  campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.HashP8P2b Rv64mc.Table.HashP8P2c \
    Rv64mc.Table.TranscriptP8P2b Rv64mc.Table.RuntimeP8P2c Rv64mc.Spec.Merkle.MerkleAlloc \
    Rv64mc.Proof.Runtime.KeepsNext Rv64mc.Spec.Runtime.KeepsNext
  ```

  gives `Build completed successfully (5328 jobs).` with no warning (the lakefile makes warnings errors). These targets import every new module and every module importing `KeccakFP` (`grep -rln "HashP8P2b\|KeccakFP"`: only `KeccakFP/*`, `Table/HashP8P2b`, `HashP8P2c`, `TranscriptP8P2b`). Lines at most 120 characters and no en-dash or em-dash in the new files (Python check).

## D1. `NEXT` kept by `memcpy` and `memset` (item 1)

* **What.** `Proof/Runtime/KeepsNext.lean`: `memcpy_keepsNext (hal) : MemcpySpec → Holds … (WithNext env (CopyPost env)) CopyOut` and `memset_keepsNext (hal) : MemsetSpecO → Holds … (WithNext env SetPost) CopyOut`, same preconditions. Helpers: `Holds.mono_pre` (a weaker post under the whole `Holds.pre`), `Env.next_eq_of_bytes`, `Env.next_eq_of_keep`, `Env.next_setMem_ne`, `Env.next_setMem_stack_trans`, `Env.not_inRange_of_owned`, `Env.offStack_of_next`.
* **Why `hal : env.nextAddr.toNat % 8 = 0`.** `env.next m = m.getMem env.nextAddr`, a doubleword at `nextAddr`; the byte frames speak of `getByte b`, the byte of `getMem (alignToDword b)`. Only when `nextAddr` is aligned are `NEXT`'s eight bytes the bytes of `getMem nextAddr`; otherwise `Env.Frame` (which always allows writing `nextAddr`) leaves `getMem nextAddr` free. The image's `nextAddr` is aligned: `Table/HashP8P2c.next_aligned` derives it from the `env` fact `hnext` (legend: "env") by `decide` on `d_NEXT.addr`.
* **Claims.** `NEXT`'s bytes are outside an owned destination (`Owned`: below `next m ≤ heapEnd < nextAddr`, or at or above the callee's `sp ≥ stackLimit ≥ nextAddr + 8`), and apart from the stack (`b + 1 ≤ stackLimit`), so `CopyPost`'s and `SetPost`'s keeps cover them.

## D2. `keccak_f` keeping `NEXT`: an edit of `KeccakFP/`, not a copy (item 1)

* **What.** `KeccakFP.MemInvP` gains a fourth conjunct `env.nextAddr.toNat % 8 = 0 → env.next M = env.next m`; `ContFP` is over `PostNC env ws := Post ws ∧ (aligned → next kept)`; `MemInvP.call` takes the callee's `aligned → next M' = next M`. New `entry_okNC` (the old body); `entry_ok` (statement unchanged) is its `Holds.mono`; new `spec_okN (hn) : Spec.Hash.KeccakF.specN`. `Table/HashP8P2c.keccakFN (hd) (hnext)`.
* **Why an edit** (the brief allows it when clearly simpler): a copy would duplicate the seven `KeccakFP` files (about 1000 lines) to change one invariant; the edit is 30 lines, no statement changes, and `spec_ok` keeps its hypotheses because the conjunct is conditional on alignment (an unconditional one would need `hal` in `spec_ok`). The other edits: `hsv := hM.2.2` became `hM.2.2.1` in `R1` to `R4` (the saved-slots conjunct moved one level), `R4`'s return adds `hM.2.2.2`, `R1`'s `memset` call and `Entry`'s `memcpy` call pass `Env.next_eq_of_keep` on the callee's byte keep (`hret1_18`; the destinations `top - 0x130` (the `π` array) and `top - 0x1f0` (the round constants' copy) are in the frame, at or above `stackLimit`).
* **Claims.** Every store of the body is into the state (owned, so not `nextAddr`: `MemInvP.state`'s `hne`) or the stack (`next_setMem_stack`); `MemInvP.prologue`'s saves are stack stores.

## D3. `xor_block` and `Input::word` keeping `NEXT` (item 1)

* `Spec/Runtime/KeepsNext.lean`: `WithNext env Post := Post ∧ env.next m' = env.next m`; `XorBlock.specRN`, `KeccakF.specN`, `InputWordSpecN` (each the first contract's `Pre`/`Out`, post `WithNext`); `Holds.of_withNext`, `specR_of_specRN`, `spec_of_specN`, `inputWordSpec_of_specN`.
* `Proof/Hash/XorBlockN.ok` is `XorBlock.ok_sealed` with the sealed post `WithNext`; the extra goal is read through the 18 stores (`Env.next_setMem_ne` with the existing `hout … .1`, then `next_setMem_stack`). `Proof/Runtime/InputWordN.ok` is `InputWord.ok` with `(next_setMem_ne hn8).trans (next_setMem_ne hn0)` (its existing `hn0`, `hn8`). No alignment needed: no callee.
* **Pre at the sites**: the preconditions are the existing ones (`sites2.py xorBlock`: `KeccakHash` 32, 60, discharged by D4's proof; `keccakF`: `KeccakHash` 35, 63 by D4, `Duplex` 52, `Sponge::new` 20, `Layout/Tables` 28 as before; `word`: `Input/Digest` 11, 15, 19, 23 by D5).
* **Post users**: `next m' = next m` is used by D4 (`MemInvK.call`'s `hn`, from `hret1_17`/`hret2_17` of each call) and D5 (`keep_low`, `keep_call`).

## D4. `keccak_hash` (122) against `KeccakHash.specS` (item 2)

* **What.** `Proof/Hash/KeccakHashP/`: `Defs` (`KeepAll`, `keep_call`, `keep_setMem`, `MemInvK` with `prologue`, `call`, `stack`, `byte`; `step`, `St`, `St_succ`, `length_St`, `keccakHashRust_eq` by `rfl`; `data_bytes`; `FxK`, `ContK`, `CtxK`), parts `Fin` (128 to the return, `fin2_ok` from 256), `Tail3` (114), `Tail2` (100; `BytesAt.setByte_set`, `truncate_xor`, `length_padBlockRust`), `Tail` (78), `Loop` (58; `body_ok`, `loop_ok` by `CopyP.SafeN.loop` on the blocks left, `ih (k - 1)` under `0 < k`), `Entry.ok (hn) … : KeccakHash.specS env p i (0x180 + needC)` over `MemcpySpec`, `MemsetSpecO`, `XorBlock.specRN`, `KeccakF.specN`. `Table/HashP8P2c.keccakHashS (hd) (hnext)`, `needC := 672` as `Table/HashT.keccakHash`.
* **Why this invariant.** `MemInvK`'s fourth conjunct `KeepAll env top m M` (every byte with `OffStack env top b 1` as at entry) is exactly `DigestPostS`'s keep before the digest stores; it survives a call that keeps `NEXT` and writes only its stack and an `Out` in the caller's stack (`keep_call`: the byte's doubleword is not in the callee's stack (top is a multiple of 8), not fresh (next kept), equal to `nextAddr` only when kept by `hn`, not in `Out`). The data's bytes are read through it (`data_bytes`, the data `Owned`).
* **Functional content.** Loop invariant `LoopK`: the state at `sp` is `St bs (q - k)`; each block is `(bs.drop (136 j)).take 136` at `regs .x11 + 136 j`, read through `KeepAll`. Tail: after `memset` and `memcpy` the buffer holds `tl ++ (replicate 136 0).drop tl.length` (`tl = bs.drop (136 q)`), the two byte XORs give `Model.padBlockRust tl` (`rfl` after the two `List.set`s). Fin: the 32 byte stores are `toLeBytes` of lanes 0 to 3 (`interval_cases` with `getByte_setByte_*`, as `DigestFromHalves`).
* **Pre at the two `xor_block` calls (`XorBlock.PreR`), now proved, not argued**: at 32 (`body_ok`) the block at `r .x11` (data, owned by the caller: below `next m` or at or above `top`) is apart from the state's doublewords at `sp + 8k` (the `intro b hb k' hk' he` bullet, `rcases hdown`), owned at `xor_block`'s `sp`; at 60 (`tail3_ok`) the buffer at `sp + 0xc8` is above the state (`halign`). `keccak_f`'s `Pre` at 35, 63: the lanes from `xor_block`'s post (`hx`), length 25, the state at `sp` owned.
* **Pre of `specS` at its call sites** (unchanged `Pre`, P4's D1): `Bytecode::new` 73, `hash_leaf` 52 (tail call), `hash_pair` 106. No proof of those callers yet.
* **Post users**: none proved yet; `DigestPostS` is what `hash_pair`'s and `hash_leaf`'s specs restate.
* **Execution cost.** `Tail3` needed the alignment fact and the two `toNat` facts (`hsp`, `hbn`) in context before `rv_sym`: without them `rv_sym` timed out at 200000 heartbeats (it passed at 2000000), with them it runs at the default.

## D5. `Input::digest` (5) against `InputDigestSpecS` (item 3)

* **What.** `Proof/Runtime/InputDigestP.lean`: `saves` (the six prologue stores), `saves_keep`, `saves_get`, `saves_byte`, `saves_frame`, `keep_low`, `keep_call`; parts `epi_ok` (168 to the return), `stores_ok` (48 to 168, from `StoresD`), and `ok (hw : InputWordSpecN …) : InputDigestSpecS env p i (48 + needW)`. `Table/RuntimeP8P2c.inputDigestS`, no hypothesis (also `inputWordN`, moved there from `HashP8P2c`).
* **How.** After the four calls (`rv_auto … stop [48]`) the call facts are restated over `saves m top ret regs` by type ascription (the chain is the definition's body). The words lie below `stackLimit` (`DigestPre`'s last conjunct), so each call keeps them (`keep_low`: not stack, not fresh, `nextAddr` only via `hn`, not the reader, which is at or above `stackLimit`). The reader's pointer and length step by `+ 8`, `- 1`; `4 ≤ l` and `l - 1 - 1 - 1 - 1 = l - 4` by `bv_omega` from the four `≠ 0`. Bytes outside the result and the reader and `OffStack`: `saves_byte`, then `keep_call` (the reader's two words are the calls' `Out`; a byte whose doubleword is one of them lies in the reader), then the 32 byte stores (`getByte_setByte_ne`).
* **Pre at the sites** (`InputDigestSpecS`, P4's D1): `main` 50 and 222 (result `sp + 0x98`/`sp + 0xe8`, reader `sp + 0x48`, all `main`'s frame). `Input::word`'s `WordPre` at 11, 15, 19, 23: the reader `x18 = regs .x11 ≥ stackLimit` (`hpre_6`), closed by `rv_auto`.
* **Post users**: `main` (not proved partially yet) reads the result's bytes and the reader.

## D6. Finding: `HashLeaf.specS` and `Root.specS` are false of the binary (item 4)

* **What.** `Spec/Merkle/MerkleAlloc.lean`: `DigestPostA` (`DigestPostS` without `NEXT`'s eight bytes and without `[next m, next m')`, the byte complement of `Env.MayWrite`'s allocation, as review R1-3 of P2b proposed), `HashLeaf.specA`, `Root.specA`, `DigestPostA.of_digestPostS`, `specA_of_specS`.
* **The argument (call site, not a run).** `hash_leaf`'s template, steps 12 to 15: `x9 := a2 << 3`; if `a2 ≠ 0` it calls `alloc` with `8 * a2` bytes. `alloc`'s contract (`Spec.Runtime.AllocPost`) gives `next m' = a0 + size ≥ next m + 8 a2 > next m`; `NEXT` only grows after (`Env.Frame`). Then `reserve` and `memcpy` write the block (bytes in `[next m, next m')`, `OffStack`, outside the digest), then the tail call to `keccak_hash`. `DigestPostS` keeps `NEXT`'s bytes (they are `OffStack`, below `stackLimit`), so with `nextAddr` aligned (the image) it forces `next m' = next m`: false at every return on a nonempty leaf. `root` calls `hash_leaf` (`sites2.py hashLeaf`: `MerklePath/Root` 13, the path's leaf), so `Root.specS` fails with it. A kernel refutation in `DigestScratch`'s style would need a run through `keccak_f`; not attempted.
* **Who moves.** No proof uses either `specS`; `notes/status.md` rows 119, 120 now point to `specA`.

## Not done

* **`hash_pair` (121) against `HashPair.specS`.** Not started as Lean. Its spec looks true (no allocation: the left digest's 32 bytes are loaded and packed into four doublewords stored at `sp`, the right one copied to `sp + 0x20` by `memcpy`, then `keccak_hash(a0, sp, 64)`, whose `specS` (D4) keeps every `OffStack` byte outside the digest). The obstacle is size and context: the 32 byte loads are packed by a compiler-interleaved shift/or tree before the four doubleword stores at `sp`, which needs a byte-packing lemma like `XorBlockLanes.asm8` for this order, then the composition with `memcpy_keepsNext` and `keccakHashS`.
* **`hash_leaf` (120) and `root` (119) against `specA`.** Not started: `hash_leaf` needs `alloc`'s, `reserve`'s and `memcpy`'s partial contracts composed into the `Vec<u8>`'s bytes (`flatMap toLeBytes` of the words) and a frame through the allocation; `root` is a loop over the siblings with `hash_pair`.

## Where to look hardest

* `KeccakFP/Defs.lean`: the conditional `NEXT` conjunct of `MemInvP` and `PostNC`; that `spec_ok`'s statement is unchanged (`Entry.entry_ok` from `entry_okNC`).
* `KeccakHashP/Defs.keep_call` and `MemInvK.call`: the byte keep through a callee's `Env.Frame` (the `nextAddr` case by `hn`, the stack case by `top % 8 = 0`).
* `KeccakHashP/Tail.lean`'s `bytes` case (which memory each buffer byte is read from: `memcpy`'s copy, `memset`'s zeros) and `Tail2`'s `hpad` (`padBlockRust` by `rfl`).
* `InputDigestP.ok`: the type ascriptions restating the call facts over `saves`, and `keep_call`'s reader case.
* `MerkleAlloc`: whether `DigestPostA` is what `Transcript::merkle` (78), `root`'s caller, needs from `root` (it reads the digest and its own frame, at or above `root`'s `top`, both kept).

## Coordinator note (merge)

Review R1-4: "no statement changes" means no exported statement: `MemInvP`, `ContFP`, `MemInvP.call` and the R1 to R4 goals changed inside `KeccakFP/`. R1-2 fixed in the merge (`next_aligned` pinned with no axioms, `memset_keepsNext` pinned); R1-1 fixed (row 114).
