# Defence: wave 8, track P2f (the transcript's merkle), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2f`. Base `e8bea2384`. Head `f03fa4a44`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `f03fa4a44` feat(formal): Transcript::merkle against its contract with the leaves aligned and a nonzero block length (Merkle.specAlN) (item 1)

Item 2 (`read_ood` 47) is not done (see Not done).

## Claims common to the batch

* **No existing Lean file changed.** `git diff e8bea2384 --name-status` prints `M README.md`, `M notes/status.md` and eight added files: `Proof/Transcript/MerkleP.lean`, `Proof/Transcript/MerkleP/{Defs,Loops,Roots,Leaves,Entry}.lean`, `Spec/Transcript/MerkleAlN.lean`, `Table/TranscriptP8P2f.lean`.
* **One new statement, a second contract** implied by the first: `Merkle.specAlN` (`Spec/Transcript/MerkleAlN`), `PreAlN := PreAl ∧ regs .x13 ≠ 0`, `specAlN_of_specAl`. `Post` and `Out` are `Merkle.Post`, `Merkle.Out` unchanged.
* **No forbidden constructs.** `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats"` over the eight new files prints nothing. (`Entry.log2_none` uses `bv_omega`, which is `omega` after a `BitVec` to `Nat` rewrite, not `bv_decide`.)
* **Heartbeats.** None raised; every declaration runs at the default.
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms` on `Table/TranscriptP8P2f.merkleAlN` and `Proof/Transcript/MerkleP.ok`.
* **Style.** No line over 120 columns (`awk 'length > 120'` prints nothing), no U+2013 or U+2014 (`grep -P "[\x{2013}\x{2014}]"` prints nothing), a module docstring on each new file.
* **Evidence, last build after the final edit**, from `formal/rv64mc`:

  ```
  campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Transcript.MerkleP \
    Rv64mc.Table.TranscriptP8P2f Rv64mc.Spec.Transcript.MerkleAlN
  ```

  gives `Build completed successfully (5326 jobs).` with no warning (the lakefile makes warnings errors, including the unused-tactic linter, which caught two dead `first` alternatives during the work).

## D1. Finding: `Merkle.specAl` is false at block length `0` (argued); `Merkle.specAlN` adds `regs .x13 ≠ 0`

* **What.** `Spec/Transcript/MerkleAlN.lean`: `PreAlN`, `specAlN`, `specAlN_of_specAl`.
* **Why.** `Model.TM.merkle` starts with `Model.log2StrictRust blockLength`, which is `none` at `0` (`value ≠ 0#64 ∧ …`). The template tests only `x13 & (x13 - 1) == 0` (steps 7 to 9, labels 7, 8, 9), which `0` passes; the Model's own docstring says the code omits the `≠ 0` test because LTO knows the block length is nonzero at every call. From `x13 = 0` the code goes on: `((0 & -0) * C) >> 58 = 0`, the table's byte 0 is `0x00` (`d_c64_b1d69b10_words[0] = 0x13080d0307020100`), so the height is `0`. A concrete failing input: the transcript's current phase empty (`t.proof.openings[t.openingOffset] = []`, offset in range) and no queries (`a5 = 0`). The shape's check passes vacuously, the length check `0 = 0` passes, the positions' and roots' checks pass vacuously, `16 * 0 = 0` takes the no-allocation path (label 131: `x13 = 0`, `x12 = 8`), and the exit stores `(0, 8, 0)` into the slot and returns. The slot's tag word is `0`, while `Merkle.Post`'s `none` case asks `getMem slot = 2^64 - 1`. Every conjunct of `PreAl` can hold on such a state (it is the state `main` builds, with an empty phase), so `specAl` is false of the binary. Not machine-checked: a concrete run would need a whole `TranscriptAt` with its `ProofAt` laid out in memory (`Table/CopyScratch.lean`-style), which I judged not worth the budget next to the argument.
* **Alternative rejected.** Changing `Model.TM.merkle` (it is the trusted mirror) or `Merkle.Post` (no statement changes).
* **Claims.** `specAlN_of_specAl` (the new contract is implied by the old); the proof `MerkleP.ok` uses `regs .x13 ≠ 0` exactly once, in `Entry.pow2_of` (with the code's test `hc_1` it gives `x13 = 2^h`, `h < 64`).
* **Pre at the sites** (`python3 campaign/scripts/sites2.py merkle`: `VerifyWhirVerifyStackedOpeningClosure1` 351 and 710, `x10 = sp + 0x1e8`, `x11 = x18` resp. `x20`, `x12 = *(sp + 0xb8)`):
  * `PreR` and `TranscriptAl`: as tracks P4 and P2e argued (`MerkleAl`'s docstring, P2e's D1); argued, `verify_whir` has no partial proof.
  * `regs .x13 ≠ 0` at 351: `x13 = x8` (label 346), `x8 = 1 << (x11 & 63)` with `x13 = 1` (labels 254, 255), and no write of `x8` between 255 and 346 (writes of `x8` in that template are at labels 19, 54, 100, 127, 168, 243, 255, 394, ...). `1 << s` for `s < 64` is not `0`. Argued.
  * `regs .x13 ≠ 0` at 710: `x13 = x8` (label 705); I did not find `x8`'s last write on the path into 705 (label 590 is `x8 = x11 xor x8`, label 627 is an epilogue reload). **Not traced**; recorded on row 78.
* **Post users**: unchanged from `Merkle.Post`: `verify_whir` reads the slot (the leaves' `Vec<&[K]>` for `ext_row`, or the `Err` tag to propagate) and the transcript `t'` for its next reads.

## D2. `Transcript::merkle` (78) against `Merkle.specAlN` (item 1)

* **What.** `Proof/Transcript/MerkleP.ok (hp) (hL) (hc8) (hc64) (hB) (hBn) … : Merkle.specAlN env p i need` from `Root.specAl`, `MemcmpSpec`, `AllocSpec`, `NoReturn`; `Table/TranscriptP8P2f.merkleAlN (hd) (hdat) (hnext) (hend)` over `MerkleP8P2e.rootAl`, `Runtime.memcmp`, `Runtime.alloc`, `Runtime.handleError`. The data facts are `MerkleT.tables`' `DataRef.InData` (the same hypothesis the total contract takes, `TranscriptT5b.merkle`), turned into the two `DataRef.Words` by `InData.words`; the table's address aligned and not wrapping (`hB`, `hBn`) are decided at the image's link (`by decide`).
* **Why windows-free.** All callee contracts it needs are windows-free partial ones, so the proof needs no `Windows`; the hybrid route was not needed.
* **Structure** (`MerkleT`'s cuts, each a lemma from an invariant, each in a cached module):
  * `Defs`: `run_none_log`, `run_none_off`, `run_eq` (the Model's run by cases), `BaseP` (MerkleT's `BaseM` without the code equation, which partial callee posts do not give), `EInv`, `err_ok` (instruction 132: niche `-1` into the slot, `Merkle.Post`'s `none` case from a hypothesis that the Model is `none`), `keepLow` (a word below `NEXT` at entry is kept: the only extra write is the opening offset at `a + 344 ≥ top`), `PCtx` (the opening at `o`: header live, `n` paths, each `PathAt` and `LeafAl`), `PathAt.words`.
  * `Loops`: `loop1` (82; `ShapeTo`: the first `n - k` paths have `leaf_words` words and `height` siblings; each exit to the error is `all_false` of one path; the length exit is `paths.map leafIndex ≠ qs` by length), `loop2` (112; `PosTo`; mismatch by `pos_ne`, exhaustion by `pos_eq`; the `x16 = 0` exit is unreachable from `x16.toNat = 8 k`, `k ≥ 1`).
  * `Roots`: `mid_ok` (154; the `checked` byte kept, `checked_kept`, then `boolByte`), `loop3` (162; `RootsTo`; `root` called at `ph[n - k]` with `PathAt` and `Live` in the current memory by `PathAt.keep` over `HeapKept m M`, and `LeafAl` read through `keepLow`; `memcmp`'s word compared by `sext_memcmp`: `(memcmpVal xs ys).setWidth 32` sign-extended is `0` iff `xs = ys` for equal lengths; the left string is `root`'s digest (`bytesFrom_of` of `DigestPostA.1`), the right the given root kept from the entry, `root_bytes`; `BaseP` and the opening offset across both calls by `baseP_call`).
  * `Leaves`: `coll_ok` (204; capacity check by `MerkleT.cap_ok`, `alloc`'s `AllocPost`), `loop4` (274; `Copied`: element `k` of the buffer is path `k`'s leaf pointer and length words; `MerkleT.copy_step`, `baseP_fresh2`), `fin_ok` (288; the slot's `VecAt (ArrayAt 16 SliceWordsAt)` with capacity `n`, `Fresh` unless `n = 0`, each slice's `WordsAt` from `PathAt`'s leaf `VecAt` kept by `keepWords`; `TranscriptAt.bump` for `t'`).
  * `Entry`: `pow2_of`, `log2_none`, `debruijn_table` (`decide` over `Fin 64`: the code's table byte for `2^h` is `h`), `debruijn` (the byte read from memory, through `getByte_aligned` and `DataRef.Words.get`), `pctx_of` (the phase from `ProofAt.openings` and `ProofAl`), `pro_get`, `run_some`.
  * `MerkleP.ok`: `rv_auto … stop [2]`, the entry's facts, `rv_sym … stop [32, 132]` (block length and offset checks, each error with its Model `none`), `rv_sym … stop [82, 132]`, then `loop1`'s continuation chain with every success path reaching `coll_ok` through `run_some`.
* **Brief's first step, `root`'s byte-level `DigestPostA` into word keeps.** Not needed: `Holds.post` already gives `root`'s word-level `Env.Frame` from its stack pointer with `out = DigestOut sp` (inside merkle's frame), and every header the loops read is a word below `NEXT` at entry, kept through `BaseP` (`keepLow`). The only byte-level fact is the given root's bytes for `memcmp`, read through `BaseP`'s word frame at each byte's aligned doubleword (`root_bytes`: below `NEXT`, or at or above `top`, where `top % 16 = 0` keeps the aligned doubleword at or above `top`, and apart from the opening offset by `Apart root transcript`).
* **Pre of the callees inside the proof.** `Root.specAl` at 172 (template step 86): `DigestSlot` closed by the executor; `PathAt`, `Live` (`hPM`, `hPL`) and the leaf alignment (`hAl`, from `PCtx.al`, i.e. `TranscriptAl`) as above. `memcmp` (`True`), `alloc` (`16 n < 2^63` from `cap_ok`), `handle_error` (`True`).
* **Post of `Merkle.specAlN`**: as D1.

## Not done

* **Item 2, `read_ood` (47) against `readOodSpec`.** Started after item 1, not committed. Obstacle: budget. What I found: the template (50 instructions) calls `grind_check` (bits `15` in `x11`), `samples` into `sp`, `next_scalar` into `sp + 24`, then copies `samples`' `Vec` header and the scalar's limbs into the slot on `Ok`, or writes the niche `-1` and the error's payload. All three callees have windows-free partial contracts at the image (`TranscriptP8P2b.{grindCheck, samples, nextScalar}`). The Model is total for `samples` (`TM.sample` is always `some`), which `Samples.Post` (an implication from `some`) needs. A first `rv_auto … stop [36] using [hgc t]` leaves `grind_check`'s `TranscriptAt` through the prologue (`TranscriptAt.stack`), its `ProofSafe` at `sp`, and, on the error path, the saved slots read through `grind_check`'s frame (its `Out` is the sponge and the stream offset, at or above `top`); the transcript states for `samples` and `next_scalar` have to be named after the entry (`rv_sym … using [hsm t1, hns t2]` with `t1`, `t2` the Model's states), as `NextScalar.ok_at` does with `getD`.
* **The block length at `verify_whir` 710** (D1): not traced.

## Where to look hardest

* D1's counterexample: that `PreAl` holds on a state whose current phase is empty with `a5 = 0` and `a3 = 0` (nothing in `PreR`, `TranscriptAt` or `TranscriptAl` excludes it), and that the code's path from `x13 = 0` is as described (labels 9, 12 to 41, 52, 56, 77, 102 to 133, 144 to 147, 69 to 76).
* `Entry.debruijn_table`: that the term it decides is the executor's (`(x &&& 0#64 - x) * 151050438420815295#64 >>> 58`, the multiplier `d_c8_14ca7de5_words[0] = 0x0218a392cd3d5dbf`), and `debruijn`'s address split `B + I = (B + 8 (I / 8)) + I % 8` under `B % 8 = 0`.
* `Roots.sext_memcmp`: the sign extension from 32 bits of `x - y` (bytes widened) is zero only at `x = y`; the code's `x12 = sext.w(x10)` (template step 94) is `UnOp.sext Width.b4`.
* `Roots.root_bytes`: the case `top ≤ root` relies on `top % 16 = 0` so that a byte at or above `top` has its aligned doubleword at or above `top`.
* `Leaves.TranscriptAt.bump`: every field but the opening offset is carried word by word, the offset is `m.getMem (a + 344) + 1` (stored at label 36, kept by every later frame since `OffOut` is the only out besides the slot) and `ofNat off + 1 = ofNat (off + 1)`.
* `Loops.loop1`'s length exit: the Model checks the shape before the positions, and the code checks the opening's length against the queries' only after the shape loop; with the shape passed, a length mismatch makes `paths.map leafIndex ≠ qs`.

## Coordinator note (merge)

Review (2): block length 0 reaches neither call site. At 710 the only reaching write of `x13` is label 255 (`1 << (x11 \& 63)`), as at 351; `whir.rs:276` and `Model/Whir.lean:734` compute the same nonzero value, so the binary and the statement's verifier agree here and `MainSpec` is not threatened. Row 78 records it.
