# Defence: wave 8, track P2b (Keccak and the sponge), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2b`. Base `a21fadc5d`. Head `68a710df4`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `85f1eb429` feat(formal): keccak_f's windows-free contract at the image, and the sponge chain over it
* `68a710df4` feat(formal): Sponge::new's windows-free contract, and Transcript::new over it

## Claims common to the batch

* **No existing Lean file changed.** `git diff a21fadc5d --name-status -- formal/rv64mc/Rv64mc | grep -v '^A'` prints nothing. Outside `Rv64mc/`: `README.md` (the `Proof/` bullet, the `Table/` list), `notes/status.md` (rows 43, 51, 52, 109, 112, 113, 114, 132, 149, 213), `campaign/wip/` (the file `SpongeNewF.lean` deleted, `README.md` updated).
* **No statement changed or added.** Every theorem proves an existing contract (`Spec.Hash.KeccakF.spec`, `Spec.Transcript.SpongeNew.spec`, and through them the existing sponge-chain and `Transcript::new` specs). The only new hypotheses are internal to the generic proof: `KeccakFP.TablesAligned L` (the three tables' bases aligned and not wrapping), discharged at the image by `decide` on the link's addresses.
* **No forbidden constructs.** No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`. Pins `[propext, Classical.choice, Quot.sound]` on `KeccakFP.spec_ok`, `SpongeNewP.ok`, `HashP8P2b.keccakF`, and the nine `TranscriptP8P2b` theorems.
* **Raised `maxHeartbeats`** (measured with `#count_heartbeats in` on copies, `scratchpad/runW8p2b/HB_R1.lean`, `HB_R3.lean`):
  * `KeccakFP/R1.lean` `r1_ok`: measured 1616918, set 2500000 (1.55x).
  * `KeccakFP/R3.lean` `r3_ok`: measured 590930, set 900000 (1.52x).
  * Each keeps the total proof's comment (one executor run plus the lane matching). `Entry.entry_ok`, `R2`, `R4`, `SpongeNewP.ok` and `tail_ok` pass at the default 200000 (the total `entry_ok` needed 800000; `rv_auto`'s partial closer is cheaper here). No `maxRecDepth` is raised.
* **Evidence, the last build after the final edit**, from `formal/rv64mc`:

  ```
  campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Hash.KeccakFP.Entry \
    Rv64mc.Proof.Transcript.SpongeNewP Rv64mc.Table.HashP8P2b Rv64mc.Table.TranscriptP8P2b
  ```

  gives `Build completed successfully (5280 jobs)`, with no warning (the lakefile makes warnings errors). No line of the new files is over 120 characters (checked by Python, counting characters); no en-dash or em-dash.

## D1. `keccak_f` (114): the windows-free `Spec.Hash.KeccakF.spec`

* **What.** `Proof/Hash/KeccakFP/Entry.spec_ok : spec env p i (0x290 + needC)` from `MemcpySpec`, `MemsetSpecO`, `DataRef.InData env (tables L)` and `TablesAligned L`. `Table/HashP8P2b.keccakF (hd : HashT.KeccakTables env) : Spec.Hash.KeccakF.spec env (liftProg fns) Idx.Verifier.Hash.KeccakF Needs.Verifier.Hash.KeccakF`, over `RuntimeP8P1.memcpy` and `RuntimeP8P1.memset`, `TablesAligned` by `decide`.
* **Why this route** (review R1's answer to (4)): the windowed `keccakFW` cannot discharge the windows-free spec `DuplexO` and P1's chain take; re-proving them windowed would cascade.
* **How.** `KeccakF/`'s five segments re-run with `rv_sym` against `SafeN … sp1Ctx`, the loops by `CopyP.SafeN.loop`. Reused unchanged: `Round`, `Tables`, `stAt`, `Lanes`, `RCAt`, `rcAt_of_copy`, `rc_words`, `KeccakFT`'s `saves`, `cnt*`, `memset_out`, `memcpy_out`, `sp_room`, `idx_last`, `off_succ`, `data_static`, and every lane-matching block verbatim. `R1` to `R3` were produced from the total files by a mechanical rename (`rv_symT`/`rv_introT`/`rv_closeT`, `Total`, the `F` invariants), then edited where the windows were used. The edits, all in `Defs` and the headers of `R1`, `R2`, `Entry`:
  * `MemInvP` is `MemInv` without `M.code = m.code`: a partial callee's `Holds.post` gives no code fact. So `InvP`, `HeadP`, `BodyP`, `InnerP` and the `F`-invariants are copies over it, with the same shapes, so that the destructuring patterns of the total proofs stay as they were.
  * `FxP` replaces `Fx`: no `win`, `swin`, `soff`, `sal`; `own : env.Owned m top (regs .x10) 200` (the spec's own conjunct) instead. `FxP.swin` derives `(x10 + 200 ≤ heapEnd ∨ top ≤ x10) ∧ x10 + 200 < 2^64` from `own` and `nx`, which is what the total proofs' `omega` calls used `swin`/`soff` for. `MemInvP.state` and `cnt_stateP` use it.
  * The tables: `tables_okP` (from `data_static` on the first and last word, with `TablesAligned`) gives each table aligned, at or above `staticLo`, and ending by `staticHi + 7`. That replaces `tables_ok`'s window facts: with `env.layout` the tables lie below `nextAddr + 8 ≤ stackLimit`, apart from the frame. `R2`'s `ρ` load uses `DataRef.Words.load` with the alignment.
  * No alignment of the state is needed: `rv_sym` steps loads and stores without it (a misaligned access traps, which is safe), and every frame or `NEXT` argument is by byte ranges.
  * Side goals: `rv_sym` closed `memset`'s `MemsetSpecO` precondition at `R1`, and at `Entry` left `memcpy`'s three: the table's no-wrap (`rc3`), the disjointness (table below `stackLimit`, copy in the frame) and `CopyApart` (destination `Owned` by the callee's `sp`, source `OffStack`).
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py keccakF`: `KeccakHash` 35, 63; `Layout/Tables` 28; `Duplex` 52; `Sponge::new` 20). The spec is the existing one; its `Pre` at `Duplex` 52 is discharged by `DuplexO`'s kernel-checked proof, at `Sponge::new` 20 by `SpongeNewP.ok` (below). `KeccakHash` and `Layout/Tables` have no partial proof yet; at each the state is a slot of the caller's frame (`x10 = x2 + 0` or `x2 + 0x50`), so `Owned` holds at or above `keccak_f`'s `sp`, and `WordsAt` is the caller's lanes.
* **Post users.** `DuplexO.tail` (through `TranscriptP8P1.duplex`), `SpongeNewP.ok` (`hret4_*`, the permuted lanes, into `TailInvP`).

## D2. The sponge chain on environment facts only

* `Table/TranscriptP8P2b`: `duplex` (113), `absorb` (112), `sample` (52), `absorbNonce` (149), `nextScalar` (109), `grindCheck` (51), each `TranscriptP8P1.<name> env (HashP8P2b.keccakF env hd)`, with the one hypothesis `hd : HashT.KeccakTables env` (`Final/EnvFacts.hk`); `samples` (132) also takes `hnext`, `hend`.
* Rows updated: module "with keccak_f proved: Table/TranscriptP8P2b `<name>`", remaining "keccak tables (`hk`)" (plus "env" for 132), the older theorems' hypotheses kept in parentheses.

## D3. `Sponge::new` (213): windows-free, not the wip functional total

* **What.** `Proof/Transcript/SpongeNewP.ok : SpongeNew.spec env p i need` from `Spec.Hash.DigestWords.spec`, `MemsetSpecO`, `Spec.Hash.KeccakF.spec`, `MemcpySpec`. `Table/TranscriptP8P2b.spongeNew (hd)`, over `HashP8P1.digestWords`, `RuntimeP8P1.memset`, `HashP8P2b.keccakF`, `RuntimeP8P1.memcpy`.
* **Why not the brief's route** (finish `campaign/wip/…/SpongeNewF.lean`): that file proves a functional *total* contract, which gives only a windowed partial contract (`holds_stop_code`). `Transcript::new`'s proof (`Proof/Transcript/New.lean`, `Table/Transcript.new`) takes the windows-free `SpongeNew.spec`, so P2's plan needed `Transcript::new` re-proved total as well. With D1 done, the windows-free route proves the spec `Transcript::new` already consumes, and item 2's second half becomes a one-line instance. I deleted the wip file in the same commit (as the brief asks of a resumed file) and noted the supersession in `campaign/wip/README.md`. Coordinator: if the functional total contract is wanted for its own sake (no current caller needs it), it can be restored from `a21fadc5d`.
* **How.** Cut at the permutation's return as `SpongeNewT` is.
  * `wordsB`: `Digest::words`' contract at the digest its bytes hold (`bytesOf m x11 32`), so one contract serves both calls; its extra precondition `x11 + 32 < 2^64` comes from `DigestAt`'s `BytesAt`.
  * The head (`rv_auto … stop [42]`): `rv_sym` closed every callee precondition but `keccak_f`'s `WordsAt m3 sp (newLanes iv pi)` and its length. Lanes 0 to 3: `memset`'s and the second `words`' keep hypotheses, then `hret1_16` with `bytesOf … = iv` (`bytesOf_keep`, through the three saves, `saves_keep`). Lanes 4 to 7: `memset`'s keep, then `hret2_16` (its digest read through the first `words`' frame `keep1_2`, `NEXT` unchanged by the saves `Env.next_setMem_stack`). Lanes 8 to 24: `memset`'s zero bytes (`getMem_zero_of_bytes`). `newLanes_getD` (`SpongeMem`) splits the cases.
  * `tail_ok` from 42: `rv_sym` to the tag's store (55), `safe_aligned_store` there gives `x10 % 8 = 0`, then to the return. `SpongeAt`: the state from `memcpy`'s bytes, through the tag's store and the last `memset` (`words_of_copy`, `getByte_congr`); `inv` from the lanes' length (`KeccakF.length_stAt`, `stAt_0`, and `new_state`); `pending` vacuous (`take 0`); `nPending` and the tag from the last `memset`'s zero bytes and the tag's store.
* **Pre at the call sites** (`sites2.py new`: `Transcript/Transcript/New` 9). Discharged by the existing kernel-checked `Proof/Transcript/New.ok_at`, now instantiated (`transcriptNew`).
* **Post users.** `New.ok_at` (the transcript's sponge).

## D4. `Transcript::new` (43)

`Table/TranscriptP8P2b.transcriptNew (hd) := Table.Transcript.new env (spongeNew env hd)`. Row 43: remaining "keccak tables (`hk`)".

## Not done

* **`keccak_hash` (122) against `KeccakHash.specS`, and `XorBlock.PreR` at its two `xor_block` calls.** Not started as Lean. Two obstacles:
  * **A finding about `specS`.** `DigestPostS` keeps every byte outside the digest and apart from the stack below `top`, including bytes in `[NEXT at entry, NEXT at return)`. Every callee's partial contract (`MemsetSpecO`, `MemcpySpec`, `XorBlock.specR`, `KeccakF.spec`) returns an `env.Frame`, which lets the callee write `[next M, next M')` and does not say `NEXT` is unchanged. So `specS` cannot be derived from its callees' contracts, though it is very likely true of the binary (none of these callees allocates). The same holds for the Merkle `specS` contracts that call `keccak_hash` and for `InputDigestSpecS` if its frame has the same shape. A corrected second contract would limit the byte frame to bytes a caller can own, `b.toNat < (env.next m).toNat ∨ top.toNat ≤ b.toNat`, which is all a caller's own objects need (`Env.Owned`). Alternatively, the four callees would need second contracts stating `env.next m' = env.next m`. Neither is written: it is a statement decision for the coordinator.
  * **Size.** The functional port of `KeccakHashT` (527 lines) needs, besides `D1`'s pattern: a loop invariant `WordsAt sp (foldl … j blocks)` with the data's bytes kept through four frames; the padded block's bytes as `Model.padBlockRust tail` after `memset`, `memcpy` and two byte XORs (a `getByte_setByte` lemma and `padBlockRust`'s index formula); the 32 byte stores of the digest as `toLeBytes` of four lanes; the byte frame through every call (the obstacle above).
  * `XorBlock.PreR` at 32 and 60 remains argued from the templates (P2's defence), not proved.
* **`Input::digest` (5) against `InputDigestSpecS`.** Blocked on `keccak_hash`.

## Where to look hardest

* `KeccakFP/Defs.lean`: `FxP.swin` and `MemInvP.state`, the replacement of the windows by `Owned`; `table_rangeP`'s bound `+ 7` and its uses in `R2` and `Entry` (`rc3`, `pi3`, `ro3` with `env.layout`).
* `R1`'s keep hypotheses `hk1`, `hk2` against `memset`'s `CopyOut` (unchanged text from the total proof, now with `FxP.own` and `hM.1.1`).
* `SpongeNewP.ok`'s head: `rw [bytesOf_keep …] at hret1_16 / hret2_16` (which memory each digest is read from), and the three lane cases.
* `SpongeNewP.tail_ok`: `hc17`/`hc18` keep `memcpy`'s facts under names before the second `rv_sym` reuses `hret1_*`.
* The heartbeat bounds above (1.5x margins).

## Coordinator note (merge)

Review R1-1, R1-2: `DigestPostS` also keeps `NEXT`'s own bytes, so the missing fact is "NEXT unchanged"; `memcpy` and `memset` already keep it, `xor_block`, `keccak_f` and `Input::word` do not (`Input::digest` calls only `Input::word`). The coordinator chose fix (b): NEXT-keeping second contracts for those callees, windows-free, so that `KeccakHash.specS`, the Merkle `specS` and `InputDigestSpecS` are proved as written.
