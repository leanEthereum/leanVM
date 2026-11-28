# Defence: wave 8, track P2 (Keccak and the sponge), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2`. Base `bff4ac1c6` (track P0's head). Head `be7b3f7b7`. Paths below are relative to `formal/rv64mc/`.

Commits (first parent, oldest first):

* `caeea949d` Merge track P4's corrected contracts (`fd753e9c8`), as the coordinator allowed. Conflicts in `notes/status.md` and `README.md` resolved by keeping both sides.
* `58630f427` feat(formal): `xor_block`'s lanes under a corrected contract (A), and the refutation `Table/XorBlockScratch.lean`
* `0daab81dc` style(formal): line length in `XorBlockScratch`
* `cac3011fa` feat(formal): `Digest::words` windowed (A, no `memcpy` hypothesis)
* `2a58310bd` Merge track P4's round 2 (`f0d7f058b`). `xor_block`'s proof is moved onto P4's `XorBlock.specR`, and this branch's identical `Spec/Hash/XorBlockO.lean` is deleted.
* `6815ef195` feat(formal): `keccak_f`'s functional contract at the image (A)
* `be7b3f7b7` docs(formal): `Sponge::new`'s functional total contract, unfinished, in `campaign/wip/`

## Claims common to the batch

* **No existing Lean file changed.** `git diff bff4ac1c6 --name-status -- formal/rv64mc/Rv64mc | grep -v '^A'` prints nothing: every Lean file this branch touched is new, including those the two P4 merges brought in. Outside `Rv64mc/`, this branch changed only `README.md` (the `Proof/` and `Table/` bullets), `notes/status.md` (rows 114, 123, 144) and `campaign/wip/` (one file and one `README.md` bullet).
* **No forbidden constructs.** No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide` or `implemented_by`. `Table/XorBlockScratch.lean` uses `decide +kernel` for its concrete run. Every new deliverable carries a `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`.
* **Raised `maxHeartbeats`**, each with a comment saying why. The measurements are below, not in the comments:
  * `KeccakF/R1.lean` `r1_ok`: 2000000. It fails at 1000000 and at 1500000.
  * `KeccakF/R3.lean` `r3_ok`: 1000000. It fails at 600000.
  * `KeccakF/Entry.lean` `entry_ok`: 600000. It fails at 300000.
  * Each is a single `rv_symT` run of 37 to 160 instructions that carries the values, plus the lane matching.
  * `maxRecDepth 10000` in `Proof/Hash/XorBlock.lean`: the body lookup `by rfl` for the return at instruction 859. `maxRecDepth 4000` on the three explicit-lane lemmas of `KeccakF/Round.lean`.
* **Evidence: the last build after the final edit**, from `formal/rv64mc`:

  ```
  campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.HashP8P2 Rv64mc.Table.XorBlockScratch \
    Rv64mc.Proof.Hash.KeccakF.Entry Rv64mc.Proof.Bridge.KeccakFW Rv64mc.Proof.Bridge.DigestWordsW Rv64mc.Proof.Hash.XorBlock
  ```

  gives `Build completed successfully (5090 jobs)`. This lakefile treats warnings as errors (an unused `simp` argument failed the build earlier), so the new modules have no warnings. No new line is over 120 columns except the `#guard_msgs` docstrings, as in `CopyScratch.lean`. There are no en-dashes or em-dashes.

## D1. `xor_block` (123): its partial contract is false; proved under the corrected one (`XorBlock.specR`)

* **Finding.** `xor_block` stores `s0` at `sp - 8` (instruction 1) before it reads the block's bytes. `XorBlock.Pre` places the block nowhere, so a block over that slot is read after it has been overwritten.
  * `Table/XorBlockScratch.xorBlock_spec_false` is a concrete run (`Isa.lrunReturns`, `Contract.not_of_lrun`, over `CopyScratch`'s `entryM scrambled`/`entryRegs`/`entry_pre`) at `env` from `stackTop`. The block is at `stackTop - 8` and the state at `stackTop + 0x100`. The run returns with lane 0 other than `Model.xorBlockRust`'s.
  * `pre0` shows `XorBlock.Pre` holds at that state, its disjointness conjunct included, so the refutation is not vacuous.
* **Corrected contract.**
  * I first wrote `Spec/Hash/XorBlockO.lean` (block `Owned`). Track P4 independently found the same defect and wrote `XorBlock.specR` (`Spec/Hash/XorBlockR.lean`), which is definitionally the same.
  * After the coordinator's message I merged `f0d7f058b`, retargeted the proof to `specR` and deleted `XorBlockO`. `XorBlockScratch`'s docstring names `specR`.
* **Proof** (`Proof/Hash/XorBlock.lean`, `XorBlockLanes.lean`):
  * **Why the postcondition is sealed.** `rv_auto` over the whole body with the plain postcondition exhausts any heartbeat budget at the return: 4000000 was not enough, measured. Its closer searches the 18 stores. So `ok_sealed` proves the contract with the postcondition sealed (`SPost`, `@[irreducible]`) and stops at the `Lret` (instruction 859). The return is stepped by hand (`Tactic.step_ret`).
  * **The return's obligations.** `AbiRegs` holds by `rfl`. The frame is closed by 17 `frame_out` and one `frame_slot`. Static data is closed by 17 `static_store` and one `static_setMem_stack`.
  * **The lanes.** Each of the 25 lanes is read through the stores with `rv_mem`. The executor's `neByHyp` uses `PreR`'s disjointness hypothesis for the byte reads. Each lane is matched with `getElem_xorBlockRust`.
  * **The byte assembly.** It is one lemma, `asm8`. The compiler groups the eight byte loads identically in all 17 lanes, so `rw [asm8]` closes each. An AC `simp` per lane cost over 1000000 heartbeats in all.
  * `ok` unseals the postcondition with `Holds.mono`. It needs `16 ≤ need` for the saved slot.
* **Table.** `Table/HashP8P2.xorBlock : XorBlock.specR env (liftProg fns) Idx… Needs…`, with no hypothesis.
* **`PreR` at the call sites** (`sites2.py xorBlock`: `KeccakHash` 32 and 60). The state is `x10 = sp + 0` of `keccak_hash`'s frame.
  * **`WordsAt`**: the lanes `keccak_hash` keeps.
  * **`Owned` for the state**: the state lies at or above `xor_block`'s `sp`.
  * **The block** is `x9`, the data at an offset, `Owned` by `KeccakHash.Pre`'s `Owned` of the data at `keccak_hash`'s `sp`, which is above `xor_block`'s. At 60 the block is `x2 + 0xc8`, `keccak_hash`'s buffer, at or above `xor_block`'s `sp`.
  * **No byte of the block in a state doubleword.** At 32 the data is above `keccak_hash`'s frame or allocated, and the state is inside the frame. At 60 the buffer is `[sp+200, sp+336)` and the state is `[sp, sp+200)`.
  * These are arguments from the templates. `keccak_hash`'s partial proof is not done (Not done).
* **Post users.** `keccak_hash`'s functional proof (not done) reads the lanes.

## D2. `Digest::words` (144) windowed, from its functional total contract

* **What.** `Proof/Bridge/DigestWordsW.specW := ∀ d, HoldsW … (DigestWordsT.PreT env d) (DigestWords.Post d) DigestWords.Out`. `ofT` is `holds_stop_code` with `Stop := False`. `Table/HashP8P2.digestWordsW` instantiates it from `CopyUseT.digestWords`.
* **Why.** `DigestWordsT.specT` already carries the partial postcondition and rests on `memcpy`'s total contract. So, unlike `Table/Hash.digestWords`, it has no `memcpy (223)` hypothesis.
* **Precondition.** `PreT` is the corrected partial precondition (`OffStack` of the digest) plus the window facts, which are needed because the total contract requires them. At the call sites (`Sponge::new` 8 and 12: `x10 = sp`, `sp + 0x20`; `Digest::halves` 6) the slots are the callers' frames. `SpongeNewT` and `DigestHalvesT` already discharge these conjuncts for the total contract.
* **Ledger.** Row 144: A, Table/HashP8P2 `digestWordsW`, remaining hypotheses "none".

## D3. `keccak_f` (114): a functional **total** contract, then the windowed partial one

* **What.** `Proof/Hash/KeccakF/Entry.entry_ok : ∀ ws, HoldsT env p i (0x290 + needC) (KeccakPreT ∧ KeccakF.Pre ws) (KeccakF.Post ws) KeccakF.Out`. The windowed partial contract follows from it (`Proof/Bridge/KeccakFW.specW`, `ofT`).
* **Table.** `Table/HashP8P2.keccakFT2` gives the functional total contract and `keccakFW` the windowed one. Both take the hypothesis `HashT.KeccakTables env`, which `Final/EnvFacts.hk` discharges at `Rv64mc.env`.
* **Why total, not partial.**
  * The total proof `KeccakFT` already holds the skeleton: `Fx`, `MemInv`, `Inv`/`Head`/`Body`/`Inner`, the table and counter lemmas. Its parts are public and reused as they are.
  * `keccak_f`'s callees have proved functional contracts only on the total side: `memcpy`'s `MemcpySpecT` (`CopyPostT`), while `MemcpySpec` is class C; and `memset` (`MemsetSafeT`), while P4 has refuted `MemsetSpec`.
  * A total functional contract gives the windowed partial one for free (`holds_stop_code`), and total callers can use it too.
* **Structure** (`Proof/Hash/KeccakF/`):
  * **`Round`**: `keccakRoundRust` as θ (`thetaR`), ρ and π (`piR`), χ (`chiR`) and ι (`round_eq`, by `rfl`). Explicit 25-lane forms (`thetaR_eq`, `piR_eq`, `chiR_eq`) and the per-lane lemmas `thetaR_lane`, `piR_getD`, `round_getD`.
  * **`Tables`**: the π and ρ tables (`pi_word`, `pi_inj`, `rho_word` by `decide`), and the π loop's rotation by a register (`rot_reg`).
  * **`Defs`**: `stAt ws k` (the state with `k` rounds left), `Lanes` (fifteen lanes in registers, ten in slots at the loop head, read off the code: the entry's loads and the round's last stores agree), `RCAt` (the round constants' copy), and `HeadF`, `InnerF`, `ChiF`, `PostChiF`, `CtxF`. Each extends `KeccakFT`'s invariant.
  * **`R1`, instructions 116 to 399** (θ, the round constant into its slot, `memset`, to the π loop). The run goes through `memset` in one `rv_symT`. `memset`'s frame enters `rv_mem` as two keep hypotheses (`hk1` for the state, `hk2` for the slots below the array). Every θ lane is read back and matched by `thetaR_lane` and an AC `simp`. The round constant read at a symbolic address resolves through `rv_mem` with three disequality hypotheses (`hn1`, `hn2`, `hn3`), which the executor's `neByHyp` uses.
  * **`R2`, the π loop** (`Total.loop` on lanes left). Entry `j` of the array is written at `sp + 0x160 + 8 π j` with `rotl (θ j) (ρ j)`. The ρ word comes from `DataRef.Words.load` and `rho_word`; the store address from `pi_word`; the earlier entries are kept by `pi_inj`.
  * **`R3`, instructions 430 to 751** (χ, ι). The array's 25 entries are rewritten to `piR`'s (`piR_getD`, `pi_piInv`). Every lane, in the head's registers and slots and in the state, is matched by `round_getD` and `stAt_pred`, with `x ^^^ -1 = ~~~x` (`xor_allOnes`) and an AC `simp`.
  * **`R4`**: the back edge with one round fewer left, or the epilogue. At the return the state is `stAt ws 0 = keccakFRust ws`.
  * **`Loop`, `Entry`**: `Total.loop` over the rounds. At entry, `RCAt` comes from `memcpy`'s copied bytes (`rcAt_of_copy`), and the lanes are loaded into `HeadF … 24`.
* **`CtxF` adds two facts to `KeccakFT.Ctx`**: `ws.length = 25` and the state `Owned` at entry. `Owned` is used for the case of `memset`'s frame where a state below `NEXT` could fall in a new allocation (`R1`).
* **Precondition at the call sites** (`sites2.py keccakF`: `Duplex` 52, `Sponge::new` 20, `KeccakHash` 35 and 63, `Layout/Tables` 28).
  * **The state** is in the caller's frame at every site (`x10 = x2 + 0`, `x2 + 0x50`).
  * **`KeccakPreT`** (aligned, window, `OffStack`): the same facts the callers' total proofs already discharge for `KeccakFSafeT`.
  * **`KeccakF.Pre`**: `ws.length = 25` and `WordsAt` are the caller's lanes. `Owned` holds because the state is at or above `keccak_f`'s `sp`.
* **Post users.**
  * `Duplex` (A over the windows-free `KeccakF.spec`; the windowed contract does not give that spec, see Not done).
  * `Sponge::new` (wip), `keccak_hash` (not done), `Layout/Tables` (`keccakFRust` of zero lanes).
* **Ledger.** Row 114: A, Table/HashP8P2 `keccakFW`, from `keccakFT2`. Remaining hypotheses: "env; keccak tables (`Final/EnvFacts` `hk`)".

## Not done

* **`Sponge::new` (213), in progress.** `campaign/wip/Rv64mc/Proof/Transcript/SpongeNewF.lean` is a functional total contract over `SpongeNewT`'s skeleton; `campaign/wip/README.md` gives the state.
  * Done: `rv_autoT` runs to `keccak_f`'s return with every callee's functional total contract, including `wordsF` (`Digest::words` at the bytes in memory) and `KeccakFW.specT`.
  * Left: `keccak_f`'s precondition (lanes 0 to 7 from the two `Digest::words` postconditions through the later frames; lanes 8 to 24 from `memset`'s zero bytes), and the tail (`memcpy` into the slot, then `SpongeAt`).
  * Obstacle: time, not a defect.
* **`Transcript::new` (43).** Blocked on `Sponge::new`. `Proof/Transcript/New.lean` takes the windows-free `SpongeNew.spec`, which a windowed proof does not give. The plan is the same route: a functional total over `TranscriptNewT`, then `holds_stop_code`.
* **`keccak_hash` (122), `Input::digest` (5).** Not started. They are unblocked now: P4's `KeccakHash.specS` and `InputDigestSpecS` (the latter now also asks `sp ≤ a1`), plus `xor_block` and `keccak_f` above. `keccak_hash` has a 527-line total skeleton (`KeccakHashT`); the same route applies.
* **Windows-free `KeccakF.spec`.** I did not prove it, and `Duplex`'s and other windows-free callers' rows still name it. It would need `memcpy`'s and `memset`'s partial contracts, which are class C or false.

## Where to look hardest

* `Defs.Lanes`' register and slot map. It is read off the template (instructions 43 to 115 and 689 to 747). The build checks it on both sides: the entry establishes it and `R3` re-establishes it.
* `R1`'s keep hypotheses `hk1` and `hk2`, the `¬ MayWrite` case analysis against `memset`'s `CopyOut`. Check the stack-below-`sp` case and the allocation case, which uses `CtxF.own` and `MemInv`'s `NEXT` monotonicity.
* `R2.kp` and `hb'`: two array entries at different π indices are different doublewords.
* `XorBlockScratch.pre0`'s disjointness proof. The block `[stackTop - 8, stackTop + 128)` is apart from the state's doublewords from `stackTop + 0x100`.
* The heartbeat bounds above. They are tight to about 1.3 to 2 times the need. A slower host, or a change in the executor's closer, could push them over.
