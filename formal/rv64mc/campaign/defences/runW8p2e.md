# Defence: wave 8, track P2e (Merkle root and the transcript's merkle), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2e`. Base `bbe77e9f3`. Head `ec656c432`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `ae6fa386b` feat(formal): the leaves' alignment stated once (ProofAl) and Transcript::merkle's contract over it (Merkle.specAl) (item 1)
* `4fe32de29` feat(formal): MerklePath::root against its contract with the leaf aligned (Root.specAl) (item 2)
* `ec656c432` feat(formal): the leaves' alignment in verify_whir's, verify_stacked_opening's and walk's contracts (statements) (item 4)

Item 3 (`Transcript::merkle` proved) is not done (see Not done).

## Claims common to the batch

* **No existing Lean file changed.** `git diff bbe77e9f3 --name-status` prints `M README.md`, `M notes/status.md` and six added files: `Proof/Merkle/RootP.lean`, `Spec/Transcript/LeafAligned.lean`, `Spec/Transcript/MerkleAl.lean`, `Spec/Walk/ExecutionAl.lean`, `Spec/Whir/StackedOpeningAl.lean`, `Table/MerkleP8P2e.lean`.
* **New contracts are second contracts**, each with a proof that the first implies it (they add a precondition conjunct): `Merkle.specAl_of_specR`, `StackedOpening.whirSpecAl_of_whirSpecR`, `StackedOpening.specAl_of_specR`, `Execution.specAl_of_spec`. `Root.specAl` is P2d's, unchanged.
* **No forbidden constructs.** `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom"` over the six new files prints nothing.
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms` on `Table/MerkleP8P2e.rootAl` and `Proof/Merkle/RootP.ok`.
* **Heartbeats.** One raise: `RootP.loop`, `set_option maxHeartbeats 520000 in`, with its reason as a comment (both sides of a pass, each through `hash_pair`, 32 byte loads and four stores, and both exits, in one run). Measured on a copy with `#count_heartbeats in` in place of the option (`scratchpad/runW8p2e/HB_RootP.lean`, log `HB_RootP.log`): `Used 345145 heartbeats`, margin 1.51x. Everything else at the default (RootT's safety loop needs 800000).
* **Style.** No line over 120 columns and no U+2013 or U+2014 in the new files (`awk 'length > 120'`, `grep -P "[\x{2013}\x{2014}]"`); module docstrings on all six.
* **Evidence, last build after the final edit**, from `formal/rv64mc`:

  ```
  campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.MerkleP8P2e Rv64mc.Spec.Transcript.MerkleAl \
    Rv64mc.Spec.Whir.StackedOpeningAl Rv64mc.Spec.Walk.ExecutionAl
  ```

  gives `Build completed successfully (5274 jobs).` with no warning (the lakefile makes warnings errors; every check also ran through `lean-check.sh`, which passes `-DwarningAsError=true`).

## D1. Where the leaf alignment lives: once, of the decoded proof (`Spec/Transcript/LeafAligned`) (item 1)

* **What.** `LeafAl m a o` (the leaf of the `MerklePath` at `a` is empty or its buffer at a multiple of 8, exactly `Root.PreAl`'s second conjunct), `PhaseAl` (every path of a `Vec<MerklePath>`, by `ArrayAt` at its `vecPtr`), `ProofAl m q pf` (every path of every phase of the `Proof` at `q`), `TranscriptAl m a t := ProofAl m (proofAddr m a) t.proof`. Lemmas: `ProofAl.leaf` (path `k` of phase `j` at the addresses `ProofAt` names), `getMem_live`, `ProofAl.keep` (kept by a call that keeps the heap below `NEXT` and the proof's 48 bytes, given `ProofAt`: every header it reads lies in a `Live` vector), `TranscriptAl.keep` (the same, with the proof reference kept).
* **Why a separate predicate beside `ProofAt` rather than an aligned `PathAt`.** The review (R1-1) suggested an aligned `PathAt`. A variant `PathAt` would need variants of `PhaseAt`, `ProofAt` (a structure), `TranscriptAt` (a structure) and of every keep lemma over them, and every contract that names `TranscriptAt` would have to be restated over the variant. A conjunct `TranscriptAl` (or `ProofAl`) beside the unchanged `TranscriptAt` states the fact once, composes with every existing contract by `∧`, and needs one keep lemma. The obligation is still discharged once, at the decoder.
* **Why the disjunction `leaf = [] ∨ aligned`.** It is `Root.PreAl`'s form, so `ProofAl.leaf` gives `Root.PreAl`'s conjunct directly. At the image the alignment in fact holds unconditionally (below), so the weaker form costs the decoder nothing.
* **Decoder (argued, obligation recorded on `main`'s row 7).** `main`'s template decodes each path inline: step 182 calls `try_allocate_in @verifier_rv64` with `x11 = x22` (the leaf's word count), `x12 = 8` (alignment), `x13 = 8` (size); step 186 loads the result's pointer into `x21`, the copy loop (193 to 197) writes the words, and step 160 stores `x21` at the path's offset 8 (`Layouts.MerklePath.leaf + Layouts.Vec.ptr`), with `x23` (capacity) at 0 and `x22` (length) at 16. `TryAllocRv64Post` gives, on `Ok`, either a `Fresh` block with `ptr % 8 = 0` or, for zero bytes, `ptr = regs .x12 = 8`. Both are multiples of 8, so `ProofAl m (sp + 0xb8) pf` holds at `verify_execution`'s call (step 250, `x13 = sp + 0xb8`). Not proved: `main` is class C with only partial parts.
* **`Merkle.specAl`** (`Spec/Transcript/MerkleAl`): `PreAl := PreR ∧ TranscriptAl m (regs .x11) t`, `specAl`, `specAl_of_specR`. The finding against `Merkle.specR` (review R1-1) is restated in the module docstring: in checked mode the result depends on the roots, which `root` computes from the leaf's bytes, while `PreR` fixes the leaf only through `WordsAt`.
* **Pre of `Merkle.specAl` at its sites** (`sites2.py merkle`: `verify_whir` 351 and 710, transcript `x11 = x18`, `verify_whir`'s `a0`): `PreR` as track P4 argued; `TranscriptAl` from `whirSpecAl`'s `TranscriptAl` at `verify_whir`'s entry (same transcript), carried to the call by `TranscriptAl.keep` across the calls before it (each keeps the heap below `NEXT` and the proof's 48 bytes, as `TranscriptAt` already needs). Argued, `verify_whir` has no partial proof.
* **Post**: unchanged (`Post`, `Out`).

## D2. `MerklePath::root` (119) against `Root.specAl` (item 2)

* **What.** `Proof/Merkle/RootP.lean`, `ok : Root.specAl env p i need` from `HashLeaf.specAl`, `HashPair.specS` and `MemcpySpec`, with `112 + need_callee ≤ need`. `Table/MerkleP8P2e.rootAl (hd) (hnext) (hend)` over `MerkleP8P2d.hashLeafAl`, `MerkleP8P2d.hashPairS` and `RuntimeP8P1.memcpy`.
* **`pairM`: `hash_pair` without ghosts.** `HashPair.specS` quantifies the two digests `l r` before the state, but the loop calls `hash_pair` on two sides (`(cur, sib)` when the bit is clear, `(sib, cur)` when set; template steps 124 to 127 and 24 to 26), from one executor run. `pairM` restates it with `PairPre` (slot, both pointers `Owned`) and `PairPost` (the digest `hashPairRust (readDigest m x11) (readDigest m x12)`, the bytes in memory at entry), proved from `specS` at `l := readDigest m x11`, `r := readDigest m x12` (`readDigest_at`: any 32 non-wrapping bytes are a `DigestAt`). After the call, `readDigest_eq` turns the read bytes back into `climbTo P j` and `P.siblings[j]`.
* **Invariant.** `climbTo P j := (P.siblings.zipIdx.take j).foldl (rootStep P.leafIndex) (hashLeafRust P.leaf)` (`climbTo_zero`, `climbTo_succ`, `climbTo_length : climbTo P P.siblings.length = P.root`). `LInv` at the head (instruction 248): registers (`x9 = q + 32 j`, `x19 = j`, `x20 = n`, `x18 = leafIndex`), `j < n`, `Frame top F m M`, `Static`, the six saved slots, callee-saved registers, `BytesAt M sp (climbTo P j)` and `KeepA env top m M` (every byte off the stack below `top`, off `NEXT`'s bytes and outside `[next m, next M)` as in `m`). `ExitInv` at the copy (262): the same with the digest `d`.
* **How.**
  * `exit_ok`: `rv_sym` through `memcpy` (its precondition closed by the executor); post by `rv_close` (ABI, frame) and by hand: the slot's bytes from `memcpy`'s copy (no-wrap from `DigestSlot`), the keep from `memcpy`'s keep (off the stack below `sp`), `KeepA` and `next M ≤ next m1` (the callee's frame).
  * `loop` (strong induction on `k`, `j + k + 1 = n`): one run `stop [248, 262] through [48, 54]` (the two sides' call setups are backward-jump targets) gives four leaves (two sides by two exits). `hash_pair`'s `Owned` of the sibling from `hql` (siblings below `next m ≤ next M`). The new digest: `repack` (the 32 byte loads and the compiler's `pk` assembly, `HashPairP.left_bytes` after rewriting each `top + c` literal as `(top + c0) + k`) gives `BytesAt` of `hash_pair`'s digest at `sp`; `next_digest` and `shamt` (`(ofNat j &&& 63).toNat = j % 64`) identify it with `climbTo P (j + 1)` on either side. `KeepA` by `keepA_call` (`hash_pair`'s keep) then four `keepA_store`s. The sibling's bytes in `M` by `sib_at` (`KeepA`, the sibling `Live` in `m`, below `heapEnd ≤ nextAddr`). Exit when `ofNat (j+1) = ofNat n` (so `j + 1 = n`, `n < 2^64` from `hql`); back edge otherwise (`k ≠ 0`), `ih (k - 1)`.
  * `ok`: `rv_auto stop [262, 248]` through `hash_leaf` (given its ghost `(ofOpening o).leaf`): `HashLeaf.PreAl`'s length and alignment from `PathAt`'s leaf `VecAt` and `Root.PreAl`'s conjunct, its `WordsAt` and `Live` across the prologue's stores by `rv_close`. `KeepA env top m m1` by six `keepA_store`s from `keepA_refl`, then `keepA_call` with `hash_leaf`'s allocation-aware keep (`hret1_17`). No siblings: `climbTo P 0 = hashLeafRust leaf = P.root`, `exit_ok`. Otherwise `loop` at `j = 0`, `x20` by `RootT.cnt_eq`.
* **Pre of `Root.specAl` at its site** (`Transcript::merkle` 86): `Root.Pre` as P2d argued; the new conjunct is `ProofAl.leaf` of `Merkle.specAl`'s `TranscriptAl` at the path `merkle` passes (argued; `merkle` not proved).
* **Pre of the callees inside `ok`/`loop`**: `HashLeaf.specAl` and `PairPre` are discharged in the proof (above); `MemcpySpec`'s `CopyPre`, `CopyApart` by the executor (slot `Owned` by `top`, source `sp` in the frame).
* **Post users**: `Transcript::merkle` (not proved) compares the digest at its slot (`memcmp`, step 91) and reads its transcript and proof afterwards: `DigestPostA` keeps every byte off the stack, off `NEXT` and off what `root` allocated, which covers merkle's frame (at or above `root`'s `top`) and the proof (below `NEXT` at entry).

## D3. Item 4: the gap reaches 74, 66 and walk (statements only)

* **Answer: yes.** `whirSpecR` (74) calls `Transcript::merkle` with its own transcript (steps 351, 710) and `specR` (66) passes its transcript to `verify_whir` (step 88); both carry the paths only through `TranscriptAt`. In checked mode their result (`StepPost` over the Model) depends on the roots, so both fail on an unaligned nonempty leaf by the same argument. One level up, `walk`'s `Execution.spec` (42, and `verify_execution` 214, whose `Table/Walk.verifyExecution` takes it as hypothesis) carries the proof through `ProofBodyAt`, also without alignment, and `walk` runs with `checked = true` (folded) and reaches `merkle` through `verify_stacked_opening` (step 697).
* **What.** `Spec/Whir/StackedOpeningAl.lean`: `WhirPreAl := WhirPreR ∧ TranscriptAl m (regs .x10) t`, `whirSpecAl`, `PreAl := PreR ∧ TranscriptAl m (regs .x10) t`, `specAl`, with the two implications. `Spec/Walk/ExecutionAl.lean`: `PreAl := Pre ∧ ProofAl m (regs .x13) pf`, `specAl`, `specAl_of_spec`. No proofs of the functions.
* **Pre at the sites** (argued): `whirSpecAl` at `verify_stacked_opening` 88 (`x10 = x19`, its transcript) from `specAl`'s `TranscriptAl` kept by `TranscriptAl.keep`; `specAl` at `walk` 697 (`x10 = sp + 0x98`, the transcript `Transcript::new` built over the proof at `a3`, so `proofAddr = a3`) from `Execution.specAl`'s `ProofAl`; `Execution.specAl` at `main` 250 (`x13 = sp + 0xb8`) by the decoder (D1).
* **Ledger.** Rows 7 (obligation), 42, 66, 74, 78, 214 annotated; 119 moved to A.

## Not done

* **Item 3, `Transcript::merkle` (78) against `Merkle.specAl`.** Not started beyond the statement. Obstacle: size. 148 instructions with four loops (shape check, positions check, roots check with `root` and `memcmp` per path in checked mode, the leaves' copy into a fresh `Vec` of slices after `alloc`), each needing a functional invariant against `Model.TM.merkle` (`paths.all` prefixes, `map leafIndex = queries` prefix, the roots' prefix, the copied slices' `ArrayAt SliceWordsAt`), every failure exit tied to the Model's `none` and the `Err` tag, and the transcript's `opening_offset` store carried through. `Proof/Transcript/MerkleT.lean` (996 lines, safety only, cut at `kept`, `loop1` to `loop4`, `mid_ok`, `coll_ok`, `fin_ok`, `err_ok`) is the template: its cut points and `BaseM`/`keepLow` carry over. The callee contracts it needs exist now: `Root.specAl` (`rootAl`), with `ProofAl.leaf` for its new conjunct; `memcmp`'s, `alloc`'s and `handle_error`'s partial ones. One step to check first: converting `root`'s byte-level `DigestPostA` into word keeps of the transcript and the proof's headers (all 8 bytes of an aligned word kept gives the word kept).
* **The decoder's `ProofAl`** at `main` 250 and the `TranscriptAl` carries at `verify_whir`, `verify_stacked_opening` and `walk`: argued only (D1, D3).

## Where to look hardest

* `LeafAligned.ProofAl`: that `ArrayAt ... (vecPtr ...)` indexes the same objects `ProofAt` does (`PhaseAt` is `LiveVecAt` over `ArrayAt 56 PathAt` at `ptr`, and `VecAt.ptr_eq` says `vecPtr m a = ptr`); `ProofAl.leaf` restates `ProofAl` for path `k` of phase `j`, and `Root.PreAl`'s conjunct is `LeafAl` at the path address `merkle` passes.
* `RootP.pairM`: that reading the digests from memory at entry is sound (it is `specS` at those two lists; `hk`'s post is converted field by field because the whole-structure defeq check timed out).
* `RootP.repack`: the 31 literal rewrites `top + (c0 + k) = (top + c0) + k`, and that the store addresses match `left_bytes`' `sp`, `sp + 8`, `sp + 16`, `sp + 24` (by `BitVec.add_assoc; rfl`).
* `RootP.loop`'s side choice: `next_digest` gives `if bit = 0 then hashPair cur sib else hashPair sib cur`, matched with `PairPost`'s `(readDigest x11, readDigest x12)` on each side by `ite_eq_left_of_eq_true`/`ite_eq_right_of_eq_false` from `hc_1`, and the call numbering differing by path (`hret1_*` or `hret2_*`, handled by `first`).
* `KeepA` vs `DigestPostA` at the exit: the final keep's allocation exclusion uses `next m'` (final) while `KeepA` uses `next M` at the copy; `memcpy`'s frame gives `next M ≤ next m'`.
* D1's decoder argument (alignment `8` at step 182, `ptr = 8` for an empty leaf) and D3's claim that `walk`'s checked mode reaches the roots' comparison.

## Coordinator note (merge)

Review R1-1: walk's `Execution.spec` is not shown false. Its post is conditional on an `Ok` return, and an unaligned leaf traps at `ext_row`'s first load before any `Ok`. The merge rewords rows 42 and 214 and `ExecutionAl`'s docstring: `spec` does not follow from the aligned callee contracts, whether it is false is open, and the aligned route proves `specAl`. 74, 66 and 78 remain false, since their posts decide the result exactly. R1-2: row 7 cites the `sd` trap.
