# Defence: wave 8, track B2b (MainSpecB: Keccak), batch 2

- Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-boolb-b2b2`.
- Base `1ac99b2ac`. Head `7df11f44c`.
- Commits:
  - `ebacdcc31` feat(formal): rv64mc's next_scalars returns count elements on Ok, with no abort
  - `5b624aec4` feat(formal): rv64mc's keccak::open loop nest with no abort
  - `7df11f44c` docs(formal): rv64mc README for the keccak::open loop nest

Paths are relative to `formal/rv64mc/`.

## Summary

Item 1 of the brief is done: `Transcript::next_scalars` has a second no-abort contract whose `Ok` vector has exactly `count` elements (`NextScalarsEB.specE`, `LenEq`), at the image (`Table/BoolB2b2.nextScalarsE`, `nextScalarsWE` with its heap use `nsBudget`). It needed three more second contracts below it, because the loop-count route alone is not enough (D1). Item 2 (`Keccak::open` 139) is half done: its loop nest with no abort (`Proof/Keccak/OpenB/Loop.outerB`, both bounds checks refuted), not its head nor its `total`. Item 3 (`verify_layer` 138) is not started (see "Not done").

| idx | function | proof | `Table` |
| --- | --- | --- | --- |
| 111 | `Transcript::next` | `Proof/Transcript/NextErrB.totalE` (`specE`: `NextSafeT.specT` and `ErrTwo`) | `BoolB2b2.nextE` |
| 109 | `Transcript::next_scalar` | `Proof/Transcript/NextScalarEB.totalE` (`specE`: `NextScalarB.specB` and `ErrTwo`) | `BoolB2b2.nextScalarE` |
| 212 | `next_scalars`' iterator | `Proof/Transcript/ScalarsIterEB.totalE` (`specE`: `PreE` to `PostE`, `IterEnd`) | `BoolB2b2.scalarsIterE`, `scalarsIterWE` |
| 44 | `Transcript::next_scalars` | `Proof/Transcript/NextScalarsEB.totalE` (`specE`: `NextScalarsB.PreB` to `PostE`, `LenEq`) | `BoolB2b2.nextScalarsE`, `nextScalarsWE` |

No existing statement or proof changed: `git diff 1ac99b2ac..HEAD --stat` lists five new proof files, one new `Table` file, `README.md` (the `Proof/` bullet, the `Table/` list) and `notes/total-status.md` (four appended rows of "No-abort contracts", and the obligation at line 153 updated: exactly `count` is now proved).

## Decisions

### D1. The loop count alone does not give `len = count`: the error word is needed

- **What.** The plan (batch 1's defence) said `NextScalarsB`'s loop already counts the pushes (`len + left = count`). That is true at the element's store, but the loop exits at the iterator's first `None`, and the iterator returns `None` in two cases: the range exhausted (`left = 0`, so `len = count`), or `next_scalar` returned `Err`, which the `GenericShunt` stores in the residual. The exit (`fin_ok`) then reads the residual's first word: `-1` (`Ok`'s niche, stored by the prologue) gives `Ok` of the vector, anything else `Err`. So `len = count` on `Ok` needs: the error word stored in the residual is never `-1`.
- **Why it holds of the binary.** `next_scalar`'s only error is `next`'s `StreamExhausted` (`transcript.rs:154-157`), whose discriminant `2` `next` stores after the tag `1` (`Gen/Tmpl/Verifier/Transcript/Transcript/Next.lean`, steps 14 to 17: `x12 = 1`, `x13 = 2`, stored at `a0`, `a0 + 8`). `next_scalar` copies `next`'s two words into its slot on the tag `1` (steps 11 to 16, 24 to 26 of its template: `x10 = 1`, `x9`, `x18` from `sp + 8`, `sp + 16`). The iterator copies the slot's word at `+ 8` into the residual on the tag `1` (steps 16 to 23: `x12 = [sp + 8]` to `[x9]`). None of the existing total contracts says anything about these words (`NextSafeT.PostT`, `NextScalarT.PostT` are about the transcript only).
- **Claims.** Four second contracts, each the existing one with one more postcondition conjunct:
  - `NextErrB.ErrTwo regs m' := m'[a0] ≠ 0 → m'[a0 + 8] = 2`, for `next` (`err` walks `next` from `NextSafeT.PreS`, as `NextSafeT.safe`; `totalE` is `HoldsT.and_post` of `NextSafeT.total` and `err`, the stop of `err` lifted by `mono_stop`).
  - `NextScalarEB`: `ErrTwo` of `next_scalar`'s slot; the state after `next`'s return carries `next`'s error word (`TailInvE := NextScalarB.TailInvB ∧ (M[sp] ≠ 0 → M[sp + 8] = 2)`).
  - `ScalarsIterEB.IterEnd regs m m' := m'[a0] = 0 → end ≤ start (at entry) ∨ m'[residual] = 2`. The exhausted branch (`NoneInvE`) carries the comparison (`end ≤ start`, from the branch fact the total proof cleared), the error branch the word `2` from `TailInvE`.
  - `NextScalarsEB.LenEq regs m' := m'[a0] ≠ -1 → m'[a0 + 16] = count`. The exit's invariant (`FinInvE := FinInvB ∧ (x19 = count ∨ M[sp + 8] = 2)`) is established at both `None` exits (`first_okE`: `start = 0`, so `end ≤ 0` gives `count = 0 = x19`; `loopE`: `Shunt`'s `start + left = count` and `LInvB`'s `x19 + left = count` with `end = count ≤ start` give `left = 0`), and consumed in `fin_okE`, where the `Ok` branch's fact `M[sp + 8] = -1` excludes `2`.
- **Evidence.** `campaign/scripts/lean-check.sh` on each file: `NextErrB` `6.83 s`, `NextScalarEB` `~12 s`, `ScalarsIterEB` `26.32 s, peak 4947940 KB`, `NextScalarsEB` `52.03 s, peak 5543864 KB`, `Table/BoolB2b2` `2.3 s`, all with no message.

### D2. The iterator's second contract asks the slot apart from the residual (`ScalarsIterEB.PreE`)

- **What.** `PreE := ScalarsIterB.PreB ∧ Apart a0 24 residual 16`.
- **Why.** `ScalarsIterT.PreT` does not separate the result's slot from the residual. On the error branch the code stores the error into the residual and then `0` into the slot; if the two overlapped, the residual's first word would be `0`, not `2`, and `IterEnd` would be false. The conjunct is needed, not a convenience.
- **Claims.** It is discharged at both call sites inside `next_scalars` (template steps 28 and 64; the residual is `sp + 0x8`, the slot at the first call `sp + 0x50`, `CallInv`'s `x10 = top - 112`, and at the loop's call another word of the frame above `sp + 0x18`) by `rv_symT` from the frame offsets, with no script (the executor's `omega` closes `Apart` of two frame ranges; a wrong offset would leave the iterator's precondition unproved and the call unexecuted). The iterator has no other caller: `sites2.py` lists `GenericShuntMapRangeUsizH358d5da0` (function 171) as a different template.

### D3. A continuation takes the new conjunct apart (`NextScalarEB.tail_okE`, `mid_okE`)

- **What.** `tail_okE` and `mid_okE` take `hk : ∀ r' m', HoldsT.post env (NextScalarB.PostKB env) .. → ErrTwo regs m' → Total ..` instead of a continuation over `PostKB ∧ ErrTwo`, and apply it by hand (`refine hk _ _ ?qq ?ee`); `keptE` converts.
- **Why.** With `PostKE := PostKB ∧ ErrTwo` in the continuation, `rv_symT` tried to close the whole postcondition at the return, failed on `ErrTwo`, and the declaration then failed in the kernel (`(kernel) unknown constant 'Rv64mc.Proof.Transcript.NextScalarEB.tail_okE._proof_1_68'`): a proof the executor abstracted in its failed attempt was reused by a later goal (the `Static` goal's `rv_closeT`, found by bisection, then another goal once `Static` was proved by hand) after the attempt was rolled back. Taking `ErrTwo` out of the continuation keeps the executor from attempting it. In `ScalarsIterEB` and `NextScalarsEB` the flat conjunction (`PostKE := PostK ∧ tag ∧ IterEnd`, `PostK ∧ tag ∧ LenEq`) is split by the executor into separate goals and did not hit this, so they keep the continuation's form.
- **Claims.** A tooling pitfall, not a soundness question: the files build with `lake build` and the axioms are pinned.

### D4. Copies of the existing proofs, and their heartbeats

- **What.** `tail_okE`, `mid_okE`, `keptE` are `NextScalarB`'s; `tailE`, `midE`, `none_okE`, `keptE` `ScalarsIterB`'s; `fin_okE`, `loopE`, `first_okE`, `keptE`, `totalE` `NextScalarsB`'s (the element's store `NextScalarsB.store_ok` is reused, since its invariants do not change). The diffs: the extra hypothesis threaded, the executor's hypothesis indices after a call whose postcondition gained a conjunct (`hret1_32` is `IterEnd`, so the next and code facts move to `hret1_33`, `hret1_34`), and the new goals.
- **Claims.** The raised heartbeats are the copied ones with their reasons, unchanged: `ScalarsIterEB.tailE` `600000` (as `ScalarsIterB.tail`), `NextScalarsEB.loopE` `800000` and `first_okE` `400000` (as `NextScalarsB.loop`, `first_ok`). No new raise.

### D5. `keccak::open`'s loop nest with no abort (`OpenB/Loop`)

- **What.** `p210B`, `p238B`, `p250B`, `p262B`, `p284B`, `p288B`, `innerB`, `p314B`, `middleB`, `outerB`: `OpenT.Loop`'s and `OpenT.Inner`'s parts with the stop `False`, each invariant the `OpenT` one and two more conjuncts: `FW top regs M` (frame words: `first` at `sp + 0x60` equal to `a5`, `first + count ≤ 2`, `count ≤` the segments' length at `sp + 0x50`, the claim's weights' length at `sp + 0x58` equal to `1600`) and `LW regs s r d R` (`x9 = 25 (first + s)`, `64 x8 + r = 1600 + 64 d`, `64 ≤ x22`), `d = 1` after the lane counter's increment (step 134) and `0` before.
- **Why.** The two aborts of the nest: step 106 (`segments[segment]`, `panic_bounds_check` at 204) and step 124 (`slots[25 (first + segment) + lane]`, 201). `OpenT`'s invariants do not track the lane counter `x8`, the slot base `x9` nor `first`, so the nest cannot be reused: its parts are copied with the conjuncts threaded. `slot_lt` gives `(x8 + x9).toNat < 64` from `LW` (`r ≠ 0` and `64 lane + r = 1600` give `lane ≤ 24`; `s < count`, `first + count ≤ 2` give `first + s ≤ 1`). In `p210B` and `p238B` the abort branch is closed by the executor's own `omega` once `count ≤ segLen` (resp. `slot_lt`, `64 ≤ x22`) is in the context, with no script. `LW`'s `r` stays a multiple of `64`, so the next lane's `r - min r 64 = r - 64` keeps it (`p314B`).
- **Claims.** `FW` is kept across `E::mul` and the row's stores by `fw_keep` (its words, `top - 1200`, `- 1208`, `- 1216`, are outside the row `[top - 1128, top - 104)`), `LW` by the callee-saved `x8`, `x9`, `x22`. The parts' continuations are the `B` ones; nothing of `OpenT` changed.
- **Evidence.** `campaign/scripts/lean-check.sh Rv64mc/Proof/Keccak/OpenB/Loop.lean 600` -> no message; `lake build Rv64mc.Proof.Keccak.OpenB.Loop` -> `Build completed successfully`.

## New `Pre` conjuncts: which call-site fact discharges each

- `NextErrB.specE`, `NextScalarEB.specE`, `NextScalarsEB.specE`: no new conjunct (the existing `NextSafeT.PreT`, `NextScalarB.PreB`, `NextScalarsB.PreB`), so every site that discharges the existing contract discharges these.
- `ScalarsIterEB.PreE`'s `Apart` (D2): the two sites in `next_scalars`, by the frame offsets.

## New `Post` conjuncts: which caller uses each

- `ErrTwo` of `next`: `next_scalar` (`NextScalarEB.mid_okE`, into `TailInvE`).
- `ErrTwo` of `next_scalar`: the iterator (`ScalarsIterEB.midE`, into `TailInvE`, used on the error branch of `tailE`).
- `IterEnd`: `next_scalars` (`NextScalarsEB.loopE`, `first_okE`, into `FinInvE`).
- `LenEq`: owed to the three sites batch 1 named, all in this track's later items: `verify_layer`'s `product = next_scalars(47)` (`ESumRangeB.Room` asks `47 ≤ product.len()`) and `t = next_scalars(3)` (`t[0..2]` bounds-checked), and `verify_keccak`'s `slices = next_scalars(64)` (`dot` asserts `64 = 64`). Each reads `nextScalarsWE`'s `PostE.2` after the `Err` check.

## Evidence (final)

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Transcript.NextErrB Rv64mc.Proof.Transcript.NextScalarEB Rv64mc.Proof.Transcript.ScalarsIterEB Rv64mc.Proof.Transcript.NextScalarsEB Rv64mc.Table.BoolB2b2 Rv64mc.Proof.Keccak.OpenB.Loop
-> rc=0, Build completed successfully (5676 jobs).
```

No warning from these modules (the only warnings in the log are the pre-existing `Proof/Field/Reverse.lean` module-system note). `grep -n "sorry\|admit\|native_decide\|bv_decide\|trace_state"` over the new files: empty. No line over 120 characters (Python `len`), no em-dash or en-dash. Every `Table` theorem and every `totalE` carries `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`.

## Not done

- **`Keccak::open` 139: the head and `total`** (obstacle: budget; the loop nest is done, D5). What remains, all copies of `OpenT.Head`/`Loop` parts with conjuncts threaded, since every part's continuation must carry them:
  - `PreB = OpenT.PreT ∧ Ground none ∧ StreamPlaced ∧ a3 = 12` (depth: the inlined ladder at steps 22 to 44 gives `slot_bits = 6` exactly for `8 < depth ≤ 12`) `∧ 4 ≤ a2` (log_steps; step 64 computes `log_steps - 4` and checks it against the point's length, `slice_index_fail` at 198) `∧ point.len = a2 - 3` (the claim's `0x28`) `∧ weights.len = 1600` (`0x40`) `∧ a5 + a6 ≤ 2` (`first + count`) `∧` the point's buffer `Placed` `∧ Fits opBudget`, `opBudget = feoBudget 6 + scBudget (n = 6, count 3) + eqBudget 1 + eqBudget 6`.
  - The head parts `p90B` (`from_elem` through `FromElemOptB` with its heap use, the element `None` on the stack), `p98B` (`sumcheck` through `sumcheckW`: `Ground none`, `StreamPlaced` across `from_elem` by the frame, `x14 = 3 ≥ 2`, `Fits`; its post gives the slot's length `x16 = 6` and `Ground none` unless `Err`), `p126B` (the slice check refuted by `point.len = log_steps - 3 ≥ log_steps - 4`), `p136B`, `p158B` (`eq_kernel` through its `...W` contract: lengths `2^1 = 2` and `2^6 = 64`; `Fits` from the running bound `NEXT ≤ NEXT₀ + Σ` of the earlier budgets), `p172B` (`memset`), `p182B`, `p194B` (producing `OInvB`: `FW` from the prologue's store of `a5` at `sp + 0x60`, kept like `CntW`, and the segments' length `2 ≥ count`, the slots' `x22 = 64`). Each `S*` invariant gains `FirstW`, the running `NEXT` bound, the ground tag and `StreamPlaced`.
  - `PostB = OpenT.PostT ∧ (Ok → Ground none ∧ the slot's length 6)`, what `verify_keccak` reads.
- **`verify_layer` 138** (obstacle: budget; not started). Batch 1's plan stands, with `LenEq` now available for `product = next_scalars(47)` and `t = next_scalars(3)` (`nextScalarsWE`).
- **`verify_keccak` 60**: not in this batch's list.

## Where to look hardest

1. D1's chain: that `ErrTwo`'s `2` is the word the code stores (the `next` template's steps 14 to 17), and that `FinInvE`'s disjunction is established at both `None` exits from `IterEnd` with the right frame words (`top - 104` start, `top - 96` end, `top - 88` the residual's address `top - 184`; at the first call the shunt at `top - 168`).
2. D2: that `Apart slot residual` is needed (the store order on the error branch) and discharged at both sites.
3. D3: the curried continuation in `NextScalarEB`, and that `keptE` converts it faithfully.
4. D5: `slot_lt`'s arithmetic, and that `p210B`/`p238B` leave no abort branch (the executor closed them; a remaining one would be an unsolved goal).
