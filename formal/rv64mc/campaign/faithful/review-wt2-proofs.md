# Review wt2-proofs, round 1: `Sponge::duplex`, `Transcript::sample`, `keccak_hash` at the image, `Hash/Closed.lean`

Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-faithful-wt2`. Commits `f0428e0257` and `3d01abeaea`, read at `d1befeef4f` through `git show`; nothing in the worktree was edited. The head moved to `da83c28e8d` during the review; the two new commits touch only `Shared/Lemmas/Transcript.lean` and the fuzz scripts, none of the files in scope. No `next_scalar` or `grind_check` proof is committed: `ProofF/Transcript/NextScalar/` is untracked, so it was not reviewed.

## Verdict

**The proofs can merge into the faithful branch.** No critical finding. The three image theorems have exactly the frozen contracts as their types, take only environment facts, build against the statements of `d1befeef4f`, and carry their axiom pins. The two major findings are paperwork the campaign's rules require before the merge (the ledger and the defence); neither touches a proof or a statement. Under `WFcommon` section 13 they need no second round.

## What was checked, and how

| check | result |
| --- | --- |
| The in-scope modules are built and current at `d1befeef4f` | `lean-slot.sh lake build --no-build Rv64mcFaithful.ProofF.Hash.Closed Rv64mcFaithful.ProofF.Transcript.SampleImage` gives `All targets up-to-date (5798 jobs)`, rc 0, with no tracked file modified. No warning or linter message from any in-scope module in the replay log (`/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wt2p-nobuild.log`). |
| Statement is the frozen contract | Each image theorem's conclusion is the contract constant itself applied to `env (liftProg GenF.fns) GenF.Idx.… need`: `DuplexC`, `SampleC`, `KeccakH`. Nothing is restated, so the match is definitional. `git diff 3d01abeaea d1befeef4f` on `Shared/Contracts/` leaves the `def`s of `DuplexC` and `SampleC` unchanged (only the module docstring, the `Apart` export and the other contracts moved) and does not touch `Hash.lean`. |
| Hypotheses | `duplex_image`, `sample_image`, `keccakHash_image`: `hdata : KeccakFData env`, `hsl : env.stackLimit.toNat % 8 = 0`, and the stack need's bound. No `variable` in any of the files. |
| Stack needs | `880`, `896`, `1152`, `needNew 0 16 1152 = 1456`: each equals `GenF/Needs.lean`. |
| Hygiene greps | No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `decide +kernel`, `unsafe`, `opaque`; no `linter` option at all; no line over 120 characters; every `set_option` is scoped with `in` to one declaration. |
| Axiom pins | On `duplex_image`, `sample_image`, `keccakHash_image`, the three `Closed` theorems, and `Duplex.total`, `Sample.total`, `KeccakHash.total`: all `[propext, Classical.choice, Quot.sound]`, checked by `#guard_msgs` in the build above. |
| Heartbeats | Every part remeasured with `#count_heartbeats in` under `Elab.async false` in scratch copies (table below). |
| Disassembly | `llvm-objdump -d out/genF.elf` (sha256 equal to `imageF.sha256`), `keccak_hash` at `0x8001ca64`, 665 instructions. |

## Check 1: the image theorems

```lean
theorem duplex_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat}
    (hn : 880 ≤ need) : DuplexC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Sponge.Duplex need
theorem sample_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0) {need : Nat}
    (hn : 896 ≤ need) : SampleC env (liftProg GenF.fns) GenF.Idx.Verifier.Transcript.Transcript.Sample need
theorem keccakHash_image {env : EnvH} (hdata : KeccakFData env) (hsl : env.stackLimit.toNat % 8 = 0)
    {need : Nat} (hn : 1152 ≤ need) : KeccakH env (liftProg GenF.fns) GenF.Idx.Verifier.Hash.KeccakHash need
```

All three pass. The callees are discharged inside the proofs by theorems that themselves take only environment facts: `Mem.Closure.memcpy_image env`, `Mem.Memset.memset_image env 0`, `Mem.Closure.keccakF_closed hdata hsl`, `Runtime.Panics.sliceIndexFail_image env 0`. `DuplexC` says the call never stops; the `slice_index_fail` path in `Duplex.mid` is closed by contradiction from `SpongeAt`'s `Inv` (`nPending ≤ 4`), not by a stop.

## Check 2: `Hash/Closed.lean`

Yes. `Bytecode::new`'s three contracts hold at the image with environment facts only. Every remaining hypothesis, the same five on each of `newContractT_image_c`, `newContract_image_c` and `newContractTH_image_c`:

1. `hae : env.alloc = AllocEnv.image`
2. `htag0 : (0xa0000fc0#64, 0x762d6d766e61656c#64) ∈ env.data`
3. `htag1 : (0xa0000fc8#64, 0x31#64) ∈ env.data`
4. `hdata : KeccakFData env`
5. `hsl : env.stackLimit.toNat % 8 = 0`

`newContractTH_image_c` also quantifies `ws : List Word`, the contract's own argument. No `htop` is needed: `memsetH_image`'s heap-end alignment is discharged inside `newContractT_image_k` by `rw [hae]; decide`. The file is three one-line compositions (`newContractT_image_k` with `keccakHash_image`, then `newContract_of_exact` and `newContractTH_of_exact`), all pre-existing lemmas.

## Check 3: `keccak_hash` reads `data` bytewise

Yes, in the binary and in the proof.

- **Disassembly.** The function has 75 `ld`, every one with base `sp`; no `lw`, `lwu`, `lh` or `lhu`. Of its 138 `lbu`, 136 are through `s3` while it holds the block pointer (17 lanes of 8 bytes, assembled with `slli`/`or`), one is `lbu a0, 0x0(s3)` after `s3` has become `sp + 0x100 + rem` (the pad byte in the frame's buffer), and one is `lbu a4, 0x187(sp)`. The tail's bytes go through `memcpy(sp + 0x100, s2, rem)`. The digest is written with 32 `sb` through `s0`.
- **Proof.** The model faults on an unaligned doubleword access (`WinOk`), and `KeccakH` is proved total with stop `False` from a `Pre` that gives no alignment of `data`, so the kernel has checked the same thing. `Ctx` carries `ReadOk` as stated; `blk_byte` and `data_byte` read the block through `getByte` only; at the `memcpy` call `Tail.tail_ok` discharges `MemcpyGH`'s `ReadOk` from `Ctx.raw` (the doubleword-rounded window, no alignment). The block comments on `BlockA` to `BlockD` ("41 byte loads") agree.

## Check 4: proof techniques

- **Registers at cuts.** `JRegs`, `Fix` and `TRegs` were compared with the disassembly: the fifteen lanes after the loop (`s6, s7, t5, t4, s8, s11, s10, t0, s9, a6, a5, a4, s5, s1, a3`), the three moves before the tail (`s4 = t0`, `s1 = t4`, `s5 = t5`), the six lanes spilled to `sp` to `sp + 0x28`, `s0 = out`, `s2` the full blocks' end, `sp + 0x30` the tail's length. All match. The entry's short path (`n < 136`) reaches `Join` with those registers set by `li`, which `entry_ok` proves.
- **`getMem_setMem` over stated addresses.** Memory is a map keyed by doubleword address, so `getMem_setMem_ne` from an address inequality is sound whatever the alignment; alignment is enforced where the executor loads and stores. The inequalities are discharged by `omega` on `toNat` facts or by `decide` on literal offsets from one base (`getMem_setMem_lane`, `getMem_setMem_off`, `slot_ne`). `data_byte` correctly uses `out`'s 8-alignment to keep a data byte's doubleword outside the 32 bytes of `out`.
- **Loop.** `Permute.loop_ok` uses `Total.loop` with measure `k = q - j` and invariant `Head … (q - k)`; the step calls `ih (k - 1)` with `k - 1 < k` from `j < q`. It decreases.
- **Pitfalls.** No `try rv_closeT`, no blanket `simp` over a register file after a call, no `BitVec.toNat_ofNat` on a literal near `2^64` under `simp` (negative offsets go through `off_toNat` and `slot_toNat` with `rfl` or `decide`).
- **Heartbeats.** Every raise is under 1M, sits at 1.5 times the measured use, and has its reason beside it with no measurement in the comment. Remeasured:

| declaration | commit message | remeasured | limit | ratio |
| --- | --- | --- | --- | --- |
| `KeccakHash.pad_ok` | 466,728 | 466,730 | 700000 | 1.50 |
| `KeccakHash.digest_ok` | 294,028 | 294,036 | 450000 | 1.53 |
| `Duplex.mid` | 265,363 | 265,330 | 400000 | 1.51 |
| `KeccakHash.entry_ok` | 219,089 | 219,092 | 330000 | 1.51 |
| `KeccakHash.blockA` | 210,738 | 210,740 | 320000 | 1.52 |
| `KeccakHash.blockD` | 201,267 | 201,269 | 300000 | 1.49 |
| `KeccakHash.blockC` | 197,490 | 197,492 | 300000 | 1.52 |
| `KeccakHash.blockB` | 197,435 | 197,437 | 300000 | 1.52 |
| `KeccakHash.permute_ok` | 171,628 | 171,639 | default | |
| `KeccakHash.tail_ok` | 170,709 | 170,708 | default | |
| `Sample.total` | 145,384 | 145,384 | default | |
| `Duplex.tail` | 91,875 | 91,875 | default | |
| `Duplex.head` | 56,205 | 56,205 | default | |

## Findings

### Critical

None.

### Major

**R1-1. The ledger does not record the wave's results.** `campaign/faithful/status.md`, last changed in `b61a333554`:

- row 27 `Verifier.Hash.KeccakHash`: contract "`KeccakH` (planned, `waves.md` 2.3)", state `todo`, no theorem;
- rows 28 and 31 (`Sponge.Duplex`, `Transcript.Sample`): state `fuzzed`, no theorem;
- row 143 `Verifier.Bytecode.Bytecode.New`: state `image`, open "`MemcpyGH`, `MemsetH`, `KeccakH`", which `Hash/Closed.lean` now closes.

`WFcommon` sections 7 and 10 make the ledger the list of each image theorem's open hypotheses, and E3 reads the environment facts from it. Fix: set the three T rows to `closed` with `duplex_image`, `sample_image`, `keccakHash_image`, open "env (`KeccakFData`, stack limit 8-aligned)" and their commits; set row 143 to `closed` with `Hash.Closed.newContractT_image_c` and open "env (`hae`, `htag0`, `htag1`, `KeccakFData`, stack limit 8-aligned)"; add the new facts to the note at line 151.

**R1-2. The defence says nothing about the proofs.** `wt2-defence.md` opens "(In progress; the full defence follows the wave…)" and its four sections are all about frozen statements; `grep -i 'duplex_image\|keccakHash_image\|Closed\|heartbeat'` finds nothing. `WFcommon` section 11 asks for every heartbeat raise with its measurement, the legacy lemmas imported, and "Not done". All of that exists, but only in the two commit messages, and it checked out (table above). Fix at the close-out: a "Proofs" section carrying the two commit messages' content, the imported legacy modules, the missing map (R1-5), and `next_scalar` and `grind_check` under "Not done".

### Nit

**R1-3. Two copied helpers.** `Hash/KeccakHash/Defs.lean`:

- `bytesOf` (line 55) is `Spec.Runtime.bytesFrom` (`Rv64mc/Spec/Runtime/Mem.lean:91`) word for word, and that module is already imported through `Shared/Contracts/Mem`. It is used in every cut predicate, so replace it before another track copies the cuts.
- `off_toNat` (line 262) has the statement of `ProofF/Alloc/Deallocate/Walk.lean:153`'s `toNat_add_neg'` (`c.toNat + k = 2 ^ 64 → k ≤ t.toNat → (t + c).toNat = t.toNat - k`), which `WFcommon` section 6 names.

Neither is in `Shared/`, `CoreH` or `Heap` proper, and `Duplex` reuses the legacy `slot_toNat` and `getMem_setMem_off` as intended. A candidate for `Shared/Lemmas/`, not a blocker.

**R1-4. The `Closed` theorems are stated at one need.** They hold at exactly `needNew 0 16 1152`, where the other image theorems of this wave take `{need} (hn : N ≤ need)`, as `WFcommon` section 2 asks. It mirrors the pre-existing `newContractT_image_k`, and `HoldsTH.mono_need` recovers the general form, so a caller loses one line. Either state them for `1456 ≤ need` or leave it to the caller.

**R1-5. No map for `keccak_hash`.** At 665 instructions, section 6 asks for `campaign/faithful/maps/keccak_hash.md` first and section 13 for cut predicates fuzzed with `capture.py --cut`; `campaign/faithful/maps/` does not exist. `Defs.lean`'s docstring is the map (labels 51, 173, 273, 373, 476, 496, 517, 583, 586, 650), and the parts are proved, so the fuzz would add nothing now. Say so in the defence.

**R1-6. Three parts sit close under the default limit with no raise.** `blockB` and `blockC` measure about 197,000 and were raised to 300000; `permute_ok` (171,639) and `tail_ok` (170,708) run at 86% of the default 200000 with none. Within policy today; a toolchain or tactic change of 15% breaks them. Optional.

**R1-7. `waves.md` names the closure `BytecodeNew/Closed.lean`; it landed as `Hash/Closed.lean`.** Line 113 of `waves.md`. Update the plan or note it in the defence.

## Not verified

- That `GenF`'s template for each function is the ELF's code: the review trusted `tmpl_eq` and `wf`, as every image theorem does.
- Whether each `Post` gives its callers what they need: that is the statements' review.
- The untracked `ProofF/Transcript/NextScalar/` work.

## Scratch files

- Disassembly: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wt2p/genF.dis` and `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wt2p/kh.dis`
- Heartbeat copies and logs: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wt2p/hb/`

No process is left running.
