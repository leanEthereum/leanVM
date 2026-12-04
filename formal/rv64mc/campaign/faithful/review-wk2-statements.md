# Review of wave K2's frozen statements (statements only), round 1

- **Reviewed:** `formal/rv64mc-faithful-wk2` at `94a103d2f0` (commits `db8a8eb7a7`, `c1650b2ced`, `a1f2b1c7a3`, `94a103d2f0`; the merge `16fc9dba94` skipped), read from a `git archive` of `94a103d2f0`. The worktree `leanVM-t13` was not edited and nothing was built in it. Untracked proof files there (another agent's phase 2) were not reviewed.
- **Verdict: not fit to build on.** `OpenC` and `VerifyLayerC` are false on inputs their `Pre` admits (C1, C2, C3, C4), eight cut predicates or part goals are false at their program counters (C5 to C9), and three callee drafts are not what their owners state and are false where the owners' are true (C1, M1). Every fix is small and free at `verify_keccak`'s real call sites, but most change a frozen statement, so parts proved against the current text are at risk. Parts that survive unchanged are listed in the tables below.

## How it was checked

- **Code:** each cut walked against the template listings (`scratchpad/run-wk1/maps/open.t`, `vl.t`; label `N` is `Llabel N`), cross-checked with `out/genF.elf` (sha256 `8174ecc2...`, the same file as on the faithful branch). For `verify_layer`, a backward liveness pass over the 1,850 instructions (`wk2s/forkV/live.py`) compared with each cut's pinned registers and slots.
- **Kernel checks** (elaborated against the worktree's oleans, read-only, rc 0, standard axioms only):
  - `wk2s/cex/Cex.lean`: `vlPost_at_absorb_panic`, `openPost_at_absorb_panic` (C1), `transcript_inside_claim_block` (C3), `proof_inside_result_slot` (C4).
  - `wk2s/forkV/Cex.lean`: what `C1267`, `C1487`, `C1497`, `C1508`, `C549`, `C1561`, `C1589` and `Heap` literally assert (C6 to C8, C3).
  - The kernel checks cover the predicate level. That the code behaves as described at each label rests on the listing, quoted with each finding.
- **Owners' statements:** T at `d1befeef4f` (the `wt2` head `255c1f1cbf` differs only in fuzz files), F at `8ca6e5701f`, `wf2` (`5c46d990e1`) and `wf3` (`d76389af93`), W at `formal/rv64mc-faithful-ww1`; `def` texts compared after whitespace normalisation.
- **Fuzz:** the three `k2_*.py` contracts and their logs read against the Lean.
- Scratch material: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wk2s/`. Nothing is left running.

## Answers to the brief's questions

| question | answer |
| --- | --- |
| Faithful to `crates/verifier` and the Model? | The Model shapes and their order are right (`verifyLayerRust`, `openRust`, `openRow` prefixes). The inlined `segments()` and `slot_bits` agree with the Model for every `depth ≤ 24`, `depth = 0` included. Not faithful at the two panics of C1 and C2. |
| Two-sided, exact stop? | Two-sided in form. The stop is not exact: both contracts claim `HeapStop` only, and the code also stops at `absorb`'s assertion (C1) and, for `verify_layer`, at `dot`'s length assertion (C2). |
| `0 < depth ≤ 24`, `16 ≤ |mu|`, stack result slot (K1 R1-7)? | Yes. `VlArgs` has `step < depth ≤ 24` (so `0 < depth`), `|mu| = 16`, and the slot on the caller's stack. `OpenPre` has `depth ≤ 24` and the stack slot; `open` needs no `0 < depth` (checked: `slot_bits` matches the Model at `depth = 0`). |
| Do they chain? `TrHomeH`, the cuts' proof blocks? | Partly. `VlPost` keeps `proofAddrH`, `TrHomeH live'` and the result's alignment; `OpenPost` keeps `proofAddrH` but not `TrHomeH live'` (derivable, N3). `TrHomeH` is too permissive (C3, C4). Moving the cuts' `TrLiveH` to the entry's live set is right, but it needs a lemma that is not shipped (M3). |
| Each cut true at its pc? | No: C5 to C9. |
| Parts compose? | `total_of_parts` and `lanes_of_parts` are proved in the commit, no `sorry`, axioms pinned; exits match entries and measures decrease. The composition is sound but several goals it takes are unprovable. |
| Cuts fuzzed with `capture.py --cut` on all 12 fixtures? | Yes in count: 36 word files (the 12 fixtures, honest, flipped and truncated) each with one random flip, 72 runs. But the Python cuts skip exactly the conjuncts that are false, five `verify_layer` error cuts and `open`'s `Err` cut are never visited, and the unchecked-transcript path has 0 visits (N1). "47 cuts" is 44 Lean cuts plus 3 Python-only record points. |
| Callee drafts verbatim? | The copies of F's and W's are. The five drafts are not the owners' statements, which now exist (M1). |

## Critical

### C1. `absorb`'s panic is not excluded: `OpenC`, `VerifyLayerC`, and the drafts `GrindCheckC`, `NextScalarsC`, `SumcheckC` are false

- **Where.** `Pending.lean` (the three drafts), `Open/Defs.lean`, `VerifyLayer/Defs.lean`.
- **Issue.** `next_scalar` and `grind_check` panic (`a0 = 2`) where a scalar is left in the stream and the sponge holds a ground challenge (`assert!(self.ground.is_none())`). There the Model is `none`. T's reviewed statements say so: `GrindCheckC` has `Stop := r' .x10 = 2 ∧ grindFail …`, and `NextScalarsC`, `SumcheckC` are `ContractXTH` with `Fail := nextScalarsFail`, `sumcheckFail`. K2's drafts are `HoldsTH` with no stop and `ContractTH` (stop `HeapStop` only), and their `none` case demands a returned `Err`. No K2 statement constrains `t.sponge.ground` (`grep ground` finds nothing in `Pending`, either `Defs` or either `Cuts`).
- **Counter-state.** `t.sponge.ground = some _`, a scalar left, room in the heap. `verify_layer`'s first act is `next_scalars(47)`, `open`'s is `sumcheck`: the machine stops with `a0 = 2` with `Room`, which `ContractTH` forbids.
- **Kernel-checked.** `vlPost_at_absorb_panic`: under T's `nextScalarFail t`, `VlPost` is exactly "the slot holds `Err` and `live' = live`", a return. `openPost_at_absorb_panic`: the same for `OpenPost` at `depth = 12`.
- **Fuzz.** Blind to it: the Python `stop` is `stop_exact(…, False)` and no fixture absorbs with a ground challenge waiting.
- **Fix.** Either adopt T's exact-stop shapes (`ContractXTH`, with `Fail` the Model's failure by panic), or add `t.sponge.ground = none` to `OpenPre` and `VlPre`, with the same fact about `t'` in the `some` posts so that calls chain, and derive `¬ Fail` at each callee site from `absorb_some_ground_none`. The second is simpler if K3 can supply it at both entries; check that against `verify_keccak`'s code (it samples before the first `verify_layer`, so a ground challenge may be waiting unless an absorb or grind comes between).

### C2. `VerifyLayerC` is false where `weights.length` is not a multiple of 64

- **Where.** `VlArgs`: `64 ≤ c.weights.length`.
- **Issue.** Closure 3 (label 1350) is `weights.chunks(64).zip(&eq_lane).map(|(lane, &e)| e * dot(&eq_z, lane))`; a short last chunk hits `dot`'s `assert_eq!`. K1's own contract says it: `SumLocalStop := r' .x10 = 2 ∧ Model.atLocalRust ws zs ls = none`. With `|weights| = 100`, a checked transcript and a passing product check, the code stops with `a0 = 2` with room, where the Model is `none` and `VlPost` demands a returned `Err`. `C1351` asserts `atLocalRust … = some al`, which `GAA` cannot establish.
- **Why missed.** The map's section 6 does not list this panic; every fixture has 1,600 weights.
- **Fix.** `c.weights.length = 1600` (`KeccakSized`, the legacy `FnTP`), true at every `verify_keccak` site.

### C3. The transcript may lie inside a block in use, a claim block included

- **Where.** `TrHomeH` (`Pending.lean`), `VlPre`, every `verify_layer` cut's `Heap`.
- **Issue.** `TrHomeH` puts the transcript's 360 bytes "on the caller's stack or inside a block in use".
  - Every cut's `Heap` says `∀ b ∈ V.live, ∀ a, b.Mem a.toNat → M.getMem a = V.m.getMem a`. After `next_scalars(47)` writes the sponge this is false for a transcript in a block, so every cut from `C74` on is false there and `GA` is unprovable.
  - `VlPre` has no `∀ b ∈ cbs, ApartB (regs .x11) Transcript.byteSize b` (`OpenPre` has). With the transcript inside the claim's `weights` block, `iota` reads sponge bytes: the contract itself is false. `StableAt` and the `Apart`s cover only the claim's 88-byte header.
- **Kernel-checked.** `transcript_inside_claim_block`: `HdrAtN live [] sp a 360`, the claim's blocks in use and 8-aligned, and the transcript not `ApartB` from one of them, all at once. `heap_forbids_transcript_in_block` (`forkV`).
- **Fix.** Put the transcript on the caller's stack in `VlPre` and `OpenPre` (every fixture call reports "t caller stack"; it is a local of `verify_execution`). If the heap case must stay, add apartness from `cbs` to `VlPre` and exempt `TrOut` in `Heap`.

### C4. The result slot is not apart from the `Proof`'s 48 bytes

- **Where.** `Pending.SlotArg`, `OpenPre`, `VlPre`.
- **Issue.** The slot is kept apart from the transcript only. `TrHomeH` lets the `Proof` struct sit on the caller's stack, where the slot is. With the `Proof` inside the slot, `open`'s labels 1816 to 1827 and `verify_layer`'s 1645 to 1655 (and `linear_transpose` at `res + 0x30`) overwrite it; `Out` permits the write and the post's `TranscriptAtH` fails. T's `TranscSlotPre` has this conjunct, and slot apart from every proof block.
- **Kernel-checked.** `proof_inside_result_slot`.
- **Fix.** Add `Apart slot n (proofAddrH m a) Proof.byteSize` to `SlotArg`, `OpenPre` and `VlPre`.

### C5. `open`: `FillAt` and `FillGoal` are false at `k = slotBits - 1`

- **Code.** `63: x11 = x27 + 24 sb - 0x18`, `65: store [x10] 0`, `66: x10 += 0x18`, `67: ne x10 x11 → 65`, `68: store [x10] 0`. The head is reached with `k ≤ sb - 2`; label 68 writes the last tag.
- **Lean.** `FillAt` has `k < X.sb` with `x10 = x27 + 24 k`, `x11 = x27 + 24 (sb - 1)`. At `k = sb - 1` it is satisfiable; the code stores, steps past `x11` and loops, and the only continuation is `FillAt X sb`, which is false. `FillGoal` quantifies over all `k`.
- **Corroboration.** The log has 5 visits per call at `sb = 6`.
- **Fix.** `k + 1 < X.sb`, in Lean and Python.

### C6. `open`: `InnerAt` and `LatchAt` misstate slot `0x168`; `LaneGoal` is false for a short last chunk

- **Code.** `398: store sp+0x270 x15`, `712: load x11 sp+0x270`, `713: store sp+0x168 x11`, and `LaneAt` pins `x15` to the chunk's end. So `0x168` is `P + 1024 lane + 16 |chunk|`.
- **Lean.** `M.getMem (X.at_ 0x168) = M.getMem (X.at_ 0x70) + 1024 (lane + 1)`: true only for a 64-element chunk. `OpenPre` allows any `|weights| ≤ 1600`.
- **Why missed.** Fixtures have 1,600 weights; the Python cuts never read `0x168`.
- **Fix.** `c.weights.length % 64 = 0` (or `= 1600`) in `OpenPre`, or state the slot as the chunk's end.

### C7. `verify_layer`: `C1267` reads registers before they are loaded

- **Code.** `1266: call sumcheck`, `1267: load x23 sp+0x2b0`, `1268: load x24 sp+0x2b8`, `1269: load x25 sp+0x2c0`.
- **Lean.** `C1267`, used at pc 2534 by `GZ1` and `GAA`, states `r .x23 ≠ -1`, `EBuf M (r .x24) (r .x23).toNat point bPt`, `r .x25 = point.length`, and `r .x23 = -1` on `none`. At 1267 those registers hold older values, so `GZ1` is unprovable.
- **Why missed.** Python's `cut_sumcheck1` reads the slots.
- **Fix.** State the three facts on the slots `0x2b0`, `0x2b8`, `0x2c0`, or cut at 1270.

### C8. `verify_layer`: the forwarded-`Err` cuts `C1487`, `C1497`, `C1508` are false and insufficient

- **Code.** `1487: load x10 sp+0x48`, `1488: store [x10] x22`, `1489: store [x10+8] x24` (likewise 1497, 1508).
- **Lean.** Each carries `ErrSt`, hence `M.getMem V.res = -1`, before the store; none pins `M[sp + 0x48] = V.res`, which the first instruction reads. `GE1b`, `GE1c`, `GE1d` are unprovable.
- **Why missed.** These are among the five cuts the fixtures never reach; the commit message says they "rest on the code walk".
- **Fix.** Drop the tag conjunct there and pin slot `0x48`.

### C9. `verify_layer`: the unchecked-transcript path breaks `C549`, `C1561`, `C1589`, `C1658`

`VlPre` quantifies over every `t`, `t.checked = false` included (`replay_unchecked`).

- `C549` pins `M[sp + 0x1f8] = step`; the store is `32`, after `31: Lcond … 549`. `GA`'s exit to `C549` is unprovable.
- `C1561` (`Ladder 0`) pins `M[sp + 0x50] = pcap` and `x22 = M[sp + 0x58]`; on 31 → 549 → `grind_check` `Err` → 557 → 1561 neither slot is written (stores at 36 and 45). `GU` is unprovable.
- `C1589` and `C1658` carry `Bufs`, which pins `M[sp + 0x128]`; the store is `1332`, after `1331: Lcond … 1587`. `GAA`'s unchecked exit is unprovable.
- All three slots are dead on those paths. The fixtures have 0 visits there.
- **Fix.** Drop the dead conjuncts (move `0x128` from `Bufs` to `C1351` and `C1444`).

## Major

### M1. The callee drafts are not the owners' statements

T and F have since stated every contract the docstring calls "not yet stated by their owners". A swap at the merge breaks K2's call sites as follows.

| K2 definition | owner | verdict | difference |
| --- | --- | --- | --- |
| `Callees.ClmulC`, `EListAtH`, `ESliceH`, `DotPost`, `DotStop`, `DotC` | F | identical at all three F refs | none (K1's R1-1 is fixed) |
| `Pending.EMulC`, `PolyEvalC` | F | identical | none |
| `Callees.MemsetGH` | T | identical | none |
| `Pending.DuplexC` | W, T | identical to W's; T's differs by an `open` only | none |
| `DigestAtH`, `PathAtH`, `PhaseAtH` | T | different | K2 adds `a % 8 = 0` to the digest |
| `ProofAtBH`, `TranscriptAtBH`, `TranscriptAtH` | T `ProofAtH`, `TranscriptAtH env M a t bs` | different | T has `bs.Nodup` and `InHeapB`; K2 has neither `Nodup`, adds apartness of the blocks from the `Proof`, and hides `bs` |
| `TrArg` | T `TranscPre` | reworded | same content |
| `TrHomeH`, `OffFreeH` | T `OffFree` | different | K2 adds alignment, has no `n = 0` case; implies T's away from C3 |
| `SlotArg` | T `TranscSlotPre` | weaker | no slot apart from the `Proof` (C4) or from the proof's blocks |
| `SampleC` | T | derivable | T's is over the sponge only; one bridge lemma |
| `GrindCheckC` | T | false as drafted | no stop (C1); `Out` smaller |
| `NextScalarsC` | T | false as drafted | C1; `Pre` weaker; `Out` smaller; `FreshH`. `collectP n ≤ nsD n`, so peak and drift are safe |
| `SumcheckC` | T (`Shared/Contracts/Sumcheck.lean`) | false as drafted | C1; T also asks the equalities apart from the transcript; `sumcheckP ≤ scP` |
| `EqKernelC` | F at `wf3` | different | F asks `SlotH`, `KeptH` and slot apart from the point (the header is stored before the point is read); K2 asks none of the last and admits a static slot. `ekP`, `ekD` equal F's; K2's `< 59` is stronger than F's `< 64` |
| `FreshH` | T, F | stronger | `live' = bufs ++ live` where the owners give `live'.Perm (bufs ++ live)` |

Consequences beyond C1 and C4:

- **`Out`.** K2's `TrOut` is the sponge and the two offsets; T's is the whole transcript. On `some`, T's post gives the rest back. On `none`, T says nothing of the transcript, while K2's drafts state `proofAddrH m' = proofAddrH m` and `TrHomeH live'` outside the `match`: stronger than the owner delivers, and the forwarded-`Err` cuts' `Tr` facts depend on it.
- **`Perm`.** `VlPost`, `OpenPost` and K1's `NwPost`, `LtPost` use `FreshH`'s equality. `Canon` and `GhostOk` are order-insensitive in `live`, but no permutation lemma for `AllocAt` is shipped. Either add it and re-pick `live'`, or move the posts to `Perm`.
- **`Nodup`.** T's `Pre` needs `bs.Nodup`; neither K2's transcript predicate nor `VlPre`, `OpenPre` carries it.
- **Fix.** Replace the drafts by T's and F's statements now, and restate `TranscriptAtH` with explicit `bs` as T does. That also removes M3.

### M2. `VlPre` lacks `point.length - pack_bits < 59`

`GR` must discharge `EqKernelC`'s `pt.length < 59` at label 313 and has only `point.length < 2^59`. The contract stays true (the peak exceeds the heap), but it is unprovable from the frozen callee. `OpenPre` has `tailOf … < 59`; add the same.

### M3. `TrLiveH` over the entry's live set needs a lemma that is not shipped

`TrLiveH` is `∀ bs, TranscriptAtBH env M a t bs → …`. The callees' posts give it over `live'`; the cuts (`Tr`, `Mid`) want it over the entry's `live`. Bridging needs "`TranscriptAtBH`'s `bs` is determined by the memory" and "the callee keeps `t.proof`". `Pending` ships only `TranscriptAtBH.keep`, which needs all 360 bytes kept and so does not apply after a sponge write. Affects `EntryGoal`, `SumGoal`, `OkGoal` and every `verify_layer` goal after a transcript callee. Ship the uniqueness lemma with the statements, or use T's explicit-`bs` form.

## Nits

- **N1. Fuzz coverage.** `open`: 26 calls, all `depth = 12`, 1,600 weights, `(first, count)` in `{(1, 1), (0, 2)}`; `open-err` never visited; loop cuts sampled (3 visits, then 1 in 61). `verify_layer`: 222 calls; five error cuts never visited, the ladder and both `require` failures 3 to 5 visits, the unchecked path none. No Python cut checks `FrameW`, `Static`, `Heap`, `Tr` or the Model's run equations; every false conjunct above is one Python skips. Mutations (two per function, five for the drafts) are caught, but none perturbs a `Pre`, a stop, a peak or an error cut, and the drafts' mutation logs predate `94a103d2f0`.
- **N2. `BufRd` constrains an empty buffer's pointer** (`OpenPre`): `inWindow 8 0 = false`, so a capacity-0 `point` cannot meet `Pre`. Harmless at `verify_keccak`; use `∀ b ∈ bsc, b.addr % 8 = 0` as `VlPre` does. The Python twin already differs.
- **N3. `OpenPost` omits `TrHomeH live'`**, which `VlPost` has. Derivable; make them agree.
- **N4. `point.length < 2^59`** is weaker than the code's bound at 1190 (`0x0555555555555555`); `capacity_overflow` is unreachable only through the heap's size. State the code's bound.
- **N5. Stale text.** `Pending.lean`'s docstring ("not yet stated by their owners", `wf2` at `41e3b5c64`); `Open/Defs.lean` and the commit cite `wk2-defence.md`, which is not in the tree.
- **N6. Dead pins, harmless:** `C549`'s `0x208`, `C1658`'s `x19`.

## What held

- `slot_bits` (open 21 to 43) and the inlined `segments()` (verify_layer 317 to 341, 1737 to 1745) equal the Model for every `depth ≤ 24`; the round-constant index stays at most 23 under `step < depth`.
- The panic exclusions other than C1 and C2 match the checks: open 99, 202, 209, 396; verify_layer 40, 84 to 228, 236, 305, 429, 453, 1305, the `t` bounds, 1192.
- Liveness: every register and frame slot live at a `verify_layer` cut is pinned, except `0x48` at the three forwarded-`Err` cuts; the mask, copy, embedding and kappa tables equal the live sets. `open`'s mask registers are restored before each back-edge.
- All loops are bottom-tested with a nonempty first iteration under `Pre` (after C5), and the measures decrease. The diamond lemmas `GP 0..13` chain and cover both branches and the unreachable bounds stop.
- K1's callees' preconditions are dischargeable at their sites (`LaneWeightsC` 32 ≥ 25, `NextWeightsC`, `LinearTransposeC` with the stack slot, `ZipNewC` chunk 64), as are `OffFreeH` for the static `[None; 11]`, `equalities`, and sub-ranges of live blocks (`HdrAtN` accepts a sub-range), and the empty tail and empty point.
- `VlData` is the link's words in `env.data` form. `vlP`, `openP`, `openD` are conservative and cover each callee's stop.

## Verdict per statement

| statement | verdict |
| --- | --- |
| `Callees.*`, `Pending.EMulC`, `PolyEvalC`, `DuplexC` | fit |
| `Pending.SampleC` | fit with a bridge lemma to T's |
| `Pending.GrindCheckC`, `NextScalarsC`, `SumcheckC` | not fit (C1, C4, M1) |
| `Pending.EqKernelC` | not fit (M1): use F's |
| `TranscriptAtBH`, `TranscriptAtH`, `TrLiveH`, `TrHomeH`, `SlotArg`, `FreshH` | not fit (C3, C4, M1, M3) |
| `OpenC` (`OpenPre`, `OpenPost`) | not fit (C1, C3, C4, C6) |
| `VerifyLayerC` (`VlPre`, `VlPost`) | not fit (C1, C2, C3, C4, M2) |

`open`, cuts and goals:

| item | verdict |
| --- | --- |
| `FillAt`, `FillGoal` | not fit (C5) |
| `InnerAt`, `LatchAt`, `LaneGoal` | not fit (C6) |
| `SumAt`, `ErrAt`, `Mid`, `LoopsAt`, `SegAt`, `LaneAt`, `OkAt` | fit as predicates |
| `EntryGoal`, `SumGoal`, `OkGoal` | provable only with M3's lemma; `EntryGoal` also changes with C5 |
| `LoopsGoal`, `SegGoal`, `InnerGoal`, `LatchGoal`, `ErrGoal` | fit (`InnerGoal`, `LatchGoal` restated by C6's fix) |
| `lanes_of_parts`, `total_of_parts` | proved; unchanged by the C5 and C6 fixes |

`verify_layer`, cuts and goals:

| item | verdict |
| --- | --- |
| `C74`, `J 0..13`, `C300`, `C421`, `C449`, `C361`, `C459`, `C465`, `C1193`, `C627`, `C684`, `C764`, `C857`, `C1093`, `C1185`, `C1249`, `C1257`, `C1351`, `C1444`, `C1519`, `C1529`, `C1539`, `C1572` | fit once the transcript is on the stack (C3) |
| `C549`, `C1561`, `C1589`, `C1658` | not fit (C9) |
| `C1267` | not fit (C7) |
| `C1487`, `C1497`, `C1508` | not fit (C8) |
| `GP 0..13`, `GQ`, `GS0`, `GS1`, `GS2`, `GT0`, `GT1`, `GE0`, `GV`, `GW1`, `GW2`, `GX`, `GY`, `GZ`, `GZ0`, `GAB`, `GAC`, `GAD`, `GE1a`, `GL0` to `GL3`, `GRet` | fit; safe to prove now, their cut predicates are unchanged by the fixes except through `Base`'s `Heap` and `Tr` (C3, M3) |
| `GA` | not fit (C3, C9) |
| `GR` | not fit (M2) |
| `GU` | not fit (C9) |
| `GZ1` | not fit (C7) |
| `GAA` | not fit (C2, C7, C8, C9) |
| `GE1b`, `GE1c`, `GE1d` | not fit (C8) |
| `total_of_parts` | proved; survives the fixes if the cut names stay |

## Suggested order of repair

1. Swap the drafts for T's and F's statements (M1), which settles C1's shape, C4 in `SlotArg`, `Perm`, `Nodup` and M3.
2. In `VlPre` and `OpenPre`: transcript on the caller's stack (C3), slot apart from the `Proof` (C4), the ground or `Fail` decision (C1), `weights.length = 1600` (C2, C6), the tail bound (M2).
3. The cut fixes C5, C7, C8, C9, each local.
4. Make the Python cuts check what the Lean ones say, add a fixture or random-state run with an unchecked transcript and with a failing callee, then a second review round, as the statements change.

# Round 2: the repaired statements, and one proof round

- **Reviewed:** `formal/rv64mc-faithful-wk2` at `9fb44c0e4` (the repairs `611a33c15`, `8f4ef0e58`, `9941f482d`; the five later statement changes; the proofs up to `f0825084c`; the defence `campaign/faithful/wk2-defence.md`), against WFcommon at `ab35483e6a`. Read through `git show` and the worktree's files, which are clean at that head; nothing edited, nothing built there.
- **Verdict: clean. K2 can merge.** Every round-1 finding is resolved, the five later changes are true and minimal, the two image theorems take only what the defence says, and no `important` finding remains. Five nits, the first worth doing at the close-out.

## How it was checked

- **Build state.** `lake build --no-build Rv64mcFaithful.ProofF.Keccak.VerifyLayerImage Rv64mcFaithful.ProofF.Keccak.OpenImage`: "All targets up-to-date (6116 jobs)", rc 0, so the oleans are those of the head's sources and every `#guard_msgs` axiom pin passed. I did not re-elaborate the 65 part modules.
- **Kernel checks** (`wk2s/r2/R2.lean`, elaborated read-only against the worktree's oleans, rc 0, standard axioms): `vlFail_none`, `openFail_none` (each `Fail` is a failure of the Model), `c1_vl`, `c3_c4_vl`, `c3_c4_open` (the round-1 counter-states are now outside `Pre` or inside `Fail`).
- **Round-1 counterexamples re-run.** `wk2s/cex/Cex.lean` and `wk2s/forkV/Cex.lean` no longer elaborate (2 and 9 errors): the predicates they refuted (`TrHomeH`, the old `VlPost`, `OpenPost`, `C549`, `C1267`, `C1487`, `C1497`, `C1508`, `C1561`, `C1589`) are gone or restated. Their replacements are the positive checks above and the reads below.
- **Heartbeats.** `VerifyLayer/PW.lean` with its two limits above 1M lowered to 1,000,000 elaborates (rc 0, `wk2s/r2/PW1M.log`).
- **Owners' statements.** `git diff` of the shared contract files between `9fb44c0e4`, the faithful head `ab35483e6a` and T's head (`wt3`, `5c910578b3`); K's `EqKernelC` copy against F's head (`wf3`, `3d888ea153`).

## 1. Statements

### Round-1 findings

| finding | state | how |
| --- | --- | --- |
| C1 `absorb`'s panic | resolved | Both contracts are `ContractXTH` with `Fail := vlFail` / `openFail`, the transcript callees' panics in the Model's order; the `none` posts carry `¬ Fail`. Kernel-checked that each `Fail` implies the Model is `none` (so the `some` posts imply `¬ Fail` and the stop is exact both ways). The second `grind_check` (0 bits) is in `vlFail` and is vacuous, as it should be. |
| C2 `|weights|` | resolved | `c.weights.length = 1600` in `VlArgs`. |
| C3 transcript in a block | resolved | Both `Pre`s put the transcript's 360 bytes on the caller's stack; `VlPre` adds the claim's blocks apart from it. Kernel-checked projections. |
| C4 slot and `Proof` | resolved | T's `TranscSlotPre` (slot apart from the transcript, the `Proof` and its blocks). |
| C5 `FillAt` | resolved | `k + 1 < X.sb`. |
| C6 slot `0x168` | resolved | Stated as the chunk's end, and `OpenPre` has `|weights| = 1600`. |
| C7 `C1267` | resolved | Stated on the slots `0x2b0`, `0x2b8`, `0x2c0`. |
| C8 forwarded `Err`s | resolved | `ErrSt0`: no tag, slot `0x48` pinned. |
| C9 unchecked path | resolved | `0x1f8` gone from `C549`; `Ladder 0` no longer pins `0x50`, `0x58`; `0x128` only in the checked cuts. |
| M1 drafts | resolved | T's statements are imported from `Shared/Contracts`, identical to the faithful head and to T's head. `EqKernelC` and its eight helper definitions are textually identical to F's at `wf3`'s head (last changed in `0cd273a88`). `FreshH` is gone; posts use `Perm`; `Nodup` comes with T's `TranscriptAtH`. |
| M2 tail bound | resolved | `c.point.length - (shape.logSteps - 4) < 59` in `VlArgs`. |
| M3 `TrLiveH` | resolved | The transcript's blocks `bs` are explicit, as T has them; no uniqueness lemma is needed. |
| N2 `BufRd` | resolved | `n = 0 ∨ …`. |
| N3, N5 | resolved or moot | `TrHomeH` is gone; the docstrings are current; the defence exists. |
| N4 `point.length < 2^59` | unchanged | Harmless, still weaker than the code's constant. |
| N1 fuzz coverage | resolved | Unit drivers `wk2_verifylayer.py` (16 scenarios) and `wk2_open.py` (8) reach the unchecked path, all five forwarded-`Err` cuts, failing callees and the panic; mutations now touch a `Pre` (`vl-pre-weights`, `k2open-pre-weights`), a stop (`*-stop-nofail`) and an error cut (`vl-errcut-tag`, `k2open-errcut-model`), each caught (rc 1). |

### The five later changes

| commits | change | true? | minimal? |
| --- | --- | --- | --- |
| `94991bb11`, `40deca06c` | `RcTab`: the table ends below the stack limit, as `a + 184 < stackLimit` | Yes: the table is static data below the allocator's static, and `total_image` gets the bound from `env.stat_le_stack`. | Yes: one conjunct of a cut helper, with its Python twin. The odd form (`+ 184 <` instead of `+ 192 ≤`) is what the proof's arithmetic produced; fine. |
| `81355d81f`, `6259a19b6` | `Ok.hDA` to `hDA3`, `Fx.hDA`: the link's `ALLOCATOR` references are `0xa0002008` | Yes: discharged by `rfl` at the image's link. | Yes: link facts in the parts' context, not in the contract. |
| `accb3a695` | `Ladder 0`: `pcap ≠ 0` | Yes: label 1561 is reached only from `557: ne x18 0` and by falling through `1560: eq x18 0 → 1572`. | Yes. |
| `5e7007c62` | `Ok.hNB`: the eleven static `None`s end below the stack limit | Yes: `0xa0001d50 + 264 ≤ stackLimit`, by `omega` from `stat_le_stack` at the image. | Yes. |
| `d61103907` | `ErrAt` keeps `¬ openFail` | Yes: T's `SumcheckC` gives it in its `none` case, and `OpenPost`'s `none` case needs it. | Yes. |

None touches `VlPre`, `VlPost`, `OpenPre`, `OpenPost` or a `Fail`. All five sit inside predicates that the kernel-checked composition consumes, so a false one would have left a goal unprovable.

### The current WFcommon rules

- **`KeptH` is not a window.** Every region the two functions load through has a window fact: the claim's header `ReadOk`, the transcript and the slot a stack bound below `0xc0000000`, the `Proof` `ReadOk` (T's `TranscPre`), the claim's and the proof's blocks in the heap, `open`'s buffers `BufRd`. `KeptH` appears only inside F's `EqKernelPre`, beside `ESliceH`.
- **Rust-only `Fail`s.** Neither `Fail` is Rust-only: both are the Model's failure (kernel-checked), so no unreachability lemma is owed. Every other panic is excluded by `Pre`.
- **`own.Nodup`.** Both contracts have `own = []`.
- **Growing functions pin the capacity.** Neither function regrows a buffer it is given; the results are fresh `Vec`s.
- **Python covers the Lean, and every path has a state.** Met for the contracts (`pre` checks each conjunct group of `VlPre`; `stop_exact` with the computed `Fail`); see the gaps below for the cuts.
- **Vacuity.** `Pre` held at all 203 `verify_layer` and 26 `open` calls on the 72 fixture runs (logs `2401`, `2141`, committed with the repairs; `Pre` has not changed since).
- **Chaining.** `VlPost`'s `some` case gives the next call what it needs: the claim at the slot with its blocks in `live'` and 8-aligned, `TranscriptAtH … t' bs`, `proofAddr` kept. The lengths of the next claim (`|mu| = 16`, 1,600 weights, the point's length) are Model facts K3 must prove about `verifyLayerRust`'s result.

## 2. Proofs

- **Hypotheses.** `VerifyLayer.total_image`: `TrKeepT`, `TrSpongeT`, `hae`, `VlData`, `ClassMaskData`, `LtData`, `KeccakFData`, `stackLimit % 8 = 0`, and `NextScalarsC`, `GrindCheckC`, `SumcheckC`, `EqKernelC` at the image's indices and generated needs. `Open.total_image`: `TrKeepT`, `hae`, `ClassMaskData`, `SumcheckC`, `EqKernelC`. Nothing else; every other callee is discharged by its image theorem, and the link facts by `rfl` and `omega`. This matches the defence and the two `status.md` rows.
- **Are the four contracts the owners' current statements?** Yes. The three transcript contracts are T's own definitions, with no difference to the faithful head or to T's head. `EqKernelC` is a verbatim copy of F's, which is not on the faithful branch yet; if F's F3 review changes it, K re-points.
- **`TrKeepT`, `TrSpongeT`.** Universally quantified statements taken as hypotheses, in the form T announced in `Shared/Lemmas/Transcript.lean`. T has not landed them (nothing on `wt3`'s head). The T2 contract review judged both true; I read K's forms and agree (everything `TranscriptAtH` reads is in the 360 bytes, the 48 bytes or a block of `bs`; `TrSpongeT` takes the new offset's word and its bound as hypotheses). I did not prove them. They are the one unproved, non-environment input, and are listed as open in `status.md`.
- **Axiom pins.** Present on both `total_image`s and both `total_of`s, `[propext, Classical.choice, Quot.sound]`, and passing (the build is up to date). No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in `Keccak/Open`, `Keccak/VerifyLayer` or the top modules.
- **Heartbeats.** 32 raises, each with its reason beside it. Two limits exceed 1M (`VerifyLayer/PW.lean`: 1,200,000 and 1,150,000); the file elaborates with both at 1,000,000, so every declaration uses under 1M.

### The author's flagged gaps

None matters for the merge.

- **Unreached forwarded-`Err` cuts, `Io`'s `EBuf`/`RcTab`, `C1093`/`C1193`, `open`'s sampled loop cuts.** These are cut predicates. No cut appears in `VerifyLayerC`, `OpenC` or a hypothesis of either `total_image`; each is an intermediate of a proof the kernel checked from the contract's `Pre` to its `Post`. A cut the fuzz under-checks can no longer hide a false statement: a false cut would have left its part goal unprovable (which is how the five later changes were found).
- **What fuzz still has to carry** is the contracts' vacuity and the `Pre`s' Python twins, and those are covered (above). The forwarded-`Err` and unchecked paths are also now reached by the unit drivers.

## Findings

- **R2-1 (nit, do at close-out).** No shipped lemma says `vlFail → (Model.verifyLayerRust …).run t = none` or `openFail → … = none`, nor T's `nextScalarsFail`, `grindFail`, `sumcheckFail` → `none`. K3 needs them to turn a stop at `Fail` into its own Model failure, and WFcommon 3 asks that `Fail` be the Model's failure "stated as such". They are true: `wk2s/r2/R2.lean` proves all five (about 70 lines). Adopt them (the three base lemmas belong in T's module).
- **R2-2 (nit).** Lower `PW.lean`'s two limits to at most 1,000,000; the proofs fit.
- **R2-3 (nit).** The defence says "no warning from these modules"; `Open/ModelC.lean` and `Open/PEntry.lean` each warn about importing `Mathlib.Tactic.IntervalCases`.
- **R2-4 (nit).** The two `status.md` rows have an empty extra cell (`env (…) || \`hash\``), as K1's rows did (K1 review R1-6).
- **R2-5 (nit).** `VlArgs` still states `point.length < 2^59` rather than the code's bound (round 1 N4).

## Verdict

| item | verdict |
| --- | --- |
| `VerifyLayerC`, `OpenC` (`Pre`, `Post`, `Fail`, `Out`, `P`, `D`) | fit: frozen, two-sided, exact stop |
| callee statements used | fit: T's and F's current texts |
| cut predicates and part goals | proved; no longer trust-bearing |
| `Keccak.VerifyLayer.total_image`, `Keccak.Open.total_image` | proved, pinned, hypotheses as declared |
| merge | **yes**, with `TrKeepT`, `TrSpongeT` and the four callee contracts recorded as open (they are), and R2-1 to R2-4 in the close-out pass |
