# Review of `VerifyKeccakC` round 2 and of its cut predicates round 1 (wave K3)

Worktree `/home/devops/leanEthereum/leanVM-t13`, branch `formal/rv64mc-faithful-wk3`, head `0df693d662`. Read-only. Paths are under `formal/rv64mc/`.

**Verdict.** Round 1 is closed by `b1bfa80c6c` and `VerifyKeccakC`'s statement is unchanged. The 28 cut predicates of `ae42c250b0` are true at their labels (read against the listing, and the fuzz agrees), cover every `Err` exit, and no top bound pre-charges. **One major finding (M1): `Lp` and `Tl` do not pin the first claim's weights capacity word (`sp + 0x100 = 1600`), so the eight `Err` entries reached after label 564 cannot be proved from the cuts before them.** It is a two-line change to two frozen predicates and their twins. Parts A to E and L1 to L3 can start now; F, G, H, I, J, K wait for the fix (their start or end predicates contain `Lp` or `Tl`). No critical finding.

## What was checked, and how

- The template `Rv64mc/GenF/Tmpl/Verifier/Keccak/VerifyKeccak.lean` rendered to a compact listing (1,245 instructions) and read from label 0 to 1244 against every cut, every `dealloc` site and every `Err` exit.
- `lake build --no-build` of `VerifyKeccak.Fail`, `VerifyKeccak.Cut`, `Shared.Lemmas.TranscriptFail`: `All targets up-to-date (4854 jobs)`, rc 0, so the `#guard_msgs` axiom pins hold on the committed sources.
- One scratch file through `lean-slot.sh` (rc 0): `#print axioms not_vkFail` gives `[propext, Classical.choice, Quot.sound]`; `#check @not_vkFail` gives `∀ {shape} {inst output} {t}, shape.depth = 12 → ¬vkFail shape inst output t`; `vkSL (s + 1) ls = vkSL s ls + vlP ls (ls - 3)` for `s < 12`; `vkS k ls ≤ vkP ls`; `(Model.multilinearEvalRust mu low).isSome` from `mu.length = 16`, `low.length = 4`.
- `git diff 2060dafada 0df693d662` over `Rv64mcFaithful` and `Rv64mc`: the only files with deleted lines are `Pending.lean` (docstring), `VerifyKeccak/Defs.lean` (docstring) and `VerifyKeccak/Fail.lean` (lemmas moved); everything else is additions.
- `k3_cuts.py` read conjunct by conjunct against `Cut.lean`; the logs of seeds 3151, 3152, 3153 and the round 1 logs 3142, 3143.
- Not run: any fuzz, any build.

## (A) Round 1

| item | state |
| --- | --- |
| M1 `not_vkFail` | Closed. `Fail.lean:138`: `shape.depth = 12 → ¬ vkFail shape inst output t`, every other argument implicit and universal, no hypothesis on `t`. The proof drops `grindFail` by `bits = 0` at two segments, takes `Ground0 t₃` from `samples_succ_ground0` (no assumption on the entry state), then `not_nextScalarFail`, `not_vkBodyFail`. Axiom pin present and passing. `status.md:103` lists it for E. |
| M2 cuts | Done; reviewed below. |
| M3 scenarios | Done: `unchecked+trunc:4`, `trunc:5`, `inst:12` (`Ok`), `inst:16` (`Err` at the slices, `vk-e1051`), `stackio`, `unchecked+stackio`. See (C) for what is still thin. |
| M4 wording | Closed: `Defs.lean:18` to `:20`, `status.md:103`, defence section 2. |
| m1 to m5 | Closed (`Pending.lean:138`; `vkP_le` owed in `status.md` and defence 5; headers of `wk3_verifykeccak.py` and `run_k3.sh`; bind lemmas in `TranscriptFail.lean`; `k3.py:210`). m6 needs no action. |
| statement text | Unchanged: the diff of `Defs.lean` against `2060dafada` touches the module docstring only; no definition `VerifyKeccakC` unfolds to changed (`Shared/Repr`, `Shared/Contracts`, `CoreH`, `Model` have no deleted line). |

One wording slip: defence 4b says "axiom pins on every lemma of `TranscriptFail.lean`"; 13 of about 30 are pinned (`not_nextScalarFail`, `not_grindFail`, `nextScalar_ground0`, `sample_ground0`, `not_roundPolyFail`, `sumcheckRound_ground0`, `samples_ground0`, the bind lemmas, `sumcheck_none`, `ofOption_state` are not). All of them are under `not_vkFail`'s pin, so nothing is unchecked (minor, m7).

## (B) The cuts

### Major

**M1. `Lp` and `Tl` lose the first claim's weights capacity; eight `Err` entries are not derivable.** `Cut.lean:456` to `:461` (`Lp`), `:496` to `:501` (`Tl`), against `FirstB` at `:572` to `:574`.
- The code frees the first claim's weights on the `Err` path with a constant size and the pointer from slot `0x70`: labels 1002 to 1008, `x13 = 0x19 << 10 = 0x6400`, `x11 = [sp + 0x70]`. `FirstB` rightly asks `M[0x70] = M[0x108] ∧ M[0x100] = 1600`.
- `Lp` and `Tl` give `KeccakClaimAtH M (sp + 0xd0) (V.first X) bF` and `M[0x70] = M[0x108]` only. `EVecAtH` is `∃ cap, … xs.length ≤ cap ∧ BufH ptr (16 * cap) buf` (`Shared/Repr/Vec.lean:50`), so the weights block has size `alignSize (16 * cap)` for some `cap ≥ 1600`, not `alignSize 25600`. Nothing else in the cut fixes `cap`: the frame is in the write set, `Heap` only bounds the block's end.
- Failure scenario: part G from `C564 s`, `verify_layer` returns `Err`, the part must establish `E670`, whose `Drops` contains `FirstB`; `M[0x100] = 1600#64` is not provable, and without it `dealloc_site` at 1008 cannot match the block. The same for `E917`, `E925`, `E929` (from `C682`), `E1034`, `E1042`, `E1051` (from `C823`) and `E902` (from `C1174`). `E627` is fine (part F stores `0x100` itself at label 500) and so is `E637`.
- The fuzz cannot see it: the conjunct is missing, not false, and the twin `first_b` checks `0x100 = 1600` at the `Err` entries where it holds.
- Fix: add `M.getMem (X.at_ 0x100) = 1600#64` to `Lp` and to `Tl` (or replace their two first-claim conjuncts by a `FirstC X V bF` that is `FirstB` with the claim named), add `(0x100, 1600)` to the twins `lp` and `tl`, rerun seeds 3151 and 3152. This is the lesson "a block named by a slot while the code frees through something else" in its constant-size form; it is the only instance (table below).

### Per cut: true at its label, and what the next part reads

Prologue: `sp -= 0x7f0`, thirteen stores at `0x7e8` down to `0x788`, `sp -= 0x260`: so `sp + 0xa48` (`ra`) down to `sp + 0x9e8` (`s11`), in the order of `savedRegs`. `Saved` is right; `open`'s slot `0x5c0 .. 0x9e8` ends where `s11` starts.

| cut | true | registers and slots the next part reads | note |
| --- | --- | --- | --- |
| `C109` | yes | `x18, x21, x22, x24, x25, x26`; `0x80, 0x90, 0x98` | `x23` is set at 109 |
| `C149` | yes | adds `x19, x20, x23`; stores `0x88 = x21` | top `vkS 1` |
| `C252` | yes | `x9, x10, x11, x18 .. x26`; `0x88, 0x48, 0xa0` | fifth sample in `x10, x11` on both entries (246, 251); top `vkS 3`, the 80-byte buffer still live |
| `C294 j`, `C336` | yes | `x11, x20, x21, x25, x27, x9`; `0x70, 0xb8`; loop clobbers `x8, x18, x19, x26`, all saved to slots at 252 to 256 | invariant closes: `x26 = j + 1`, `x20 += 16`; `1217` dead from `x9 = 32` |
| `C488` | yes | `x8, x9, x20, x22, x23, x24, x27`; `0x50, 0x70, 0x80, 0x88, 0xa0 .. 0xb0, 0xd0` | top `vkS 7` |
| `C564 s` | yes | `x8, x18, x19, x21, x22, x23, x24, x26`; `0x88, 0x128 .. 0x178` | **M1** for `E670` |
| `C541 s` | yes | `x9, x18, x19, x20, x25`; `0x180 .. 0x1b8` | `x18 = s - 1` before 553 |
| `C682` | yes | `x9, x20, x25`, `Lp` | depth 12 goes 686, 709, 722, 724; **M1** |
| `C823` | yes | `x9, x19, x20, x22, x23, x24, x25, x27`; `0x30, 0x28, 0x38, 0x40, 0x88, 0x90, 0x170, 0x178, 0x1c0` | `0x50` is rewritten at 839 before any read; **M1** |
| `C892` | yes | `x10 .. x14`, `In` | see below |
| `C1094`, `C1174`, `C1096` | yes | `x8, x18, x19, x21, x24, x25/x22, x26`; `0x8, 0x10, 0x18, 0x20, 0x28, 0x30, 0x38, 0x40, 0x48, 0x50, 0x60, 0x80, 0x88, 0x148, 0x150, 0x1c0` | `x22` is no longer the transcript after 895; `Tr` uses `X.tr`, right |

- **Frame and windows.** `Fr` carries `VkPre` (windows, `DstOk`, `OffFree`, apartness) through `Ent`. `InstH`/`OutH` are stated at `X.sp`, which implies them for every callee below. No `KeptH` stands in for a window.
- **Live set and top.** `Heap X own δ` is exactly `own ++ live`, `own` fresh, distinct, 8-aligned. `δ` at each cut is the sum of the charges of the allocations already made, in program order: 1 (149), 3 (252), 5 (294, 336), 7 (488), `7 + s` (564, 541), 19 (682), 21 (823), 24 (892, 1094), 25 (1174, 1096). **None pre-charges.** `C1096` reached from `C1094` carries `mleP` that was not spent: looser, still below `vkP` less the last `concat`. The `Err` entries use `vkP`; nothing allocates after them (L1 to L3 only free), so that is usable.
- **Budget.** `vkS_add_rest` gives `vkS k + vkRest k = vkP`. A part also needs the step `vkS (k + 1) = vkS k + charges[k]` and `vkS k ≤ vkP`; both hold (kernel-checked in the scratch file, the layer step for symbolic `s < 12`) but are not in `Cut.lean` (m2).
- **Model.** Every `Ok` cut has its `Run*` and `Cont` (or the final run at `C1096`); `kGrind` to `kFinish` follow `Model.verifyKeccakRust` bind for bind; `kFromFail` at `s = 12` reduces to `vkTailFail`, matching `C682`. `ContF`'s `fun _ ↦ False` is right: no transcript call follows the slices.

### The `Err` entries: all covered, the free's operands stated

All `Err` exits of the listing: 40 and 90 (inside the entry part), 412 to 637, 514 to 627, 574 to 670, 738 to 917, 742 to 925, 793 and 795 to 929, 837 to 1034, 859 to 1042, 880 to 1051, 898 and 1193/1195 to 902. Fourteen entries with the four shared ones; none missing.

| dealloc | pointer, size in the code | stated by |
| --- | --- | --- |
| 649 | `[0x70]`, `0x6400` | `E637`: `BufH (M 0x70) 25600` |
| 660 | `x27`, `[0xb8] << 4` | `E637`: `LanesB`, `x27 = M 0xc0` |
| 912 | `[0x20]`, `x24` | `E902` |
| 941 | `x21`, `x18` | `E925`, `E929` |
| 953 | `x9`, `x26` | `E948`: both equations, `x26 ≠ 0`; fed by `E670` (`x8`), `E917`, `E925`, `E1034` to `E1051`, `E902` (`x20`) |
| 965, 976 | `[0x148]`, `[0x140]`; `[0x160]`, `[0x158]` | `CurB`, `E957` |
| 987, 998 | `[0xd8]`, `[0xd0]`; `[0xf0]`, `[0xe8]` | `FirstB` |
| 1008 | `[0x70]`, `0x6400` | `FirstB`: `0x70 = 0x108`, `0x100 = 1600` (**M1** upstream) |
| 1019 | `[0xc0]` or `x11`, `x13` | `LanesB`; `E1015`: `EB x11 x13`, `x13 ≠ 0` |
| 1029 | `[0x68]`, `x21` | `SegB`, `EDone`: `x8 = 1`, `x21 = 16` |
| 1064, 1075, 1087 | `[0x88]`, `x19`; `[0x80]`, `x18`; `[0x30]`, `x19` or `[0x50]` | `E1051`, `E1042`, `E1034`, `E902`; `EB` excludes the niche at 1081 |

The hole list is `x23 + 8`, `x9` (`E1015`, `E1023` state it) or `x26` (`E902` states it; the others set it). `MNone` holds at each entry from the callee's two-sided post and `Cont`.

### `E902`'s `x12 = 16`

Dead in fact: 898 is reached only if `multilinear_eval` returns `Err`, which `MultilinearEvalEC`'s two-sided post makes `Model.multilinearEvalRust V.cl.mu V.low = none`, and that is `some` at `|mu| = 16` (`Sized`) and `|low| = 4` (`Open.sumcheck_length`, `Keccak/Open/ModelA.lean:93`, on `RunS`'s `sumcheck` over `replicate 4 none`). Part I has two routes: prove the branch dead with those two facts and the unfolding (kernel-checked: `simp [Model.multilinearEvalRust, h1, h2]`), or not bother: in the branch the Model's `none` under `t10.checked` gives `MNone` through `ContF`, and `E902` with `x12 = 16` follows as stated. Either is sound; say which in the map (it lists `E902 (forwarded)` as an end of I while the defence says I proves it dead) (m4).

### The loop cuts

Usable as an induction on `s`. `C564 s` (`1 ≤ s < 12`), `verify_layer` at step `s` on the claim at `0x128`, `Ok`: the eight words staged at `0x180 .. 0x1b8`, the old claim's three buffers freed through `x26`/`x8`, `0x140`/`0x148`, `0x158`/`0x160` (all stated), giving `C541 (s + 1)` with `x18 = s`; 541 to 563 move the words, set `x18 = s + 1`, and reach `C682` at 12 or `C564 (s + 1)`. `layersTo (s + 1)` is `layersTo s` then step `s`, and `kFrom s` peels one step: list lemmas only. `Sized` is in `Lp`, so `VlArgs` and label 1222 are covered. What the parts must supply and nobody owns yet: `verifyLayerRust` keeps `Sized` (the new `mu` is `instanceWeightsRust s`, the weights `linearTransposeRust`'s), needed by F and G (m3).

### `C892` against `f671125ee2`

`MultilinearEvalEPre` asks `mle = [] ∨ a0 + 24 ≤ a1 ∨ a1 + 16 |mle| ≤ a0` and the same for the point at `a3`. `C892` gives `r .x10 = sp + 0x5c0` and `Apart (sp + 0x5c0) ResultE.byteSize (r .x11) (E.byteSize * |mu|)`, `… (r .x13) (E.byteSize * |low|)`, with `Apart` the `toNat` form (`Spec/Transcript/Repr.lean:93`): exactly F's two disjunctions. The rest of F's `Pre` follows from the cut: `ESliceH` for `mu` (`x11 = x9 = M 0x130`, `x12 = x25 = M 0x138`) and `low` (`M 0x80`, `x21`), alignment from `Heap`'s `b.addr % 8 = 0`, `KeptH` from the blocks being in use, `SlotH` from the frame. Matches.

## (C) The fuzz

- **Conjuncts.** The twins follow the Lean conjunct for conjunct; what is not checked is listed honestly in defence 4b. Every one of the 28 cuts is visited (3152: `vk-e627` by `short:1`, `e637` by `short:0`, `e670`, `e917`, `e925`, `e929` with both `x12` values, `e902`, `e1034`, `e1042`, `e1051`, the shared four; `1094` and `892`/`1174` by the unchecked and checked runs).
- **Mutations.** A `Pre` (`k3-pre-depth`), a stop (`k3-stop-noroom` on `full:4096`), an `Err` cut (`k3-cut-blocks` at `vk-e948`), plus slot, loop index, step, continuation and apartness: adequate.
- **M3.** `inst:16` gives the `Err` at the slices; `stackio` places `instance` and `output` on the caller's stack beside the slot, checked and unchecked.
- Thin spots (m5):
  - Rule 16's adversarial slot placement (`slot:K`, `slotnext`) ran only in seed 3142, before the cuts existed (`visits:` empty). No cut run moves the slot, while `Sres`, `EBase` and `EDone` name it. Add `slot:7` and `slot:5+short:100` to the cut scenarios.
  - Away from `log_steps = 9` only the unchecked `Ok` path and `E1051` are visited. `trunc:4+short:N` and `inst:12+short:N` (unchecked) would visit `E637`, `E670`, `E917`, `E925`, `E1034`, `E1042` at other sizes for a few minutes each. The checked cuts (`C892`, `C1174`, `E902`, `E929` at 8) can only be reached at 9; say so.
  - `heap()`'s fourth conjunct hashes the entry blocks at the first cut visited and compares later cuts with that, not with the entry; the write-set check covers the gap.
  - `C294` is checked in full at ten sampled `j`.
  - No mutation touches an `Err` entry's address equation (for example `E1042`'s capacity taken from `x19` instead of `0x50`).
  - The top bounds cannot be validated by the fuzz (the sum convention is far above the measured top); they rest on the reading above.

## Minor findings

- m1. `Cut.lean` freezes predicates but not the parts' goals: no `Ok`, `At` or one `def` per part as K2's `VerifyLayer/Parts.lean` has. `Fr` says nothing of the frame's window or `sp`'s alignment; in K2 those come from `Ok`. Freeze `Parts.lean` before briefing sub-agents, or each will invent its own.
- m2. Add `vkS_succ`/`vkSL_succ` and `vkS_le` to `Cut.lean` (proofs in the scratch file `…/scratchpad/review/Chk.lean`).
- m3. Model lemmas the parts need and no one owns: `Sized` kept by `verifyLayerRust` and true of `vkFirst`; `|seg| = 1`, `|lp| = 5`, `|lanes| = 32`, an `open`'s slot of 6 and row of 64, 64 slices, `|low| = 4`. Put them in one module so that F, G, H, I, K do not each prove them.
- m4. `E902`'s dead disjunct: pick the route (above) and align map and defence.
- m5. The fuzz items above.
- m6. Map: section 0 says depth 12 takes "696 to 700, then 724" after the layers; it takes 686, 709, 722, 724 (696 to 700 is the entry from 535 at depth at most 2). L1's "dealloc × 2": from `E627` it is three (987, 998, 1008) before `E1015`.
- m7. Defence 4b: the pins are not on every lemma of `TranscriptFail.lean`.
- m8. `allocA` duplicates `Shared/Lemmas/Free.lean:33`; `LimbsIn` duplicates `VerifyLayer/Cuts.lean`'s.

## To change before the parts

1. M1: `M[sp + 0x100] = 1600` in `Lp` and `Tl`, twins, rerun 3151 and 3152. Second look at those two predicates only.
2. m1 to m3 with it (part goals, budget steps, the Model lemmas' owner).
3. m5's two scenario additions in the same rerun.

**Round 1 closed; `VerifyKeccakC` unchanged and fit. The cuts fit once M1 is fixed.**

## Re-check (head `aa64db48fc`)

Read-only. `lake build --no-build` of `VerifyKeccak.Parts`, `VerifyKeccak.ModelL`, `Shared.Lemmas.TranscriptFail`, `Open.PSumC`: `All targets up-to-date (5236 jobs)`, rc 0, so the committed pins (`total_of_parts`, `RunL.sized`, the `TranscriptFail` lemmas) hold. `liveness.py` was run here to stdout only, with and without `--exact-args`.

**Verdict: M1 is closed and the cuts fit; the parts can start. One new finding, R1, is about the liveness tool, not the cuts: `--exact-args` as implemented drops every argument register, so `liveness_vk.out`'s "0 gaps" does not cover them. I ran the tool without the option and checked the difference by hand: no cut is missing a live word. Fix the option before another track cites the tool.**

### (1) M1: closed

- `Cut.lean` `Lp` and `Tl` both state `M.getMem (X.at_ 0x100) = 1600#64`. Part F can supply it (it stores `0x100` at label 500) and every later part keeps it (no store to `0x100` after 500; callees do not write the caller's frame outside their slots).
- Twins `lp` and `tl` check `(0x100, 1600)` through `cap1600()`.
- `k3-cut-cap` (capacity 1601 wanted) is caught: `cut vk-564 FAILED: slot 100: 640, want 641`, rc 1.

### (2) Rule 17: the liveness pass

**R1 (major for the tool, no consequence for these cuts). `--exact-args` makes every call use no argument register.** `liveness.py`, the `args` computation in `analyse`: the walk back from a call stops at the first label that is in `targets`, and `targets` is built from all of `succ`, fall-through successors included, so every label is a target. The walk therefore sees only the `set x1` before the call, and `args[k]` is empty for every call.
- Evidence (run here): at label 892, without the option `a0 .. a7` are live; with it none is. `x10 .. x14` are truly live there (`multilinear_eval`'s five arguments, set at 886 to 890), and `liveness_vk.out`'s line for 892 lists none of them.
- Why no cut is affected: without the option the tool reports 105 gaps, all of them `x13 .. x17` at some cut. Each is above the arity of the call that the conservative rule blames: `concat` and `eq_kernel` (3), `clmul` (2), `verify_layer` (6: `x16`, `x17` flagged), `sumcheck` (7: `x17`), `multilinear_eval` (5: `x15` to `x17`), `dot` (4), `deallocate` (4). No `x10 .. x12` appears at any cut, and at 892 `C892` states `x10 .. x14`.
- Failure scenario for a later user: a cut placed between an argument's `mv` and its call (as `C892` is) with the argument missing from the predicate; the tool prints "none".
- Fix: replace the option by `--arity callee:n,…` (the callee contracts' argument counts) and use `a0 .. a(n-1)`; or build `targets` from branch and goto targets only. Then rerun; the expected output is still 0 gaps.

The other options and fixes:

| item | sound | tied to | note |
| --- | --- | --- | --- |
| `--decided 29:fall,31:taken,345:fall,347:taken,683:fall,686:taken,535:fall` | yes | `Pre`'s `depth = 12`, carried as `x24 = 12` by `C109`, `Wt`, `C488`, `Lp` at each decided branch | each arm checked against the listing; the map calls 345/347 "`log_inv_rate`'s table", it is `segments() - 1`'s index (wording) |
| `--sret` | yes | the callees' slot sizes (24, 24, 24, 88, 1064, 40, 24) | applied only when `a0 = sp + c` is set in the block, so `concat`'s table at `0x5c0` and the call at 1112 (`a0 = x25`) are not killed; a word the callee's post does not define would fail in the kernel, not pass silently |
| `--saved 0x9e8:0xa50` | yes | `Fr`'s `Saved` | the thirteen slots |
| `sp` along control flow | yes | | it stops with an error if two paths disagree |
| aborts without successor | yes | | `halt` and the panics |
| `--exact-args` | **no** | nothing | R1 |

Three limits of the pass to state beside "0 gaps" (minor, R2):
- `mentions` counts an address as a mention of its content: `r .x19 = X.at_ 0x140` hides slot `0x140` at `C541` (it is live in the tool's sense and is not in the dead list, which names `0x148` to `0x178` only). It is dead for the same reason as the listed six (stored through `x19` at 545), so nothing real is hidden; add it to the list and match only `getMem (X.at_ …)` and the structural predicates.
- Any textual `r .xN` in a reachable definition counts, whatever the conjunct says.
- Slots read by a callee through a pointer are invisible: `0x90`, `0x98` (`segments`), the claims' words at `0x100 .. 0x138`, `0x168`. The cuts state them, but the pass would not have found M1 (`0x100` is never loaded by this function).

**The dead-on-purpose list (map section 6): all nine lines hold.**
- `Err` payload words (627 `x9`, `x25`; 670 `0x5c8`, `0x5d0`; 902 `x22`; 917 `x20`, `x21`; 1034 `x11`, `x21`; 1042 `x8`, `x12`; 1051 `x12`, `x13`): each is stored once into the slot's words 1 and 2 (in `VkOut`) and then overwritten or reloaded before any other use (`x9` at 634, `x21` at 922 and 1039, `x8` at 1047). `VkPost`'s `none` side restates only word 0. Right.
- `a0`, `a1` at 1023: live only through the direct branch to the epilogue; `VkPost` ignores `r'`. Right.
- `C541`'s staged claim: 545 to 560 store all eight words `0x140 .. 0x178` through `x19`, which `C541` states, and 541 to 552 load only `0x180 .. 0x1b8`. Right (with `0x140` to add, above).

### (3) `C892`'s `hi`

Right. Label 891 is `x1 := L.s40.hi`, 892 the call through `(x1 + L.s40.lo) & ~1`; at label 892 `x1` holds the upper half and is read by the call, so it belongs in the cut. `hi` is a parameter of `C892`, and `C892` is no end of any goal in `Parts.lean` (`InputsGoal` runs from `C823` to `C1094`, `C1174` or an `Err` entry), so the change touches no frozen goal: part I instantiates `hi := L.s40.hi` from its own step at 891. The twin computes the same value from the image and `vk-892` held in every checked run.

### (4) Lemmas and the `E902` route

- `vkS_le`, `vkS_succ`, `vkSL_succ` are in `Cut.lean` and built.
- `E902`: the pass-through route is chosen (defence line "m4": `MultilinearEvalEC`'s `none` side gives `MNone` through `ContF`), `InputsGoal` has the `E902` continuation, and `ModelL.mle_isSome` exists for the other route. Map and defence agree.
- Also done: `Parts.lean` (16 goals, `Fx`, `total_of_parts` proved and pinned), `ModelL.lean` (`sized_verifyLayer`, `RunL.sized`, the lengths), `allocA` and `LimbsIn` reused, `TranscriptFail.lean` pinned.

### (5) Fuzz reruns and the driver

- Capture 3151: 72 runs, 19 calls, 0 failures, 0 cut failures, rc 0. Scenarios 3152: 23 scenarios, 0 failures, rc 0. Mutations 3153: all eight rc 1, the new `k3-cut-cap` and `k3-cut-errcap` (`vk-e1042 FAILED: OutB`) included.
- New scenarios: `slot:7`, `slot:5+short:100`, `slotnext` with the cuts (rule 16), and `E670` at `log_steps = 4`, `E627` at 12.
- Driver fix: a moved slot's 88 bytes are copied back to the caller's slot when `verify_keccak` returns, after the post is checked (`super().ret` first), and the overwritten caller words restored. The moved-slot runs now end `halt 0` instead of the fault in `walk`. Sound: it changes nothing the contract or a cut sees.
- Still thin (minor): `E917`, `E925`, `E1034`, `E1042` are visited at `log_steps = 9` only.

### To do

1. R1: fix `--exact-args` (or replace it by arities), rerun `liveness.py`, keep the output. Not blocking the parts.
2. R2: the three notes on the pass, and `0x140` in the dead list.
