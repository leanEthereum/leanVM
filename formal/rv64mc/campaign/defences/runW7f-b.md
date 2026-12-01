# Defence: wave 7, track T6, `walk` (42) parts S4 to S7 (run W7f-b)

Base: `cac1e7073`. Branch `formal/rv64mc-total-t6-1-t11`, worktree `/home/devops/leanEthereum/leanVM-t11`. Head: `84550e35a`.

## Commits

- `84550e35a` feat(formal): walk's keep lemmas for the parts S4 to S7 (WalkT.S4Keep)

## Status

No part proved. Stopped as the brief says: **three cut invariants in `Cuts.lean` must change** before `S4`, `S6` and `S7` are provable (each is unprovable as stated; reasons below, each read from the template, `runW7f/walk.txt`). `S5` was not started: its end cut `I524` is one of the three, so a proof now would be redone. Committed only `WalkT/S4Keep.lean` (keep lemmas every part from `I252` to `I661` needs; builds, no `sorry`, no warning).

## D1. Cut changes needed (the finding)

### `I252` (pc 504): the powers' length

Proposed conjunct: `M.getMem (top + 18446744073709551312#64) = R .x24 + 3#64` (the length word of the powers' vector at `sp + 0x3b0`, i.e. `sp + 0x3c0`, is `n_constraints + 3`).

Why: step 252 loads that length, 253 panics if it is `<u x24`; then `dot` (263) takes `(ptr + 16 x24, len - x24)` and `(x25, x26)`, and `table_sumcheck` (284) takes `cp = (ptr, x24)` and `fp = (ptr + 16 x24, len - x24)`. `DotOwnT.PreT` (or `DotSafe2T.PreS2`) and `TableSumcheckT.Ctx.cp`/`fp` (`ESl`) ask each slice `Owned` **even when empty**: `(a + n ≤ NEXT ∨ sp ≤ a)`. `I252` gives the powers only `VecT`, whose `BufT` says nothing of the pointer when the capacity is `0`. Counterexample to `S4` as stated: length `0`, capacity `0`, pointer `0x50000000` (between `NEXT` and the stack), `x24 = 0`: the check passes and `table_sumcheck`'s `cp` is not `Owned`, so its contract cannot be applied. With the conjunct: the check leaves `len = x24 + 3` with no wrap, so `len >= 3`, capacity `>= 3`, the buffer `Live`, every sub-slice `Owned`. S3 can prove it: step 176 sets `x27 = x24 + 3`, step 249 passes it as `powers`' `a3`, `PowersT.PostT` gives `vecLen = a3`, and `x24` is callee-saved through `grinding_bits`, `grind_check`, `sample`, `powers`.

The totals `(x25, x26)` have the same empty-pointer problem but need no cut change: if `x26 ≠ len - x24 (= 3)` then `dot` aborts (`VerifyKeccakT.NeSpecT`, `neT`, no other precondition); if `x26 = 3` the totals' capacity is at least `3`, so their buffer is `Live`.

### `I524` (pc 1048): `x13 = 5`

Proposed conjunct: `R .x13 = 5#64`.

Why: step 518 sets `x13 = 5`; at 526 the code checks `x13 <u [sp + 0x28]` (the rows' count) before reading row 5's words (`[x16 + 0x118]` at 527, `+0xf8`, `+0x100`, `+0x110` at 531 to 533). With `x13` unconstrained, `x13 < n` does not give `5 < n`, so those loads are not provably in a window (`n = 1`, `x13 = 0`).

### `I524` and `I541`: the claims' length word

Proposed conjunct (both): `M.getMem (top + 18446744073709551336#64) = M.getMem (top + 18446744073709550464#64) + 2#64` (`[sp + 0x3d8] = [sp + 0x70] + 2`).

Why: in `S7`, after pushing the outputs' claim at index `x22 = [sp + 0x3d8]` (577 to 582) the code sets `x22 = [sp + 0x70] + 3` (583, 584) and never stores the length back; `I661`'s `ClaimsV c q n` with `[sp + 0x2c8] = q + 48 n` (stores 649 to 659) takes `n = x22`, which is the true length `[sp + 0x3d8] + 1` only if `[sp + 0x3d8] = [sp + 0x70] + 2`. S5 establishes it at 516 to 523 (`x22 = [sp + 0x70] + 2` stored at `sp + 0x3d8`); `verify_keccak` writes neither word (its `Out` is its slot and the transcript), so S6 carries it.

### Not checked

S7 past these: whether `ring_switch` (61)'s and `committed`'s posts give the boxed claim's `WeightT` that `I661` asks (the earlier defence flags it), the `grow_one` contract at 566. S5 in full.

## D2. `WalkT/S4Keep.lean`

- `base_call_b`: `BaseM` and `OpeningsT` of the proof across a call from `sp top` whose `out` lies in `[top - 1264, top - 104)`, given the callee's `TranscriptAtT` and the word `tr + 328` kept; also the frame read outside `out` and every word below `NEXT`. From `MemOk.call_at`, `OwnedT.of_next`, and `openings_keep_b` with the proof's words kept (the proof `Owned` at `top`: below `NEXT` or above `top`).
- `base_st_b`: the same across a store at a frame word below the slots apart from the transcript's 360 bytes (`MemOk.slot`, `TranscriptAtT.of_get`).
- `layS_keep_b`, `w3_keep_b`, `claimsV_keep_b`, `busForms_keep_b`: each kept by a memory agreeing below `NEXT` and on its frame words, `NEXT` no lower (`LayW.keep`, `VecFormT.keep_below`, `vecT_keep`, `BufT.mono`).
- `openings_keep_b`: a copy of `VerifyWhirT.openings_keep` (its module is not built in this worktree's `.lake`; importing it would rebuild a chain).
- Evidence: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkT.S4Keep` -> `Build completed successfully (5115 jobs).`; lines at most 120 characters; no `sorry`.

## D3. What S4 looks like once `I252` changes (probe, run directory `P4.lean`)

The executor run from `I252` at pc 504 with `stop [570]` and `using [hpf, dotSafe2 hdot, hts]` takes about 4 s and leaves: the six `PreS2` goals of `dot` (the slices' `Owned`, `InWin`, alignment, in the words above), `TableSumcheckT.Ctx` at the call (the memory: four stores at `sp + 0..0x18` over `dot`'s), and the final `Total` goal with the post as `hret3_*` (`TranscriptAtT`, `OwnedT`, word 328, `RowsT`). Needed besides `S4Keep`: hypotheses `hst`, `hnx`, `hW'` (callee windows) in the context before `rv_introT` (as `Drops.lean`), a sealed `table_sumcheck` wrapper (pre: stack pointer, `sret = sp + 0x2c0`, `[sp + 0x18] = tr top`, `BaseM`, the six argument conjuncts; post: `BaseM`, `OpeningsT`, the frame kept outside the slot and the transcript, below `NEXT` kept, `RowsT`), and a `dot` wrapper splitting `x13 = x11` (`dotSafe2`) from `x13 ≠ x11` (`neT`). Callee contracts: `Runtime.Aborts` of `panicFmt`, `DotOwnT.specT` and `VerifyKeccakT.NeSpecT` of `dot`, `TableSumcheckT.specT`.

## Not done

`S4`, `S5`, `S6`, `S7`: all waiting on the cut changes of D1 (S5 because its end cut changes).

## Where to look hardest

- D1's three claims against the template (`runW7f/walk.txt`, steps 176, 249 to 284, 297/298, 323, 516 to 533, 554 to 584, 649 to 660).
- Whether `I252`'s conjunct is better stated as `Owned` of the powers' elements (S3 can prove either; the length form is what the code computes).

# Session 2 (parts S4 and S6)

Base: `2fbef2b2c` (the cuts with the three conjuncts of Session 1's D1). Branch `formal/rv64mc-total-t6-1-t11`, worktree `/home/devops/leanEthereum/leanVM-t11`. Head: see the commits below (the defence itself is not committed).

## Commits

- `5dfca883a` feat(formal): walk's part S4 (WalkT.S4Defs, WalkT.S4: s4)
- `ce19c97af` feat(formal): walk's part S6 (WalkT.S6Defs, WalkT.S6: s6)
- `bb1ae6cf0` feat(formal): committed's safety contract for walk's call (WalkT.S7Committed: cmSafe)

## Status

`S4` and `S6` are proved, each exactly of `Cuts.lean`'s type. `S5` and `S7` are not (below). No `Cuts.lean` change was needed for S4 or S6. No `sorry` under `Rv64mc/` (probes `S4p.lean`, `S6p.lean` here). No `maxHeartbeats` raised: each executor run takes 3 to 4 s.

## S4 (`Proof/WalkT/S4.lean`, `S4Defs.lean`)

```lean
theorem s4 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needP needD needT : Nat} (hnP : 1264 + needP ≤ need) (hnD : 1264 + needD ≤ need)
    (hnT : 1264 + needT ≤ need) (hpf : Runtime.Aborts env p L.panicFmt.idx needP)
    (hdot : Multilinear.DotOwnT.specT env p L.dot.idx needD)
    (hne : Keccak.VerifyKeccakT.NeSpecT env p L.dot.idx needD)
    (hts : Bus.TableSumcheckT.specT env p L.tableSumcheck.idx needT) : S4 env p i need
```

`hne` is discharged by `VerifyKeccakT.neT` (needs `Aborts` of `assert_failed`), `hdot` by `DotOwnT`'s total, `hts` by `TableSumcheckT`'s total, `hpf` by the panic chain.

- **What**: `B4` (the frame objects at `I252`: `BaseM`, openings, `LayS`, `W3`, `ClaimsV`, the bus point `VecOk`, the powers' `VecT`, its length `n + 3`) with `B4.keep` (by memory agreement below `NEXT` and on the frame words `[sp+0x50, sp+0x98)`, the `Layout`, the powers' header) and `B4.call` (through `base_call_b`). `dot_sealed`: `dot` from `DotPre = PreS2 ∨ a3 ≠ a1` (by `dotSafe2` or `neT`). `dot_pre`: the call's `DotPre` from the powers (`len = n + 3`, so the split leaves 3 elements, live) and the totals' `VecOk` (if their length is not 3, the right disjunct). `TsPre` (sealed): the call's registers in terms of the memory `M` before `dot`, the two stack words `table_sumcheck` reads (`[sp] = [sp+0x88]`, `[sp+0x18] = tr top`), `Frame (sp top) (InRange (sp top) 32) M M'` with the frame's other words kept, code, static, `B4 M`. `st4` gives these from `dot`'s frame and the four stores. `ts_mid` moves `B4` to the call's memory (transcript by `TranscriptAtT.of_get`, the proof's words below `NEXT` or above `top`). `ts_sealed` builds `TableSumcheckT.Ctx` (each conjunct from `B4` at the call: tables `VecT` with length 6, log heights `VecT`, forms from `W3`, `cp`/`fp` from the powers' split, `eq` from the bus point's `VecOk`) and gives `TsPost` = `I285`'s memory facts, with `RowsT` from the call's memory `M'` as `I285`'s `M0` (the claims' `BufT` at `M'` from `B4 M'`).
- **Why sealed**: the executor leaves exactly three goals (the two pres and the continuation at 570), each closed by one lemma; no setMem chain is reasoned about in the run's context.
- **Evidence**: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkT.S4` -> `Build completed successfully (5125 jobs).`, no warning from `S4Defs`/`S4`; `#guard_msgs` pins `s4`'s axioms to `[propext, Classical.choice, Quot.sound]`.

## S6 (`Proof/WalkT/S6.lean`, `S6Defs.lean`)

```lean
theorem s6 (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needB needS needK : Nat} (hnB : 1264 + needB ≤ need) (hnS : 1264 + needS ≤ need)
    (hnK : 1264 + needK ≤ need) (hpb : Runtime.Aborts env p L.panicBoundsCheck.idx needB)
    (hsi : Runtime.Aborts env p L.sliceIndexFail.idx needS)
    (hvk : Keccak.VerifyKeccakT.specT env p L.verifyKeccak.idx needK) : S6 env p i need
```

- **What**: `B6` (`BaseM`, openings, `LayS`, `W3`, the claims at `sp+0x3c8` `ClaimsV`, `[sp+0x3d8] = [sp+0x70] + 2`). `row5_w`: the sixth row's header words (`q + 248, 256, 272, 280`) in a window and aligned once `a3 = 5 < n` (the check at 526): this is where `I524`'s `x13 = 5` is used. `VkPre` (sealed): registers, the row's point `OwnSlice` and its values from the 40th on, 25 of them, `OwnSlice` (`OwnSlice.of_bufT`, `drop 40`, `take 25`; `64 < len` from the check at 529), `B6`. `vk_sealed` gives `VerifyKeccakT.PreT` and `VkPost` = `B6`, the claims' length word kept, `ResOk`. `I541`'s `x22 = [sp+0x3d8]` follows from `I524`'s and the kept word.
- **Evidence**: `lake build Rv64mc.Proof.WalkT.S6` -> `Build completed successfully (5121 jobs).`, no warning; axioms pinned.

## Not done

- **S7** (I541 to I661). Read from the template (`runW7f/walk.txt` 541 to 661), what its proof needs:
  - **Finding: `committed` (57) has no usable contract at step 609.** `CommittedT.specT` asks `Committed.Pre env ps`: a model list `ps` with every placement `OptPlacementAt` (tag word `0` or `1`). `walk` knows of the `Layout`'s placements only `VecT 24` (`LayW`, = `build_layout`'s `LayT`), so no `ps` exists to instantiate it. **Done**: `WalkT.S7Committed.cmSafe : HoldsT env p i need (CmPre env) (fun _ _ _ _ => True) Committed.Out` over `committed`'s template (`CmPre`: the slice `x12 = 0 ∨ InWin x11 (24 x12) ∧ aligned`, the slot `InWin x10 24`, aligned), proved like `CommittedT.safe` with `x13 < x12` from the bound check; the executor closed the frame goals itself. S7's proof takes it as `cmSafe env p L.committed.idx L' hp'` (its template hypothesis) instead of `CommittedT.specT`. Evidence: `lake build Rv64mc.Proof.WalkT.S7Committed` -> `Build completed successfully (4453 jobs).`, axioms pinned. Walk uses nothing of its result but the tag at `[sp+0x2c0]` (step 613) and two words copied into the box.
  - The boxed claim's `WeightT` (I661) comes from `RingSwitchT.OkW` alone: the box's words `+0..+16` are `[sp+0x2d0..0x2e0]` (the weight's first vector, `OkW`'s `VecT (slot+16)`) and `+24..+40` are `[sp+0x2e8..0x2f8]` (`VecT (slot+40)`), stored via `0x420/0x428/0x410/0x418` and registers; the tag word is that vector's capacity, `< 2^59` by `RawVecT`, so the two niche cases of `WeightT` are vacuous and its third case holds. Box `InWin 64`, aligned, owned: `BoxNewUninitSpecT`'s post. So no cut change is needed for that.
  - `grow_one` (62, `GrowOneSpecT 8 48`) at 566 on `sp+0x3c8` when `x22 = cap`: its `GrowOnePost`/`RawVecT` give the claims' new buffer; the earlier claims' points must be carried across the move (check that `GrowOnePost` states the copied bytes, as `Grown`).
  - The push (577 to 582) writes the new claim's point header from the keccak result's outputs point (`ResOk`'s third conjunct, `VecT (slot+48)`), only on the path `[sp+0x2f0] ≠ -1` (559); then `x22 = [sp+0x70] + 3` = new length by `I541`'s `[sp+0x3d8] = [sp+0x70] + 2`. On the other path `x22 = [sp+0x3d8]` unchanged.
  - `ring_switch` (61) at 589: `RingSwitchT.PreT` (slot `sp+0x2c0` 64 bytes, the point vector moved to `sp+0x440` `VecT` from `ResOk`'s first conjunct (stores 556 to 558), the slices `(x12, x13)` = `ResOk`'s second vector's pointer and length).
  - `I661`'s `Away M (sp+0x458) q (48 n)`: the claims' buffer (heap, allocated before the box) apart from the frame header and from the box (fresh after it).
  - Exits to `X192` at 618, 627, 631 (and 623 `slice_index_fail` is `Aborts`): `Mem` from `BaseM`, `LayW` from `LayS`, the forms' `BufT` from `W3`.
  The same sealing pattern as S4/S6 applies (one sealed pre/post per call; `B4.keep`-style keep lemma for the frame objects).
- **S5** (I285 to I524): not started (the column claims' loop with `clone`/`reserve`/`grow_one`, `from_elem` (58), `multilinear_eval::<K>` (59) twice); Session 1's list of its needs stands.

## Where to look hardest

- `TsPre`'s frame form (`Frame (sp top) (InRange (sp top) 32) M M'`): `dot`'s frame writes nothing at or above `sp`, the stores only `[sp, sp+0x20)`; `st4` proves it, `ts_mid` uses it to move `B4` and the transcript.
- `ts_sealed`'s `cp`/`fp` (`ESl`): both slices of the powers are owned and in a window because `len = n + 3` and the check `n ≤ len` leave `len - n = 3` with no wrap (`pw_buf`).
- `s6`'s window goals: the executor leaves eight (the four header loads), closed by `row5_w` through a `PLift`ed implication on the bound check; a plain `first | exact ...` over them timed out (defeq of distinct literal offsets), so each is closed by position.

# Session 3 (part S7)

Base: `bb1ae6cf0`. Branch `formal/rv64mc-total-t6-1-t11`, worktree `/home/devops/leanEthereum/leanVM-t11`. Probes in `scratchpad/runW7f-c/`.

## Commits

- `dffd1d5c0` feat(formal): S7's inner cuts, the keccak result's branch, grow_one's sealed contract (WalkT.S7Defs, S7A: pa0, S7Calls: go_sealed)
- `caa5c8ce9` feat(formal): labels 541 to 585: the grow and the push (S7A: pa1, pa2; S7Push: push_ok)
- `041991553` feat(formal): labels 585 to 632: ring_switch and committed (S7Calls: rs_sealed, cm_sealed; S7B: pb1, pb2)
- `3f49c2f0a` feat(formal): labels 632 to 634: the box (S7Fin: J634, pb3a)
- `a6d09dc7f` feat(formal): S7a proved (S7End: fin_ok, pb3b, s7a)

## Result

```lean
theorem s7a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needG needR needC needB : Nat} (hnG : 1264 + needG ≤ need) (hnR : 1264 + needR ≤ need)
    (hnC : 1264 + needC ≤ need) (hnB : 1264 + needB ≤ need)
    (hgo : Runtime.GrowOneT.GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG)
    (hrs : Whir.RingSwitchT.specT env p L.ringSwitch.idx needR)
    (hcm : HoldsT env p L.committed.idx needC (CmPre env) (fun _ _ _ _ => True) Rv64mc.Spec.Layout.Committed.Out)
    (hbox : Runtime.BoxNewUninitT.BoxNewUninitSpecT env 80 p L.boxNewUninit.idx needB) : S7a env p i need
-- S7a env p i need := Part env p i need 1082 I541a [(1322, I661), (384, X192)]   (WalkT.S7Defs)
```

`hcm` is discharged by `WalkT.cmSafe env p L.committed.idx L' hp'` (committed's template), `hgo` by `GrowOnesT`'s instance for `RawVec<ColumnClaim>`, `hrs` by `RingSwitchT.total`, `hbox` by `BoxNewUninitT.total`. Axioms pinned `[propext, Classical.choice, Quot.sound]`. Evidence: `campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkT.S7End Rv64mc.Proof.WalkT.S7Calls` -> `Build completed successfully (5195 jobs).`, no warning from the `S7*` modules; no `sorry`, `native_decide`, `bv_decide`, `maxHeartbeats`; lines at most 120 characters.

## Finding: `S7` as `Cuts.lean` types it is not provable; `S7a` from `I541a`

Two gaps in `I541`, each read from the template (`runW7f/walk.txt` 541 to 661):

1. **Empty column claims.** When the outputs' claim is `None` (label 559 jumps to 585), the count at `I661` is `[sp+0x3d8]` unchanged. `I661` asks `ExtendDesugaredT.Away M (sp+0x458) q (48 n)` unconditionally (although `ExtendDesugaredT.PreT` asks it only when the claims are not empty). With `n = 0` and capacity `0`, `ClaimsV`'s `BufT` says nothing of the pointer `q`; `q = sp+0x460` satisfies `I541` and falsifies `Away`. `I541` has `[sp+0x3d8] = [sp+0x70] + 2` but as a bit-vector equation (wraps for `[sp+0x70] = 2^64 - 2`).
2. **The push's stores into the claims' buffer** (labels 577 to 582, at `q + 48 n`, `n < cap`). They keep `walk`'s frame (`Mem`, a `MemOk` from the entry `m`) only if the buffer lies at or above `NEXT` at the entry (`MayWrite`'s fresh region), and keep the `Layout` (`LayS`), `W3`'s bus forms and the proof's openings only if their heap words are apart from the slot. `I541` says neither: `ClaimsV` gives only `BufT` (live, below `NEXT`), so the slot may alias a `Layout` table or a form.

`S7Defs.I541a := I541 ∧ [sp+0x3d8] ≠ 0 ∧ FreshC env top regs m M [sp+0x3d0]`, where `FreshC ... q := ∃ M0, NEXT m ≤ NEXT M0 ≤ q, NEXT M0 ≤ NEXT M, LayS M0, W3 M0, OpeningsT M0 (regs .x13), M agrees with M0 below NEXT M0, at and above top, and on the frame words of the Layout and W3` (the claims' buffer allocated after those objects). `S7a := Part env p i need 1082 I541a [(1322, I661), (384, X192)]`. Who gives it: `S5`, where the column claims' vector is built (take `M0` the memory just before its buffer is allocated; the count is the bus claims' count, `< 2^58` by `I285`'s `ClaimsV`, plus 2); `S6` carries both conjuncts (`verify_keccak` writes its slot and the transcript only; `VkPost` keeps the length word; below `NEXT` and above `sp` kept). The coordinator either adds both conjuncts to `I524` and `I541` in `Cuts.lean` (then `S7a = S7`) or keeps `I541a` and asks `S5`/`S6` for variants (`S6a` is `s6` with the two conjuncts carried, a copy of `S6.lean`). Rejected: making `Away` conditional in `I661` (fixes gap 1 only, and `S8` would need re-checking).

## The pieces (each a `Part`, each executor run 3 to 7 s, no `maxHeartbeats`)

Inner cuts (`S7Defs`): `J559` (pc 1118, after the five frame stores 554 to 558), `J569` (1138, before the push), `J585` (1170, before `ring_switch`), `J606` (1212, before `committed`), `J632` (1264, before the box), `J634` (`S7Fin`, 1268, the box allocated). `R7` = `LayS ∧ W3 ∧ ClaimsV` of the claims' header with a given count.

- `pa0 : Part 1082 I541a [(1118, J559), (384, X192)]` (`S7A`): the `Err` tag (545 to 624 to 627) through `x192_out` (three result stores keep `Mem` by `mem_out`, `LayW.keep`, the forms' `BufT`); the frame stores by `st7`.
- `pa1 (hgo : GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG) : Part 1118 J559 [(1138, J569), (1170, J585)]`: `None` to `J585`; full claims through `go_sealed`. **`GrowOnePost` gives the moved bytes** (`Grown`'s third conjunct, bytes of the old capacity copied), so no second contract: `claimsV_grown` rebuilds every claim's point header in the new buffer (`Transcript.getMem_of_bytes`, `RingSwitchT.vecT_copy`), as `VerifyWhirT.gluedT_grown` does. The new buffer is fresh after the call (`Grown`'s `Fresh`), so `FreshC` moves (`FreshC.reloc`, `FreshC.keep`).
- `pa2 : Part 1138 J569 [(1170, J585)]`: the six stores at `q + (n <<< 5 + n <<< 4) + k` in windows (`push_w`, closed by position from a `PLift`), `push_ok` (`S7Push`): `MemOk.fresh` per store (slot at or above `NEXT m`), the transcript by `of_get`, the openings, `LayS`, `W3` from `FreshC`'s `M0`, the claims one more (`ClaimsV` with the new element's point `vecT_of` of the outputs' point, `ResOk`'s third conjunct, stashed at `sp+0x430/0x438`), the new count `x22 = [sp+0x70] + 3 = n + 1` from `I541`'s length equation.
- `pb1 (hrs : RingSwitchT.specT ...) : Part 1170 J585 [(1212, J606), (384, X192)]` (`S7B`): `rs_sealed` (pre: slot `sp+0x2c0` 64 bytes, point `sp+0x440` `vecT_of` from `ResOk`'s first vector moved at 556 to 558, `s = (x12, x13)` from `ResOk`'s second vector's `VecOk`; post: `BaseM` by `base_call_b`, `OkW`'s two vectors as `VecOk` words); `Err` (594 to 628 to 631) by `x192_out`; the four stores 602 to 605; `cm_of_lay` (the placements' slice from `LayW`'s `VecT (a+96) 24`).
- `pb2 (hcm : HoldsT env p L.committed.idx needC (CmPre env) (fun _ _ _ _ => True) Committed.Out) : Part 1212 J606 [(1264, J632), (384, X192)]`: `cm_sealed` from `cmSafe` (`base_call_k`: `BaseM` across a call not writing the transcript); `Err` (613 to 618) by `x192_out`.
- `pb3a (hbox : BoxNewUninitSpecT env 80 p L.boxNewUninit.idx needB) : Part 1264 J632 [(1268, J634)]` (`S7Fin`).
- Label 623 (`slice_index_fail`) is reached only from label 48 (`S1`), not from `S7`: no `Aborts` hypothesis needed.

## Not done

- `S7` itself (from `I541`) is false as a statement for the states of gaps 1 and 2: the coordinator must strengthen `I524` and `I541` in `Cuts.lean` by `I541a`'s two conjuncts (then `s7a` proves `S7` by `rfl` on the definitions after moving them), or keep `I541a` and get `S5a` (to `I524` with the two conjuncts, from where the column claims are allocated) and `S6a` (a copy of `s6` carrying them: `VkPost` keeps the length word, `FreshC.keep` across `verify_keccak`'s frame, which writes only its slot `[sp+0x2c0, +88)` and the transcript).
- `totalA`'s composition with `S7a` in place of `S7` (it needs the `I524a` variant of `S5`/`S6`).

## Where to look hardest

- `FreshC`'s formulation (D above): whether `S5` can give it as stated.
- `go_sealed`'s pre: `GrowPreT 8 48` from `ClaimsV` (alignment of the column claims' element `8`).
- `rs_sealed`'s `Apart` of the point header `sp+0x440` from the slot: `[top-176, top-152)` vs `[top-560, top-496)`.
