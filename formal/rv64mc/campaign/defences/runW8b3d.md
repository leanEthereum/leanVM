# Defence: wave 8 track B3d (MainSpecB: `walk` 42 with no abort)

- Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-boolb-b3d`.
- Base `2a93966ac`; stage 2 head 37fae90c3; batch 2 head 0518a72a0, diff range `37fae90c3..0518a72a0`.
- Commits: `445b7069e` (stage 1: `Proof/WalkB/Defs.lean`), `37fae90c3` (stage 2: thirteen parts, `Proof/WalkB/{S0,S1,P45,S2,S3,S6,S8,S9,P66,S10,Exits}.lean`; `README.md`, `notes/walk-obligations.md`).

## Stage 1: the contract, the budget, the joins (`Proof/WalkB/Defs.lean`, commit `445b7069e`)

### D1. The contract `specB`

- **What.** `CtxB env top regs m` (structure): `st`, the proof's (`a3`) stream empty or `Placed`; `bc`, `∃ bc, Spec.Walk.BytecodeAt env m a1 bc`; `pos`, `ESumBlocksB.PosW env m top (vecPtr m a1) 0 (vecLen m a1) (min len 2^14)` (`len` the word at `a1 + 24`); `fit`, `NEXT + wB ≤ heapEnd`. `PreB := WalkT.PreT ∧ CtxB (x2)`, `specB := HoldsT env p i need PreB WalkT.PostT WalkT.Out` (no stopping set).
- **Why.** Each conjunct is what a callee's no-abort precondition reads and only `walk`'s caller can give: the stream `Placed` is `Transcript::new`'s `TnPreB` addition (`WalkB.KeepsNext`) and, through the transcript's proof word, every transcript callee's `StreamPlaced`; `BytecodeAt` is `build_layout`'s functional precondition (`BuildLayoutF.PreFA`, needed for `LayoutAt` and `LayoutOkI`, which 48 asks); `PosW` is 48's `CtxB.pos` (from `Bytecode::new`'s `BPos`, carried by `main`); `fit` is the budget. Nothing else is added: the bytecode's and proof's ownership and windows are `WalkT.Ctx`'s; the ground state is set by `Transcript::new` inside `walk` (D3).
- **Pre at the call site** (`verify_execution` 214, a tail call; `main` 7 through it): `WalkT.PreT` as `VerifyExecutionT` discharges it; the stream and `BytecodeAt` from `main`'s decoder (`Tracks.agrees`, `St.pub`) and `Bytecode::new`'s functional post; `PosW` from `Bytecode::new`'s `BPos` (owed by `main`, `notes/total-status.md`'s note for 215/161); `fit` from `main`'s heap accounting.
- **Post users.** None beyond `HoldsT`'s calling convention: `verify_execution` tail-calls `walk`, `main` reads `a0` only.

### D2. The budget `wB`

- **What.** Allowances `cS1 = 10^4` (next_scalars(8) `4351` and `alloc(48)` `55`), `cP45 = 6·10^7` (`blBud 6`), `cS2 = 10^4` (next_scalars(2) `565`, `read_ood` `64·30 + 160`), `bbB = 8.5·10^8` (48), `cS3 = 10^4` (`powers`, `87`), `cS4 = 3·10^6` (`ts e 6 3`, `e < 64`), `cS5 = 2·10^6` (S5's loop: 153 clones of at most `1031`, the reserves and pushes, `from_elem`, two `mlkBudget`), `cS6 = 2.1·10^7` (`vkB n 12 ≤ 20888844`), `cS7 = 10^6` (`rsBudget` at 64 slices `60916`, `box` `87`, a push), `cS8 = 2·10^7` (`edBudget` at 160 claims, `15556310`), `cS9 = 10^5` (`grow_one<StackClaim>` at capacity `≤ 161`, `39367`), `cP66 = 2^24` (`svBudget`). Prefix sums `k1`..`k9`, `wB := k9 + cP66`.
- **Claims.** `k_vals`: `wB = 973907216`; `wB_lt : wB < 2^30` with headroom `wB_room : 2^30 - wB = 99834608` (9.3%); `wB_heap : wB ≤ 0x78000000 - 0x20000000` (`1476395008`). Closed bounds proved: `cS1_ok`, `cP45_ok` (`blBud 6 ≤ 6·10^7`, `decide +kernel`), `cS2_ok` (`n ≤ 30`), `cS3_ok`, `cS4_ok` (`e < 64`, linear in `e`), `cS6_ok` (`n ≤ 27`, `d ≤ 12`, from `vkB_le`), `cS8_ok` (`K ≤ 160`, `L ≤ 1`, `n ≤ 30`), `cS9_ok` (`c ≤ 161`), `cP66_ok` (`≤ 512` claims, `svBudget_lt`). `cS5` and `cS7` are sums the parts S5 and S7 bound per call (not yet proved). No compounding: every allowance is a constant, every size bounded by a check before the call (`log_memory`, `stack_log ≤ 30`, `log_steps ≤ 30`, depth `< 64`, claims `≤ 160`).
- **Whose `Fits`.** `wB` is part of `main`'s: `main` calls `verify_execution` after the decoder's reservations and `Bytecode::new` (`nbBudget(n)`, about `1.4·10^8` at `n = 2^16 - 1` by B3a's `#eval`), so `main`'s `mB ≈ 2.1·10^6 + 1.4·10^8 + wB ≈ 1.116·10^9 ≤ 1476395008`, a margin of about `3.6·10^8` (estimate, B3a's figures; `main`'s proof states it).

### D3. The joins

- **What.** `TB env top m c M` (ground `none` at `tr top`, `StreamPlaced` at `tr top`, `NEXT ≤ NEXT₀ + c`) on every cut from `I23B` (`c = 0`) to `I691B` (`k9`); at `I285B` and `I541B` the ground state only unless the slot holds `Err` (the cut precedes the result's check). `BcB` (`BytecodeAt` and `PosW` in the current memory) to `I129B`. `LayM env M a P` (`∃ l bc, BuiltLayoutAt env M a l bc ∧ LayoutOkI l ∧ RowsOk l ∧ P l`) from `I85B` (at the slot) and `I129B` on (at `sp + 0x200`), with `P` the shape facts later calls read, at their memory words: `OodW` (the out-of-domain point's length word is `stack_log`, for 66's `Eq` claim), `BusX` at `I138B` (48's forms `FormsOut`, the point of `pDepth l` elements for 54's `Shape.hEq` via `LayoutOkI.heights`, three totals for `dot` at 526, at most four claims fitting the layout), `ClaimsFit` (the column claims' `ExtendDesugaredB.ClaimOk` and their count: `≤ 4` to `I285B`, `≤ 159` at `I524B`, `I541B`), `RowsW` (54's six rows, row `j`'s point `heights[j]` and values `TABLE_WIDTHS[j]` long and `Placed`, for the bounds at 1052 and 1058 and the table claims' points), the Keccak result's shape at `I541B` (`VerifyKeccakB.PostXL`'s, for `ring_switch` and the outputs' claim), `ItFit`, `SC` and `Away` at `I661B` (64's `ClaimsOk`, `PlAway`, the ring claim's `StackClaimsOk`), `SC` with the count at `I665B`, the slice's `StackClaimsOk` and `Placed` at `I691B`. The exits keep `WalkT`'s `X201`, `X236`, `X192`, `X712`.
- **Why.** As `BusBalB.Defs`: one interface fixed before the parts, so parts are proved independently; facts at memory words so a part's executor reads them without unfolding the Model; the Model layout kept whole (`LayM`) so each memory fact is derivable at the cut that first needs it.
- **Evidence.**

```
$ campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/Defs.lean 900 8
time 7.86 s, peak 6919652 KB
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkB.Defs > defs2.log; echo rc=$?
rc=0
```

Pins `[propext, Classical.choice, Quot.sound]` on `wB_lt`, `cP45_ok`. Lines at most 120 characters, no en or em dash (checked by a character count).

## Stage 2: the parts (commit `37fae90c3`)

Proved by four workers against `Defs.lean`, each part a theorem over `walk`'s template taking its callees' no-abort contracts (the `...W` `Table` statements, heap use included) as hypotheses. Every module built separately (`lake build Rv64mc.Proof.WalkB.<M>`, rc 0, no warning from these modules); pins `[propext, Classical.choice, Quot.sound]` on each main theorem; no heartbeat raised. The workers' fragments follow verbatim (`W1.md` to `W4.md`).

Interface deviations (decisions taken, to fix at assembly):

- `S0B` is proved as `s0aB` from `I14aB := I14B ∧ (memory at or above top as at entry)`: `Ctx` does not keep the result (`Out`, at or above `top`) apart from the proof header, so `ProofT` at the cut does not follow from `I14B`; the prologue gives the extra conjunct exactly as `WalkT.totalA` does. The ground tag after `Transcript::new` is by a new contract `tnGround` (over a copy of `SpongeNewT.total` with the tag word `0`), since the functional `Spec.Transcript.New.spec` needs `ProofAt`, which `CtxB` does not give. Its `Table` instance (index 43, and `NewGround.spongeG`) is owed.
- `S8B` is proved (`s8B`) and also as `s8X` to `I665X`, `S9B` as `s9X` from `I665X` to `I691X`, `P66B` as `p66X` from `I691X` (`p66B_of`): `I665B` states `LayM` only at the cut's memory, which does not separate the layout from the buffer `extend_desugared` allocated and `S9` stores into (`I665X` carries it at `I665`'s `M0`), and `I691B` omits `a2 = stack_log`, which 66's `StackClaimsOk log_n` reads. Both are `Defs.lean` oversights of mine; the back end composes through the X cuts.
- Duplicated helpers (`S2H.*` from `S8`, private copies in `S1`, `S3`, `S6`) exist because workers could not import each other's unbuilt modules; a golf pass can de-duplicate now that all are built.

### Fragment W1

# W1 defence: `S0B` and `S1B` (wave 8 track B3d)

## What

New files (no existing file edited), in `/home/devops/leanEthereum/leanVM-t5/formal/rv64mc`:

- `Rv64mc/Proof/WalkB/S0.lean`
  - namespace `Rv64mc.Proof.Transcript.NewGround`: `SpongePostG`, `SpongeG` (Sponge::new's total contract with the tag word `0` in the post), `spongeTail`, `spongeG` (proof over `Sponge::new`'s template, same callee contracts as `SpongeNewT.total`), `PostKG`, `tnTail`, `tnKept` (`TranscriptNewT.kept` with the tag kept, over `SpongeG`).
  - namespace `Rv64mc.Proof.WalkB`: `bcB_keep`, `streamPlaced_of`, `I14aB`, `S0aB`, `TnGround`, `tnGround`, `NewPostB`, `newSealedB`, `s0aB`.
- `Rv64mc/Proof/WalkB/S1.lean`: `c1a`, `c1a_k1`, `k1_wB`, `fit_ns`, `fit_al`, `end_al`, private copies of `bcB_keep` / `streamPlaced_of`, `streamPlaced_keep`, `NsWE`, `NsPreB`, `NsPostB`, `nsSealedB`, `ExtS`, `L35B`, `L46B`, `LoopIB`, `s1aB`, `s1loopB`, `AlW`, `AlPre`, `alSealed`, `set6_get`, `s1cB`, `s1B`.

Statements:

- `s0aB (p i L hp hL) (hnN : 1264 + needN ≤ need) (hnew : HoldsT env p L.new.idx needN (TnPreB env) (fun regs m r' m' => TranscriptNewT.PostT env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + 0) (SretOut 360)) (hg : TnGround env p L.new.idx needN) : S0aB env p i need`, where `S0aB = PartB env p i need 28 I14aB [(46, I23B)]` and `I14aB = I14B ∧ ∀ b, top ≤ b → M.getMem b = m.getMem b`. `hnew` is `Table/BoolB3b.transcriptNewW`'s statement verbatim.
- `tnGround (p i) (L : Transcript.New.Link) (hp hL) (hnS : 32 + needS ≤ need) (hsg : NewGround.SpongeG env p L.new.idx needS) : TnGround env p i need`.
- `NewGround.spongeG`: same hypotheses as `SpongeNewT.total` (digest words, memset, keccak_f safe, memcpy), concluding `SpongeG`.
- `s1B (p i L hp hL) (hnN : 1264 + needN ≤ need) (hnA : 1264 + needA ≤ need) (hns : NsWE env p L.nextScalars.idx needN) (hal : AlW env p L.alloc.idx needA) : S1B env p i need`. `NsWE` is `Table/BoolB2b2.nextScalarsWE`'s statement verbatim, `AlW` is `Table/BoolB1a.allocW`'s verbatim. No `Aborts` hypotheses: the abort sites are refuted.

## Why

- **`S0B` itself is not provable from `I14B` (missing fact).** `I14B` gives the memory as `Mem`, whose frame allows the result's 80 bytes (`Out`, at or above `top`) to differ from the entry's; `Ctx` does not put the result apart from the proof header (owned, possibly at or above `top`), so `ProofT` at `M` (asked by `Transcript::new`'s `PreT`) does not follow. This is exactly why `WalkT` proved `S0a` from `I14a` and assembles with `totalA`. I proved the counterpart `S0aB` from `I14aB` (`I14B` plus memory at or above `top` as at entry, the fact `WalkT.totalA`'s prologue gives by `getMem_setMem_top`). The assembly should use a `totalA`-shaped chaining with `s0aB` (or `I14B` should carry the "memory at or above `top` as at entry" conjunct; the prologue establishes it, as in `WalkT.totalA`).
- **Ground after `Transcript::new`.** The brief's route (`Table/TranscriptP8P2b.transcriptNew`, `Spec.Transcript.New.spec`, combined by `HoldsT.of_holds`) is blocked: its precondition needs `ProofAt env m a3 pf` for some Model proof `pf` (stream `LiveVecAt`, i.e. below `NEXT`, and openings as Model Merkle paths `PathAt`), which `PreB`/`CtxB` do not give (`CtxB.st` only says the stream is `Placed`, possibly on the stack; nothing gives the openings' Model values), and also `Safe` for the public input, which may be static data. The total contract only gives `tag = 0 ∨ tag = 1`. So I proved a ground contract over the templates instead: `Sponge::new`'s tail stores `0` into the tag (`SpongeNewT.tail_ok`'s last goal already proved exactly that word), giving `spongeG`, and `Transcript::new`'s tail writes only from offset 328 on, giving `tnKept` (the executor closed the kept tag itself; the tag goal at the call's return is `hret1_20`). `TnGround` is taken with `AbortStop` and combined with `transcriptNewW`'s statement by `HoldsT.and_post`, so `s0aB` needs no new `Table` theorem beyond `TnGround`'s.
- **`BcB` kept.** `bcB_keep`: `BuildLayoutF.bytecodeAt_keep` (header owned, buffers live) and `ESumBlocksB.PosW.keep` with `BlocksReprT.blocksW_of` from `BcT`'s `BlocksT`; the empty blocks vector is the vacuous case (its pointer need not be owned). Used with `Agree env top M X` from each call/store.
- **`S1B` abort sites**: label 46 (`x18 = 0`, pc 1472), 48 (`x18 ≤ 6`, pc 1238, the `slice_index_fail` path), 68 (`x18 = 7`, pc 1488) are refuted from `(R .x18).toNat = 8` (`NsPostB`'s `LenEq` at `count = 8`, loaded at `sp + 0x2d0`); label 53 (`alloc` null, pc 1480) from `AllocPost`'s `next ≤ r` and `Windows.next_ge`. The executor is run with these pcs as `stop`s, so no abort callee contract is used.
- **Budget**: `nsBudget` at `8` is `c1a = 4351`; `alloc(48)` uses `55`. `Fits` for each from `CtxB.fit` and `c1a + 55 ≤ k1 ≤ wB` (`c1a_k1`, `k1_wB` via `k_vals`); arithmetic over variables only (`fit_ns`, `fit_al`, `end_al`), no `omega` over closed budget constants.
- **`TB` across alloc and stores**: ground word and `NEXT` word through the six fresh stores by `set6_get` (addresses below `a + 48 ≤ heapEnd ≤ nextAddr < tr top`), through `alloc` by its frame (`keep1_1`, at or above its `sp`); stream `Placed` by `streamPlaced_keep` with the transcript's proof address from `BaseM`.

## Claims

- No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, no `maxHeartbeats` change. Lines at most 120 characters, no dashes.
- `#print axioms` pins: `s0aB`, `tnGround`, `NewGround.spongeG`, `s1B` depend on `[propext, Classical.choice, Quot.sound]` only.
- `S1.lean` duplicates `bcB_keep` and `streamPlaced_of` as `private` theorems because `S0.lean` is not built yet; once built, `S1.lean` can import `WalkB.S0` and drop them.

## Owed to the coordinator (Table / assembly)

- `Table` instance of `NewGround.spongeG` (as `TranscriptT3.spongeNew`: `CopyUseT.digestWords`, `VecT.memset`, `HashT.keccakFT env hd`, `CopyUseT.memcpy`, four `by decide`), then `tnGround` at `Transcript::new` (index 43) as `TranscriptT3.transcriptNew`.
- The assembly must chain `s0aB` (from `I14aB`) like `WalkT.totalA`, or `I14B` must be strengthened; `S0B` as stated is not proved.

## Evidence

From `formal/rv64mc` with `export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S0.lean 1800 8
rc=0
time 15.25 s, peak 8078804 KB

timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S1.lean 1800 8
rc=0
time 16.08 s, peak 7458100 KB
```

(`lean-check.sh` passes `-DwarningAsError=true`, so a `sorry` or failed `#guard_msgs` axioms pin would fail the check.)


### Fragment W2

# W2: `P45B` and `S2B` (wave 8 track B3d)

## What

* `Rv64mc/Proof/WalkB/P45.lean`: `p45B : P45B env p i need`, from `hn : 1264 + need45 ≤ need`,
  `h45 : BlW env p L.buildLayout.idx need45` (the statement of `Table/BoolB1e19.buildLayoutW`: `BuildLayoutB.PreB` to
  `BuildLayoutT.PostT` and `NEXT ≤ NEXT + blBudget`, `OutT`, no stop) and `h45f : BlF env p L.buildLayout.idx need45`
  (the body of `Table/LayoutP8P5oE.buildLayoutW`, `specWA`: `∀ bc rows, HoldsW ... (PreFA env bc rows) (PostF env bc rows) OutT`).
* `Rv64mc/Proof/WalkB/S2.lean`: `s2B : S2B env p i need`, from the four `1264 + needX ≤ need` and
  `hcp : CpWB` (`Table/BoolB0.memcpyW`'s statement), `hns : NsWE` (`Table/BoolB2b2.nextScalarsWE`: `NextScalarsB.PreB`
  to `NextScalarsEB.PostE` with `nsBudget`), `hfh : FhWB` (`Table/BoolB2a7.digestFromHalvesW`, `VerifyWhirB.FhW`'s
  body), `hro : RoWB` (`Table/BoolB2a5.readOodW`). No `panic_bounds_check` contract is taken: both bounds sites are
  refuted.

## Why (design)

* `P45B`: `blBoth` combines the two `build_layout` contracts by `HoldsT.of_holds` (the windowed partial contract's
  `Windows` from the total precondition's). `sealed45B` restates it at the one call over `WalkT.CallPre45` (reused) and
  `CallPost45B` (`CallPost45`, `TB` within `k45`, the bytecode's positions, and unless `Err` the bytecode's
  `BytecodeAt` and `LayM` at the slot). `pre45B` discharges `PreB` (`RowsB` from `x14 = 6`, `ArgsPlaced` from `BcT`'s
  ownership and `I73B`'s `Live` rows, `Fits blBudget` by `cP45_ok`, `TB`'s `k1` and `CtxB.fit`, `k45 ≤ wB`) and
  `PreFA` (`WalkT.preT45_at`; the slot owned and `InFrame`; the bytecode owned and a Model bytecode from `BcB`; the
  trusted spec's `Spec.Layout.Apart` and `PreFA`'s separation by cases on the bytecode below `NEXT` or at or above
  `top`; the rows are `rows45`, the six words of the buffer, so `SliceArgs WordsAt` holds by construction and
  `rows ≠ []`). `post45B`: on `Ok`, `ResultLayoutAt` at `none` is the `Err` niche (refuted by the tag), so `some l`
  gives `BuiltLayoutAt`, `LayoutOkI` (`buildLayoutRust_okI`) and `RowsOk` (`buildLayoutRust_rowsOk`), both with
  `rows45_len`; `BytecodeAt` of `regs .x11` is the layout's own (`bus.bytecode`, its word `+144` the argument by
  `LayT`). Ground and stream kept: the slot misses `tr top` and `tr top + 328` and the proof's header
  (`StreamPlaced.frame`); positions kept by `posB_keepF` (every word read is in the owned header or in a buffer below
  `NEXT`, as `BusBalB.PB.posW_at` argues).
* `S2B`: `WalkT.s2`'s three runs with cuts `JB k45` (pc 194) and `JB (k45 + 565)` (pc 234), each `WalkT.J` plus `TB`,
  `BcB` and `LayM` at `sp + 0x200`. Sealed contracts: `cpSealedB` (`NEXT` kept; the destination on the stack, so
  `Placed`), `nsSealedB` (count pinned to `2`, `565 = nsBudget(2)` bytes; `LenEq` gives two elements, so the branches
  to `panic_bounds_check` at labels 108 and 109 (pcs 1511, 1517) are refuted from the tag and length hypotheses),
  `fhSealedB` (`NEXT` kept), `roSealedB` (`vars` pinned to the `stack_log` word, `16..30` by `LayS`; `x12 ≠ 0`;
  `2080 = 64 * 30 + 160` bytes; unless `Err` ground `none` and the point's length the `stack_log` word). The `Layout`
  moves by `builtLayoutAt_move` (headers by `FormInKeep.vecAt_move`, elements and buffers below `NEXT` by `HeapKept`,
  the bytecode by `BuildLayoutF.bytecodeAt_keep`), driven by `WalkT.moved`'s word equalities; kept across the later
  calls by the same lemma with `a = b`. At `I129B`, `(R .x20).toNat = l.stackLog`: `R .x20` is the slot's length word,
  `vecLen = ` the `stack_log` word (`RoPostB`), which is `ofNat l.stackLog` (`BuiltLayoutAt.stackLog`, kept) and
  `l.stackLog < 64` (`LayoutOkI.ok.stackLog`). Budgets: `565 + 2080 ≤ cS2` (`cS2_ok 30`), `k2 = k45 + cS2 ≤ wB`.

## Claims

* No `sorry`, axiom, `native_decide`, `bv_decide`, heartbeat or recursion-depth option; no existing file edited.
* Every abort site in both ranges is either a callee with no stop or refuted (`panic_bounds_check` at labels 108,
  109). The `Err` exits go to `WalkT`'s `X201` and `X236` unchanged.
* Names that could clash with other workers' in `Rv64mc.Proof.WalkB`: S2's element-keep helpers live in
  `Rv64mc.Proof.WalkB.S2H` (they duplicate those in the uncommitted `WalkB/S8.lean`: `live_word`, `formsAt_keep(H)`,
  `tableAt_keep`, `busBlockAt_keep`, `optPl_keep`); `posB_keepF` (P45, `kb`/`kt` form) and `S2H.posB_keepS` (Agree
  form) are the same argument twice because S2 cannot import P45 before it is built. Dedupe candidates for the
  assembly.

## Evidence

```
cd formal/rv64mc && export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/P45.lean 1800 8   # rc=0: time 4.15 s, peak 7265316 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S2.lean 1800 8    # rc=0: time 13.98 s, peak 7536136 KB
```

Both files end with `#guard_msgs` pins: `p45B` and `s2B` depend on `[propext, Classical.choice, Quot.sound]`.


### Fragment W3

# W3 defence: `walk`'s back end with no abort (wave 8 track B3d, stage 2)

Worktree `/home/devops/leanEthereum/leanVM-t5`, project `formal/rv64mc`. New files only (no existing file edited, nothing committed): `Rv64mc/Proof/WalkB/Exits.lean`, `S10.lean`, `S8.lean`, `P66.lean`, `S9.lean`.

## What

| part | status | file, theorem | callee contract hypotheses |
| --- | --- | --- | --- |
| `E712B`, `E192B`, `E236B` | done | `Exits.lean`: `e712B`, `e192B`, `e236B` | as `WalkT.e712/e192/e236`: `DropT.DropSpecT` (68), `DropSliceT.DropSliceSpecT env 24` (69), `DropLayoutT.SpecT` (70), each with `1264 + needD ≤ need` |
| `S10B` | done | `S10.lean`: `s10B` | `hfin : HoldsT env p L.finish.idx needF (WalkT.FinPre env) (fun _ _ _ _ => True)` (no stopping set; `WalkT.finishSafe` proves it at every `env`), `1264 + needF ≤ need` |
| `S8B` | done | `S8.lean`: `s8B` | `hext : HoldsT env p L.extendDesugaredFilterMapH564fde45.idx needE (ExtendDesugaredB.PreB env) (PostB ∧ NEXT ≤ NEXT + edBudget) ExtendDesugaredT.Out` (exactly `BoolB3b2.extendStackWeightsW`'s statement), `1264 + needE ≤ need` |
| `P66B` | not done as stated; done from `I691X` | `P66.lean`: `p66X : PartB env p i need 1382 I691X [(1404, I702), (1424, X712)]`, `p66B_of` | `h66` = `BoolB2a7.verifyStackedOpeningW`'s statement at `env` (`VerifyStackedOpeningB.PreB` to `PostT ∧ NEXT ≤ NEXT + svBudget`, `Out`), `1264 + need66 ≤ need` |
| `S9B` | not done as stated; done from `I665X` to `I691X` | `S9.lean`: `s9X : PartB env p i need 1330 I665X [(1382, I691X), (384, X192)]` | `hg` = `BoolB1a2.growOneStackClaimW`'s statement (`GrowOnePreB env 8 80` to `GrowOnePostB ∧ NEXT ≤ NEXT + growOneBudget`, `GrowOut`), `1264 + needG ≤ need` |
| (`S8` to `I665X`) | done | `S8.lean`: `s8X : PartB env p i need 1322 I661B [(1330, I665X), (384, X192)]` | as `s8B` |

`WalkT.ret_ok` needs no restating: it takes no abort hypothesis.

## Why (the two missing facts)

1. **`I691B` lacks `a2`.** `verify_stacked_opening`'s `PreB` asks `StackClaimsOk (regs .x12).toNat ...`: `log_n` is `a2`, loaded at label 689 (pc 1378) from the `Layout`'s `stack_log` word `sp + 0x2a8`, before the cut at label 691 (pc 1382), and not written from 691 to the call (697). `I691` and `I691B` say nothing of `R .x12`, so from `I691B` the callee may be called with any `log_n`, and its `PreB` cannot be discharged. Fix: `I691X` (in `P66.lean`) is `I691B` with `(R .x12).toNat = l.stackLog` inside the `LayM` predicate (same `l`). The producer (`S9`) establishes it: label 689's load reads `sp + 0x2a8`, which the stores keep, and `BuiltLayoutAt.stackLog` with `LayoutOk.stackLog` (`< 64`) gives the value (`fin691X`, last bullet).
2. **`I665B` places the `Layout` only at the state itself.** When the stack claims' vector has room (no `grow_one`), `S9` stores the claim into its buffer at `ptr + 80 len`, which `I665` only places at or above `I665`'s `M0`'s `NEXT` (allocated by `extend_desugared`). `I665B`'s `LayM env M (lay top)` says the `Layout`'s objects are below `M`'s `NEXT`, which does not separate them from that buffer, so `LayM` at the state after the stores does not follow. Fix: `I665X` (in `S8.lean`) carries its own `M0` with `G`, the frame from `M0` (writes only `Hdr`), the room fact, and `LayM env M0 (lay top) (fun l => OodW top M l ∧ SC l.stackLog (scl top) M ∧ len ≤ 161)`. The producer (`S8`) establishes it with `M0` the `I661B` state, where `I661B`'s `LayM` holds (`fin665X`, `s8X`). From `M0` the stores and `grow_one`'s writes are all above `M0`'s `NEXT` or in `Hdr`, so `builtLayoutAt_keep` applies.

Proposed amendment of `Defs.lean`: `I665B := I665X`, `I691B := I691X` (then `S8B := s8X`, `S9B := s9X`, `P66B := p66X`, and `s8B` becomes redundant). Without it, `S9B` and `P66B` as stated stay open.

## Claims

- `builtLayoutAt_keep` (`S8.lean`): `BuiltLayoutAt env M a l bc` is kept by any `X` with `HeapKept env M X`, the `Layout`'s 192 bytes and its bytecode's 64-byte header kept (its pointer aligned, below `2^64`). Reusable by other parts (the brief's "keep lemma for `BuiltLayoutAt`"); `layM_keep` lifts it to `LayM` at `lay top` for calls that write only `Hdr` in the frame.
- `tb_keep` (`S8.lean`), `tb_keepW` (`S9.lean`): `TB` kept when the transcript (frame) and the proof's header (owned at the entry: below the entry's `NEXT` or at or above `top`) are kept and `NEXT` does not drop.
- `sealedB`: `ExtendDesugaredB.PreB` at the one call from `I661`, `ItFit` (`ClaimsOk` verbatim after `x11 = slot top`), `Away` (`PlAway` after `M.getMem (slot + 16) = lay top`, from `I661`), and `Fits edBudget` from `cS8_ok` (claims `≤ 160` from `ItFit`, length `1` from `I661`, `stackLog ≤ 30` from `LayS`'s word `sp + 0x2a8`) and `NEXT + cS8 ≤ heapEnd` (`TB` within `k7`, `CtxB.fit`, `wB = k7 + cS8 + cS9 + cP66` by `rfl`, `linarith`). Post: `I665B`'s length bound from `PostB` (`≤ 1 + 160`), `SC` at `nOf (lay top) M = l.stackLog`, `NEXT` within `k8`.
- `sealed66B`: `VerifyStackedOpeningB.PreB` from `I691X`: `PreT` by `WalkT.preT_at`, `StreamPlaced` from `TB`, `StackClaimsOk` at `a2`, `Placed`, `Fits svBudget` by `cP66_ok` (at most `162 ≤ 512` claims) and `NEXT ≤ NEXT₀ + k9`, `wB = k9 + cP66`.
- `sealedGB`: `GrowOnePreB` at the call, which happens only when the vector is full (`GPreB` carries the branch's `len = cap`), so the capacity is the length `≤ 161`: bytes below `2^63`, `8 ≤ 80`, `Fits` by `cS9_ok`. Post `GPostB` adds the first `len` claims' words moved (from `Grown`'s bytes, `words_of_bytes`) and `NEXT` within `cS9`; `NEXT` at `I691X` within `k8 + cS9 = k9`.
- Every abort site in the ranges is unreachable because every callee contract taken has no stopping set and `PartB` accepts none; the executor closed all branches without an abort exit.

## Evidence

All from `formal/rv64mc` with the `COMMON.md` environment, one Lean process at a time:

```
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/Exits.lean 1800 8   ->  time 3.71 s, peak 6874136 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S10.lean 1800 8     ->  time 5.86 s, peak 7073532 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S8.lean 1800 8      ->  time 3.06 s, peak 7008524 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/P66.lean 1800 8     ->  time 3.48 s, peak 6931472 KB
```

`S9.lean` imports `WalkB.S8` and `WalkB.P66`, which are not built; it was checked as a scratch file combining `S8.lean`'s keep lemmas and `I665X`, `P66.lean`'s `I691X` and `S9.lean`'s body (`runW8b3d/w3/combine2.py` writes `runW8b3d/w3/Comb2.lean`):

```
python3 .../runW8b3d/w3/combine2.py .../runW8b3d/w3/Comb2.lean
timeout 2000 campaign/scripts/lean-check.sh .../runW8b3d/w3/Comb2.lean 1800 8      ->  time 6.11 s, peak 7247752 KB
```

Each file pins its main theorems' axioms with `#guard_msgs` (`[propext, Classical.choice, Quot.sound]`). No `sorry`, `axiom`, `native_decide`, `bv_decide`, no `maxHeartbeats` raise, no line over 120 characters, no dashes.

Pitfall met: in `tail671X` the register goal `a2 = (stores).getMem (sp + 0x2a8)` closed by `rfl` pushed the check over the 8 GB cap (killed at about 8.5 GB); `rw [Tactic.rf_get_x12]` closes it at no cost.

## For the coordinator

- Build order: `WalkB.S8`, `WalkB.P66`, then `WalkB.S9` (it imports both). `Exits`, `S10` import only committed modules.
- Table instantiation: `e*B` with `RuntimeT.dropVecStackClaim`, `VecT.dropVecVecForm`, `VecT6c.dropLayout` (as `WalkT`'s); `s10B` with `WalkT.finishSafe`; `s8B`/`s8X` with `BoolB3b2.extendStackWeightsW`; `p66X` with `BoolB2a7.verifyStackedOpeningW` at `e₀.lowerHeap h` (or its `env` instance); `s9X` with `BoolB1a2.growOneStackClaimW`.


### Fragment W4

# W4: `S3B` and `S6B` (wave 8 track B3d, stage 2)

## What

Two new files, nothing existing edited, nothing committed:

- `formal/rv64mc/Rv64mc/Proof/WalkB/S6.lean`: `s6B : S6B env p i need`.
- `formal/rv64mc/Rv64mc/Proof/WalkB/S3.lean`: `s3B : S3B env p i need`.

Both are over the template (`p i L hp hL`) and take only callee contracts at the same `env` and the `need` bounds:

- `s6B`: `(hnK : 1264 + needK ≤ need)` and `hvk : HoldsT env p L.verifyKeccak.idx needK (Keccak.VerifyKeccakB.PreB env) (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out` (`Table/BoolB2b5.verifyKeccakW`'s statement). No `panic_bounds_check` / `slice_index_fail` hypothesis: both bounds sites are refuted.
- `s3B`: `hnK hnG hnC hnS hnW : 1264 + need_ ≤ need` and five contracts, each the statement of its `Table` theorem: `hnc` (`BoolB1e.nConstraintsW`: `Layout.TableB.OpPre` to `NConstraintsPost ∧ NEXT + 0`, default `Out`), `hgb` (`BoolB3b.grindingBitsW`), `hgc` (`BoolB1c.grindCheckW`: `GrindCheckB.PreBP` to `GrindCheckB.PostB ∧ NEXT + 0`, `GrindCheck.Out`), `hsa` (`BoolB1c.sampleW`: `SampleT.PreT` to `SampleB.PostB ∧ NEXT + 0`, `Sample.Out`), `hpw` (`BoolB1b3.powersW`: `PowersB.PreB` to `PowersT.PostT ∧ NEXT + powBudget`, `SretOut 24`).

## Why (structure)

`S6B` copies `WalkT.s6` / `vk_sealed`. `vkSealedB` is `vk_sealed` over the no-abort contract: `VkPreB` adds to `VkPre` `Ground` and `StreamPlaced` at `tr top` (from `I524B`'s `TB`), `a2 = M[sp+0x2b0]` (`log_steps`, `≤ 30`) and `8 < a3 ≤ 12` (`depth`), and `NEXT + cS6 ≤ heapEnd`; `Fits vkBudget` by `cS6_ok` (`log_steps - 3 ≤ 27`). `VkPostB` exports `VkPost`, `NEXT ≤ NEXT' + cS6`, `StreamPlaced`, `HeapKept`, the `Layout`'s 192 bytes kept, the words at or above `top` kept, the `OodW` word and the claims' pointer word kept, and `PostXL` restated at the frame word `M[sp+0x2b0]`. `fin541B` turns these into `I541B`'s B part (`layM_keepA`, `claimsFit_keep`, `logSteps_word`). The bounds checks: label 526 (`5 ≥ rows`, stop at pc 1518) refuted by `RowsW`'s count `6`; label 529 (`64 ≥ values.len`, stop at pc 1496) refuted by row 5's values `wOf 5 = 92` long.

`S3B` copies `WalkT.s3`'s three runs (`s3a`, `s3loop`, `s3c`) as `s3aB`, `s3loopB`, `s3cB`, carrying besides `WalkT`'s `C3`/`L170`: `XB3` (stream `Placed`, `LayM` with `OodW`, `ClaimsFit` of `sp+0x90`/`sp+0x70` at most 4, `sp+0x88` = `pDepth`, `FormsQ` of `sp+0x78`/`sp+0x80`), `Ground` at `tr top`, `NEXT ≤ NEXT m + k48`, `x26 = 3`, and in the loop `x24 = ofNat (ncPart j)` and `TabOps` (the six tables' opcode words `= j`, below `NEXT`). `xb3_intro` builds `XB3` after the fourteen stores from `I138B`'s `LayM`/`BusX` and `BusResW` (via `claimsV_of`, `vecT_buf`); `XB3.keep` carries it under exactly `WalkT.M3.keep`'s hypotheses (`Agree`, `FrameW` words kept) plus the proof's address word. The loop discharges `OpPre` by `TabOps` (`tabOps_of`: `LayoutOkI.ok.tables = tablesRust`, `tablesRust_push`'s opcode `k`), and ends with `ncPart 6 = nConstraintsRust.sum` (`decide`). `grind_check` gets `Ground`/`StreamPlaced` kept through the stores, `n_constraints` and `grinding_bits` (`keep1_1`); `sample`'s `PostB` resets `Ground` whatever the grind left; `powers` gets `x13 = x24 + 3`, `toNat = sum + 3`, `Fits powBudget` by `cS3_ok`; after it `Ground` is kept (`pwOut` misses `tr top`) and `NEXT ≤ NEXT m + k48 + cS3 = k3`. The `X192` exit is `WalkT`'s, unchanged.

The `Layout` keep lemmas (`builtLayoutAt_keep` and its helpers) are copied from W3's uncommitted `WalkB/S8.lean` (private in both of my files); `layM_keepA`, `claimOk_keep`, `plAt_lt`, `claimsFit_keep`, `claims_below` are new (public in `S6.lean`, private copies in `S3.lean`, since neither file can import the other unbuilt).

## Claims

- No `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`; axioms pinned: `s3B`, `s6B` depend on `[propext, Classical.choice, Quot.sound]` (`#guard_msgs` in each file).
- No `maxHeartbeats` raise, no `maxRecDepth` raise.
- No existing statement changed; no existing file edited. Every cut I start from (`I138B`, `I524B`) sufficed; no missing fact.
- Lines at most 120 characters (checked by character count), no em/en dashes.
- New public names do not collide with other `WalkB/*.lean` files (grep over `^theorem|def`).

## Evidence

From `formal/rv64mc`, with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`:

```
$ timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S3.lean 1800 8   # rc=0
time 8.96 s, peak 7348672 KB
$ timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S6.lean 1800 8   # rc=0
time 4.89 s, peak 7211972 KB
```

(`lean-check.sh` passes `-DwarningAsError=true`; the axiom `#guard_msgs` pins are inside the checked files.)




## Not done

Stopped after stage 2 (partial), committed; stage 3 not started.

- `P48B` (around `verify_bus_balance` 48): blocked. `BusBalB.PostB` gives only the ground tag and `FormsOut`; `I138B` needs, unless `Err`, the point of the push layout's depth (for 54's `Shape.hEq`), three totals (for `dot` at 526, `DotB` asks equal lengths) and the claims (at most four) `ClaimOk` in the layout (for 64). A third contract of 48 (as `TableSumcheckBL` for 54) is owed. Recorded in `notes/walk-obligations.md`.
- `S4B` (around `table_sumcheck` 54): blocked. Each row's point `heights[j]` long (`RowsW`, for the table claims' `ClaimOk` and S5's clones) is only in `TableSumcheckBL.specLF`, which needs the functional `TableSumcheckW.PreF` that the no-abort proof does not carry. A no-abort contract with `RowsPt` is owed. Also the `split_at` panic at 506 lies in `S4B`'s range (`I252B` gives `x24 = nConstraintsRust.sum` and the powers' length `x24 + 3` for it).
- `S5B` (the column claims' loop, 153 clones, reserves, two `multilinear_eval::<K>`, the allowance `cS5` unproved) and `S7B` (outputs' claim with `ClaimOk` of `QKECCAK`, `ring_switch`, the ring claim's `StackClaimsOk`, `cS7` unproved): feasible against the cuts, not started (memory and context budget).
- Stage 3: `total` (chaining `s0aB` and the X cuts), `preB_lower`, `within`, the `Table` theorems (each hypothesis instantiated by its `...W` theorem; `tnGround`'s instance), the ledger row, `verify_execution` 214. None started; no ledger row added since no `Table` theorem exists.
- `main`'s headroom with `wB` is an estimate (B3a's figures), not a lemma.


## Where to look hardest

- `I138B`'s `BusX` and `I285B`'s `RowsW`: they state what 48 and 54 must give and their current no-abort contracts do not (below); check they are what the later parts need and no more.
- `CtxB.pos` at `top` versus 48's `CtxB.pos` at its own stack top (`sp`): `pos_keep` with `top' ≤ top`.
- `cS5` and `cS7`: allowances not yet backed by a proof.
- `tnGround` (`WalkB/S0.lean`): a new contract over a copy of `SpongeNewT`'s proof; check its post (the tag word `0` at the transcript's sponge) against `TranscriptOkB.Ground`.
- `S2H.builtLayoutAt_move` and `S8`'s `builtLayoutAt_keep`: what the move and keep require (the heap below `NEXT`, the 192 header bytes, the bytecode's 64 bytes).

## Batch 2: the remaining parts, the chaining, the `Table` theorem (`37fae90c3..0518a72a0`)

Commits (own): `a13d1579a`/`e417ee959` (DefsX, Total, Lower, VerifyExecution, BoolB3d's `tnGround`), `c969983fe` (S2X, P48X, S3X), `4b51f133e` (S4X), `c80b22d7e` (S6X, S7X), `02b8a6234` (RingSwitchPt, BoolB3d2), `df5fa2e61` (S5 loop), `81c429917` (plain merge of `formal/rv64mc-safety` at `c2b025d6c`, on the coordinator's instruction; README conflict resolved by re-applying this branch's one insertion), `0bff63b8c` (DefsY, P45Y, S2Y, P48Y), `4d828512f` (Table composition; S2's helpers renamed), `04381ae36` (S5X), `0518a72a0` (`walkB`, `verifyExecutionB`, ledger, README, walk-obligations).

### Result

`Table/BoolB3d.walkB : WalkB.specB env (liftProg fns) Idx.Verifier.Walk Needs.Verifier.Walk` and `verifyExecutionB` (214) hold with **no owed hypothesis**: only environment facts (`WalkT6.walk`'s list plus `hlo : 0x78000000 ≤ env.staticLo`, which `BoolB2c8` needs). Pins `[propext, Classical.choice, Quot.sound]`. The two parallel tracks' contracts were merged mid-batch and are used directly:

- 48: `BoolB2c8.verifyBusBalanceWC` (`BusBalBC.PostBC = PostBX ∧ PostCl`) with `BusT7c4.verifyBusBalanceC` (`specTC`, for `CF`). The claims' `ClaimOk` needs `PlFit m M' la`, from `plFitM_of_built` with `BusColsOk l` (from `buildLayoutRust_busCols` in P45), so `DefsY` carries `BusColsOk` inside `LayM` from `I85Y` to `I129Y`.
- 54: `BoolB3e.tableSumcheckPW`; `DefsX.H54Pt` is its statement with `PostP` unfolded (checked: `exact tableSumcheckPW ...` against `H54Pt`).
- A third owed fact surfaced in S7 (finding of W7): `I661B`'s `SC` needs the boxed ring weight's point length (`a0 + 32` after `ring_switch`) to equal its argument's (`a1 + 16`); no contract stated it. Proved: `Proof/Whir/RingSwitchPt.pt` over `ring_switch`'s template (`RingSwitchT`'s run with its two ends restated), `Table/BoolB3d2.ringSwitchPt`.

### The statements recorded for the parallel tracks (as defined in `DefsX.lean`; now superseded, see above)

- `h48X : H48X env p L.verifyBusBalance.idx need48 := HoldsT env p j need (BusBalB.PreB env) (fun regs m r' m' => (BusBalB.PostB env regs m r' m' ∧ PostXX48 env regs m m') ∧ (env.next m').toNat ≤ (env.next m).toNat + BusBalB.bbB) BusBalT.Out`, `PostXX48` verbatim `BusBalBX.PostXX` (unless `Err`: `∀ l bc, LayoutAt env m (x11) l bc → len(x10 + 48) = pDepth l`, `len(x10 + 96) = 3`), i.e. `BoolB2c7.verifyBusBalanceWX`.
- `h48C : H48C env p j need := HoldsT env p j need (BusBalB.PreB env) (fun regs _ _ m' => Claims48 regs m') BusBalT.Out`, `Claims48`: unless `Err`, `len(x10) ≤ 4 ∧ ∀ j < len, ClaimOk (ptr + 48 j) (x11) m'`. Discharged instead by `BoolB2c8`'s `PostCl` under `PlFit` (above); `P48X` (over `H48X`, `H48C`) is kept but no longer on the chain (`P48Y` is).
- `h54Pt : H54Pt env p L.tableSumcheck.idx n54 := HoldsT env p j need (TableSumcheckB.PreB env) (fun regs m r' m' => (TableSumcheckB.PostB env regs m r' m' ∧ RowsLenP54 env regs m m') ∧ (env.next m').toNat ≤ (env.next m).toNat + TableSumcheckB.tsBudget regs m) TableSumcheckT.Out`, `RowsLenP54` verbatim `TableSumcheckB.RowsLenP` (`RowsXP` unfolded to `RowsX ∧ PtX54`), i.e. `BoolB3e.tableSumcheckPW`.

### D4. The strengthened cuts (`DefsX`, `DefsY`)

- **What.** S5 and S7 store into the column claims' buffer; `WalkT` proves them from `I285s`/`I541s` (`H5`). The B parts need the same of the Model layout: `RelB` (agreement below `NEXT` outside the buffer, at and above `top`, on the `Layout`'s 192 bytes) and `H5B` (a Model layout `l`, `LayoutOkI`, `RowsOk`, kept by every `RelB` memory), with `H5B.keep`, `H5B.reloc` (buffer grown), `H5B.of_fresh` (from 48's fresh claims), and `relink` (two Model layouts at one address agree on `stack_log` and heights, heights at most 30 by `LayoutOkI.heights` and `LayoutBounds.blocks`). Cuts `I129X` (`x19 = -1`), `I138X` (`CF`, `H5B` of the result's claims), `I252X`, `I285X`, `I524X`, `I541X` (`H5`, `H5B`, count nonzero), `I85Y`, `I129Y` (`BusColsOk`).
- **Why.** `H5B` carries its own `l` because a closure over every `l` at a memory after the buffer exists would need the layout's footprint (uniqueness of the Model layout), which no lemma gives; `relink` reconnects the cut's `l` where shape facts read it.
- **Evidence.** `lake build Rv64mc.Proof.WalkB.DefsX` rc 0; pins on `H5B.of_fresh`, `relink`.

### D5. Chaining, lowering, the tail call

- `Total.totalP`: prologue to `I14aB` (`i14aB_entry`: `NEXT` kept by `Env.next_setMem_stack`, `BcB` and the stream by `agree_entry`), then `s0aB`, `S1B`, `P45Y`, `S2Y`, `P48Y`, `S3X`, `S4X`, `S5X`, `S6X`, `S7X`, `s8X`/`I665X`, `s9X`/`I691X`, `p66X`, `S10B`, exits, `ret_ok`.
- `Lower.preB_lower` (at `hE = NEXT + wB`: `Ctx` lowered by `InWin.lower` with each object owned or `Placed`, the proof's stream by `CtxB.st`, `BytecodeAt` field by field) and `Lower.within` (`HoldsT.within` with `B = wB`).
- `VerifyExecution.totalB`: `tail_totalS` with no stopping set.

### D6. Allowances proved

- `cS5` (2,000,000): loop `487` per claim (at most 157) plus `25000` per row (6), `room5`; tail `cT5 = 230520`; together `cS5_all`, over variables (W5).
- `cS7` (1,000,000): `grow_one` at capacity at most 159 (`23335 ≤ 30000`), `rsBudget` at 64 slices (`60916 ≤ 70000`), box `87 ≤ 100`, `committed` 0: `cS7_ok`, `kC_k7` (W7).
- `cS4`: `cS4_ok` at `eqN = pDepth l < 64` (W4). With these, every allowance of `wB` is proved; `wB = 973907216 < 2^30` (`wB_lt`), `≤ HEAP_END - HEAP_START` (`wB_heap`); part of `main`'s `Fits`.

### Heartbeats

`S5Inner.ilB` 1250000 (measured 832804), `S5TE.d2bB` 425000 (measured 281355), each with a reason comment.

### Evidence

```
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB3d Rv64mc.Proof.WalkB.P48X Rv64mc.Proof.WalkB.S2X > final.log; echo rc=$?
rc=0
Build completed successfully (8652 jobs).
```

No warning from `Proof/WalkB`, `Table/BoolB3d*`, `Proof/Whir/RingSwitchPt`. No `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the batch's files; lines at most 120 characters, no dashes (python check).

### Not done

- `walk`'s heap-use form at the image (`HoldsT ... PreB (PostT ∧ NEXT ≤ NEXT + wB)`): `Lower.within` is proved, but its family `walkB` at every `env.lowerHeap hE` is not, because `LayoutP8P5oE.buildLayoutW` (functional, `P45`) and `BusT7c4.verifyBusBalanceC` (`specTC`, `P48`) are stated under `hend` at `env` only. Route: restate them at `e₀.lowerHeap h` (`HoldsT.of_holds_lower`, `Env.lowerHeap_lowerHeap`), as `BoolB1e19` and `BoolB2a7` do. Recorded in `notes/walk-obligations.md`.
- `DefsX.H48X`, `H48C` and `P48X` are superseded but left in the tree (a golf pass can drop them, with `S2X`).

### Where to look hardest

- `H5B` and `relink` (`DefsX`): that one fixed `l` with the closure suffices everywhere after 48.
- `S5TDefs.pubFit`: the public claims' point is `committed`'s `variables` long and columns 0 and 1 share kappa `log_memory`.
- `RingSwitchPt`: the `PtS` wrapper (a workaround for `rv_symT`'s side-goal closer).
- `p48Y`: `PlFit` from the `LayoutAt` of the carried `l`, not `CtxB.lay`'s existential.

### Worker fragments

#### Fragment W48

##### W48: `S2X`, `P48X`, `S3X` (wave 8 track B3d batch 2)

Worktree `/home/devops/leanEthereum/leanVM-t5/formal/rv64mc`, base `a13d1579a`, with the coordinator's later `DefsX.lean` (`H48X`/`H48C` split). No existing file edited. New files, all in `Rv64mc/Proof/WalkB/`: `S2X.lean`, `P48X.lean`, `S3X.lean`.

###### What

- `S2X.lean`: `s2cX` (copy of `S2.lean`'s `s2cB` concluding at `I129X`) and `s2X : S2X env p i need`.
- `P48X.lean`: `both48`, `posW_lower`, `k48_le`, `fit48`, `nx48`, `pre48B`, `CallPost48X` (irreducible), `sealed48X`, `p48X : P48X env p i need`.
- `S3X.lean`: `relB_of`, `HX` (`H5 ∧ H5B` of the claims, capacity `c`, pointer word `sp + 0x90`), `HX.keep`, cuts `C3X`, `L170X`, `TabIX` (the B cuts with `HX` of `R .x23`), private copies of `S3.lean`'s private helpers (`offs3X`, `vals3X`, `rd3`, `ground_keep3`, `ofNat_add3`, `nc_sum3`), `s3aX`, `s3loopX`, `s3cX`, `s3X : S3X env p i need`.

####### Statements

- `s2X (p i L hp hL) (hnM hnN hnF hnR : 1264 + needX ≤ need) (hcp : CpWB env p L.memcpy.idx needM) (hns : NsWE ... L.nextScalars.idx needN) (hfh : FhWB ... L.fromHalves.idx needF) (hro : RoWB ... L.readOod.idx needR) : S2X env p i need`. Same hypotheses as `s2B`: `CpWB` is `Table/BoolB0.memcpyW`, `NsWE` `Table/BoolB2b2.nextScalarsWE`, `FhWB` `Table/BoolB2a7.digestFromHalvesW`, `RoWB` `Table/BoolB2a5.readOodW` (as in `S2.lean`).
- `p48X (p i L hp hL) (hn : 1264 + need48 ≤ need) (h48X : H48X env p L.verifyBusBalance.idx need48) (h48C : H48C env p L.verifyBusBalance.idx need48) (h48T : Bus.BusBalT.specTC env p L.verifyBusBalance.idx need48) : P48X env p i need`. `h48X` is `DefsX.H48X` (the statement of `Table/BoolB2c7.verifyBusBalanceWX`, owed by track B2c7, not in this tree yet); `h48C` is `DefsX.H48C` (owed by track P6, no `Table` theorem yet); `h48T` is `Table/BusT7c4.verifyBusBalanceC`'s statement.
- `s3X (p i L hp hL) (hnK hnG hnC hnS hnW) (hnc hgb hgc hsa hpw) : S3X env p i need`, the same hypotheses as `S3.lean`'s `s3B` verbatim: `BoolB1e.nConstraintsW`, `BoolB3b.grindingBitsW`, `BoolB1c.grindCheckW`, `BoolB1c.sampleW`, `BoolB1b3.powersW`.

###### Why

- **S2X.** `I129X` adds `R .x19 = -1`, set at label 125 before `read_ood`'s tag test, as `WalkT.s2cs` adds it to `I129`. Only `s2cB` changes: its final `refine` gets `, rfl⟩` (the executor's register file has `x19 = -1` there). `s2aB`, `s2bB` are reused from `S2.lean`.
- **P48X.** `both48`: `H48X.and_post (H48C.mono_stop (False to AbortStop)) |>.and_post (specTC.pre_mono (PreB gives PreTB = PreB.1))`, one contract with `BusBalB.PreB`, no stopping set, post `((PostB ∧ PostXX48) ∧ NEXT within bbB) ∧ Claims48) ∧ PostTC`. `pre48B` discharges `BusBalB.PreB` at the call from `I129B` with the layout `l` from `I129B`'s `LayM` at `sp + 0x200`: `PreTB` by `WalkT.pre48`; `CtxB.bc` its `BcApart`; `gr`, `sp` from `TB`; `lay` as `⟨l, bc, BuiltLayoutAt.bus, LayoutOkI, RowsOk⟩`; `pos` from `BcB`'s `PosW` at `top`, moved to the callee's `sp top` by `posW_lower` (only `PosOwned`'s "at or above top" disjunct depends on the top, and lowers), with `bcA r M = regs .x11` from `LayS`'s bytecode word; `fit` by `fit48` (`NEXT ≤ NEXT₀ + k2`, `NEXT₀ + wB ≤ heapEnd`, `k2 + bbB ≤ wB`, all as atoms after `generalize`). `sealed48X` is `WalkT.sealed48`'s post proof (same frame argument), plus unless `Err`: `TB` within `k48` (`S2H.tb_mk`, ground from `PostX`, `NEXT` by `nx48`); the same `l` kept (`builtLayoutAt_keep` with `HeapKept` from `Agree`, the `Layout`'s 192 bytes from the frame, the bytecode header by `BcT`'s ownership, as `H5B.of_fresh`'s `keep1`); `BusX` (`FormsOut` from `PostX`, depth from `PostXX48` applied to `l`'s `LayoutAt` at the entry memory, totals, `Claims48`); `H5B` by `H5B.of_fresh` with `M1` the call's entry memory and the buffer case from `ClaimsFresh`. `CF` is `sealed48`'s. `p48X` is `p48s`'s run with the sealed contract (no abort goal arises: the contract has no stopping set); `I138X`'s `LayM` uses `I129B`'s `l` and its `R .x20 = stack_log` fact (x20 callee-saved).
- **S3X.** As `WalkT.s3s` repeats `s3`: the three B runs copied with `HX` packed beside the other hidden facts. `s3aX` builds `HX` after the stores: `H5` by `WalkT.h5_intro` (from `I138X`'s `CF`, the stored `W3`, pointer and forms words read by `rd3`); `H5B` by `H5B.keep` from `I138X`'s `H5B` of the result's claims with `RelB` from the stores' `Agree` and the `Layout` `Keeps` already in `s3aB` (`hk`), then the pointer word rewritten (`e90`). Every later call keeps `HX` by `HX.keep` (the same `FrameW` keep function the runs give `M3.keep`; `W5` and the `Layout` lie in `FrameW`, `relB_of`). `I252X` takes `HX`'s two halves at pc 504. The private helpers of `S3.lean` are re-declared privately under new names (they are private there).

###### Claims

- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; no heartbeat or recursion option. `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on `s2X`, `p48X`, `s3X`. Lines at most 120 characters, no em or en dashes (checked with python).
- No abort hypotheses; the only abort-shaped site in P48X (the tag test) goes to `X236` as in `WalkT`, no stopping set accepted.

###### Evidence

From `formal/rv64mc` with `export LEAN_SLOTS=3 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-b3d2-slots`:

```
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S2X.lean 1800 9    rc=0  time 4.42 s, peak 7248148 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/P48X.lean 1800 9   rc=0  time 3.77 s, peak 7258492 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S3X.lean 1800 9    rc=0  time 20.50 s, peak 7523488 KB
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkB.S2X Rv64mc.Proof.WalkB.P48X Rv64mc.Proof.WalkB.S3X
  rc=0 (P48X 8.1 s, S2X 11 s, S3X 21 s), no warning from these modules
```

(P48X was checked after the coordinator's `H48X`/`H48C` change to `DefsX.lean`.)

###### Not done

Nothing in scope. Owed elsewhere: the `Table` theorems for `H48X` (`BoolB2c7.verifyBusBalanceWX`, track B2c7) and `H48C` (track P6) do not exist in this tree yet.

##### W48 follow-up: `P45Y`, `S2Y`, `P48Y` (after the merge of `formal/rv64mc-safety` at `81c429917`)

###### What

New files in `Rv64mc/Proof/WalkB/`: `DefsY.lean` (`I85Y`, `I129Y`, `P45Y`, `S2Y`, `P48Y`), `P45Y.lean` (`CallPost45Y`, `post45Y`, `sealed45Y`, `p45Y`), `S2Y.lean` (`JY`, `s2aY`, `s2bY`, `s2cY`, `s2Y`), `P48Y.lean` (`WC48`, `bothC`, `sealed48Y`, `p48Y`).

- `I85Y := I85 ∧ TB k45 ∧ BcB ∧ LayM (slot top) BusColsOk`; `I129Y := I129 ∧ TB k2 ∧ BcB ∧ LayM (lay top) (fun l => (R .x20).toNat = l.stackLog ∧ BusColsOk l) ∧ R .x19 = -1`. Parts `P45Y := PartB .. 146 I73B [(170, I85Y), (402, X201)]`, `S2Y := PartB .. 170 I85Y [(258, I129Y), (472, X236)]`, `P48Y := PartB .. 258 I129Y [(276, I138X), (472, X236)]`.
- `p45Y (hn : 1264 + need45 ≤ need) (h45 : BlW ..) (h45f : BlF ..)`: `p45B`'s hypotheses (`BlW` is `Table/BoolB1e19.buildLayoutW`, `BlF` the body of `Table/LayoutP8P5oE.buildLayoutW`). `post45B` copied, its Model layout also `BusColsOk` by `buildLayoutRust_busCols hm hlen`.
- `s2Y`: `s2X`'s hypotheses (`CpWB` `BoolB0.memcpyW`, `NsWE` `BoolB2b2.nextScalarsWE`, `FhWB` `BoolB2a7.digestFromHalvesW`, `RoWB` `BoolB2a5.readOodW`). The three runs copied with `JY` (`JB` with `BusColsOk` as `LayM`'s predicate); `layM_move` is generic in the predicate, so only the cuts change, and `s2cY`'s final `layM_imp` keeps `hP`.
- `p48Y (hn : 1264 + need48 ≤ need) (h48C : WC48 env p L.verifyBusBalance.idx need48) (h48T : Bus.BusBalT.specTC env p L.verifyBusBalance.idx need48)`. `WC48` is verbatim `Table/BoolB2c8.verifyBusBalanceWC`'s statement (`BusBalB.PreB` to `BusBalBC.PostBC ∧ NEXT within bbB`, `BusBalT.Out`); `h48T` is `Table/BusT7c4.verifyBusBalanceC`'s. `verifyBusBalanceWX` is not taken: `PostBC = PostBX ∧ PostCl`, so `WC` already gives everything `WX` would. `bothC` = `WC48.and_post (specTC.pre_mono)`; `sealed48Y` is `sealed48X` with the claims from `PostCl` applied to `plFitM_of_built hBC hBL.bus hBL'` (`PlFit` is `PlFitM` by `Iff.rfl`; `hBL.bus` the entry's `LayoutAt` of `I129Y`'s `l`, `hBL'` the same `l` kept to the return). `pre48B`, `CallPost48X` and the run are `P48X.lean`'s (the `I129B` for `pre48B` is rebuilt from `I129Y` by `layM_imp`).

###### Evidence

```
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/P45Y.lean 1800 9   rc=0  time 4.44 s, peak 7456760 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S2Y.lean 1800 9    rc=0  time 17.01 s, peak 7618304 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/P48Y.lean 1800 9   rc=0  time 4.17 s, peak 7272224 KB
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkB.DefsY Rv64mc.Proof.WalkB.P45Y Rv64mc.Proof.WalkB.S2Y Rv64mc.Proof.WalkB.P48Y
  rc=0 (P45Y 4.0 s, P48Y 4.9 s, S2Y 18 s), no warning from these modules
```

Pins `[propext, Classical.choice, Quot.sound]` on `p45Y`, `s2Y`, `p48Y`. Lines at most 120 characters, no dashes. No existing file edited.

###### Not done

Nothing. `DefsX`'s `H48X`/`H48C` and `P48X` are now unneeded for the chain `P45Y`, `S2Y`, `P48Y`.

#### Fragment W4

##### W4: walk's part S4X (labels 252 to 285)

###### What
`s4X : S4X env p i need` (`Rv64mc/Proof/WalkB/S4X.lean`), over the template, with no abort accepted, from `I252X` to `I285X`. Helper modules `S4XA.lean` (the call's arguments, `TableSumcheckB.PreB`) and `S4XB.lean` (`tsSealedX`, 54's contract at the call).

Hypotheses of `s4X` (besides `hp`, `hL`, `1264 + needD ≤ need`, `1264 + n54 ≤ need`):
- `hdot : HoldsT env p L.dot.idx needD (Multilinear.DotSafeT.PreS env) (fun _ m _ m' => True ∧ (env.next m').toNat ≤ (env.next m).toNat + 0)`: verbatim `Table/BoolB1b.dotSafeW`'s statement.
- `h54 : H54Pt env p L.tableSumcheck.idx n54`: DefsX's `H54Pt` as rebuilt by the coordinator (`BoolB3e.tableSumcheckPW`'s statement, `RowsLenP54`), unchanged.

###### Why / Claims
- Abort at label 253 (`len <u n`, panic at label 734, pc 1468): run with `stop [570, 1468]`, the stop goal refuted from `I252`'s `len = x24 + 3` and `I252B`'s `x24 = nConstraintsRust.sum` (`= 2`, `decide`): no wrap.
- `dot` (label 263): `DotSafeT.PreS` via `dot_preB` from `WalkT.dot_pre` (PreS2) and equal lengths: `len - n = 3` and `x26 = 3` (`I252B`). Sealed as `DotPreS4` for the run (unsealed, the executor split `PreS` into six goals). Its post gives `NEXT` kept; the four stores keep `NEXT` (`st4_next`).
- `table_sumcheck` (label 284): `TsPreX` (= `WalkT.TsPreH` + `NEXT M' ≤ NEXT M`, `NEXT M + cS4 ≤ heapEnd`, `Ground`, `StreamPlaced` at `M`, `n` the Model's, `LayM` with `I252B`'s shape facts, `H5B`) gives `PreB` (`preB_of`):
  - `PreT`: `WalkT.ts_sealed`'s argument (`preT_of`, private helpers copied).
  - `Shape` (`shape_of`): tables (six, `TabOps`, opcode `k`, below `NEXT`), heights (six, the `k`-th word `ofNat l.tableLogHeights[k]` from `BuiltLayoutAt.heights`, `≤ pDepth l` by `LayoutOkI.height_le_depth`), `nH ≤ nT`, opcodes `< 6`, `ncSum = ncPart 6 = Σ N_CONSTRAINTS = x28` (`ncSum_eq`, `ncPart_six`), forms from `FormsQ` kept by `formsAt_keepH` (headers live by `W3`'s `BusFormsT`), bus point `Placed` from its `VecOk`. Heap words moved from `M` (before `dot`) to the call's memory by `WalkT.Agree` (dot's and the stores' frame).
  - `Ground`, `StreamPlaced` at `tr M' sp = tr top` (words at and above `top - 1232` unchanged, `ts_mid`).
  - `Fits tsBudget`: `eqN = pDepth l < 64` (`BusSideOk.depth`), `nT = 6`, `nF = 3`, `cS4_ok`; `NEXT M + cS4 ≤ heapEnd` from `TB` (`k3`) and `CtxB.fit` (`wB = k3 + cS4 + ...`).
- After the call, `TsPostX`: `WalkT.TsPostH` (copy of `ts_sealed`'s and `tsH`'s post), `StreamPlaced` (agreement and the proof's address), `NEXT ≤ NEXT M + cS4` (so `≤ NEXT₀ + k4`), `LayM` kept (`layM_keepA`) with `OodW`, `ClaimsFit` (`claimsFit_keep`), and unless `Err`: `Ground` (`PostX`) and `RowsW` from `RowsLenP54` (count `min 6 6`, point `hN j = l.tableLogHeights.getD j 0` via `hts_of`, values `wOf (opN j) = wOf j` and `Placed` from `RowsX`); `H5B` by `H5B.keep` with `RelB` from the agreement and the `Layout`'s 192 bytes.

###### Evidence
From `/home/devops/leanEthereum/leanVM-t5/formal/rv64mc`, with `LEAN_SLOTS=3 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-b3d2-slots`:
`timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkB.S4XA Rv64mc.Proof.WalkB.S4XB Rv64mc.Proof.WalkB.S4X` rc=0, no warnings from these modules; wall 12.6 s, peak 7.4 GB. Each module 3 to 4 s. Axiom pins (`preB_of`, `tsSealedX`, `s4X`): `[propext, Classical.choice, Quot.sound]`. No heartbeat raise, no sorry; lines at most 120 characters, no dashes.

###### Not done
Nothing in the range. Public names added to `Rv64mc.Proof.WalkB` (checked free): `ofNat_addS4`, `pw_bufX`, `streamPlaced_keepX`, `st4_next`, `tabLen_of`, `hts_of`, `opN_eq`, `ncSum_eq`, `shape_of`, `preT_of`, `tsBudget_le`, `preB_of`, `TsPreX`, `TsPostX`, `tsSealedX`, `DotPreS4`, `dot_preB`, `s4X`.

#### Fragment W5

##### W5: `S5X`'s prefix with no abort, `I285X` to label 382 (wave 8 track B3d batch 2)

Worktree `/home/devops/leanEthereum/leanVM-t5/formal/rv64mc`, base `a13d1579a`. New files only, all under `Rv64mc/Proof/WalkB/`: `S5Defs.lean`, `S5Head.lean`, `S5Row.lean`, `S5Inner.lean`, `S5Loop.lean` (1541 lines). No existing file changed.

###### What

`S5X` (`PartB env p i need 570 I285X [(1048, I524X), (384, X192)]`) is **not** proved in full. Proved: its prefix through the column claims' loop, `s5bB`: from `I285X` at label 285 to the error exit `X192` or to a strengthened cut at label 382, `I382B`, with every abort in the range refuted or reached only through no-abort callees. Not proved: the tail 382 to 524 (the public input's point and its two claims).

###### Why the shape

`WalkT`'s loop lemmas (`s5a`, `hd`, `nx`, `pi`, `il`, `rs`, `ol`) take continuations over fixed invariants (`OInv`, `RowI`, `IInv`, `N321`, `I382`) and their memories are related to the first state `Ms` only by `Rl`, which cannot carry the B facts (the running `NEXT` bound, the ground word, the new claims' columns), so they cannot be reused by instantiation. Each is re-run (`s5aB`, `hdB`, `nxB`, `piB`, `ilB`, `rsB`, `olB`) with the T invariant conjoined with the B facts, copying the T scripts.

###### Claims

####### Definitions (`S5Defs`)
- `cb5 k = [5,18,31,38,52,66,158].getD k 0` (the frame's column offsets at `sp + 0x2e0`, stored by the head at labels 307 to 316), `wPre5 k = cb5 k - 5`.
- `kappas_eq`: `columnKappasRust tablesRust a b hs` is the five fixed columns then `replicate width_k (hs.getD k 0)` for the six tables (from `tw_eq : tablesRust.map (width, opcode) = [(13,0),(13,1),(7,2),(14,3),(14,4),(92,5)]`, `decide +kernel`). `kappas_tab`: column `cb5 k + t` (`t < TABLE_WIDTHS[k]`) has kappa `heights[k]`; `kappas_len`: 158 columns.
- `ColFit5 L M a`: the claim's column word (`a + 24`) below `L.placements.length`, and for a `Some q` placement the point length word (`a + 16`) equals `q.variableCount`. `claimOk_of` (`BuiltLayoutAt M la L` and `LayoutOk L` give `ClaimOk a la M`: column below the placements' length word, tag `1` exactly on `Some`, `variables ≤ stack_log` by `LayoutOk.vars`, `nOf` read by `BuiltLayoutAt.stackLog`), `colFit_of` (the converse, for the bus's claims at entry). `tabFit`: a claim of column `cb5 k + t` and point length `heights[k]` is `ColFit5` (`LayoutOk.columns`, `.kappa`, `kappas_tab`).
- `XL5 env top L q l n M`: ground word `0` at `tr top`, `NEXT M ≤ n`, every claim `j < l` `ColFit5 L`, the six column offsets in the frame. Keep lemmas `XL5.keep`, `.push`, `.grow`, `.mono`; in `S5Head`: `XL5.frame` (store into the frame apart from `tr top` and the offsets), `XL5.heap` (store into the claims' buffer at an element not below the length).
- `SB5` (first state `Ms`): `LayoutOkI L`, `L` built at `sp + 0x200` in every memory `RelB` to `Ms` (from `H5B`), `RowsW Ms rq rn L`, `OodW top Ms L` (heights and `stack_log` moved to `H5B`'s `L` by `DefsX.relink`), `Ground`, `StreamPlaced`, `NEXT Ms ≤ NEXT m + k4`.
- Budget: `cC5 = 487` per claim (a clone, `16 * 30 + 7`, heights `≤ 30` by `heights_le` from `LayoutOkI.heights` and the blocks' bounds), `cR5 = 25000` per row (`gaBudget` at a capacity below the length plus the count, `≤ 157`: `(3 * 157 + 8) * 48 + 7 = 22999`, `ga_le`). `cS5_loop`: `487 l + 25000 k + 1000000 ≤ cS5` for `l ≤ 157`, `k ≤ 6`; `room5`: the loop's `NEXT` leaves `1000000` below `heapEnd` (from `SB5.nx`, `CtxB.fit`, `wB = k4 + cS5 + ...`, closed atoms generalized before `omega`). No compounding: the bound is `NEXT Ms + 487 * len + 25000 * rows`, `len ≤ 4 + wPre5 k`.

####### The cuts (`S5Head`, `S5Row`)
`OInvB k` (`OInv` + length word `≤ 4 + wPre5 k` + `XL5` within `487 len + 25000 k`), `RowIB k r P` (+ `s4 = cb5 k`), `N321B k` (length `≤ 4 + wPre5 (k+1)`, `k+1` reserves), `IInvB ... t` (+ `s4 = cb5 k + t`, values `TABLE_WIDTHS[k]`, `k+1` reserves), `I382B Ms c0 q0 rq rn L` (`I382`, at most `157` claims, `XL5` within `487 len + 25000 * 6`).

####### Main theorems (each `#guard_msgs`-pinned; `[propext, Classical.choice, Quot.sound]`, `claimOk_of`, `colFit_of`, `room5` `[propext, Quot.sound]`)
- `s5aB` (`S5Head`): `I285X` at 570 to `X192` (Err) or `OInvB ... 0` at 652, building `SB5` at the entry state and `XL5` (claims `ColFit5` by `colFit_of`, column offsets from the head's stores). Hypotheses: none besides the template, frame and continuations.
- `hdB`: loop head; the branch to label 321 on a row with no values is refuted (`RowsW`: `TABLE_WIDTHS[k] > 0`); the reserve branch carries `cap < len + count`.
- `nxB`, `piB`: no calls.
- `rsB` (`S5Row`): `hdr : HoldsT env p L.doReserveAndHandleGlobal.idx needR (GrowAmortizedB.GrowPreB env) (fun regs m r' m' => DoReserveB.DoReservePostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + GrowAmortizedB.gaBudget regs m) GrowOut`, verbatim `BoolB1a.doReserveW`'s statement. `GrowPreB`'s byte bound, `0 < len + count`, `Fits gaBudget` discharged; claims' words moved to the grown buffer (`grown_word`).
- `ilB` (`S5Inner`): `hcl : HoldsT env p L.clone.idx needC (CloneB.ClonePreB env 16) (fun regs m r' m' => CloneT.ClonePostT env 16 regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + CloneB.cloneBudget 16 regs m) SretVecOut`, verbatim `BoolB1a3.cloneEW`'s statement, sealed as `clSealedB` (`ClPB`/`ClQB`). Each pushed claim `ColFit5` by `tabFit` (`xl_chain`, over the nine stores `chain9`). `maxHeartbeats 1250000` (measured: `Used 832804 heartbeats`, `#count_heartbeats in` on a scratch copy), with a reason comment.
- `olB`, `s5bB` (`S5Loop`): `s5bB p i L hp hL (hn : 1264 ≤ need) (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need) hcl hdr hstk hal hW hC hCB g192 gC : Goes env p i Q ret top rest regs m 570 I285X`, with `gC : ∀ c0 q0 rq rn Ms La bc, H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn → SB5 env top m Ms c0 q0 rq rn La bc → Goes ... 764 (I382B Ms c0 q0 rq rn La)` (as `WalkT.s5ab`'s `gC`, plus `SB5`).

###### Evidence
- Each module checked with `timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/<F>.lean 1800 9` (rc 0; `S5Inner` 31 s, peak 8.8 GB; others under 12 s, about 7.3 GB).
- Final build: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkB.S5Defs Rv64mc.Proof.WalkB.S5Head Rv64mc.Proof.WalkB.S5Row Rv64mc.Proof.WalkB.S5Inner Rv64mc.Proof.WalkB.S5Loop`: rc=0, 60.7 s, peak 9.06 GB (lake plus lean); per module 2.2 s, 12 s, 4.9 s, 37 s, 1.6 s; no warnings from these modules.
- Heartbeats: `ilB` used 832804 (limit 1250000). No `sorry`, `native_decide`, `bv_decide`. Lines at most 120 characters (python), no en or em dashes.

###### Not done (with obstacles)
1. **The tail 382 to 524**, hence `S5X` itself. Needed: B versions of `WalkT`'s `c1`, `c2`, `d1`, `d2a`, `d2b` with the sealed contracts `saK` (`Sponge::sample`, `BoolB1c.sampleW`, budget 0), `hvK` (`BoolB3b.digestHalvesW`), `cmK` (`committed`, `CmPreB`), `feK` (`from_elem`, `BoolB1a3.fromElemEW`, `64 n + 160`), `ckK` (clone again, `cloneEW`), `meK` twice (`BoolB1bI.multilinearEvalKW`, `mlkBudget`), `gwK` twice (`BoolB1a2.growOneColumnClaimW`, capacity `≤ 158`), the `panic_bounds_check` at the empty `from_elem` vector refuted (`from_elem`'s length), carrying `XL5` from `I382B` plus `StreamPlaced` (derivable at any state `St5`-related to `Ms` from `SB5.st`: proof words below `NEXT m`, `tr + 328` the proof address), and at the end `I524X`: `ClaimsFit ... 159` by `claimOk_of` at the final memory's `BuiltLayoutAt` (`SB5.lay` with `RelB.of_rl` of `St5.rel`), the two public claims' `ColFit5` (columns `MEMORY_0 = 0`, `MEMORY_1 = 1`, kappa `log_memory`, point length from the `from_elem`/sample point: still to be related to `L.logMemory`), `RowsW` moved from `Ms` (`RowsS.word`), `OodW` moved (`W5` word kept by `Rl`), `H5B` of the final buffer by `H5B.reloc`, `TB` within `k5` (`room5` leaves `1000000` for the tail's charges). Obstacle: time; the loop alone took the session.
2. **The public claims' point length** against `log_memory`: not examined; the T proof does not track it. If the public point is not `log_memory` long, `ClaimOk` of `MEMORY_0`/`MEMORY_1` fails and `extend_desugared`'s precondition is not met: worth checking before the tail is written.

###### Where to look hardest
- `kappas_tab`/`tabFit`: the claim's column is the frame offset `cb5 k` plus `t` (template labels 334, 357, 368) and table `k` is row `k` (`RowsW` indexes rows by table): if `table_sumcheck`'s rows were not in opcode order, `tabFit`'s height would be the wrong row's.
- `I382B`'s `XL5` budget bound uses `len ≤ 157`, which rests on the entry's claims count `≤ 4` (`I285B`'s `ClaimsFit ... 4`).

##### W5, continuation: the tail and `s5X` (after `df5fa2e61`, base `81c429917`)

###### The risk checked first: the public claims' point length (resolved, provable)
Template labels 402 to 431: `committed(placements, 0)` writes `Result<Placement>` at `sp + 0x2c0`; on `Ok` (tag `0`), `a2` is loaded from `sp + 0x2c8`, the placement's `variables` (`Ok.f0 + variables = 8`), and is `from_elem`'s length (labels 416 to 419, `a1 = 0`); the point is `vec![0; n]` with `point[0]` the sample; both public claims' `+16` words are the clones' lengths (`= n`), their `+24` words `0` (label 470) and `1` (label 516). `committed`'s functional contract (`LayoutLeafT.committed`, `CommittedT.specT`, applied at `L.placements`) gives `ResultPlacementAt` of `L.placements.getD 0 none`, so `placements[0] = some p` and `n = p.variableCount`; `LayoutOk.kappa` and `kappas_eq` give `kappa[0] = kappa[1] = log_memory`, so every placement of columns `0` and `1` has `n` variables, and `LayoutBounds` gives `1 ≤ n ≤ 30` (`pub_res`, `PubLen5`, `pubFit`). No finding.

###### What (new files `S5TDefs`, `S5TK`, `S5TC`, `S5TD`, `S5TE`, `S5`; 1838 lines)
- `S5TDefs`: `XT5` (ground, `NEXT` bound, claims `ColFit5`) with keep lemmas; `PubLen5`, `pub_res`, `pubFit`; budget `cFe5 = 2080`, `cMl5 = mlkBudget (90542)`, `cGr5 = 23191`, `cA5`, `cT5`, `cL5 = 487*157 + 25000*6`; `cS5_all : cL5 + cT5 ≤ cS5`, `fitT`, `nx_k5`.
- `S5TK`: the seven sealed no-abort call contracts. `saKB`, `hvKB` combine the W statement with `WalkT.saK`/`WalkT.hvK` (T contracts derived from the W statements, same precondition) by `HoldsT.and_both`; `cmKB` combines `committedW` and `CommittedT.specT` (`and_post`, as `S7XB.cmSealedX`); `feKB`, `ckKB`, `meKB`, `gwKB` copy `WalkT.feK/ckK/meK/gwK` over the W statements (the T total contracts of these four need `heapEnd = 0x78000000`, so they are not usable at a lowered heap).
- `S5TC`: `c1B` (382 to 416), `xt_fe2`, `c2B` (416 to 440; the `panic_bounds_check` branch at label 420 (pc 1472) refuted: the length is `n ≥ 1`).
- `S5TD`: `J473B`, `J494B`, `F7_get`, `xt_F7`, `d1B` (440 to 473), `d2aB` (473 to 494).
- `S5TE`: `fin524X` (`I524X` from `WalkT.I524a`, `St5`, `XT5`, `SB5`, rows), `push2B`, `d2bB` (494 to 524).
- `S5`: `s5X : S5X env p i need`.
- Changed (own files from `df5fa2e61`): `SB5` takes `regs` and gains `rok` (`RowsOk L`, for `LayM` and `H5B` at `I524X`), `p328` (the transcript's proof word is `a3`, for `tb_of`), `nm` (`NEXT m ≤ NEXT Ms`); `s5aB` supplies them from `H5B` and `St5.base`; the other files only pass `regs` (5 files, 17 insertions, 13 deletions).

###### `s5X`'s hypotheses (each verbatim a `Table` theorem's statement)
`hcl` `BoolB1a3.cloneEW`; `hdr` `BoolB1a.doReserveW`; `hsa` `BoolB1c.sampleW`; `hhv` `BoolB3b.digestHalvesW`; `hcmF` `LayoutLeafT.committed`; `hcmW` `BoolB3b.committedW`; `hfe` `BoolB1a3.fromElemEW`; `hme` `BoolB1bI.multilinearEvalKW`; `hgo` `BoolB1a2.growOneColumnClaimW`; and `1264 ≤ need`, `1264 + need_X ≤ need` for the nine callees. No `Aborts`.

###### Budget (no compounding)
Loop: `NEXT ≤ NEXT Ms + 487 len + 25000 rows`, `len ≤ 157`. Tail: one `from_elem` (`64 n + 160`, `n ≤ 30`), two clones (`16 n + 7`), two `multilinear_eval::<K>` (`mlkBudget`), two `grow_one` (capacity equal to the length, at most `158`): `cT5 = 230520`; each call's `Fits` from `fitT` (`NEXT Ms ≤ NEXT m + k4`, `CtxB.fit`, `wB = k4 + cS5 + ...`); end `NEXT ≤ NEXT m + k5` (`nx_k5`).

###### Evidence
- Checks: `timeout 600 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/<F>.lean 500 9`, rc 0 for each.
- Build: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkB.S5` (and before it the five prefix modules plus the new ones): rc=0, 41.7 s, peak 7.7 GB; per module `S5TDefs` 2.4 s, `S5TK` 4.7 s, `S5TC` 4.0 s, `S5TD` 10 s, `S5TE` 14 s, `S5` 1.6 s; the prefix modules rebuilt rc=0 (62.5 s, peak 9.0 GB). No warnings from these modules.
- Heartbeats: `d2bB` `maxHeartbeats 425000`, measured `Used 281355` (`#count_heartbeats in` on a scratch copy); `ilB` unchanged (1250000, measured 832804).
- Axioms pinned on every main theorem; `XT5.callG`, `claimOk_of`, `colFit_of`, `room5` use `[propext, Quot.sound]`.
- Lines at most 120 characters, no en or em dashes.

###### Not done
- Nothing in `S5X`'s range. `S5X` is composed with the coordinator's other parts by whoever assembles `walk`.

###### Where to look hardest
- `pub_res`/`kappas_01`: column `1`'s placement (if `Some`) has `log_memory` variables, the same as column `0`'s, via `LayoutOk.kappa`.
- `saKB`/`hvKB`: the T contracts are derived from the W statements by weakening only the post (same pre, `False` stop to `AbortStop`).
- `SB5`'s added fields, and the `heapEnd` dependence that ruled out the T total contracts of `clone`, `from_elem`, `multilinear_eval::<K>`, `grow_one` as hypotheses.

#### Fragment W7

##### W7: `S6X` and `S7X` (wave 8 track B3d batch 2)

Worktree `/home/devops/leanEthereum/leanVM-t5`, project `formal/rv64mc`, head `a13d1579a`. New files only (no existing file edited, nothing committed): `Rv64mc/Proof/WalkB/S6X.lean`, `S7XDefs.lean`, `S7XA.lean`, `S7XB.lean`, `S7XC.lean`.

###### What

| part | status | file, theorem | callee hypotheses (each the statement of the named `Table` theorem) |
| --- | --- | --- | --- |
| `S6X` (`PartB ... 1048 I524X [(1082, I541X), (384, X192)]`) | done | `S6X.lean`: `s6X` | `hvk`: `BoolB2b5.verifyKeccakW`; `hnK : 1264 + needK ≤ need` |
| `S7X` (`PartB ... 1082 I541X [(1322, I661B), (384, X192)]`) | done, one owed callee fact | `S7XC.lean`: `s7X` | `hgo`: `BoolB1a2.growOneColumnClaimW`; `hrs`: `BoolB2a4.ringSwitchW`; `hcmW`: `BoolB3b.committedW`; `hcmF`: `LayoutLeafT.committed` (`CommittedT.specT`, functional, no stop); `hbox`: `BoolB0.boxNewUninitW`; **`hpt : HRsPt env p L.ringSwitch.idx needR` (new statement, owed by `ring_switch`'s track, below)**; `1264 + need_ ≤ need` for each callee |

Inner pieces (all `PartB`, all built): `pa0X` (541 to 559), `pa1X` (559 to 569/585, `grow_one`), `pa2X` (569 to 585, the push), `s7XA` (541 to 585 composed), `pb1X` (585 to 606, `ring_switch`), `pb2X` (606 to 632, `committed`), `pb3aX` (632 to 634, the box), `pb3bX` (634 to 661), `s7X` (all).

Full statements:

- `s6X (p i L hp hL) {need needK} (hnK : 1264 + needK ≤ need) (hvk : HoldsT env p L.verifyKeccak.idx needK (Keccak.VerifyKeccakB.PreB env) (fun regs m r' m' => Keccak.VerifyKeccakB.PostB env regs m r' m' ∧ (env.next m').toNat ≤ (env.next m).toNat + Keccak.VerifyKeccakB.vkBudget regs m) Keccak.VerifyKeccakT.Out) : S6X env p i need`.
- `s7X (p i L hp hL) {need needG needR needC needB} (hnG hnR hnC hnB) (hgo : HoldsT env p L.rawVecColumnClaim_GrowOne.idx needG (GrowOneB.GrowOnePreB env Layouts.ColumnClaim.byteAlign Layouts.ColumnClaim.byteSize) (fun regs m r' m' => GrowOneB.GrowOnePostB env Layouts.ColumnClaim.byteSize regs m r' m' ∧ NEXT' ≤ NEXT + GrowOneB.growOneBudget Layouts.ColumnClaim.byteSize regs m) Spec.Runtime.GrowOut) (hrs : HoldsT env p L.ringSwitch.idx needR (RingSwitchB.PreB env) (fun regs m r' m' => RingSwitchB.PostB env regs m r' m' ∧ NEXT' ≤ NEXT + RingSwitchB.rsBudget regs m) RingSwitchT.Out) (hpt : HRsPt env p L.ringSwitch.idx needR) (hcmF : Layout.CommittedT.specT env p L.committed.idx needC) (hcmW : HoldsT env p L.committed.idx needC (CmPreB env) (fun _ m _ m' => True ∧ NEXT' ≤ NEXT + 0) Spec.Layout.Committed.Out) (hbox : HoldsT env p L.boxNewUninit.idx needB (Fits env BoxNewUninitB.boxBudget) (fun _ m r' m' => ((r' .x10).toNat % 8 = 0 ∧ env.Fresh m m' (r' .x10) 80) ∧ NEXT' ≤ NEXT + 87)) : S7X env p i need`.

###### Why (design)

- **`S6X`** (`S6X.lean`): `S6.s6B`'s run with `verify_keccak` through `vkSealedX`, `S6.vkSealedB` strengthened as `WalkT.vk_sealedS` strengthens `vk_sealed`: `VkPreX`/`VkPostX` add the claims' count word (`≠ 0`), `H5` and `H5B` of the buffer at `sp + 0x3c8`. The call writes only the result, the sponge and the stream offset (frame, below `sp + 0x3c8`, apart from `W5`), so the memory after is `Rl` to the one before (as in `vk_sealedS`), hence `RelB` (`RelB.of_rl`) and `H5B.keep`. `I541B`'s part is `S6.fin541B` unchanged.
- **`S7X`'s carried facts** (`S7XDefs.lean`): every inner cut is `WalkT`'s (`J559s`, `J569s`, `J585`, `J606`, `J632`, `J634`) plus `B7`: `TB` within the allowance so far, and one Model layout `l` at `sp + 0x200` (`LayoutOkI`, `RowsOk`, `BuiltLayoutAt`, kept by every memory `RelB` to the state outside the column claims' buffer, as `H5B`), with `OodW` and the shape facts. The column claims are carried as `ClaimM l` (column below the placements' count; on `Some p`, point length `p.variables`), which reads only the claim's two words, so it survives the buffer's moves; `claimM_of_ok`/`claimOk_of_m` convert to/from `ClaimOk` at any memory where `l` is the `Layout`. At `I541X`, `b7_541` builds `B7` with `H5B`'s layout, transporting `I541B`'s facts (stated for `LayM`'s layout) by `relink` (`stack_log` and heights equal, so `keccak` equal by `LayoutOk.keccak`).
- **The outputs' claim fits** (`qk_ok`): column `QKECCAK = 4` is below the placements' count (`columns`: 5 initial kappas), and on `Some p`, `p.variables = kappasOf l [4] = log_steps + slot_bits = log_steps + 6` (`foldl_append_getElem?`, `slotBits_ks` at depth 12) and `≤ stack_log` (`LayoutOk.vars`); its point is the outputs' point, `log_steps + 6` long by `I541B`. So `ItFit` holds with `≤ 159 + 1 = 160` claims.
- **The ring claim's `SC`** needs the boxed `PlacedRing` weight's point length (`box + 16`, the word `ring_switch` leaves at `slot + 32`) to equal its variables (`box + 48`, `committed`'s `QKECCAK` variables, `s11`), and the variables `≤ stack_log`. `committed`'s functional contract (`CommittedT.specT` at `ps = l.placements`, its `SliceArgs`/`OptPlacementAt` precondition from `BuiltLayoutAt.placements`) gives `s11 = log_steps + 6 ≤ stack_log` (`qk_res`). The weight's point length is **not** in `RingSwitchB.PostB` (nor `RingSwitchT.OkW`: only `VecT`s). So I stated the missing fact as an owed contract (`S7XDefs.HRsPt`, as `DefsX` states `H48X`/`H54Pt`): `HoldsT env p j need RingSwitchT.PreT (fun regs m _ m' => RsPtB regs m m') RingSwitchT.Out (Stop := AbortStop)`, `RsPtB`: unless the slot's word at `+16` is the `Err` niche, `m'[a0 + 32] = m[a1 + 16]` (the weight's point is the argument point, moved; `Model.ringSwitchRust` returns `⟨point, coefficients⟩`). It is the weakest form (the total precondition, an abort allowed), combined with `ringSwitchW`'s statement by `HoldsT.and_post`.
- **Calls**, each sealed (`goSealedX`, `rsSealedX`, `cmSealedX`, and the box directly): `grow_one` only when full, capacity = count `≤ 159`, `GrowOnePreB`'s bytes bound and `Fits` from `grow_fit`; the claims' two words copied from `Grown`'s bytes (`claimsM_grown`); `B7` moved to the new buffer by `B7.reloc` (fresh above the old `NEXT`). `ring_switch`: ground and stream from `TB`, the slices (`64`, `I541B`) `Placed` from their `VecOk`, `Fits rsBudget` (`56820 + 64·64`); after it, ground from `PostB` on `Ok`, stream by the proof word kept (`tb_ground`). `committed`: `CmPreB` (placements below `NEXT`, slot on the stack) and `CommittedT.PreT` from the `Layout`; `NEXT` kept. The box: `Fits 87`.
- **`I661B`** (`fin661B`, over `fin6`, the six frame stores, same memory term as `WalkT.fin_ok`): `TB` within `k7`; `LayM` with `B7`'s layout at the memory before the box (kept: box above its `NEXT`, frame stores off the `Layout`); `ItFit` (iterator `q`, `q + 48 n`, `lay top`; `ClaimOk` from `ClaimM`); `SC` (the `PlacedRing` tag is the point's capacity `< 2^59`, so neither niche); `Away` (placements below `NEXT` before the box, so below the box and below the stack header).
- **Abort sites**: the range has no panic site (as `WalkT.s7s` takes no `Aborts`); every callee contract has no stopping set. No `Aborts`/`AbortStop` hypothesis.

###### Budget (`S7XDefs.lean`)

`cS7 = 10^6` split as `cG7 = 30000` (`grow_one<ColumnClaim>` at capacity `≤ 159`: `(3c + 9)·48 + 7 ≤ 23335`, `grow_fit`), `cR7 = 70000` (`rsBudget` at `64` slices `= 60916`, `rs_fit`), `cB7 = 100` (box `87`), `committed` `0`; `kC_k7 : kC ≤ k7` (`cG7 + cR7 + cB7 ≤ cS7`), `cS7_ok {c} (hc : c ≤ 159) : (3c+9)·48+7 + (56820+64·64) + 0 + 87 ≤ cS7` (a lemma over the variable `c`). No compounding: each charge is a closed constant bounded by a check before the call (count `≤ 159` from `I541B`'s `ClaimsFit`, `64` slices from `I541B`'s result shape). Each call's `Fits` from `TB`'s `NEXT ≤ NEXT₀ + k` and `CtxB.fit` by `fit7` (`k7 ≤ wB`, `k7_wB`). Arithmetic over atoms only (`omega` with `k6`, `kA`, `kB` unexpanded; no closed-constant prefix sums).

###### Claims

- No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`; no `maxHeartbeats` or `maxRecDepth` option. Pins `[propext, Classical.choice, Quot.sound]` on `s6X`, `s7XA`, `pb1X`, `pb2X`, `s7X` (`#guard_msgs`).
- Lines at most 120 characters, no en or em dash (checked by a Python character count over the five files).
- New public names checked against every `Rv64mc/Proof/WalkB/*.lean` (none clashes).
- `HRsPt` is the only fact assumed beyond existing `Table` statements; it is needed by `I661B`'s `SC` as stated in `Defs.lean`.

###### Evidence

From `formal/rv64mc` with `export LEAN_SLOTS=3 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-b3d2-slots`:

```
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S6X.lean 1800 9      # rc=0, time 5.09 s, peak 7321920 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S7XDefs.lean 1800 9  # rc=0, time 3.83 s, peak 7327936 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S7XA.lean 1800 9     # rc=0, time 11.28 s, peak 7649484 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S7XB.lean 1800 9     # rc=0, time 10.28 s, peak 7701388 KB
timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/WalkB/S7XC.lean 1800 9     # rc=0, time 13.19 s, peak 7549184 KB
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.WalkB.S6X Rv64mc.Proof.WalkB.S7XC > c.log 2>&1; echo rc=$?
rc=0   (Built S7XDefs 2.4s, S7XA 10s, S7XB 10s, S7XC 13s; S6X built earlier, rc=0; no warning from these modules)
```

Build order: `S6X` (imports `S6`, `DefsX`); `S7XDefs` (imports `S6`, `DefsX`, `WalkT.S7s`, `KeepsNext`, `RingSwitchB`, `GrowOneB`, `BoxNewUninitB`, `CommittedT`), then `S7XA`, `S7XB`, `S7XC`.

###### Not done / owed

- `HRsPt` (owed by `ring_switch` (61)'s track): from `RingSwitchT.PreT`, unless `Err`, the weight's point's length word (`a0 + 32`) is the argument point's (`a1 + 16`) at entry; abort allowed. `ring_switch` moves its `point` into `RingWeight { point, coefficients }` (`Model.ringSwitchRust`), so it holds of the binary if the header is copied (I did not prove it over the template). Its `Table` instance and a row in `notes/walk-obligations.md` are for the coordinator. Without it, `S7X` is proved up to everything but `I661B`'s `SC` conjunct (the prefix through `J632X` uses no `HRsPt` fact: `s7XA`, `pb2X` and `pb3aX` take none; `pb1X` takes it only for `J606X`'s weight-point length).
- For assembly: `s7X`'s `hcmF` is `LayoutLeafT.committed`, `hcmW` `BoolB3b.committedW`, at the same `needC`.

#### Fragment WRS

##### WRS: `ring_switch`'s owed `HRsPt`

###### What
- `Rv64mc/Proof/Whir/RingSwitchPt.lean` (new): `PtW` (verbatim `WalkB.RsPtB`'s body), `PtS` (a one-field structure wrapping `PtW`), `PostKP` (`RingSwitchT.PostK`'s two conjuncts and `PtS`), `err_okP`, `out_okP`, `keptP`, and the main theorem `pt`:
  `HoldsT env p i need (RingSwitchT.PreT env) (fun regs m _ m' => PtW regs m m') RingSwitchT.Out (Stop := AbortStop)`,
  with exactly `RingSwitchT.total`'s hypotheses (`hp`, `hL`, `144 + need{G,S,C,T} ≤ need`, `GrindCheckT.specT`, `SamplesT.specT`, `RingCoefficientsT.specT`, `RingTargetT.specT`).
- `Rv64mc/Table/BoolB3d2.lean` (new): `ringSwitchPt : WalkB.HRsPt env (liftProg fns) Idx.Verifier.RingSwitch.RingSwitch Needs.Verifier.RingSwitch.RingSwitch` under `FieldT.ClmulTable env`, `HashT.KeccakTables env`, `NEXT`'s data reference, `heapEnd = 0x78000000`, in `WhirT6f.ringSwitch`'s style (same callee theorems: `TranscriptT3.grindCheck`, `TranscriptT3.samples`, `WhirT6d.ringCoefficients`, `WhirT6d.ringTarget`). `PtW` and `RsPtB` agree by unfolding, so `pt` is `HRsPt` with no conversion.

###### Why / claim checked against the binary
The claim is true as stated. At instruction 114 (`out_ok`) the slot gets eight stores; `GRegs` holds the point's header as at the entry in `a2..a4`, and the third, `m.getMem (regs .x11 + 16)`, is stored at slot `+ 32` (`stores_ok`'s `getMem (a + 16 + 16) = v4`). So the word at `a0 + 32` is the point Vec's **length** word (Vec layout cap, ptr, len; the weight's point header is at slot `+16`, its len at `+32`), equal to the argument's `a1 + 16`. On the error path (instruction 40) the slot's word at `16` is `-1`, so `PtW` is vacuous.

###### How
`RingSwitchT`'s parts are generic in the final predicate except the two ends that consume `hk` (`err_ok`, `out_ok`). Copied those two with `PostKP`, and `kept` as `keptP` wiring in `err_okP`/`out_okP` (every other part, `mid_ok`, `sam_ok`, `len_ok`, `rc_ok`, `rt_ok`, `fin_ok`, reused unchanged). `pt` is `Isa.TContract.mono` dropping the first two conjuncts.

Pitfall met: with the new fact as a plain conjunct (implication to a `getMem` equation over a `setMem` chain), `rv_symT`'s side-goal closer (`closeSideSafe`) hit a runtime exception on it and restored the whole `Holds.post` goal unsplit. Wrapping it in a structure (`PtS`, not unfolded by `unfoldHead?`) leaves it as one goal; closed by hand (`err_okP`: `getMem_setMem_eq` and `h12`; `out_okP`: `stores_ok`'s fifth read).

###### Evidence
All from `/home/devops/leanEthereum/leanVM-t5/formal/rv64mc` with the COMMON.md pool env.
- `timeout 2000 campaign/scripts/lean-check.sh Rv64mc/Proof/Whir/RingSwitchPt.lean 1800 9`: rc=0, 14.5 s, peak 4.08 GB.
- `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Whir.RingSwitchPt > wrs-pt.log`: rc=0, 17.6 s, peak 4.2 GB.
- `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.BoolB3d2 > wrs-tbl.log`: rc=0, 3.6 s, peak 7.4 GB.
- Axiom pins `#guard_msgs` on `RingSwitchPt.pt` and `BoolB3d2.ringSwitchPt`: `[propext, Classical.choice, Quot.sound]`. No sorry, native_decide, heartbeat raise; lines at most 120 characters; no dashes.

###### Time
About 25 minutes.

###### Not done
Nothing. The coordinator should add both modules to whatever aggregate imports list the Table files (none edited here).

## Coordinator note (review R1 of batches 1 and 2)

Clean; squash-merged. `main` needs no heap use from `walk` (it allocates nothing after `verify_execution`), so the lowered-heap restatements are unneeded (track B3g stopped). Dead code left: `H48X`, `H48C`, `p48X`/`sealed48X`/`both48`, `s2X`, and the superseded `s2B`, `p45B`, `s3B`, `s6B`, `s8B`; `Defs.lean`'s docstring describes the superseded `S0B` to `I691B` chain; `BoolB3d`'s docstring omits `walkB`/`verifyExecutionB`.
