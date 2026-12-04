# Review of `VerifyKeccakC` (wave K3 step 1, statement round 1)

Worktree `/home/devops/leanEthereum/leanVM-t13`, branch `formal/rv64mc-faithful-wk3`, head `2060dafada` (still the head when this was written; no `Keccak/VerifyKeccak/Cut.lean`, committed or in the working tree). Read-only. Paths below are under `formal/rv64mc/`.

**Verdict: `VerifyKeccakC` fits.** No critical finding, no change to the frozen statement required. Three major items, none a statement change, must be settled before the parts start (M1 to M3); one major item is for E (M4).

## What was checked, and how

- Statement read against `crates/verifier/src/keccak.rs` (`verify_keccak`, lines 243 to 305), `transcript.rs` (`absorb`'s assertion line 64, `sample` line 77, `grinding_bits` line 98), `Model.verifyKeccakRust` (`Rv64mc/Model/KeccakGkr.lean:1355`), `Model/Sponge.lean`, `Model/Transcript.lean`, and the template `Rv64mc/GenF/Tmpl/Verifier/Keccak/VerifyKeccak.lean` (labels 0 to 175, 682 to 726, 1076 to 1132 read instruction by instruction) and `walk`'s call site in `GenF/Tmpl/Verifier/Walk.lean` (labels 840 to 876).
- One Lean check, on a scratch file importing `VerifyKeccak.Defs` (slot script, timeout 600, rc 0): `vkP 4 = 699264`, `vkP 10 = 702432`, `vkP 20 = 707712`, `vkP 30 = 712992`, `vkP 63 = 730416`, `vkP (2^27) = 70867657536`; `vlP 20 17 = 56232`, `vkOpenP = 1440`, `mleP 16 4 = 256`, `nsP 64 = 1984`, `scP 3 4 = 208`.
- Not run: any fuzz, any build of the tree. The unreachability of `vkFail` (M1) is argued here from the definitions, not kernel-checked.

## The six questions

### (1) `vkFail` and the stop: correct, and the author's argument holds

- `grinding_bits(6) = 0`: the code computes `segment_bits` by the split at labels 29 to 49 (at `depth = 12`: 29 not taken, 31 taken, `x18 = 1`), then the popcount form of `u128::BITS - (5).leading_zeros() = 3`, less 3. `GrindCheckC`'s `grindFail` needs `bits ≠ 0`, so the first disjunct is false.
- The segment's sample (labels 125 to 147) loads the ground tag at transcript `+ 0`, clears it, and takes the value at `+ 8`, `+ 16` if set, else calls `duplex`: exactly `SpongeRust.sample`. So after `samples 1` the ground is `none`, and `nextScalarFail t₃` is false.
- After that, every `grindCheck` in `verifyLayerRust` (lines 848, 861), `sumcheckRound` (the round polynomial's grind, then `sample`) and `openRust` (a `sumcheck`) is followed by a `sample` before the next absorb, and `absorb`, `push`, `duplex` keep `ground`. So `vkFail` is false for every `t` at `depth = 12`, with no invariant on `t` needed.
- Order: `vkFail` follows the Model's binds one for one (`require`, `grindCheck`, `samples sb`, `samples 5`, `dot`, `nextScalar`, layers `0 :: range' 1 (depth - 1)`, `open first 1 (segments - 1) committed`, `nextScalar`, the checked `require`, `sumcheck 3 [None; 4]`, `open claim 0 segments`, `nextScalars 64`), and the Rust has the same order. `vkTailFail` threads the checked `require` as a success, so an `Err` there is not a panic. The inlined `next_scalar`s read the stream before `absorb`'s assertion, as `nextScalarFail` (`isSome ∧ ground.isSome`) has it.
- Exact both ways: `vkFail_none` gives `some → ¬ vkFail`; the `none` post carries `¬ vkFail`; the `require`'s `Err` is outside `vkFail` (its first conjunct). The Model-only failures (`dotRust` and `multilinearEvalRust` returning `none`) are where the Rust would panic or return `Err`; both are unreachable (`openRow` always has 64 entries, `lanes.take 25` against `output.length = 25`, `mu` 16 against `low` 4), which the parts will have to prove, and the kernel will hold them to it.

### (2) `P = D = vkPR`: every allocation charged, not too low, fits

- The three direct allocator sites (118: `16 sb`; 168: `0x50`; 279: the weights) and every allocating callee are in `vkP` in program order: `concat` × 3, `eq_kernel` × 4 (5, 1, 4 coordinates, plus those inside `open`), twelve `vlP`, two `vkOpenP` (`openP` at `slotBits = 6`, tail 1), `scP 3 4`, `nsP 64`, `mleP 16 4`. Nothing is netted against a free, so every partial sum bounds the top on every path, the `Err` paths included.
- `0` where `a2 ≠ a5 ∨ a2 < 4`: the test at labels 17 to 23 precedes `grind_check` and every allocation, and jumps to the `Err` store at 91, so no halt is possible there. With `ESliceH`'s `a5 = ofNat inst.length` the register test is the Model's `require`. Honest.
- `Room` is `τ + P + minSize ≤ top`; at `P = 0` it can fail and the stop is then permitted but never taken. Harmless.
- Allowance: about 0.7 MB for any realistic `log_steps`, growing 528 bytes per step; `waves.md` section 6 gives `verify_keccak` a share of 27 MB. Fits. Not vacuous: far below `2^30`.

### (3) `Pre`

- Windows, not `KeptH`: slot and transcript have stack bounds (`sp ≤ a`, `a + n ≤ 0xc0000000`) on top of `TranscSlotPre`; `instance` and `output` have `ESliceH`'s `inWindow` and alignment in the nonempty case, and `OffFree`.
- Written-slot apartness: slot against transcript, `Proof` and `bs` (`TranscSlotPre`), against `instance` (nonempty case) and `output`. Transcript against `instance` and `output`. Complete for what the post restates.
- Empty `instance` is unconstrained, correctly: the code reads nothing of it before the `require`, which fails at length 0.
- `walk`'s call (Walk labels 842 to 862): `a0 = sp + 0x418`, `a1 = sp + 0xf8` (360 bytes end at `0x260`, apart from the slot; both inside walk's `0x620` frame), `a4`, `a5` loaded from the `Vec` header at `[x11 + 0xf8]`, `a6 = [x11 + 0x110] + 0x280` after the length test at 851 (more than 64 elements, so 25 `E`s inside a heap buffer). All of `Pre` is met, as the capture's 23 calls say.
- **`depth` is not an immediate at the call**: `a2` and `a3` are loaded from `sp + 0x5a0`, `sp + 0x5a8` (`layout.keccak`). See M4.

### (4) `Post`

- `some`: niche excluded, `bufs` fresh with `live'.Perm (bufs ++ live)`, `KeccakOpeningsAtH` (offsets 0, 24, 48, 72 match `GenF.Layouts` and the stores at labels 1118 to 1127), transcript at `t'`, `proofAddr` kept. Chainable: walk next reads the stream offset and calls `ring_switch`; `TranscPre` is re-established from the kept `proofAddr`, the `Perm` and register facts. `instance` and `output` are kept by the write set (`HeapW`), not restated; enough.
- `KeccakOpeningsAtH`'s `none` niche `2^64 - 1` is right (label 702 sets it; the drop's test at 1079 to 1081 skips `0` and `-1`), though dead at `depth = 12` and so never fuzzed.
- Capacities are not pinned. Not needed: walk only moves the three `Vec`s (`lib.rs` 371 to 381), never grows them, and `BufH` gives the block's size for the later drops. No change asked.
- `none`: niche, `live'.Perm live`, `¬ vkFail`. The error's variant and the transcript are not pinned, as in T's and K2's contracts.

### (5) The cuts: see M2

### (6) Fuzz: see M3

## Findings

### Major

**M1. `vkFail`'s unreachability is argued, not stated, and nobody owns it.** `wk3-defence.md` section 4, `status.md:103`. E needs `¬ vkFail` on decodable inputs to exclude a stop in `walk` under `Room` (`waves.md` 7, E3), and today the ledger's `open` column for `VerifyKeccak` lists only `depth = 12 from E`. Fix: state and prove, beside `vkFail_none`, `shape.depth = 12 → ¬ vkFail shape inst output t` (true for every `t` by the argument in (1): it needs `ground = none` after a successful absorb and after a `sample`, and that `absorb`/`duplex`/`push` keep `ground`), or list it in `status.md` as owed with an owner. With it, each part's stop still passes through `vkFail`'s disjuncts, and E gets the stop as `¬ Room` alone. Until it is proved, the claim "not reachable from `VkPre`" in the defence and in `wk3_verifykeccak.py`'s header is unverified.

**M2. No cut predicate is frozen or fuzzed; `CUTS = {}` (`contract-fuzz/contracts/k3.py:304`).** `WFcommon.md` section 13 asks the lead to freeze the cut predicates of a function over about 600 instructions, fuzzed with `capture.py --cut`, before sub-agents prove parts. The defence cites "section 11" for deferring them; section 11 is the defence's form and gives no such licence. The map's partition (14 parts, section 5) is adequate: every part is within about 150 instructions and 8 calls (E is at the limit: 152 instructions, 8 calls), loops are cut at their heads, and the `Err` tails are separated. But its one paragraph on what a cut carries is not a predicate. To freeze, in Lean and in Python, before any part starts:
- the cuts at 149, 252, 294 (with the loop index), 336, 488, 564/541 (with the step), 682, 823, 1174, 1094, and the `Err` entries 627, 637, 670, 902, 917, 925, 929, 1034, 1042, 1051, 948, 957, 1015, 1023;
- in each: the frame (entry `sp`, saved registers, `x22`, `x23`, `x24 = 12`, `x25` and slot `0x60` the result pointer, the slots of the map's section 1 with what each holds at that label, since `0x80`, `0x88` and `0x1c0` change meaning);
- the entry facts still needed (the slot's `DstOk`/`OffFree`/apartness, `instance`'s `ESliceH` and `OffFree`, `output` until 375, `bs`, the entry's `a2` for `vkPR`);
- the heap: the live set as an explicit list (the call's own blocks named, then `live`), and the top bounded by `τ` plus a named partial sum of `vkP`, as a function of `logSteps`, with the lemma that it plus the rest is at most `vkP`;
- the Model: the prefix's run `= some (values, t_k)`, and the continuation, so that both post cases and the stop follow: `verifyKeccakRust … .run t = (rest_k values).run t_k` and `vkFail … t ↔ restFail_k values t_k` (`vkBodyFail`, `vkTailFail`, `vkInputsFail` already are the continuations at 488, 682, 823; the others need theirs);
- the loop invariants: D's (first `j` weights), G's (the `foldlM` prefix over `0 :: range' 1 s`, the claim at `0x128` with its three blocks, `|point| = logSteps - 3`, `|mu| = 16`, 1,600 weights, the staged words at `0x180`);
- at each `Err` entry: the Model's run is `none` with `¬ vkFail`, where the error sits (registers or the slot), and exactly which blocks remain to free; these differ per entry and are where K2's false cuts were;
- the checked/unchecked split at 884.

**M3. The fuzz reaches one shape: every call has `log_steps = 9`.** `run_capture_k3_3141.log` (`instance heap block (9)` at all 23 calls) and `run_wk3_verifykeccak_3142.log` (one fixture, `chain4-rate1`; `ls:3` and `ls:30` change `a2` alone, so they only reach the `require`'s `Err`). `VkPre` admits every `log_steps ≥ 4`, and `vkP`, the three `concat`s, `claim.point[..pack_bits]` and the layers' sumcheck all depend on it. Never visited: `log_steps = 4` (`instance[4..]` empty with the pointer `instance + 0x40` one past the end handed to `concat`, `pack_bits = 0`, a point of one coordinate), and any `log_steps > 9`. `WFcommon.md`: "every path needs a state that reaches it", and the empty-buffer rule. Fix: unit scenarios on an unchecked transcript (every check skipped, so any instance gives `Ok` if the stream is long enough) with `a2 = a5 = 4` and one larger value, the instance truncated or extended in place; and one with `instance` and `output` on the caller's stack next to the slot, which `Pre` admits and no run places. Also: the mutation `k3-p-low` shows only that a `P` of one buffer is caught; with the sum convention the fuzz cannot find a `P` slightly too low, so `P`'s correctness rests on the reading in (2).

**M4 (for E). `depth = 12` comes from memory, not from an immediate.** `Defs.lean:18` and the defence say walk "passes the constant `KECCAK_DEPTH = 12`"; the code loads `a3` from `sp + 0x5a8`, the `depth` field of `layout.keccak` written by `build_layout`. E can discharge `regs .x13 = 12#64` only if L's frozen `Layout` representation pins that word (the Model's `keccakShapeOf` gives depth 12). Check L's representation states it before E relies on it; correct the docstring's wording.

### Minor

- m1. `Pending.mleP` (`Keccak/Pending.lean:141`) is identical to `multilinearEvalEP` at `f671125ee2` (`Shared/Contracts/Multilinear.lean:239`) and at `c3bb430bb`; the docstring names the older commit. `MultilinearEvalEPre` changed between them (slot apartness), which the defence notes for the cut at 892.
- m2. `vkP_le` at the allowance (`WFcommon.md` section 4, `<Area>/<Fn>Budget.lean`) is owed and not listed in the defence's open items; it needs walk's bound on `log_steps`.
- m3. `wk3_verifykeccak.py:11` and `run_k3.sh`'s header still say the `ground` scenario makes `grind_check` panic; the same file's lines 21 to 24 say the opposite, which is the truth (the run ends in an `Err`).
- m4. `Fail.lean:19` to `:53`: `bind_none`, `bind_some`, `bind_bind_none`, `bind_bind_some`, `sumcheck_none` are generic `TM` lemmas in `VerifyKeccak`'s namespace; they belong in `Shared/Lemmas/TranscriptFail.lean`.
- m5. `k3.py:209` adds `n >= 1 << 59` to `Pre`'s instance check; the Lean has it only through `inWindow`. Equivalent, but say so.
- m6. `KeccakOpeningsAtH`'s `none` branch and `vkFail`'s `else` branches are dead at `depth = 12`; nothing tests them. Acceptable for this contract; a later user at another depth must fuzz them.

### K2 close-out (`9841dbb1d2`), read lightly

`nextScalarFail_none`, `nextScalarsFail_none`, `grindFail_none`, `roundPolyFail_none`, `sumcheckFail_none`, `vlFail_none`, `openFail_none` state `Fail → run = none` against the Model's own definitions, with axiom pins on the two K lemmas; `VlArgs` has `c.point.length ≤ 0x0555555555555555`. Nothing found. The five lemmas in `TranscriptFail.lean` carry no `#print axioms` pin; add them if T does not when it takes the file over.

## To change before the parts

1. M1: state (and prove or assign) `¬ vkFail` at `depth = 12`; ledger entry.
2. M2: freeze and fuzz the cut predicates listed above (their own review).
3. M3: scenarios at `log_steps = 4` and above 9, and stack-placed `instance`/`output`.
4. M4: confirm with L and E where `depth = 12` comes from; fix the docstring.

None of these changes `VerifyKeccakC`. **VerifyKeccakC fits.**
