# Wave T3 (second lead) defence: T3's runtime functions

- **Worktree / branch:** `leanVM-t7`, `formal/rv64mc-faithful-wt4`.
- **Base:** `4cffacd71e` (wt3's head), then `formal/rv64mc-faithful` at `28cd9928ac` merged (`dc4f8bb1cf`, no conflict; its tree equals wt3's merge `f59aa3fecb`).
- **Brief:** the coordinator's message for wave T3 (second lead): prove `next_scalars`, the two `concat`s, `Vec<E>::clone`, `from_elem<E>`, `from_elem<Option<E>>`, `box_new_uninit`, `Transcript::merkle`, `drop<RingWeight>`, `frobenius_8`; freeze, fuzz and send for review every new statement.

## Merge fix-ups (two modules failed the first full build after the merge)

**What.** wt3's `72ae904025` named `VecAtH`'s header offsets `GenF.Layouts.Vec.cap/ptr/len` in place of the legacy `Rv64mc.Layouts.Vec.*`; two modules of the merged branch still named the legacy ones in `simp only` lists, where they no longer rewrite anything (the linter's unused-argument error, and `simp made no progress`): `Shared/Lemmas/Slice.lean` line 90 (F's), `Keccak/VerifyLayer/PAB.lean` lines 158 to 160 (K2's). Both now name `GenF.Layouts.Vec.*`; no statement changed.

**Evidence.** The first `lake build Rv64mcFaithful` after the merge failed in exactly these two modules (and the modules importing them); see the build at the end of this section.

## New frozen statements: `Shared/Contracts/VecRuntime.lean`

Five contracts T3 owns and no earlier wave froze (`status.md` had them `todo`): `BoxNewUninitC`, `CloneEC`, `FromElemEC`, `RingWeightDropC` (with `RingWeightAtH`), `Frobenius8C`. Module docstring and each docstring say what the code does. Decisions:

- **`CloneEC` allocates for `n = 0`.** The faithful image's `clone` (43 instructions) passes `16 n` to `allocate_first_fit` with no zero-size test (the legacy image's had one), so for an empty source a block of `alignSize 0` is allocated, and the header says capacity `0`: the block is live and owned by no `Vec`. The post names it (`∃ b, live' ~ b :: live ∧ b ∉ live ∧ b.size = alignSize (16 n) ∧ ptr word = b.addr ∧ EVecAtH … (if xs = [] then [] else [b])`), peak and drift `alignSize (16 n)` always. Batch I's Python `CloneEC` says the same (`contracts/runtime.py`). It also pins the capacity word (`= n`), WFcommon's capacity rule. The source is F's `ESliceH` at `(a1, a2)`, off the free heap (the code reads it after its allocation, in `memcpy`), apart from `sret` when nonempty (the header is stored before the copy: legacy `CloneR`'s reason); `16 n ≤ isize::MAX` (no overflow check in the code; `16 n` must not wrap).
- **`FromElemEC`** is `vec![E::ZERO; n]` (the code takes no element: `a0` the slot, `a1` the count, zeros stored by `memset` and two `sd zero`): no input to read, so no `OffFree` but `sret`'s (`SretOk`); `capacity_overflow` excluded by `16 n ≤ 2^63 - 1`; the capacity word pinned (`= a1`); `allocP` (no block for `n = 0`: the code tests the byte count).
- **`BoxNewUninitC`**: `alloc` with no argument; the block's `InHeapB` (8-aligned, inside the heap) and address in `a0`.
- **`RingWeightDropC`**: `DropGlueVecPairs`' shape over the two `Vec<E>`s of `RingWeight` (offsets `GenF.Layouts.RingWeight.point/coefficients`), `own.Nodup` (WFcommon rule from L1), the header's 48 bytes by `HdrAtN`. `Shared/Contracts` imports `Drop/DropGlueClaimDefs` and `Drop/DropGlueVecVecFormDefs` for `HdrAtN` and `DropPost` (no second definition).
- **`Frobenius8C`**: a leaf (no frame, no call: `E::square` inlined), legacy `Spec/Whir/Frobenius8`'s pre and post over `HoldsTH` with `W := StackW env sp (fun _ => False)`; the mask `0xaaaa…` it loads is an environment fact of the image theorem (as `EPow.total_image`'s `hd'`). The code tests `p = 0` before its bottom-tested loop (label 0), so `p = 0` needs nothing.

**Python coverage.** `contracts/t3.py` (capture) and `wt3.py` (random states). Conjunct by conjunct:

| contract | conjunct | checked by |
| --- | --- | --- |
| `BoxNewUninitC` | `b` new, in use, `live' ~ b :: live` | capture's `alloc` shape with `bufs = [(a0, alignSize 80)]`; `wt3 box`: apart from every block in use |
| | `InHeapB b`, `b.addr = a0` | `t3.py` post (alignment), `wt3 box` (inside `[BOT, top)`, 8-aligned) |
| | peak, drift, stop exact | capture (`P`, `D`, `stop_exact`); `wt3 box`: a heap too small halts with `a0 = 2` exactly when no room |
| `CloneEC` | `Pre` (`ESliceH`, `OffFree`, `SretOk`, apart, size) | `t3.py` pre at every call |
| | header, contents, capacity, block (also `n = 0`), frame | `t3.py` post and capture's shape; `wt3 clone` (adversarial slot in a block in use, empty sources with junk pointers) |
| `FromElemEC` | header, capacity, zeros, block iff `n > 0`, frame, peak | `t3.py`, capture; `wt3 fromelem` (the block's bytes junk before the call) |
| `RingWeightDropC` | both buffers freed, nothing else, frame | `wt3 rwdrop` (never reached on the fixtures): the hole list after equals the one before the two vectors were built |
| `Frobenius8C` | value, nothing written, ABI | `t3.py`, `wt3 frob` (`p` up to 39) |

**Evidence.**

- `run_wt3.sh` (seed 931, 3000 cases a mode): `frob` 3000 ok; `box` 2857 ok, 143 stops (all without room); `clone` 1939 ok, 1061 `n = 0` ok; `fromelem` 1989 ok, 1011 `n = 0` ok; `rwdrop` 250/1271/1479 with 0/1/2 buffers freed, ok. Logs `run_wt3_*_931.log`.
- Negative controls (seed 933, 300 cases, `MUT=1`): `frob` 252 failures, `clone` 188, `fromelem` 197, `rwdrop` 274 (the passes are the cases a mutation cannot see: `p = 0`, `n = 0`, no buffer). `badargs` (seed 932): `clone` with `sret` over the source breaks the copy in all 202 cases; `fromelem` with `sret` in the free hole breaks the post in all 198 (the `Pre`'s apartness and `OffFree` are needed).
- Capture on all 36 fixture files, one flip each (`capture.py --contracts box,clone3,fromelem,frob --flips 1 --seed 934 --jobs 6`, `run_capture_t3_934.log`): `summary: … 72 runs, 298 calls checked, 0 failures (Pre 0, other 0)`, rc 0: `BoxNewUninitC` 14 calls, `CloneEC` 40, `Frobenius8C` 224 (`p` 0 to 7, all from `ring_switch`), `FromElemEC` 20 (all from `walk`, `n ≥ 4`). `Pre` held at every call.
- Capture negative controls on `chain4-rate1` and `hint-rate4` (`--mutate <m> --seed 935`, `run_capture_t3_mut_<m>_935.log`): `t3-box-size` 2 of 2 box calls fail; `t3-clone-cap0` 4 of 4 clone calls; `t3-fromelem-one` 2 of 2 `from_elem` calls; `t3-frob-short` 30 of 32 `frobenius_8` calls (the two passes are `p = 0`). Each rc 1, no other contract failing.
- `HdrAtN` is a window: the 48 bytes 8-aligned on the caller's stack below `0xc0000000` or inside a block in use (heap, inside `inWindow`'s range). `EVecAtH`'s empty rule: a capacity-0 `Vec` owns no block and its pointer is unconstrained; the drop tests the capacity before freeing (labels 8 and 19), so a dangling pointer is never read.

## Transcript step lemmas for B, K, W (`Shared/Lemmas/TranscriptStep.lean`)

**What.** Track B's request (via the coordinator): projections of `TranscriptAtH`'s fields and memory-level step lemmas for an inlined `next_scalar` and `sample`, shared by B, K and W. `NextScalar/Defs.lean`'s `base`, `base_lt`, `run_some`, `run_none`, `sponge0`, `ground_word`, `elem`, `stream_none` moved there unchanged (re-exported from `Defs` by `export`, so `NextScalar.*` and `GrindCheck` build unchanged). New: `base_lt'`, `base_four`, `base_ne`, `run_grounded`, `sample_run`; `nextScalar_cursor`, `nextScalar_duplex`, `nextScalar_noDuplex`, `nextScalar_push`, `nextScalar_exhausted`, `slot_addr`; `TranscriptAtH.ground_cases`, `.lane`, `.slot`, `.count`, `.streamLen`, `.of_inside`, `.setCursor`, `.push`, `.clearGround`, `.of_duplex`, `.sample_take`, `.take_none`, `.sample_squeeze`; `layout_offsets`.

**Why literal offsets.** Statements over sums of `GenF.Layouts` names did not rewrite against the executor's `a + 320#64` (only `exact` by defeq matched), so the statements use the executor's literals; `layout_offsets` (by `decide`) pins each literal to its layout sum, so a layout change breaks the build. `samples` needs no lemma of its own: `sample_run` has the shape `Model.samples_snoc` appends.

**Caveats for callers.** `hbs` (the proof's blocks apart from the transcript) is in `Nat` form, as `Fx.bsa`; from `TranscPre`'s `Apart (ofNat b.addr) …` a caller converts with `b.addr < 2^64`. Merged `{t with a := …, b := …}` next states are defeq to nested ones (`exact`/`show`).

**Evidence.** By the sub-agent: `lake build Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep` rc 0; `lake build Rv64mcFaithful.ProofF.Transcript.NextScalarImage Rv64mcFaithful.ProofF.Transcript.GrindCheckImage` rc 0; no heartbeat raise; every theorem pinned (most to `[propext, Quot.sound]`, `layout_offsets` to none).

## Review of the statements (`review-wt4-statements.md`, round 1): no critical or major; the six minors fixed, no statement changed

- **M1.** `wt3.py`'s `t_clone` now checks, for every `n` (also `0`), that the hole list after is the one before minus `[ptr, ptr + alignSize (16 n))` and that `used` grew by `alignSize (16 n)`, and that `ptr` is 8-aligned.
- **M2.** `t_clone` and `t_fromelem` run a quarter of their cases on a heap of 16 to 160 bytes (`small_stop`): a stop must be `a0 = 2` without `Room` at `P` (`tau + P + minSize <= top`). The mutation `stop-p-low` (in `MUT=1`) checks the stop's `Room` at `P - 32`, more than `minSize` low.
- **M3.** `VecRuntime.lean`'s module docstring and `CloneEC`'s say why `clone` has no zero-size test: LLVM removed `try_allocate_in`'s test and `to_vec`'s `len > 0` guard because the one call site (`walk`) has `len ≠ 0`.
- **M4.** `RingWeightDropC`'s docstring now says its stop is `HeapStop` at peak `0`, which the code never takes (the docstring fix; the no-stop `HoldsTH` form may come with the drop's proof).
- **M5.** `status.md`: the five rows have their contracts and `fuzzed`.
- **M6.** `TranscriptStep.layout_offsets` adds `Proof.stream + Vec.ptr = 8`, `Sponge.byteSize = 328`, `Transcript.byteSize = 360`; `sample_take`'s docstring un-wrapped.

**Evidence.** `wt3.py` seed 931, 3000 cases (`run_wt3_clone_931.log`, `run_wt3_fromelem_931.log`, overwritten): `clone` 1432 ok, 830 `n = 0` ok, 414 small-heap returns with room, 86 without, 238 stops, 0 failures; `fromelem` 1504, 764, 421, 82, 229 stops, 0 failures. `MUT=1` seed 933, 300 cases: `clone` 140 failures (130 `header`, 10 `stop`), `fromelem` 136 (128 `elements`, 8 `stop`). `lake build Rv64mcFaithful.ProofF.Shared.Contracts.VecRuntime Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptStep` rc 0, no warning from them.

## Proof: `from_elem<Option<E>>` at the image (`Runtime/FromElemOpt/`, by a proof sub-agent, brief `campaign/briefs/brief-fromelemopt.md`)

**Theorems.** `Runtime.FromElemOpt.total` (`FromElemOptEC` over any program holding the template, from `AffSpecT`, `capacity_overflow`'s `AbortsH`, `HaltH`, `hD : L.d_ALLOCATOR.addr = 0xa0002008`, the static word `(L.d_c8_d6dfd6bc.addr, 0x0555555555555555) ∈ env.data`, `80 ≤ need`, `env.alloc = AllocEnv.image`) and `Runtime.FromElemOpt.total_image` at `liftProg GenF.fns` from `hae`, `hdat : (0xa0000388#64, 0x0555555555555555#64) ∈ env.data` (the capacity bound `isize::MAX / 24` the code loads; `Whir/SubspaceRootsImage` takes its static word the same way) and the `GenF.Needs` bound. Both pinned to `[propext, Classical.choice, Quot.sound]`; the frozen statement unchanged.

**Structure.** `Defs.lean` (`OptPre` from the contract's `Pre`, `Kept` after the allocation, the representation lemmas), `Tail.lean` (`tailT`, label 67 to the return), `Loops.lean` (the `Some` and `None` fill loops by `Auto.loopUp`, `fillT` at label 40), `FromElemOpt.lean` (`run` with A0's `AffSpecT.site`, `AllocAtS`, `AffNew.of_ne`, `AffErr.of_eq`; `total`), `FromElemOptImage.lean`.

**Heartbeats** (bisected in real builds; `#count_heartbeats` under `Elab.async false` did not finish in 30 minutes at load 70): `tailT` fails at 250k, passes at 300k (limit 450000); `run` fails at 300k, passes at 400k (limit 600000). Everything else under the default.

**Proposal for `Shared/`.** `Defs.lean` imports `Bus.Shifted` for `mem0`, `mem0_frame`, `mem0_read`; moving them to `Shared/Lemmas` would drop that dependency (not done).

**Evidence.** `lake build Rv64mcFaithful.ProofF.Runtime.FromElemOpt.{Defs,Tail,Loops,FromElemOpt,FromElemOptImage}` rc 0.

## Frozen statement changed: `NextScalarsC`'s `Err` post gives the error word (B's request, review of `verify_bus_balance` R3-3)

**What.** `verify_bus_balance` (labels 829, 921) compares the result's second word with `2^64 - 1` after `next_scalars` returns; the `none` post gave only the tag word. The `none` branch now also says `m'.getMem (a0 + ResultVecE.Err.f0) = ofNat VerifierError.StreamExhausted.tag` (`= 2`):

```lean
      | none => live'.Perm live ∧ ResultVecEAt m' (regs .x10) none [] ∧
          m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultVecE.Err.f0) =
            BitVec.ofNat 64 GenF.Layouts.VerifierError.StreamExhausted.tag ∧
          ¬ nextScalarsFail (regs .x12).toNat t)
```

**Why this value.** The code's two `Err` exits (label 131, the first scalar missing; label 150, a later one, after which the buffer is freed) both store `-1` at `sret + 0` and `2` at `sret + 8`; `next_scalar` has no other error, and a ground challenge waiting is the panic (`nextScalarsFail`), not an `Err`. The exact value, stronger than `≠ 2^64 - 1`. Only the post changed (`Pre`, `W`, `P`, `D`, the stop as frozen); no proof of `NextScalarsC` exists yet. K's two call-site restatements (`Keccak/VerifyLayer/PA.lean` `a1_post`, `PAAx.lean` `aa2_post`) gain the conjunct in their `hm` and drop it in the `none` destructuring (`⟨hp, ⟨-, htag⟩, -, hnf⟩`).

**Uniformity.** `NextScalarC` (`ResultEAt none`, closed at the image) writes its error the same way; adding the word there means re-proving its tail, not done unless a caller asks. `SampleC` cannot fail. `MerkleC`'s `Err` writes codes `1`, `4`, `5`, `6`, `7` at `sret + 8` (map `maps/merkle.md`); its post gives only the tag; a caller testing that word would need the same strengthening (W: say so before the proof starts).

**Python and fuzz.** `contracts/t2.py`'s `NextScalarsC.post` checks the second word on `err` (mutation `scalars-err-code`); `wt2.py scalarserr` builds stream-exhausted states (both exits, checked and unchecked, `n_pending` 0 to 3): seed 951, 3000 cases, `[('ok err first', 1558), ('ok err later', 1442)]`, 0 failures, the hole list back to the empty heap's each time (`run_wt2_scalarserr_951.log`); `MUT=1` seed 952: 300 of 300 fail (`run_wt2_scalarserr_mut_952.log`). Capture on all 36 words files, `--flips 1 --seed 953` (`run_capture_t2_errcode_953.log`): `6391 calls checked, 0 failures`, rc 0; the fixtures reach no `Err` of `next_scalars` (a capture mutation run on four truncated fixtures checked 0 calls), so the unit mode is the evidence for the new conjunct.

## Round 1 review of the cuts: fixes (`review-wt4-ringswitch.md`; brief `campaign/briefs/brief-rs-cuts-r2.md`)

Committed in `2289dd3ba6` (round 2 accepted it, `review-wt4-ringswitch.md`). `RingSwitchC` unchanged; the only cut changed is `Co`'s top (M1, by the lead); rule 17's liveness pass found no other cut to change.

### M1. `Co`'s top at `ringSwitchP 0`

**What.** By the lead: `RingSwitch2/Cuts.lean`'s `Co` takes `Hp X M (pw :: kb :: cb :: X.live) (ringSwitchP 0)` (the three buffers; the images not yet allocated, so part K charges them against `Im`'s `ringSwitchP |s|`), its docstring says why; `contracts/t3rs.py`'s `co` checks `rs_p(0)`. New mutation `rs-co-top` (`Co`'s top at `ringSwitchP 0 - 32`, more than `minSize` low), listed in `t3rs.py`'s header.

**Evidence.**
* `lake build Rv64mcFaithful.ProofF.RingSwitch2.Cuts` (lean-slot, `LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1`): `Build completed successfully (4469 jobs).`, rc 0, no warning from the module (4479 jobs after the `Defs.lean` change, rc 0).
* `capture.py --mode contracts --contracts rs --cut rs-grind --cut rs-coef --cut rs-mul --cut rs-mulend --cut rs-sq --cut rs-coefdone --flips 1 --seed 961 --jobs 6` on the 36 words files (`run_capture_t3rs_co_961.log`): `summary: contracts rs, 72 runs, 12 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors, 0 cut failures, ...`, rc 0; held 12 `rs-grind`, 96 `rs-coef`, 768 `rs-mul`, 768 `rs-mulend`, 6144 `rs-sq`, 12 `rs-coefdone`.
* Negative control on capture, `--mutate rs-co-top`: not reachable on the fixtures. On all 36 words files (`--cut rs-coef --cut rs-coefdone --mutate rs-co-top --seed 963 --jobs 2`, `run_capture_t3rs_mut_co_top_963.log`): `summary: contracts rs, 36 runs, 12 calls checked, 0 failures (Pre 0, other 0), 0 shadow/ABI errors, 0 cut failures, ...`, rc 0 (`rs-coef` held 8 a call): at every captured call the three buffers fit in holes below the entry's top, so the top never comes within 32 bytes of `τ + ringSwitchP 0`. The unit driver, whose heap is free above the entry's blocks, catches it (next point).
* Negative control in the unit driver, `wt3_ringswitch.py ... cuts 40 972 rs-co-top` (`run_wt3rs_cuts_mut_co_top_972.log`): 66 failures, all `cut rs-coef: Hp: the top above tau + 1376`, in every `Ok` case (empty, short and 64-element `s`).

### m1. The cuts after `GrindAt` visited on other shapes (unit driver)

**What.** `wt3_ringswitch.py` now runs every predicate of `t3rs.CUTS` at its label wherever the `Pre` holds, as `capture.py --cut` does, through a shim (`Shim`: the registers and memory of the emulator; `live`, the blocks in use, kept at each `allocate_first_fit` entry and return and each `deallocate` entry; `hi`, the top hole's start; `stack[-1]`, a frame with the entry registers, a fresh `seq0` per case, and the contract's snapshot `RingSwitchC.snap`). A failing cut is a `FAIL`. Visits are tabulated per cut and shape: `|s|` empty, 1 to 9, 64 or other, and the transcript checked (`ground` cases, a nonce ground to pass) or not. New mode `cuts` draws `|s|` from `{0, 1..9, 64}` and the kind from `ok`, `ground`, `short`, `panic`; the 6th argument may name mutations (`rs-co-top`, `rs-cut-psi`, ...). One driver bug fixed: the `ground` search could hit `absorb`'s panic when the layout put the `Proof` header over the transcript's ground tag (a `Pre` failure), which raised out of the driver; it now counts as `ground not found`. `run_wt3_ringswitch.sh` lists the new runs.

**Evidence** (all in `contract-fuzz/`, every run under `timeout`, `python3 -I`).
* `cuts 300` seeds 974, 975 (`run_wt3rs_cuts_974.log`, `run_wt3rs_cuts_975.log`): 0 failures; `cuts 300 seed 974 [... ('ok err', 42), ('ok ok heap', 59), ('ok ok s empty heap', 27), ('ok ok s empty stack', 34), ('ok ok stack', 60), ('ok panic stop', 42)] 494s` and `cuts 300 seed 975 [... ('ok err', 49), ('ok ok heap', 65), ('ok ok s empty heap', 20), ('ok ok s empty stack', 28), ('ok ok stack', 53), ('ok panic stop', 49)] 485s`. Visits, both seeds summed (`samp` is each of `rs-samp1` .. `rs-samp15`):

| shape | grind | samp | coef | mul, mulend | sq | coefdone | psi, psiend | tgt | tgtdone |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `s` empty, unchecked | 83 | 64 | 512 | 4096 | 32768 | 64 | 0 | 512 | 64 |
| `s` empty, checked | 57 | 45 | 360 | 2880 | 23040 | 45 | 0 | 360 | 45 |
| `|s|` 1 to 9, unchecked | 103 | 80 | 640 | 5120 | 40960 | 80 | 3408 | 640 | 80 |
| `|s|` 1 to 9, checked | 57 | 46 | 368 | 2944 | 23552 | 46 | 2160 | 368 | 46 |
| `|s|` 64, unchecked | 92 | 74 | 592 | 4736 | 37888 | 74 | 37888 | 592 | 74 |
| `|s|` 64, checked | 45 | 37 | 296 | 2368 | 18944 | 37 | 18944 | 296 | 37 |

  So `Im`'s empty disjunct, `Tgt`'s dangling `8` and `0xd0 = 0` (at every `rs-tgt`, `rs-tgtdone` visit with `s` empty), part K's direct edge 1362 to 2332 (`rs-coefdone` followed by `rs-tgt` with no `rs-psi`), and the `n`-dependent conjuncts at `n ≠ 64` (`Im`'s `0xd0`, `Hp` at `ringSwitchP n`, `Img`'s `i < n`, `Tgt`'s images) all have visits; `rs-grind` beyond `rs-samp1` are its `Err` visits (stream exhausted, a nonce failing).
* The existing modes rerun with the cut hooks (`run_wt3_ringswitch.sh`'s seeds; each final line identical to the T5 run's but for the time, so the hooks change no outcome): `rand 600` seeds 936 to 939 and `room 400` seed 940, 0 failures (`room 400 seed 940 [... ('ok ok room heap', 51), ('ok ok room s empty heap', 57), ('ok ok room s empty stack', 47), ('ok ok room stack', 64), ('ok stop, no Room', 128)] 299s`); their cut visits, summed: `s` empty 732 / 389 `rs-grind` (unchecked / checked), 558 / 169 `rs-coefdone`, 4464 / 1352 `rs-tgt`; `|s|` 1 to 9 377 / 108 `rs-coefdone`, 9144 / 2784 `rs-psi`; other `|s|` (10 to 24) 174 / 50 `rs-coefdone`, 23072 / 6944 `rs-psi`. In `room`, the cuts before a failing allocation are checked too.
* Mutations: `rand 300 941 1` (`run_wt3rs_mut_941.log`): `[('FAIL', 355), ...]`, the T5 run's 268 plus 87 `cut rs-grind: mutated: GrindAt wants a panic` (the cut hook catching `rs-grind-err`); `cuts 40 973 rs-cut-psi` (`run_wt3rs_cuts_mut_psi_973.log`): 51 failures, all `cut rs-psi: Psi 0 0: (psi, power)`, one per `Ok` case with `s` nonempty; `rs-co-top` above.

### m2. `cut_grind` fails where the reference panics

**What.** By the lead: `t3rs.py`'s `cut_grind` returns `GrindAt: reached where the reference panics` when `d['kind'] == 'panic'`.

**Evidence.** The capture above and every unit run pass with it (the driver's `panic` cases never reach label 23: `absorb` panics inside `grind_check`).

### m3. The call's constants: `Ctx.Ok` and `LinkOk` (`RingSwitch2/Defs.lean`)

**What.** `structure Ctx.Ok (X : Ctx) (need : Nat)`, fields `need_ge : GenF.Needs.Verifier.RingSwitch.RingSwitch ≤ need`, `room : X.env.stackLimit.toNat + need ≤ X.top.toNat`, `align : X.top.toNat % 16 = 0`, `win : WindowsH X.env X.top X.m`, `alloc : X.env.alloc = AllocEnv.image`, `d8888 : (0xa0000348#64, 0x8888888888888888#64) ∈ X.env.data`, `daaaa : (0xa00003e0#64, 0xaaaaaaaaaaaaaaaa#64) ∈ X.env.data`; `Ctx.Ok.offs : Offs X.env.alloc` (by `offs_of_image`); `Ctx.Ok.of_entry`, which builds it. The Link facts cannot live in a `Ctx` (it holds no Link), so they are a separate named predicate: `LinkOk L := L.d_ALLOCATOR.addr = 0xa0002008#64 ∧ L.d_c8_d07a1b83.addr = 0xa0000348#64 ∧ L.d_c8_6893a08c.addr = 0xa00003e0#64`. The docstring lists each field and the parts that need it. Not in it: `KeccakFData` and the stack limit's alignment, which only `duplex`'s and `grind_check`'s image theorems need (no part calls `keccak_f`; parts take the callees' contracts).

**Satisfiable from the entry** (`Ctx.Ok.of_entry`, proved, one term): `room`, `align` from `HoldsH.pre` inside `HoldsTH.pre` (`env.stackLimit.toNat + need ≤ top.toNat`, `top.toNat % 16 = 0`), `win` from `HoldsTH.pre`'s `WindowsH env top m` (all of `ContractXTH`'s `HoldsTH` entry, for any `Pre`); `need_ge` from the image theorem's `need` hypothesis; `alloc` the image theorem's `hae`; `d8888`, `daaaa` the image's static data (as `FromElemOpt.total_image`'s `hdat`). `LinkOk link` holds by `⟨rfl, rfl, rfl⟩` at the image's link (checked in a scratch file importing `Rv64mc.GenF.Link.Verifier.RingSwitch`, rc 0; not committed).

**Evidence.** `lake build Rv64mcFaithful.ProofF.RingSwitch2.Cuts` (rebuilds `Defs`): `Build completed successfully (4479 jobs).`, rc 0, no warning from either module. `Defs.lean` now imports `ProofF/Heap/Step`, `GenF/Needs` and the template.

### m4. Docstring

**What.** By the lead: `Cuts.lean`'s docstring names `contracts/t3rs.py`.

### WFcommon rule 17: the liveness pass

**What.** `liveness.py` over `Rv64mc/GenF/Tmpl/Verifier/RingSwitch/RingSwitch.lean` at every cut label (23, the fifteen sample labels, 412, 588, 1203, 1226, 1343, 1416, 2321, 2339, 2420), output in `contract-fuzz/liveness_ringswitch.log`, compared with each cut. Every register and slot it reports is pinned by the cut, except three kinds, now listed as dead on purpose in `Defs.lean`'s docstring ("Dead on purpose"): argument registers `a1` .. `a7` the tool counts at every call though the callee reads fewer (at most `a0 .. a3`; per label in the docstring; at 412 `a4` comes from `do_reserve_and_handle`'s branch, which `CoefAt`'s `p < 8` excludes); `allocate_first_fit`'s result slots `0x210 .. 0x220`, which it writes before each load; the `*` slots `0x1f8 .. 0x208` and `0x228 .. 0x288`, pinned by `Co` and `Fr`. The log also holds a second run, by a wrapper (its source in the log) that gives each call its callee's arity: there every register reported is pinned by its cut, and the slots beyond each cut's are only `0x210 .. 0x220`. No cut changed.

**Evidence.** `python3 -I campaign/faithful/contract-fuzz/liveness.py <template> <labels>`: rc 0, 25 labels; the wrapper's run rc 0. Agrees with the round-1 review's own analysis (its "How it was checked").

## next_scalars at the image (wave T4)

**What.** `NextScalarsC` proved over the template (`Transcript/NextScalars.lean`'s `run`, `total`) and at the image (`NextScalarsImage.lean`'s `total_image`, open only `env.alloc = AllocEnv.image`, `KeccakFData env`, `env.stackLimit.toNat % 8 = 0`, for every `need` at least the generated 1040). Parts: `Entry`, `Alloc` (`Fst` to `Hd 1`), `BodyA` (`Hd` to `Pu`, `Er` or the stop), `BodyB` (`Pu` through the grow, `GrowSpecT.siteHdr`, to `Hd (j+1)`), `ErrExit` (`Er` to `ret_ok`), `Loop` (frame and heap keep lemmas); the loop closed by strong induction on `count - j`. Callees from `Duplex.duplex_image`, `Alloc.Halt.panic_fmt_image`, `Alloc.Halt.halt_image`, `Mem.Closure.alloc_image_c`, `Alloc.Deallocate.total_image`. `Defs.lean`'s cuts unchanged; nothing found false.

**Claims.** No `sorry`, axiom, `native_decide`; pins on `alloc_ok`, `total`, `total_image` give `[propext, Classical.choice, Quot.sound]`. Raises: only `Entry.lean`'s three (measured earlier); `alloc_ok`'s unmeasured 4000000 removed (measured 98,119; `post_mem` 125,433). Rule 18: `noRoom`, `grow_noRoom`, `ground_fail`, `notFail_of_exhausted` (no-abort side, stop goals and the Err post's `¬ Fail`); `none_of_exhausted`, `err_spec`, `exhausted_er` and `err_exit`'s use of `none` (complete side; review M1, M2 split `exhausted_of_prefix` and took `err_ret`'s Model step out as `err_spec`, so `err_ret` is memory safety only, over `hspec`). Review M5: the saves proofs go through `saves_keep` (now in `Exit.lean`), the nine `(top + c).toNat` haves through `top_add_toNat` (public: `private` is file-local and four other part files use it); `entry_a1` re-measured 506,872 against its 760,000, `entry_a0` 501,747, `entry_a2` 317,955; the `Ok` side (`body_store`, `grow_st`, `ok_exit`) and memory safety (`loop_keep`, `heap_keep`, `st_hd`) use none of them. Reuses `Whir.DeriveConfig.Grow.copied_word` and `NextScalar.fx_of` by import.

**Evidence.** From `formal/rv64mc`: `export LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1; campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mcFaithful.ProofF.Transcript.NextScalarsImage; echo rc=$?` gave `rc=0`, no warning from these modules (the only warnings are the known `consider adding module` ones on `Rv64mc.Heap.*` and `Rv64mc.Proof.Field.*`); each part module built rc 0 by the worker. Heartbeats (`#count_heartbeats in`, `Elab.async false`, the review's independent run): `body_read` 139,894, `post_mem` 125,432, `alloc_ok` 98,112, `err_exit` 75,603, `body_store` 67,499, `body_grow` 63,268, `pushL0` 58,975, `grow_st` 45,818; the three raised `Entry` declarations as measured before.

**Helpers for Shared** (review M6; for the coordinator to move at merge, WFcommon section 7): (1) `Runtime/FromElemOpt/Defs.lean`'s `Unwritten` family (`Unwritten`, `unwritten_of`, `keepA_of_unw`, `apart_of_unw`, `heapW_of_blk`), now used by two functions; (2) `copied_word`, at `Whir/DeriveConfig/Grow.lean` (imported by `NextScalars/BodyB.lean`) and again at `Whir/SubspaceRoots/Calls.lean`, a fact of `Alloc.Hyps.Copied`, for `Auto/SiteGrow.lean`; (3) `pushMem_keep` (`NextScalars/Entry.lean`), proved inline again in `NextScalar/Push.lean` and `Shared/Lemmas/TranscriptStep.lean`, for `TranscriptStep`; (4) the `WindowsH` window-facts block (`hW.winFacts; unfold WinFacts; omega`), seven copies here and five in `NextScalar` and `GrindCheck`, as one `WindowsH.facts8`; (5) the Model and capacity facts of `NextScalars/Caps.lean` (`nextScalars_zero`, `nextScalars_one`, `nextScalars_len`, `notFail_step`, `notFail_append`, `fail_of_prefix`, `none_of_exhausted`, `notFail_of_exhausted`, `collectCap_*`, `collectP_*`, `le_collectCap`), which every caller chaining the returned `Vec` wants, in `Shared/Lemmas/NextScalars.lean` with the Model side apart (rule 18).

**Not changed:** `Shared/Contracts/Transcript.lean:165`'s docstring line is 152 characters (review M7c, from `853e04f953`); it is wrapped in the next commit that touches that frozen file, to avoid rebuilding every importer for a docstring.

## The two concats at the image (wave T4)

**What.** `ConcatSliceEC` and `ConcatVecEC` proved over their templates (`Runtime/ConcatSlice.lean`, `Runtime/ConcatVec.lean`, `total`) and at the image (`ConcatSliceImage.lean`, `ConcatVecImage.lean`, `total_image`), open only `hae : env.alloc = AllocEnv.image`, for every `need` at least the generated 320; callees `Alloc.AllocateFirstFit.total_image`, `Mem.Closure.memcpy_image`, `Alloc.Halt.halt_image`. `ConcatSliceEC` closes F3's open hypothesis (`stack_point`, `extend_desugared`). Parts: `ConcatSlice/{Defs, Next, Loop, Exit, Entry}`, `ConcatVec/{Defs, Stg, Exit, Copy, Entry}`; a shared exit `Runtime/VecPost.lean` (`VecOut`, `memV`, `sret_where`, `vec_post`: a fresh `Vec<E>` stored at `sret`). `ConcatVec/Entry` reuses `ConcatSlice.stop_room`, `shl4_eq`, `memP_ok` and Layout's `memP`, `saved_keep`.

**Claims.** Nothing found false. Unreachable branches refuted from `Pre`: `capacity_overflow` (by `eB * total ≤ 2^63 - 1`), the reserve calls (the capacity is the total), memcpy of an empty input (skipped, so its unconstrained pointer is never read); total zero allocates nothing and stores `(0, 8, 0)`; `ConcatSlice`'s bottom-tested sum loop is entered with `ss ≠ []`. Rule 18: the `Ok` paths and memory safety use no `Room` or `¬ Fail` fact; the stop's room arithmetic is the named `ConcatSlice.stop_room`. No heartbeat raise (every declaration under the default). Pins on `total` and `total_image` of both: `[propext, Classical.choice, Quot.sound]`.

**Evidence.** From `formal/rv64mc`: `export LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1; campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mcFaithful.ProofF.Runtime.ConcatVec.ConcatVecImage Rv64mcFaithful.ProofF.Runtime.ConcatSlice.ConcatSliceImage; echo rc=$?` gave `rc=0`, no warning from these modules. Heartbeats (the review's `#count_heartbeats in`, `Elab.async false`; re-measured after the fix-ups below): `ConcatSlice.exit_ok` 106,750, `ConcatVec.alloc_ok` 89,551, `ConcatSlice.alloc_ok` 82,715, `ConcatVec.exit_ok` 77,699, `ConcatSlice.loop2` 72,985, `ConcatVec.entry` 53,241, `ConcatVec.copy2` 47,457, `ConcatSlice.Stg.next` 30,793, `ConcatSlice.entry` 30,013; all under the default.

**Satisfiable** (WFcommon section 4). `Pre`'s `eB * total ≤ 2^63 - 1` keeps `allocP (eB * total)` below `2^64`, so neither contract is vacuous by its peak. The peak is one block of `alignSize (16 * total)`: at `walk`'s shapes the inputs are already live heap blocks of the same total size, so the peak is at most the inputs' own footprint; the budget against the heap at the faithful shapes belongs to the callers' budget modules (`stack_point`, `extend_desugared`, rule 18's BoolVerdict-only side).

**Review fixes (`review-wt4-concats.md`).** M1: one stage core `Runtime/VecStage.lean` (`VecStg`, with `buf_word`, `q_top`, `live_off`, `store`, `app`, `copy_els`, `alloc` (the shared `Ok` branch of both `alloc_ok`s), `stg0`, `allocP_eB`, `stop_room`); `ConcatSlice.Stg` extends it with `len`; `ConcatVec/Stg.lean` deleted; ConcatVec no longer imports ConcatSlice, ConcatSlice no longer imports `Layout.Concat.Entry`. New `Shared/Lemmas/Concat.lean`: `flatten_take_succ` (generic), `shl4_eq`, and in `Shared.Concat` `Saved`, `memP`, `saved_keep`, `memP_ok` (the `hstk` form), `live_bound`, `not_stepW_above`, `not_stepW_live`, `not_stepW_in`, each over only the hypotheses its proof needs (`AllocAt`, `stackLimit ≤ top`), not over an `Fx`. `Saved` and `memP` moved there because `memP_ok`'s conclusion names them and Shared cannot import `Layout`. m1: `Shared.shl4_eq` everywhere. m2: `Shared/Lemmas/Store.lean` gains `copy_pairs` (`elist_copy` over raw pairs), and `copy_elems` is derived from it with its statement unchanged; its users `Bus/Claim`, `Bus/TryMap/Nz1`, `Nz2`, `Keccak/Open/POk` rebuilt rc 0. m3: `Runtime.allocP_eB (h : N ≠ 0) : allocP (eB * N) = alignSize (16 * N)`. m6: lines at most 120. Heartbeats after the fixes: `ConcatSlice.exit_ok` 106,819, `ConcatVec.exit_ok` 77,742, `ConcatSlice.loop2` 73,494, `ConcatVec.alloc_ok` 66,246, `ConcatSlice.alloc_ok` 58,512, `ConcatVec.entry` 53,623, `ConcatVec.copy2` 45,533, `ConcatSlice.entry` 30,014, `Shared.Concat.memP_ok` 22,865, `Runtime.vec_post` 20,047.

**Helpers for Shared.** Proposed: `Runtime.VecPost` (`vec_post`, `sret_where`, `VecOut`, `memV`) and `Runtime.VecStage` for any function returning a fresh `Vec<E>` at `sret`. Track L's copies for the coordinator's dedup at merge, all in `Layout/Concat/`: `Defs.lean:36` `Saved`, `:82` `flatten_take_succ`, `:209` `Fx.live_bound`, `:220` `Fx.not_stepW_above`, `:231` `Fx.not_stepW_live`; `Entry.lean:28` `saved_keep`, `:251` `memP`, `:258` `Fx.memP_ok`. Other copies of `shl4_eq`: `Keccak/Open/Common.lean:106` (with a hypothesis), `Multilinear/IndexMle.lean:222`, `Keccak/NextWeights/State.lean:228`, `Drop/DropGlueClaim.lean:109` (word form).

## Not done / open

- **`next_scalars`**: done, at the image (see "next_scalars at the image" above).
- **`ring_switch` parts** (paused by the user, `brief-rs-parts-abc.md`): `RingSwitch2/Parts.lean` builds (continuations `At`, `Ret`, `Stp`; `Away` and region lemmas; `evec_buf`, `ringSwitch_none`; `Tr.keep`, `Inp.keep`, `Hp.keep` over any `OffFree` region). Part A (`partA`, entry to `GrindAt`, 158,691 heartbeats, no raise) built rc 0 before a later change of `Hp.keep`'s signature and was edited to match but not rebuilt against it, so it is an untracked draft at `campaign/faithful/wip/ringswitch2/A.lean` (the wip commit was dropped from the branch's history so that no wip is merged); B does not build (epilogue slot reads after the `used` store at `0xa0002008` hit max recursion: the address appears as `2684362760#64` and `0xa0002008#64`; the fix to try is `keep_slot` over a generic `A` with `A.toNat = 0xa0002008`), at `wip/ringswitch2/B.lean`; C is a first probe (`wip/ringswitch2/C_draft.lean`: split at the allocation call, pc 86). D to O not started. Nothing in the cuts or the contract was found false.
- **Paused** (user, 2026-12-03): no build was run after the pause; every committed Lean module under `Rv64mcFaithful/` has its `.olean` newer than its source.
- **Not started:** the five VecRuntime contracts' proofs (`BoxNewUninitC`, `CloneEC`, `FromElemEC`, `RingWeightDropC`, `Frobenius8C`), `Transcript::merkle` (map `maps/merkle.md`, five parts; cut predicates to freeze, fuzz and liveness-check first).
