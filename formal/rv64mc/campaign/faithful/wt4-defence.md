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

## Not done / open

(filled in as the wave goes)
