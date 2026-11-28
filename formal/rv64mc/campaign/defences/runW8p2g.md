# Defence: wave 8, track P2g (transcript leaves of WHIR), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t5`, branch `formal/rv64mc-partial-p2g`. Base `5a5ec92f1`. Head `c453728b3`. Paths below are relative to `formal/rv64mc/`.

Commits (oldest first):

* `125941c5f` feat(formal): read_ood against readOodSpec at the image (Table/WhirP8P2g.readOod) (item 1)
* `284094a08` style(formal): ReadOodP.Tail lines within 120 columns (item 1, two lines of `125941c5f` were 124 columns)
* `e0fb1da99` feat(formal): sample_queries against its contract with a nonzero block length (Table/WhirP8P2g.sampleQueriesN) (item 2)
* `c453728b3` feat(formal): next_scalars' iterator against ScalarsIter.spec at the image (Table/TranscriptP8P2g.scalarsIter) (item 3, the iterator)

Item 3's `next_scalars` (44) is not done (see Not done).

## Claims common to the batch

* **No existing Lean file changed.** `git diff 5a5ec92f1 --name-status` prints `M README.md`, `M notes/status.md` and eleven added files: `Proof/Whir/ReadOodP.lean`, `Proof/Whir/ReadOodP/{Defs,Tail}.lean`, `Proof/Whir/SampleQueriesP.lean`, `Proof/Whir/SampleQueriesP/{Model,Defs,Loop}.lean`, `Spec/Whir/SampleQueriesN.lean`, `Table/WhirP8P2g.lean`, `Proof/Transcript/ScalarsIterP.lean`, `Table/TranscriptP8P2g.lean`.
* **One new statement, a second contract** implied by the first: `sampleQueriesSpecN` (`Spec/Whir/SampleQueriesN`), `sampleQueriesSpec` with `regs .x12 ≠ 0` added to the precondition; `sampleQueriesSpecN_of_spec`. Post and Out are `QueriesPost` and `TOut 24` unchanged. `read_ood` is proved against the existing `readOodSpec` unchanged.
* **Windows-free.** Every callee contract used is a windows-free partial one at the image (`TranscriptP8P2b.{grindCheck, samples, nextScalar, sample}`, `Runtime.{alloc, handleError}`); the hybrid route was not needed.
* **No forbidden constructs.** `grep -rn "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats"` over the eleven new files prints nothing (exit 1). `SampleQueriesP.Model.chunk_lo`/`chunk_hi` use `bv_omega` (omega after a `BitVec` to `Nat` rewrite) for `bl + (2^64 - 1) = bl - 1`; `shifts` is a kernel `decide` over `Fin 129`.
* **Heartbeats.** None raised.
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs in #print axioms` on `Table/WhirP8P2g.readOod`, `Table/WhirP8P2g.sampleQueriesN`, `Table/TranscriptP8P2g.scalarsIter`, `Proof/Whir/ReadOodP.ok`, `Proof/Whir/SampleQueriesP.ok`, `Proof/Transcript/ScalarsIterP.ok`.
* **Style.** No line over 120 characters (a Python character count over the eleven files prints nothing), no U+2013 or U+2014, a module docstring on each new file.
* **Evidence, last build after the final edit**, from `formal/rv64mc`:

  ```
  campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Whir.ReadOodP Rv64mc.Proof.Whir.SampleQueriesP \
    Rv64mc.Table.WhirP8P2g Rv64mc.Spec.Whir.SampleQueriesN Rv64mc.Proof.Transcript.ScalarsIterP \
    Rv64mc.Table.TranscriptP8P2g
  ```

  gives `Build completed successfully (5440 jobs).` with no warning from these modules (the lakefile makes warnings errors; the unused-variable linter caught an unused `hL` in `Loop.inner` during the work).

## D1. `read_ood` (47) against `readOodSpec` (item 1)

* **What.** `Proof/Whir/ReadOodP.ok (hp) (hL) (hnG hnS hnN) (hgc : GrindCheck.spec) (hsa : Samples.spec) (hns : NextScalar.spec) : readOodSpec env p i need`; `Table/WhirP8P2g.readOod (hd) (hnext) (hend)` over `TranscriptP8P2b.{grindCheck, samples, nextScalar}`.
* **Structure** (the cuts of `ReadOodT`, here against the Model):
  * `Defs`: `st1 t`, `st2 k t` (the Model's transcript after `grind_check`, after `samples`, `getD`'d to the previous state where a step fails), so that the callee contracts (quantified over the transcript state) are instantiated once, `using [hgc t, hsa (st1 t)]` and in the tail `hns t2`; `run_none_gc`, `run_some` (the Model's run by cases); `gc_ok`, `gc_err` (`grind_check`'s `Post` match read against the code's test `x10 = -1`); `keep_gc`, `keep_ns`, `heap_ns` (what a callee keeps of the caller's frame and the heap, from its `Out`); `freshVecE_move`, `freshVecE_mono`, `freshVecE_cap` (the point's `Vec` header copied from `sp` to the slot, its buffer fresh since the entry, its capacity word not `Err`'s niche); `BaseR`, `BaseQ`, `EInv`, `err_ok` (instruction 28: `Err`'s niche into the slot where `grind_check` failed, the Model `none`).
  * `Tail.tail_ok` (instruction 46, `CInv`): `next_scalar` at the Model's `t2`; `Ok` copies the `Vec` header and the scalar's limbs, the Model's `nextScalar` `some`, the transcript `t3` kept through the slot's stores (`TranscriptAt.keep`, the slot apart from the transcript and its proof); `Err` writes the niche, the Model `none`. A code path against the Model's other outcome is refuted by the tag (`NextScalar.tag_some`, `tag_none`).
  * `ReadOodP.ok`: the prologue, `grind_check`'s precondition through the prologue's stores (`TranscriptAt.stack`), `samples`' (`gc_ok` gives `TranscriptAt m1 (st1 t)`; the proof's address kept by `keep_gc`), then `err_ok` or `tail_ok` with `run_some` (the Model's `samples` always succeeds, `Model.samples_some`).
* **Pre of the callees inside the proof**: `grind_check`: `TranscriptAt` through the prologue, `InFrame`, `ProofSafe` (the proof `Live` or at or above `top`), `bits = 15 < 2^32` (closed by `rv_sym`). `samples`: `TranscriptAt m1 (st1 t)`, the slot `sp` (24 bytes) in the frame and apart from the transcript and its proof. `next_scalar`: `TranscriptAt M t2` from `CInv`, the slot `sp + 24`, apart likewise, `sp` 16-aligned (`hal`).
* **Pre at the sites**: unchanged statement; not re-argued (`sites2.py readOod`: `Verifier/Walk` 121 and `VerifyWhirVerifyStackedOpeningClosure1` 295).
* **Post users**: unchanged statement (`walk` reads the point and the value, `verify_whir`'s closure likewise).

## D2. Finding: `sampleQueriesSpec` is false at block length `0` (argued); `sampleQueriesSpecN` adds `regs .x12 ≠ 0`

* **What.** `Spec/Whir/SampleQueriesN.lean`: `sampleQueriesSpecN`, `sampleQueriesSpecN_of_spec`.
* **Why.** `Model.sampleQueriesRust bl count` starts with `TM.ofOption (log2StrictRust bl)`, which is `none` at `bl = 0` (`value ≠ 0#64 ∧ …`), so `QueriesPost`'s `none` case asks `getMem slot = 2^64 - 1`. The template tests only `x12 & (x12 - 1) == 0` (steps 15 to 18), which `0` passes. A concrete failing input: `x12 = 0`, `x13 = 0` (count 0). Step 25: `x11 = 0 << 3 = 0`; the overflow check (26 to 33) passes (`x13 >> 61 = 0`, `2^63 - 8 <u 0` false); step 37: `x11 = 0` goes to 51 (`x10 = 0`, `x19 = 8`); steps 53 to 55 store `(0, 8, 0)` at `sp + 0x20`; step 56: `x18 = count = 0` goes to 117, which copies `(0, 8, 0)` into the slot (121 to 123). The slot's first word is `0`, not the niche. The path makes no call and does not touch the transcript, so every `TPre` state with `x12 = 0`, `x13 = 0` refutes `sampleQueriesSpec` (`TPre` does not constrain `x12`/`x13`). Not machine-checked: a refutation needs a concrete `TranscriptAt` in memory (`Table/CopyScratch.lean`-style), not attempted; the same situation as `Merkle.specAl` (track P2f D1).
* **Alternative rejected.** Changing `Model.sampleQueriesRust` (trusted mirror) or `QueriesPost`.
* **Claims.** `sampleQueriesSpecN_of_spec`; the proof uses `regs .x12 ≠ 0` once, in `MerkleP.pow2_of hpre_14 hc_1` (with the code's test it gives `x12 = 2^h`, `h < 64`).
* **Pre at the sites** (`python3 campaign/scripts/sites2.py sampleQueries`: `VerifyWhirVerifyStackedOpeningClosure1` 324 and 693, `x10 = sp + 0x1e8`, `x11 = x18` resp. `x20`, `x12 = x8`):
  * `TPre`: as before (unchanged conjuncts; `verify_whir` has no partial proof).
  * `regs .x12 ≠ 0` at 324: `x8 = x13 << (x11 & 63)` at instruction 255 with `x13 = 1`; between 255 and 324 the template has no write of `x8` (writes of `x8` near there: 255, then 706), only calls (which keep `s0`) and branches out. Argued; I did not check that no jump enters 256 to 324 from elsewhere.
  * at 693: `x12 = x8`; no write of `x8` between 693 and 705, where row 78 (coordinator, review W8 P2f) found the only reaching write is 255. Argued, not traced independently.
  Recorded on row 77.
* **Post users**: `QueriesPost` unchanged: `verify_whir` passes the slot's queries to `merkle` and reads the transcript.

## D3. `sample_queries` (77) against `sampleQueriesSpecN` (item 2)

* **What.** `Proof/Whir/SampleQueriesP.ok (hp) (hL) (hc8) (hc64) (hB) (hBn) (hnH hnA hnS) (hhe : NoReturn) (hac : AllocSpec) (hsm : Sample.spec) : sampleQueriesSpecN env p i need`; `Table/WhirP8P2g.sampleQueriesN (hd) (hdat) (hnext) (hend)`, `hdat : DataRef.InData env (SampleQueriesT.tables link)` (the total instance's hypothesis, `WhirT6b.sampleQueries`), turned into the two `DataRef.Words` by `InData.words`; `hB`, `hBn` by `decide` at the link.
* **Model** (`SampleQueriesP/Model`): `run_none`, `run_eq` (the block length's `log2`), `loop_stop`, `loop_step` (the outer loop, `while len < count`), `qc_stop`, `qc_step` (the inner loop), `shr128` (`((c0 ++ c1) >>> s).setWidth 64` for `s < 128`: below 64 `c0 >>> s ||| (c1 <<< 1) <<< (63 - s)`, else `c1 >>> (s - 64)`; proved bit by bit), `shifts` (`decide` over `Fin 129`: the code's signed test `(s & 127) - 64 < 0` is `s % 128 < 64`, and its shift amounts `s & 63`, `(~(s & 127)) & 63`, `s & 127 & 63` are `s % 128`, `63 - s % 128`, `s % 128 - 64`), `chunk_lo`, `chunk_hi` (the pushed word, `(bl - 1) & …`, is the Model's chunk).
* **Structure:**
  * `Defs`: `QBase` (the frame writing at most the transcript's sponge, the static data, the thirteen saved registers' slots `SampleQueriesT.Saved`, the slot's, transcript's and count's words at `sp + 8`, `0x10`, `0x18`), `FBase` (`QBase` without the last two, which the count-0 path never stores), `FinInv`, `fin_ok` (instruction 234: the header into the slot; `FreshVecW` from the header words, the buffer's `WordsAt` kept, fresh unless the capacity is 0; the transcript the entry's through its sponge, `transcript_frame` = `TranscriptAt.through` over the frame, then kept through the slot's stores), `frame_mono`.
  * `Loop`: `LMem` (`QBase`, the header with capacity the count, the buffer `Fresh m M q (8 count)` holding `r`, the sponge `s`, `r.length ≤ count`), `lmem_keep` (across `Sponge::sample`), `lmem_push` (one query stored at `q + 8 len` and the length at `sp + 0x30`), `CInv` (instruction 152), `IInv` (instruction 194: the shift `sh`, `x11 = sh + d`, the sample's limbs and `c1 << 1`, the Model's inner then outer loop equal to the entry's run, with fuel facts `G + len = count + len0`, `count ≤ F + len0 + 1`, `len0 ≤ len`, `len0 < count`, `sh + d ≤ 128`, `d < 64`), `fin_of_lmem`, `call_ok` (152 to 194: `Sponge::sample` at the loop's sponge, `loop_step`; the `x26 = len` branch refuted by `len < count`), `inner` (strong induction on the queries left; each pass pushes the Model's chunk (`qc_step`, `chunk_lo`/`chunk_hi`) and goes back to 194 (`ih`), or through 146 to 152 (`hcall`, fewer queries left than at this sample) or to 234 (`hfin`, `qc_stop`, `loop_stop`); the 97 exit with `len = count` goes to 234, its 152 continuation refuted; `grow_one`'s call (instruction 114, pc 229) refuted: it is reached only with `len = cap`, and `cap = count ≠ len`), `outer` (strong induction on the queries left, `call_ok` then `inner`).
  * `SampleQueriesP.ok`: the entry; not a power of two: the niche into the slot, `run_none (MerkleP.log2_none hc)`; the overflow check (`VecWordT.ovf`) and `handle_error` (`NoReturn`, closed by `rv_sym`); count 0: `fin_ok` with capacity 0, buffer 8, no query (`run_eq`, `loop_stop`); `alloc` (`AllocPost`: the buffer at or above `NEXT`, `count * 8` bytes up to the new `NEXT`; a null buffer goes to `handle_error`); the depth from the de Bruijn table (`MerkleP.debruijn`, whose words constant is merkle's: the two link constants are the same list, accepted by `exact` up to unfolding); then `outer` from `CInv` with `F = count`, `r = []`, `run_eq`.
* **Loops (partial, so no measure):** `inner` and `outer` are strong inductions on `count - len`; every recursive call is at a strictly smaller value (after a push) or at the inner loop's own recursion with one more query pushed.
* **Pre of the callees inside the proof**: `alloc`: `(count << 3).toNat < 2^63` from the overflow check (`ovf`, `shl3`). `Sponge::sample`: the sponge (`LMem`) and `InFrame` of the transcript (closed by `rv_sym`). `handle_error`: `True`.

## D4. `next_scalars`' iterator (212) against `ScalarsIter.spec` (item 3, part)

* **What.** `Proof/Transcript/ScalarsIterP.ok (hp) (hL) (hnN) (hns : NextScalar.spec) : ScalarsIter.spec env p i need`; `Table/TranscriptP8P2g.scalarsIter (hd)` over `TranscriptP8P2b.nextScalar`.
* **Structure.** `ok`: the prologue; the range exhausted (`start ≥ end`): `None` into the slot, the transcript through the prologue's stores (`TranscriptAt.stack`) and the slot's store (`TranscriptAt.keep`), the residual's word kept; otherwise the start's store and `tail_ok` from instruction 24 (`CInv`: the frame writing at most `Out`, the saved slots, the transcript through the start's store, the start `+ 1`, the proof's address and the residual's word kept). `tail_ok`: `next_scalar` at `t` (its precondition closed by `rv_sym` from `CInv` and the Apart facts), then on `Ok` (tag `≠ 1`) `Some` with the limbs (`NextScalar.limbs_some`) and the transcript `t'` kept through the slot's stores; on `Err` the error word into the residual (`NextScalar.err_none`: not `Ok`'s niche) and `None`; a path against the Model's other outcome refuted by the tag. The post's second conjunct (`end ≤ start → …`) is refuted by the path's `start < end`.
* **Why cut at the call.** `read_ood`'s first one-declaration version hit the default heartbeats (`deterministic timeout at whnf`, so D1 is cut into `err_ok`, `tail_ok` and `ok`); this file's one-declaration draft was growing the same way, so it is cut at the call likewise. Every declaration runs at the default.
* **Pre at the sites / Post users:** unchanged statement (`next_scalars` 44, two call sites at steps 19 and 55).

## Not done

* **Item 3, `next_scalars` (44) functionally.** Not started. Obstacle found while scoping it: after the vector fills, the loop calls `Vec<E>::reserve`, whose partial contract (`ReserveSpec`, `ReservePost`'s `Grown`) gives the grown block's bytes but not its alignment, so the elements' words at the new pointer (`EListAt`, as `FreshVecE` asks) do not follow from it (the windowed route recovers them by `WBufW.of_grown` from the total contract's `BufT`, which states the alignment). A windows-free proof needs a corrected reserve contract stating the new block 8-aligned (true of the binary: `finish_grow` allocates through `alloc`, whose `AllocPost` is 8-aligned), or the hybrid route.
* **The block length's nonzero-ness at `verify_whir`'s sites 324 and 693** (D2): argued, not traced per site.
* **A machine-checked refutation of `sampleQueriesSpec` at `x12 = 0`** (D2): argued only.

## Where to look hardest

* D2's counterexample: that every conjunct of `TPre` can hold with `x12 = 0`, `x13 = 0`, and the code's path from there (steps 15 to 18, 24 to 37, 51 to 56, 117 to 123).
* `SampleQueriesP.Model.shifts`: that the decided term is the executor's (`((ofNat s &&& 127) + 18446744073709551552).slt 0`, `(ofNat s &&& 127 ^^^ -1) &&& 63`), and that `shr128`'s `(c1 <<< 1) <<< (63 - s)` is what the code computes at `s % 128 = 0` (a shift by 64 that leaves `0`).
* `Loop.inner`'s fuel facts: `qc_step` needs `G ≥ 1` (from `G + len = count + len0`, `len < count`), and the 152 exit needs `count ≤ F + len'` (from `count ≤ F + len0 + 1`, `len0 < len'`).
* `Loop.call_ok`'s `IInv` at 194: `F` is the outer fuel minus one (`loop_step` at `F' + 1`), the inner fuel `G = count` with `len0 = len`.
* `ReadOodP.Defs.st1`/`st2`: the callee contracts are taken at these states; where the Model fails before a call, the code never reaches it (`gc_ok`), so the `getD` default is never used at a reached call.
* `ScalarsIterP.tail_ok`: the residual's word in the `Some` case is kept through `next_scalar` (the residual apart from the transcript, at or above `top`) and the slot's stores (apart), and in the `None` case it is `next_scalar`'s error word from `sp + 8`.
* `SampleQueriesP.ok`'s count-0 path uses `FBase` (no transcript or count word at `sp + 0x10`, `0x18`, which that path never stores): `FinInv` takes `FBase` for that reason.
