# Defence: wave 8, track P3m (transcript), batch 2

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3m`. Base `8fb78ff5a`. Head `a789f39ef`. Commits:

* `7af86b79d` feat(formal): rv64mc sumcheck computes the mirror's sumcheck over Sumcheck.PreS, windowed (item 1, 85)
* `a789f39ef` feat(formal): rv64mc ring_switch computes the mirror's ring switch over SwitchPreR, windowed (item 2, 61)

Paths below are relative to `formal/rv64mc/`. Logs named here are in this directory (`runW8p3m/`).

## Claims common to the batch

* **Files**: `git diff 8fb78ff5a --name-status` lists `M README.md`, `M notes/status.md` and `A` for `Proof/Transcript/SumcheckW.lean`, `Proof/Transcript/SumcheckW/{Calls,Inv,Parts,Push}.lean`, `Proof/Whir/RingSwitchW.lean`, `Proof/Whir/RingSwitchW/{Calls,Inv,Parts,Ends}.lean`, `Table/TranscriptP8P3m.lean`. No existing `.lean` file, trusted statement, spec, contract or proof changed; no `Core/` or `Tactic/` file touched.
* **Forbidden constructs**: `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|maxHeartbeats\|maxRecDepth\|trace_state"` over the eleven new Lean files prints nothing. A Python scan (characters) for lines over 120 and for U+2013/U+2014 prints nothing. No raised `maxHeartbeats` or `maxRecDepth`, so no `#count_heartbeats` measurement was needed.
* **Axiom pins** `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`: `SumcheckW.total`, `RingSwitchW.total`, `Table/TranscriptP8P3m.sumcheckF`, `sumcheckW`, `ringSwitchF`, `ringSwitchW`.
* **Evidence**, after the last Lean edit, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.TranscriptP8P3m` -> `rc=0`, `Build completed successfully (5830 jobs).` (`b2.log`, before the first commit) and, after the last Lean edit, `Build completed successfully (5978 jobs).` (`b5.log`, before the second; the `Table` module imports every new module; the lakefile sets `warningAsError`; `grep warning b2.log` shows only the pre-existing `Reverse`/`ESumBlockT` module-system notes).

## D1. `sumcheck` (85) against `Sumcheck.specS`'s pre and post (item 1)

* **Statement** (`Proof/Transcript/SumcheckW.lean`): `PreF := SumcheckT.PreT ∧ Sumcheck.PreS env t claim eqs`, `PostW := SumcheckT.PostT ∧ Sumcheck.Post env t claim eqs` (both existing, unchanged), `FnT := ∀ t claim eqs, HoldsT … PreF PostW SumcheckT.Out (Stop := AbortStop)`, `specW := ∀ …, HoldsW …` by `ofT := holds_abort_code`. This is the shape the brief asks for P2 (`verify_layer`'s `PartsB`/`PartsC`) and P6 (54, 152): `Sumcheck.Post` with values, functional total `FnT`, windowed `specW`. `SumcheckT.Out` is `NextScalar.Out 40`, the same `Out` as `Sumcheck.specS`.
* **Pattern**: as P3l: `SumcheckT`'s cuts kept (pcs 34, 108, 132, 74, 164, 184), each T invariant the first conjunct of the W one, functional values hidden from the executor (`hY : True → …`), callees' functional halves sealed (`RpQ`, `SmS`/`SmQ`, `PeS`/`PeQ`, `PostS`, `PreSS`; `SumcheckRoundPolyW.PreSS` reused).
* **The run** (`Calls`): `Rest c eqs j pts cl tj := ((eqs.drop j).foldlM (TM.sumcheckRound c) (pts, cl)).run tj`. `rest_zero` (the whole run is `Rest … 0 [] claim t`), `rest_end` (`eqs.length ≤ j` gives `some ((pts, cl), tj)`), `rest_err` (round `j`'s polynomial fails: `none`), `rest_step` (it gives `(poly, t1)`: `Rest (j+1) (pts ++ [ch]) (polyEvalRust poly ch) {t1 with sponge := …}` with `ch = t1.sponge.sample.1`). All by `List.drop_eq_getElem_cons`, `List.foldlM_cons` and unfolding `StateT.bind`; `sample` is total.
* **The proof stays the entry's** (`rp_proof`, from `nextScalar_proof`, `nextScalars_proof`, `grindCheck_proof`): a successful round polynomial keeps `t.proof`; `sample` keeps it by `rfl`. Needed because the push stores into the challenges' buffer, allocated before the round's transcript state was reached, so `HeapKept` from that state fails; the transcript is instead rebuilt from its own 360 bytes and the entry's `ProofAt` (`TranscriptAt.reproof`, `anchor`, `tr_reF`/`tr_re`): the entry's frame `Frame top Out m M` (in `BaseM`) keeps everything below the entry's `NEXT` and the proof's 48 bytes (`Out` is the slot and the transcript, both in a caller's frame by `SlotArgs`' `InFrame`).
* **Invariants** (`Inv`): `LW` (loop head, `j` done): count in `s2` (`x18 = a4`), `Run0 = Rest … j pts cl tj`, `|pts| = j`, the claim in `s6`, `s5`, `TranscriptAt M a1 tj`, `tj.proof = t.proof`, `EListAt M s4 pts` (the challenges' buffer). `PW` (after the round polynomial): the run reduced past the round, `TranscriptAt M a1 t1`, the polynomial at `s6` (`EListAt`), its length in `s5`, and `poly = [] ∨ s4 + 16 a6 ≤ s6 ∧ Live` (so the push's stores miss it). `SW` (after the sample): the same with the sponge sampled and the challenge in `s7`, `s8`. `FW` (final stores): `Run0 = some ((pts, cl), tn)`, `|pts| = a6`, claim, transcript, `tn.proof = t.proof`, `EListAt` at the header's pointer, and the header's capacity `0` or its pointer at or above the entry's `NEXT`.
* **Parts**: `rp_okW` (`rp_pre` builds `SumcheckRoundPoly.PreS` at the call; the `Err` branch refutes `some` by `poly_of`'s capacity `< 2^63`, the `Ok` branch refutes `none` by the tag; `poly_of` reads the `FreshVecE` at `sp + 0x20`); `smp_okW` (`sm_pre`; the transcript after the sample by `TranscriptAt.through`; the point and the polynomial kept by `elist_call`); `push_okW` (`elist_push` for the challenge stored after the point, `push_keep` for the polynomial and the transcript across the three stores, `peW`'s value for the new claim); `ent_okW`; `err_okW` (`err_post`); `fin_okW` (`fin_post`: `RingCoefficientsW.post_of` for the first three stores, `fresh_keep` for the last two, `EAt` of the claim at `+24`, the transcript by `TranscriptAt.keep`).
* **`total`**: `kept` (to `PostK ∧ PostS`) and `SumcheckT.total`'s frame argument (`out_miss`, `TranscriptAtT.frameS`), the functional half by `postS`.
* **Table** (`Table/TranscriptP8P3m`): `sumcheckF` (hypotheses `hd` keccak tables, `hc` clmul table, `hnext`, `hend`, all in `notes/total-status.md`'s legend), `sumcheckW := ofT`. Callees: `RuntimeT.alloc`, `TranscriptP8P3l.sumcheckRoundPolyF`, `smF_of TranscriptT3.sample TranscriptP8P2b.sample`, `MultilinearT6e.polyEvalOwn`.

### Pre at the call sites

`python3 campaign/scripts/sites2.py sumcheck` lists eight: `TableSumcheck` 59, `VerifyBusBalance` 288, `VerifyGkrGrandProducts` 118, `Keccak/Open` 57, `VerifyKeccak` 450, `VerifyLayer` 210 and 224, `VerifyWhirVerifyStackedOpeningClosure1` 772. `SumcheckT.PreT` is what `SumcheckT`'s users discharge today. `Sumcheck.PreS` is P4's corrected precondition (`Spec/Transcript/SumcheckS`): its `Live ∨ InStatic` disjunct was chosen for exactly these sites (the three static `&[None; N]` slices at 288, 450, 224 are `InStatic`; the others pass heap vectors). Its `TranscriptAt` and `SlotArgs` are each caller's own transcript and frame slot. Argued, not checked in Lean: every caller is class C.

### Post users

`verify_layer` (P2, `PartsB`/`PartsC`), `table_sumcheck` (54) and 152 (P6): `Sumcheck.Post`'s `FreshVecE` of the point, `EAt` of the final claim and `TranscriptAt t'`, matching `Model.TM.sumcheck`.

### Pre conjuncts of the callees at 85's calls

* `sumcheck_round_poly` (`rp_pre`): `TranscriptAt` from `LW`; `SlotArgs` from the entry's `InFrame`s and `ProofSafe` (`proof_safe`, the proof's address kept by `BaseM`); the claim limbs from `LW`; `OptionEAt` of `eqs[j]` from the entry's `OptionsAt` kept by the entry's frame (`opt_re`: in the heap below the entry's `NEXT`, or in `[heapEnd, NEXT's address)`, where no frame writes); `OffStack` by its first case (both regions lie below `stackLimit`); the no-wrap from `OptionsAt`.
* `sample`: `SpongeAt` from `TranscriptAt.sponge`, `InFrame` from the transcript's `InFrame` at the entry (`sp < top ≤ a1`).
* `poly_eval`: the slice from `SW`'s `EListAt` kept across the push (`push_keep`), its length `s5`; `OwnSlice` as `SumcheckT`.

## D2. `ring_switch` (61) against `switchSpecR`'s pre and post (item 2)

* **Statement** (`Proof/Whir/RingSwitchW.lean`): `PreF := RingSwitchT.PreT ∧ RingSwitch.SwitchPreR env t point s`, `PostW := RingSwitchT.PostT ∧ RingSwitch.SwitchPost env t point s` (existing, unchanged), `FnT := ∀ t point s, HoldsT … PreF PostW RingSwitchT.Out (Stop := AbortStop)`, `specW` by `ofT`. `RingSwitchT.Out` (slot, sponge, stream offset) is narrower than `SwitchOut` (slot, whole transcript), so `specW` implies the `Out` of `switchSpecR`.
* **Route**: as P3h's defence planned: `RingSwitchT`'s cuts kept (pcs 32, 40, 48, 58, 78, 82, 96, 114), each T invariant the first conjunct; the callees' functional halves sealed (`GcS`/`GcQ` reused from `SumcheckRoundPolyW`, `SsS`/`SsQ`, `RcS`/`RcQ`, `RtS`/`RtQ`, `PostS`, `PreSS`).
* **The run** (`Calls`): `rs_err` (`grind_check(13)` fails: `none`), `rs_ok` (it passes at `t1`, `samples(16)` gives `(xs, t2)`: `some ((ringTargetRust s (take 8 xs) (drop 8 xs), ⟨point, ringCoefficientsRust …⟩), t2)`), `samples_some` (`samples` never fails, gives `n` elements), `coeffs_length` (`|f| * |g|`, so 64: the coefficients' vector is never empty, `evec_of_fresh`).
* **Transcript**: no heap store follows a transcript state here, so `TranscriptAt.frameS` (P3l) carries it across `ring_coefficients` and `ring_target` (`tr_call`, `out` in the frame), `TranscriptAt.stack` across the three frame stores (`fin_mem`), `TranscriptAt.keep` across the slot's eight stores (`keeps_stores`, the slot apart from the transcript and from the proof by `SwitchPreR`).
* **Result** (`Ends.out_post`): the tag word at `+16` is the point's capacity (`< 2^63`, so not the niche); `EAt` of the target at `+0` (`stores_get`); `RingWeightAt` at `+16`: the point's `EVecAt` from the entry's (header copied by `point_kept`, elements kept by `heap_entry` and the stores), the coefficients' `EVecAt` from the frame's (`rc_okW`, kept across `ring_target` and the frame stores by `evec_keep`).
* **Table** (`Table/TranscriptP8P3m`): `ringSwitchF` (`hd`, `hc`, `hnext`, `hend`), `ringSwitchW := ofT`. Callees: `gcF_of TranscriptT3.grindCheck TranscriptP8P2b.grindCheck`, `ssF_of TranscriptT3.samples TranscriptP8P2b.samples`, `WhirP8P3h.ringCoefficientsF`, `WhirP8P3h.ringTargetF`.

### Pre at the call site

`python3 campaign/scripts/sites2.py ringSwitch`: one site, `Verifier/Walk` step 589. `RingSwitchT.PreT` is what `WalkT` discharges. `SwitchPreR` is the existing spec's own precondition, whose docstring argues `walk` meets it (slot at `sp + 0x2c0`, header at `sp + 0x440`, transcript at `sp + 0x98`, proof in `main`'s frame). Argued, not checked in Lean (`walk` is class C).

### Pre conjuncts of the callees at 61's calls

* `grind_check` (`gc_pre`): `TranscriptAt` at the entry's state (after the prologue, `frameF`), `InFrame` and `ProofSafe` from `SwitchPreR`, `13 < 2^32`.
* `samples` (`ss_pre`): `TranscriptAt` from `grind_check`'s post, `SlotArgs` with the slot `sp + 8` in the frame.
* `ring_coefficients` (`rc_pre`): `CoefficientsPreAl`: the slot `sp + 0x38` owned (frame), `f = take 8 xs` (`f_at`: `elist_take`, `Live` from `SBlk`), `g = drop 8 xs` (`g_slice`: `EListAt.drop`), `g` aligned (`P` aligned by `SBlk`).
* `ring_target` (`rt_pre`): `TargetPreR`: `s` the entry's `ESlice` kept (`s_slice`, `heap_entry`), `f`, `g` as above.

### Post users

`walk` (42): `SwitchPost`'s target and `RingWeightAt` (to `RingWeight::evaluate`) and the transcript.

## Not done

* Nothing of the brief's list. Not proved (and not asked): the windows-free `Sumcheck.specS` and `switchSpecR`, and the first `Sumcheck.spec`/`switchSpec` (unmeetable/unprovable, per the specs' docstrings); the call sites' `PreS`/`SwitchPreR` are argued, not checked in Lean (all callers class C).

## Where to look hardest

* `RingSwitchW/Ends.out_post`: the slot's tag word is the copied point capacity; `RingWeightAt`'s offsets `16 + 0` and `16 + 24`.
* `RingSwitchW/Parts.mid_okW`: the branch compares `grind_check`'s `x10` with `-1` (`ResultUnit.Ok.tag`); each arm refutes the other outcome of `GrindCheck.Post`.

* `rest_step` and `push_okW`'s run bookkeeping: the challenge is `t1.sponge.sample.1`, the next state `{t1 with sponge := t1.sponge.sample.2}`, exactly `TM.sample`.
* `opt_re`'s `InStatic` branch: a word in `[heapEnd, nextAddr)` is not `MayWrite` for any frame (not the stack, not fresh, not `NEXT`, not `Out`).
* `fin_post`'s freshness: `FW`'s last conjunct `cap = 0 ∨ next m ≤ ptr` (the `a6 = 0` entry stores capacity `0`, the loop's buffer is `Blk` since the entry).

## Coordinator note (review R1)

Clean. `SwitchPost` states the coefficients' vector live (`EVecAt`), not fresh (row 61 corrected). `TranscriptAt.reproof` (in `SumcheckW/Calls`) is generally useful; P2 should import it. At `verify_layer` 224 (and 288, 450) `PreS` needs `OptionsAt` of `None`s in `.rodata`, an `InData` fact P2's Table theorem must discharge or carry.
