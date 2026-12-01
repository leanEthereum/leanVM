# Rust models (`X86.Model.<Crate>.<Module>`)

A model is a Rust function of the stable prover as a total Lean function of its arguments' values. One definition has two users: the binary's contract states the function's result as the model (x86 layer), and a pin lemma in `formal/x86_bridge/X86Bridge/Pin*.lean` proves the model equals `formal/`'s function (pin layer). `NodeAggModel.Fns` is built from the models by `Aggregation.Node.ofModels`.

`Keccak.lean`, `Lanes.lean`, `Sponge.lean` here are the executor's models (library `X86Sym`, listed there by `.one`), not Rust models. Every file here is in `X86Pilot` (`.submodules X86.Model`), so a Rust model may import Pilot models.

## Writing a model

1. File `X86/Model/<Crate>/<Module>.lean` for `crates/<crate>/src/<module>.rs`, namespace `X86.Model.<Crate>.<Module>`, the function named after the Rust one in camel case (`aggregate_deferred_claims` is `aggregateDeferredClaims`).
2. Arguments are values in `Fns`' encodings (`V` elements, low limb first; `List (BitVec 64)` words; `Strm` streams), never `MachineData` or addresses. Reads past an end are `getD ... 0`.
3. The result is `Option`: `none` off a guard that is the value part of the binary's `Pre` (an `abbrev`, so it is decidable). It must cover every panic of the Rust; it may exclude more. Callee contracts assume only `isSome`, so the callee's `Pre` must follow from it.
4. A callee the function calls for a value is a parameter (`count : Nat → V`), filled by `ofModels` from the record's field. Never use `formal/`'s functions: formal/x86 does not import formal/.
5. A search (a grind) is the least witness by `Classical.choose`, `none` where there is none below the bound. Prove `_isSome`/`_none` lemmas next to it (`Deferred.nonce_isNonce`, `nonce_none`).
6. If an x86 model of the function already exists (`X86.Pilot.<Fn>Model`), wrap it: convert the values to its input record and fix the choices. New contracts state `Model.fn (argsOf m)` in `PostV` directly.
7. Add the field to `Aggregation.Node.ofModels` with an `ofModels_<field>` `rfl` lemma.

The model is frozen before the x86 proof and the pin start; a change goes through the lead.

## Writing a pin

In `formal/x86_bridge/X86Bridge/Pin<Name>.lean`, namespace `X86Bridge.Pin`:

- Hypotheses: the pins of the callee models it takes as parameters (`CntOk cnt`), the `formal/`-side relation of the arguments (`Wit.BatchShape`), and the dimensions the node calls it with (`Wit.BatchDims`), since the model is `none` off them while `formal/` is total.
- Statement: the model's result mapped to `formal/`'s types (`vE`, `strmE`) is `formal/`'s, both `some` and `none`.
- Proof: build the relation of the inputs (`InAt`-style), then compose the callees' pins and the shared relations (`vE_mul`/`vE_xor`, `FsRel` for the transcript, `ARel` for arrays, `strmE_hPush` for streams).
- `#print axioms` of the pin: `propext`, `Classical.choice`, `Quot.sound` only.

Then the pinned record (`X86Bridge.Wit.pinned`, built with `ofModels`) holds the pin by the lemma (`Wit.batchPin_pinned`), and the end theorem loses that hypothesis.

## The x86 side

The callee's contract in `NodeAggCallees` is proved from the function's own contract (`X86/Pilot/BatchHAD.lean` for the batching): the model's input read from the callee contract's arguments agrees with the function contract's input (`Agree`, then `agg_of_agree`); the model being a value gives the function's value preconditions (`values`); its result is the function's (`result`); what the image gives (names, label lanes) is proved from `ImageLoaded` (`BatchHADImg.imgVals`).

Example: `Aggregation/Deferred.lean` (model), `Aggregation/Node.lean` (`ofModels`), `Aggregation/DeferredCongr.lean` (`run_congr`, `agg_of_agree`), `X86Bridge/PinBatch.lean` (`batchPin_model`, `cntF_image`), `X86Bridge/PinBatchDims.lean` (`batch_dims_chs`), `X86/Pilot/BatchHAD.lean` and `BatchHADImg.lean`.

## A transcript phase (`X86Bridge/PinMoves.lean`)

The prover's models are programs of transcript moves (`StackOpenModel.Mv`), run by `LeanVmCore.Prover.runM` (`Runs` as a function: a grind takes the least nonce below `u64::MAX`; `runM_runs` gives the x86 side its `Runs`). `formal/` runs a phase as the verifier's program beside the honest script (`Phases.phaseRun`). A phase's pin is one `Match`, and `Pin.phase_match` turns it into the runs' agreement:

- `Match Q nt held M P S`: the moves of `M` are those of `P` beside `S`. Its constructors are the steps: `send` (a send beside a read and the script's send of `vE` of it), `sample` (for every challenge `c`, the rest at `vE c`), `grind` (`0 < bits < 64` beside `.grind bits` and the script's `grind false`), `grind0` and `hint` (beside nothing), `commit` (two sends of the root's halves beside a commitment), `query` (a hint beside an opening of a committed tree, `i < nt`, for every rows), `ret` (all three return, `Q a a' b nt`). `held`: a grind's challenge waits; `nt`: trees committed.
- `phase_match hm hfuel hrel hheld htrees : PhaseRel Q (runM M s) (Id.run (phaseRun kf fuel P (some S) σ))`: from `Rel s σ` (`PRel` of lanes, held challenge and stream), both find no nonce, or both end with related states and `Q`.
- Proving a `Match`: unfold the model's program and `formal/`'s phase to constructors, apply the constructors in order, discharging `vE x = e` per send by the value pins (`vE_pair`, `vE_ofW`, the field lemmas). A list of sends beside reads is `match_sendAll` with `ReadsTo` (the verifier reads the values, then returns). A program equal to another by `rfl` (do-notation, `Mv.bind` on constructors) needs no lemma; `WitPModel.bind_assoc` reassociates.
- Pitfalls: state lemmas with a variable `fuel` and `hfuel : fuel = fuelP`, never the literal (`2 ^ 64 - 1` makes `whnf` run the nonce search); pass `phaseRun`'s results through `Pin.stepI`/`noneI`/`lastI`/`lastNoneI` (their `Id.run` conversion is made on variables); `unfold grindState` before reading its `trees`.

`Pin.ProvePhases D G` (`PinProve.lean`) is `ProveObl` cut into one hypothesis per phase, each a `Match` (or a value fact for P1, P2, P5) on a node's run (`Env`); `agree_run` composes them, `proveObl_of` gives `ProveObl`. A phase agent proves one field; the relations between phases (`cmR`, `buR`, `clR`, `piR`, `kR`, `ringR`) and the splits of `commit` and `open` (`commitSplit`, `openSplit`) are fixed with the adjacent phases.
