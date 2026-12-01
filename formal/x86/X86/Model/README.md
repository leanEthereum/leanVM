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
