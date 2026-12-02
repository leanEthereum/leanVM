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

The prover's models are programs of transcript moves (`StackOpenModel.Mv`), run by `LeanVmCore.Prover.runM` (`Runs` as a function: a grind takes the least nonce below `u64::MAX`, a `grindS` (`grind_sample`) the least whose challenge is usable (`KeccakGkr.GrindSample.nonceS`); `runM_runs` gives the x86 side its `Runs`). `formal/` runs a phase as the verifier's program beside the honest script (`Phases.phaseRun`). A phase's pin is one `Match`, and `Pin.phase_match` turns it into the runs' agreement:

- `Match Q ts held M P S`: the moves of `M` are those of `P` beside `S`. Its constructors are the steps: `send` (a send beside a read and the script's send of `vE` of it), `sample` (for every challenge `c`, the rest at `vE c`), `grind` (`0 < bits < 64` beside `.grind bits` and the script's `grind false`), `grindS` (`0 < bits < 64` beside `.grind bits` and the script's `grind true`, `formal/`'s `grindSample`; `match_grindSample`), `grind0` and `hint` (beside nothing), `commit` (two sends of the root's halves beside a commitment; its tree `buildTreeM kf ht word` is appended to `ts`), `query` (a hint beside an opening of a committed tree, `i < ts.length`, only at the rows the trees answer: `answerT ts i qs = some rows`, which is `formal/`'s `answerOf` on the commitments, `answerT_trees`), `ret` (all three return, `Q a a' b ts`). `held`: a grind's challenge waits; `ts`: the trees committed (`Trees`). A phase after the commitment starts at `Env.trees0` (the stack's tree) and its `Q` says it ends there.
- Why the rows are the answered ones (audit 15): with `query` at every rows, no `Match` could reach a verifier failure, and the stacked opening's last WHIR level fails on a row that does not fold to the claimed polynomial, so `ProveOpen.opening` had no instance (`PinOpenShape.match_reaches_fail`, `not_match_not_doomed`: now a `Match` can stand beside a program that fails off the committed rows).
- `phase_match hm hfuel hrel hheld htrees : PhaseRel Q (runM M s) (Id.run (phaseRun kf fuel P (some S) σ))`: from `Rel s σ` (`PRel` of lanes, held challenge and stream) and `σ.trees = ts`, both find no nonce, or both end with related states and `Q` at the trees after.
- Proving a `Match`: unfold the model's program and `formal/`'s phase to constructors, apply the constructors in order, discharging `vE x = e` per send by the value pins (`vE_pair`, `vE_ofW`, the field lemmas). A list of sends beside reads is `match_sendAll` with `ReadsTo` (the verifier reads the values, then returns). A program equal to another by `rfl` (do-notation, `Mv.bind` on constructors) needs no lemma; `WitPModel.bind_assoc` reassociates.
- Pitfalls: state lemmas with a variable `fuel` and `hfuel : fuel = fuelP`, never the literal (`2 ^ 64 - 1` makes `whnf` run the nonce search); pass `phaseRun`'s results through `Pin.stepI`/`noneI`/`lastI`/`lastNoneI` (their `Id.run` conversion is made on variables); `unfold grindState` before reading its `trees`.

`Pin.ProvePhases D G` (`PinProve.lean`) is `ProveObl` cut into one hypothesis per phase, each a `Match` (or a value fact for P1, P2, P5) on a node's run (`Env`); `agree_run` composes them, `proveObl_of` gives `ProveObl` with O1 and O3 (`OpeningsObl`, `ShapeObl`). A phase agent proves one field; the relations between phases (`cmR`, `buR`, `clR`, `piR`, `kR`, `ringR`) and the split of `open` (`openSplit`) are fixed with the adjacent phases; `Callees.commit` is a definition (`add_root` of `Callees.root`, then `StackOpen.ood` over `Multilinear.eqSums`), and the layout callees are `Layout.layoutOf`. `Pin.ProveOpen D` (`PinPhases.lean`) is what the end theorem takes: only the open fields, the proved phases plugged in by `ProveOpen.phases`. A newly proved phase moves from `ProveOpen`'s fields into `ProveOpen.phases`.

## The child's replay (`X86Bridge/PinChildReplay*.lean`)

The child task's replay `NewCall0CModel.rpl` (a function on `RV2.WS`: sponge, stream offset, opening offset, over the stream in memory `RVKc.Strm`) is pinned to `formal/`'s `Replay.replay` (a `ReplayM` on `Replay.Transcript`: sponge, scalars left, offset, phases left) step by step, on any machine holding the child's values (`Node.Holds`; no congruence on this side).

- Relations (`PinChildReplayRel`): `ZRel z S` (the stream the model reads is the list `S`, unchecked), `RRel S O x t` (`t` is the state `x` holds: sponge by `toSponge`, offsets, `t.stream = S.drop x.2.1`, `t.openings = O.drop x.2.2`), `Agr R f g` (both fail, or both return and `R` relates the results; `Agr.bind`, `Agr.mono`, `Agr.map_right`, `Agr.with_eq`).
- Steps, on related states: `ns_agr` (`next_scalar`), `nsN_agr` (`next_scalars`), `skS_agr` (`skip_scalars`), `gr_agr` (`grind_check`, unchecked), `smp_agr` (`sample`), `skip_agr` (`skip_samples`). An absorbing step needs `x.1.ground = none` (`formal/` throws `groundPending` where the Rust would assert); a sample restores it (`ground_sample`, `ground_skip`). Each step's post states the model's new state (offsets, or the state itself), so later steps can rely on it. Run lemmas for `formal/`: `nextScalar_run`, `sample_run`, `grindCheck_run`, `require_run`, `skipScalars_eq`/`skipSamples_eq`/`nextScalars_eq` (`for` loops as `repU`/`repV`), `ok_bind`/`error_bind`.
- The cut (`PinChildReplaySpine`): `rpl_eq` and `replay_eq` split both replays at the same places: head (C2, `hdX`/`hdF`, `hd_agr` with `HdRel`), root and OOD (C3, `rootX`/`rootF`, `root_agr`), bus (C4), tail up to the opening (C5 to C7, `tailPreX`/`tailPreF`), `finish` (C8, `finX`/`finish`, `finish_agr`; `tail_eq`). `rpl_agr` composes them given `BusAgr z S O` (C4) and `TailAgr hV P S O` (C5 to C7); `rpl_holds`, `rpl_ret`, `rpl_acc` (`PinChildReplayChild`) take it to a holding machine and to `childOf` (`childOf_replay`, `childOf_of_replay`).
- Writing C4 to C7: prove `BusAgr`/`TailAgr` for every `z`, `P` with `ZRel` (and, for the openings, a relation of the proof record's phases in memory to `O`, read through `Holds`' openings reads). Cut the model's function (a chain of `Option.bind`) and `formal/`'s (`StateT.run_bind` into `Except` binds) at the same calls, as `rpl_eq`/`replay_eq` do (`simp only [.., Option.bind_assoc]`, `bind_assoc`, then `congr 1; funext` and `ite_eq_left`/`ite_eq_right` per check), then chain the step lemmas with `Agr.bind`. Track `ground` through the posts.
- Pitfalls: `simp` on a `∀`-check does not use the hypothesis: `rw [decide_eq_true h]`; `formal/`'s `if` over a `Prop` with an `&&` of `decide`s does not match `ite_eq_left` (other instance): `simp only [h, ↓reduceIte]`; `rw [lc_eq]` leaves the main goal first; `X86.XHostV` is a class without parameters: take it as a named binder `(hV : X86.XHostV)`, never `[X86.XHostV]` (the `concreteInstances` linter).

## Merkle trees and commitments (`Pcs/Merkle.lean`, `Pcs/Whir.lean`)

A committed tree is a value: `Merkle.fromLeaves leaf` (level `k`'s node `t`, `MerkleTree::from_leaves`) with its height, as the `StackOpenModel.Oracle` a commitment returns (`node`, `height`; `Oracle.root`, `Oracle.path` = `MerkleTree::open`, siblings `node l (q / 2 ^ l ^^^ 1)`). Leaves are `Merkle.leafHash rowWords leafWords row` (`LeafHasher`), inner nodes `Merkle.hashPair`. `Whir.commit msg logN rate` is `whir::commit`'s oracle over `WhirCommit.Args` (the x86 model of `commit_words`), `Whir.root` its root (`Callees.root`), `Whir.Guard` its value precondition.

- x86 side: `commit_words`' contract states the nodes as `a.nodeW k t j`; `Whir.nodeW_eq` rewrites them to `(Whir.commitWords a).node k t`, `Whir.node_eq` the Keccak states to the model's digests. The rows are `Whir.rowOf a q` over the codeword `a.cwM`.
- Pin side (digests related by `Pin.RootOk`: a model digest's four words are `formal/`'s lanes): for any tree, `Pin.LeavesOk leaf h word` (leaf `t` is Keccak-256 of `word t`'s bytes) gives every node (`node_ok`), the root (`root_ok`) and a path's siblings against `Tree.opening` (`siblings_ok`) of `buildTreeM kf h word` (`PinMerkle.lean`). A leaf of `LeafHasher` is Keccak-256 of the zero-padded row (`leafHash_ok`). For the stack: `PinMerkleStack.lean` (`root_pin`, `rootOk_at`, `path_ok`), the codeword by `PinNttCode.cwM_eq`/`codes_lane` (transform: `PinNtt.lean`, twiddles: `PinNttTw.lean`).
- Reuse for another commitment (a deeper level's `commit_ext`, O1's openings, C13's hints): relate its rows to `formal/`'s word (as `word_eq`), get `LeavesOk` from `leafHash_ok`, then `root_ok`/`siblings_ok` apply unchanged.
