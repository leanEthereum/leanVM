# The prover model's end theorem: open work

`ProverAsm.Model.End.modelProve_eq_specProve_all` (`ProverAsm/Model/End/Combined.lean:34`) states that the model of `cpu::prove` computes `LeanVM.Prover.prove`. It uses the executor's model, the Keccak GKR's models (`withKeccakModels`, its layer prover `prove_layer` on words, `keccakLayerW`) and lane A's models (`OrchA.ModelsA`). Its hypotheses are listed below. Paths are relative to `formal/Proofs/lean_prover_asm/`, and lines are as of the commit that last changed this file.

## Open work

| Hypothesis | Definition | Statement | Owner | Branch |
|---|---|---|---|---|
| `ExecutesAs C₀ program hints pi (executeOnce …)` | `ProverAsm/Model/ExecOrch/Prove.lean:65` | `execute_with` is `execute_once`'s serial run. With the parallel segments of `cpu/segments.rs` it is not (other pages, other errors); its replacement is `SegExecutesAs C₀ T plan threads program hints pi` (`ProverAsm/Model/ExecOrch/Segments.lean`: `execute_with` is `execute_as` with segments), under which `prove_spec_seg`, `prove_spec_ok_seg`, `prove_outcome_seg` (there) and `lanes_length_of_seg` (`End/Segments.lean`) give `prove_spec`'s, `prove_spec_ok`'s, `prove_outcome`'s and `lanes_length_of`'s conclusions with one more hypothesis, the merge's claim `Segments.DispatchSoundRel names Cx plan (segMachine plan) threads` (to be discharged by `dispatchSoundRel_segMachine` from `mergeInv_step`); the end theorem's chain (`End/Exec.lean` to `End/Shim.lean`) still states `ExecutesAs` | ExecModel (Machine) / integration | `prover-fv/b-execas` |
| `ReplayKeccaks prog input adv t` | `ProverAsm/Model/End/Count.lean:107` | the specification's replay (`runSteps`) of `t` has `Execute.execKeccaks prog input adv` `KECCAK` steps, the statement's loop's; proved as `LeanVM.Prover.opCount_keccak_eq_execKeccaks` (`Proofs/lean_vm/LeanVM/Prover/ReplayFacts.lean`) on a copy of `execKeccaks`, which `lean_prover_asm` does not require | integration (Main) | `prover-fv/b-replay-facts` |
| `ModelsA C blk toBal stacked leaves mle threads nLanes chunkOf` | `ProverAsm/Model/OrchA/Stages.lean:33` | the callees are lane A's models; the obligations are `blocks`, `build : BuildKeepsLayout`, `mle : MleSpec` | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `LayoutFits C program exec` | `ProverAsm/Model/End/Prove.lean:67` | `layout_of`'s stack has at most `2^maxLogStack` words | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `RunARest C leaves threads prog t W exec w ρ` | `ProverAsm/Model/End/Shim.lean` | `RunA` (`ProverAsm/Model/OrchA/Stages.lean:52`) without `logBytecode` and `bytecode`, which `modelProve_eq_specProve_shim` discharges on the shim's program: the run's sizes (`logMem`, `rows`), the witness build's columns and stack (`cols`, `stack`), `ladder`, `aligned`, and the open models of lane A (`leaves`, `busFollows`, `deg`, `tableFollows`, `project`) | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `KeccakBuildA C w blocks W steps` | `ProverAsm/Model/End/Count.lean:119` | `cpu::build`'s Keccak data: `steps_eq`, `reduction` (`keccak::shape` of the steps), `column` (the `q_keccak` window is `Blocks::place`'s column), `qKeccak` (that window is the specification's `qkeccak` column) | lane A, OrchGlueA | `prover-fv/a-orchglue` |

## The shim's program

`ProverAsm.Model.End.modelProve_eq_specProve_shim` (`ProverAsm/Model/End/Shim.lean`) is the end theorem with the program the shim's (`Shim.Program`), `stacked := shimStacked` (`Program::stacked` as `K` words) and `logBytecode := log2_strict(program.decoded.prog.len())` (hypothesis `hlogB` on the executor's callees). `RunA`'s `logBytecode` and `bytecode` are discharged from the program `start` returns (`hstack`, `hlog`: the two last conjuncts of `Shim.start_inputAt`, from `stackBytecode_map` and `log2Strict_eq`) and the witness's layout (`Bus.Balance.witness_layout`). `modelProve_eq_specProve_start` takes the program as `start`'s output (`hd`: `start` on `Header.ofInput`, `Contents.ofAreas` of an `Encodes x A` returns it) and derives the rest from it: the hints are `program.decoded.witness`, the plan is `Plan::new`'s on `program.decoded.compiled σ` (σ any iteration order of the hint map), and `Compiled.Good`, `Compiled.Encodes`, the executor's context, `PlanRel`, `StreamRel`, the bytecode and the log-size follow from `Shim.start_okOr`, `Execute.ctxOf_ok` and `Execute.planNew_rel`, with `Exec.execute` on the statement's advice the same as on the exported one (`execute_advice_eq`). Two things stay open, both outside the model. (1) `ProgramIsStart`: that `leanvm_prover_prove` calls `cpu::prove` on the `Program` that `start` returns, and that the words `start` reads from the input are `Header.ofInput`'s and `Contents.ofAreas`'s; the orchestration (`Orch.prove`, `ExecOrch.prove_spec`) is abstract in its program value and cannot say this, it is a fact about the entry's machine code (`leanvm_prover_prove`, `Shim.ProveSpec` in `ProverAsm/Model/Shim/Output.lean`), which `lean_prover_asm` does not have yet. Until then it is the shape of `modelProve_eq_specProve_start`'s hypotheses `hd` and the arguments of `hex`. `ProverAsm/Model/End/Entry.lean` states what the entry's machine proof is to establish (`EntryPost`, from the named contracts of `start` (`StartPost`) and `cpu::prove` (`CpuProvePost`) on an abstract `ProgramRepr`), and shows that it gives `hd` for the program `cpu::prove` is called on (`EntryPost.start`) and the entry's `ProveOutcome` (`entryPost_outcome`, given `CpuProveFacts`, `proveBytes_spec`'s account of the bytes). (2) `hex` itself, now on `Plan::new`'s plan of that program: the callee `execute_with` on the program is the serial run of `execute_once` on it (owner ExecModel: the parallel segments and the trace's build). `modelProve_eq_specProve_shim`, which takes `program` with `hstack` and `hlogP`, stays for a caller that has them otherwise.

## The bytes and the failures

`ProverAsm.Model.End.proveBytes_spec` (`ProverAsm/Model/End/Bytes.lean:218`) states what `cpu::prove`'s bytes (`proveBytes`: the model's transcript run from the seed, `GrindFailed` where a grind finds no nonce) are against the statement, case by case, as `ProverAsm.Model.Shim.ProveSpec` asks of them (the end statement's `ProveOutcome`). The executor's cases (an invalid rate, unconstrained reads, a fault with the statement's code at its `pc`) come from `ExecOrch.prove_outcome`, unconditionally on the valid input's preconditions. The bytes' cases rest on three hypotheses:

| Hypothesis | Statement | Discharged by | Open |
|---|---|---|---|
| `hScript` | where `Exec.execute` gives `t` with a witness `W` at a rate in `1..=4` and the model makes the transcript `S`, `LeanVM.Prover.prove` over Keccak-f[1600] in `Id` is the run of `S` from the seed | `modelProve_eq_specProve_all`'s second conclusion, with `F := keccakF1600`, `m := Id`, on its hypotheses | that theorem's hypotheses |
| `hReplay` | `ReplayFacts prog input t` wherever `Exec.execute` gives `t`: `boundaryOK input t`, `runSteps … = some steps`, `steps.size ≤ 2^30`, and `rowsOf`'s six tables' sizes `countsOf steps` | `execute_sound` (`Proofs/lean_vm/LeanVM/Prover/ExecuteSound.lean`), `runSteps_eq`, `opCount_traceSteps` and the rows' lemmas (`Proofs/lean_vm/LeanVM/Prover/Witness.lean`), `t.stepCount ≤ maxSteps` | yes: `lean_prover_asm` does not require `lean_vm`; the boundary's decision against `HoldsPublicInput`, `t.stepCount ≤ maxSteps` and the six rows' sizes are not stated there in this form |
| `hMu` | `MuIsStackLog`: where `execute_with` gives the run `exec`, `layoutOfRun`'s `mu` is `stackLogOf prog t steps`, `placementsOf`'s stack log-size at the execution's sizes | lane A's `layoutOf_eq`, with the run's sizes the execution's (`RunA`) | yes, lane A |

`witness?_isSome_iff_fits` (from `witness?_isSome_iff`, `ProverAsm/Model/End/WitnessFits.lean`) turns `hReplay` and `hMu` into the two facts the bytes need: a run whose stack fits (every transcript the model makes, `prove_ok_fits`) has a witness, so `hScript` applies; a run out of range has none, so the statement's proof is `none` (`specProof_of_outOfRange`). `witness?` refuses an execution on four grounds, none of them a case where `cpu::prove` makes bytes and the statement none:

| Ground | On an execution `Exec.execute` returns | By |
|---|---|---|
| the public boundary fails (`boundaryOK`) | never | `hReplay.boundary` |
| the replay does not end in the final state (`runSteps`) | never | `hReplay.replay` |
| `buildLayout` refuses the sizes | never, for fewer than `2^30` instructions and `2^30` steps | `buildLayout_some` |
| the committed size passes `maxCommitted` | exactly when the stack log-size passes `maxLogStack`, `prove_execution`'s `WITNESS_OUT_OF_RANGE` | `committed_le_iff_stackLog` (the committed size is the stack's placed words), `hMu` |

Merging `proveBytes_spec` into the shim's `ProveSpec` (`ProverAsm/Model/Shim/Output.lean`, branch `prover-fv/b-shim`) waits on the Kraken pin: `b-shim`'s end statement (`Bridge/ProverAsm/Statement`) needs `Kraken.X64.WP`, which `b-orch`'s pin lacks, until `prover-fv/main` takes Bridge's port.

## Preconditions of a valid input

These are hypotheses of `Execute.executeOnce_spec` (`ProverAsm/Model/Execute/Arms.lean:46`). They are not open work; they state what a valid call is.

| Hypothesis | Definition | Statement |
|---|---|---|
| `hlog : prog.logSize < 30` | | the program has fewer than `2^30` instructions |
| `hC : Exec.Ctx.of prog adv = .ok Cx` | `formal/Spec/Prover/Execute.lean:625` | the program and its advice make a context |
| `hP : Execute.PlanRel names plan Cx` | `ProverAsm/Model/Execute/Rel.lean:177` | `Plan::new`'s plan is the context's |
| `hstr : Execute.StreamRel names Cx plan.streams ∅` | `ProverAsm/Model/Execute/Rel.lean:170` | the plan's streams are the advice's |
| `hmf : plan.mainFrame = adv.mainFrame` | | the main frame is the advice's |
| `hw : (hints.map (·.1)).Nodup` | | the witness streams have distinct names |

## The setting

- `he : Exec.execute prog input adv = .ok t`: the statement's execution.
- `hW : witness? prog input t = some W`: its witness.
- `hρ : 1 ≤ ρ ∧ ρ ≤ 4`: the rate.
- `hrun : (C₀.executeWith …).1 = .ok exec` only names the run; `executeWith_ok` (`ProverAsm/Model/End/Exec.lean`) proves that it exists.

## Proved

These are not hypotheses of the end theorem:

- `VerifierShapes`: `verifierShapes_of`, in `ProverAsm/Model/End/Prove.lean`.
- `ExecutorEnds`: `executorEnds_of`, in `ProverAsm/Model/End/Exec.lean`.
- `LaneAStages`: `OrchA.laneAStages_of`.
- `KeccakCallees`: `keccakCallees_of`, from the column's `WrittenBy`. The words-level `prove_layer` (`keccakLayerW`, `ProverAsm/Model/End/Layer.lean`) is the layer model's, hence `layerProve`, at every layer below `12` on the claims the reduction gives it: `keccakLayerW_eq`, with `proveLayerW_eq`, `blocksHold_fromCommitted`; the claims' `P + 1` coordinates and `1600` weights are kept by `returns_layerProve`, `returns_layerProve_weights`, and start from `ValidOC` (`CalleesAreModels` asks the equality on valid output claims only). `PowerBasis::new(s)` succeeding (`prover.rs:778`) is `layerPointsHaveBasis`, proved.
- `KeccakWitnessEnds`, its `WrittenBy` part included: `keccakWitnessEnds_of`.
- `LayerEnds`: `layerEnds_of`.
- The lanes' count `KeccakBuildEnds.size`: `lanes_length_of`, from `Execute.executeOnce_keccaks` (`execute_once`'s `keccak_steps` has `execKeccaks` lane states) and `ReplayKeccaks`.
