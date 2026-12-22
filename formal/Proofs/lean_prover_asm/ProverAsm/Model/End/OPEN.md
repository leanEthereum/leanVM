# The prover model's end theorem: open work

`ProverAsm.Model.End.modelProve_eq_specProve_all` (`ProverAsm/Model/End/Combined.lean:34`) states that the model of `cpu::prove` computes `LeanVM.Prover.prove`. It uses the executor's model, the Keccak GKR's models (`withKeccakModels`) and lane A's models (`OrchA.ModelsA`). Its hypotheses are listed below. Paths are relative to `formal/Proofs/lean_prover_asm/`, and lines are as of the commit that last changed this file.

## Open work

| Hypothesis | Definition | Statement | Owner | Branch |
|---|---|---|---|---|
| `ExecutesAs C₀ program hints pi (executeOnce …)` | `ProverAsm/Model/ExecOrch/Prove.lean:65` | `execute_with` is `execute_once`'s serial run (the parallel segments of `cpu/segments.rs`, the trace's rows) | ExecModel / ExecHints | `prover-fv/b-exec-orch` |
| `KeccakStepsCount G plan hints pi t` | `ProverAsm/Model/End/Count.lean:104` | `execute_once`'s `keccak_steps` has one lane state per `KECCAK` step of `t` (`executeOnce_spec`'s relation extended by the lanes) | ExecModel / ExecHints | `prover-fv/b-exec-orch` |
| `OpCountsAgree t` | `ProverAsm/Model/End/Count.lean:113` | the specification's replay (`runSteps`) of `t` has `t.opcodeCount .keccak` `KECCAK` steps; proved in `Proofs/lean_vm/LeanVM/Prover/Witness.lean` (`runSteps_eq`, `opCount_traceSteps`), which `lean_prover_asm` does not require | integration (Main) | none |
| `ModelsA C blk toBal stacked leaves mle threads nLanes chunkOf` | `ProverAsm/Model/OrchA/Stages.lean:33` | the callees are lane A's models; the obligations are `blocks`, `build : BuildKeepsLayout`, `mle : MleSpec` | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `LayoutFits C program exec` | `ProverAsm/Model/End/Prove.lean:67` | `layout_of`'s stack has at most `2^maxLogStack` words | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `RunA C stacked leaves threads prog t W program exec w ρ` | `ProverAsm/Model/OrchA/Stages.lean:52` | the run's sizes (`logBytecode`, `logMem`, `rows`), the witness build's columns and stack (`cols`, `stack`), `bytecode`, `ladder`, `aligned`, and the open models of lane A (`leaves`, `busFollows`, `deg`, `tableFollows`, `project`) | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `KeccakBuildA C w blocks W steps` | `ProverAsm/Model/End/Count.lean:119` | `cpu::build`'s Keccak data: `steps_eq`, `reduction` (`keccak::shape` of the steps), `column` (the `q_keccak` window is `Blocks::place`'s column), `qKeccak` (that window is the specification's `qkeccak` column) | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `LayerCalleeEnds layer steps col freshR` | `ProverAsm/Model/End/Keccak.lean:80` | the words-level `prove_layer` is the layer model's `stageLayer` on the rebuilt witness; it rests on `PowerBasis::new(s)` succeeding (`prover.rs:778`) | KgkrTail | `prover-fv/b-kgkr-layer` |

## The bytes and the failures

`ProverAsm.Model.End.proveBytes_spec` (`ProverAsm/Model/End/Bytes.lean:153`) states what `cpu::prove`'s bytes (`proveBytes`: the model's transcript run from the seed, `GrindFailed` where a grind finds no nonce) are against the statement, case by case, as `ProverAsm.Model.Shim.ProveSpec` asks of them (the end statement's `ProveOutcome`). The executor's cases (an invalid rate, unconstrained reads, a fault with the statement's code at its `pc`) come from `ExecOrch.prove_outcome`, unconditionally on the valid input's preconditions. The bytes' cases rest on two hypotheses:

| Hypothesis | Statement | Discharged by | Open |
|---|---|---|---|
| `hScript` | where `Exec.execute` gives `t` at a rate in `1..=4` and the model makes the transcript `S`, `LeanVM.Prover.prove` over Keccak-f[1600] in `Id` is the run of `S` from the seed | `modelProve_eq_specProve_all`'s second conclusion, with `F := keccakF1600`, `m := Id`, on its hypotheses | that the execution has a witness (`witness? prog input t = some W`) wherever the model makes a transcript: see below |
| `hfit` | where `Exec.execute` gives `t` and `execute_with` the run `exec`, a witness of `t` makes `exec`'s stack fit (`LayoutFits`) | lane A's `layout_of` against `buildLayout` (the `LayoutFits` row above, stated from the witness) | yes, lane A |

`witness?` refuses an execution on four grounds. None of them is a case where `cpu::prove` makes bytes and the statement none:

| Ground | On an execution `Exec.execute` returns | By |
|---|---|---|
| the public boundary fails (`boundaryOK`) | never: the memory holds the public input at words `0` and `1`, and has `2^1` to `2^28` words | `execute_sound` (`Proofs/lean_vm/LeanVM/Prover/ExecuteSound.lean`), not required by this library |
| the replay does not end in the final state (`runSteps`) | never: `run` takes the initial registers to the final ones in `t.stepCount` steps | `execute_sound` and `runSteps_eq` (`Proofs/lean_vm/LeanVM/Prover/Witness.lean`), not required by this library |
| `buildLayout` refuses the sizes | never, for fewer than `2^30` instructions and `2^30` steps | `buildLayout_some` (`ProverAsm/Model/End/WitnessFits.lean`) |
| the committed size passes `maxCommitted` | exactly when the layout's stack log-size passes `maxLogStack`, where `prove_execution` returns `WITNESS_OUT_OF_RANGE` | `committed_le_iff_stackLog`, `witness?_isSome_iff` (`WitnessFits.lean`); the stack log-size is `mu` by lane A's `layoutOf_eq` on the run's sizes |

`witness?_isSome_iff` takes the boundary, the replay, at most `2^30` steps and the tables' rows equal to their opcodes' counts (`opCount_traceSteps` and the rows' lemmas of `Proofs/lean_vm/LeanVM/Prover/Witness.lean`) as hypotheses. Still open: requiring `lean_vm`'s lemmas here, and lane A's equality of `mu` with the stack log-size at the statement's sizes.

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
- `KeccakCallees`: `keccakCallees_of`.
- `KeccakWitnessEnds`, its `WrittenBy` part included: `keccakWitnessEnds_of`.
- `LayerEnds`: `layerEnds_of`.
- The lanes' count `KeccakBuildEnds.size`: `lanes_length_of`, from `KeccakStepsCount` and `OpCountsAgree`.
