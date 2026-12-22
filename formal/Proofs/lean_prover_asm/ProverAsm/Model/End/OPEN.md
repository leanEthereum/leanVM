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
