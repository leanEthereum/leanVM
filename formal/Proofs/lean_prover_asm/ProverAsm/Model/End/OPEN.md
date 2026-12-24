# The prover model's end theorem: open work

`ProverAsm.Model.End.modelProve_eq_specProve_all` (`ProverAsm/Model/End/Combined.lean:34`) states that the model of `cpu::prove` computes `LeanVM.Prover.prove`. It uses the executor's model, the Keccak GKR's models (`withKeccakModels`, its layer prover `prove_layer` on words, `keccakLayerW`) and lane A's models (`OrchA.ModelsA`). Its hypotheses are listed below. Paths are relative to `formal/Proofs/lean_prover_asm/`, and lines are as of the commit that last changed this file.

## Open work

| Hypothesis | Definition | Statement | Owner | Branch |
|---|---|---|---|---|
| `SegExecutesAs C₀ G plan segThreads program hints pi` | `ProverAsm/Model/ExecOrch/Segments.lean:43` | `execute_with` is `execute_as` with segments (`cpu/segments.rs`, `execute.rs:800`) on `segThreads` threads: its error, or its execution with some trace and the lanes its `KECCAK` steps read (`Segments.ExecuteAsSeg`, whose segment machine is the model's) | ExecModel / ExecHints | `prover-fv/b-execas` |
| `ReplayKeccaks prog input adv t` | `ProverAsm/Model/End/Replay.lean:27` | the specification's replay (`runSteps`) of `t` has `Execute.execKeccaks prog input adv` `KECCAK` steps, the statement's loop's | discharged by `ProverEnd.replayKeccaks_of_execute` (`Proofs/prover_end/ProverEnd/Replay.lean`), from `lean_vm`'s `LeanVM.Prover.opCount_keccak_eq_execKeccaks` and `execKeccaks_eq` | none |
| `ModelsA C blk toBal stacked leaves mle threads nLanes chunkOf` | `ProverAsm/Model/OrchA/Stages.lean:33` | the callees are lane A's models; the obligations are `blocks`, `build : BuildKeepsLayout`, `mle : MleSpec` | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `LayoutFits C program exec` | `ProverAsm/Model/End/Prove.lean:67` | `layout_of`'s stack has at most `2^maxLogStack` words | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `RunARest C leaves threads prog t W exec w ρ` | `ProverAsm/Model/End/Shim.lean` | `RunA` (`ProverAsm/Model/OrchA/Stages.lean:52`) without `logBytecode` and `bytecode`, which `modelProve_eq_specProve_shim` discharges on the shim's program: the run's sizes (`logMem`, `rows`), the witness build's columns and stack (`cols`, `stack`), `ladder`, `aligned`, and the open models of lane A (`leaves`, `busFollows`, `deg`, `tableFollows`, `project`) | lane A, OrchGlueA | `prover-fv/a-orchglue` |
| `KeccakBuildA C w blocks W steps` | `ProverAsm/Model/End/Count.lean:119` | `cpu::build`'s Keccak data: `steps_eq`, `reduction` (`keccak::shape` of the steps), `column` (the `q_keccak` window is `Blocks::place`'s column), `qKeccak` (that window is the specification's `qkeccak` column) | lane A, OrchGlueA | `prover-fv/a-orchglue` |

## The shim's program

`ProverAsm.Model.End.modelProve_eq_specProve_shim` (`ProverAsm/Model/End/Shim.lean`) is the end theorem with the program the shim's (`Shim.Program`), `stacked := shimStacked` (`Program::stacked` as `K` words) and `logBytecode := log2_strict(program.decoded.prog.len())` (hypothesis `hlogB` on the executor's callees). `RunA`'s `logBytecode` and `bytecode` are discharged from the program `start` returns (`hstack`, `hlog`: the two last conjuncts of `Shim.start_inputAt`, from `stackBytecode_map` and `log2Strict_eq`) and the witness's layout (`Bus.Balance.witness_layout`). `modelProve_eq_specProve_start` takes the program as `start`'s output (`hd`: `start` on `Header.ofInput`, `Contents.ofAreas` of an `Encodes x A` returns it) and derives the rest from it: the hints are `program.decoded.witness`, the plan is `Plan::new`'s on `program.decoded.compiled σ` (σ any iteration order of the hint map), and `Compiled.Good`, `Compiled.Encodes`, the executor's context, `PlanRel`, `StreamRel`, the bytecode and the log-size follow from `Shim.start_okOr`, `Execute.ctxOf_ok` and `Execute.planNew_rel`, with `Exec.execute` on the statement's advice the same as on the exported one (`execute_advice_eq`). Two things stay open, both outside the model. (1) `ProgramIsStart`: that `leanvm_prover_prove` calls `cpu::prove` on the `Program` that `start` returns, and that the words `start` reads from the input are `Header.ofInput`'s and `Contents.ofAreas`'s; the orchestration (`Orch.prove`, `ExecOrch.prove_spec_seg`) is abstract in its program value and cannot say this, it is a fact about the entry's machine code (`leanvm_prover_prove`, `Shim.ProveSpec` in `ProverAsm/Model/Shim/Output.lean`), which `lean_prover_asm` does not have yet. Until then it is the shape of `modelProve_eq_specProve_start`'s hypotheses `hd` and the arguments of `hex`. `ProverAsm/Model/End/Entry.lean` states what the entry's machine proof is to establish (`EntryPost`, from the named contracts of `start` (`StartPost`) and `cpu::prove` (`CpuProvePost`) on an abstract `ProgramRepr`), and shows that it gives `hd` for the program `cpu::prove` is called on (`EntryPost.start`) and the entry's `ProveOutcome` (`entryPost_outcome`, given `CpuProveFacts`, `proveBytes_spec`'s account of the bytes). (2) `hex` itself, now on `Plan::new`'s plan of that program: the callee `execute_with` on the program is the serial run of `execute_once` on it (owner ExecModel: the parallel segments and the trace's build). `modelProve_eq_specProve_shim`, which takes `program` with `hstack` and `hlogP`, stays for a caller that has them otherwise.

For review: `isa::program::Program`'s 216-byte layout and the heap blocks it owns, in its drop's order (`ProverAsm/Model/End/Layout.lean`, `programBlocks`), and its well-formedness as the drop reads it (`ProgramOk`: the hint map's table, `HintsTableOk`, and each `Vec` whose elements own blocks no longer than its capacity), are a new statement-level fact, derived from the layout rustc gives the pinned build (its drop glues, `Program::new`, `vec_with::<Op>`), not from a Rust guarantee. `ProgramRepr.programAt` asks them, so `start`'s and the drop glue's contracts rest on them.
- `HintsTableOk` asks the control bytes 16-aligned: the drop reads them 16 at a time with `vmovdqa`; hashbrown allocates them so (its `Group::WIDTH` alignment), which `start`'s contract must show.
- `HintsTableOk` asks every `RHint`'s tag in a full bucket below 16, a variant's: the drop jumps on it through a 16-entry table; `start` writes only valid tags, which its contract must show.
- `ProgramDropPre` (`Shim/Contracts.lean`) asks the drop's jump table `.LJTI11_0` placed (`HintsJtAt`: its 16 offsets reach `hintsJtTargets`), like `JumpTableAt` for `.LJTI32_0`; `rodata-contracts.json`'s `jump_tables` entry checks the targets against the pinned assembly.

## The bytes and the failures

`ProverAsm.Model.End.proveBytes_spec` (`ProverAsm/Model/End/Bytes.lean:218`) states what `cpu::prove`'s bytes (`proveBytes`: the model's transcript run from the seed, `GrindFailed` where a grind finds no nonce) are against the statement, case by case, as `ProverAsm.Model.Shim.ProveSpec` asks of them (the end statement's `ProveOutcome`). The executor's cases (an invalid rate, unconstrained reads, a fault with the statement's code at its `pc`) come from `ExecOrch.prove_outcome_seg`, unconditionally on the valid input's preconditions. The bytes' cases rest on three hypotheses:

| Hypothesis | Statement | Discharged by | Open |
|---|---|---|---|
| `hScript` | where `Exec.execute` gives `t` with a witness `W` at a rate in `1..=4` and the model makes the transcript `S`, `LeanVM.Prover.prove` over Keccak-f[1600] in `Id` is the run of `S` from the seed | `modelProve_eq_specProve_all`'s second conclusion, with `F := keccakF1600`, `m := Id`, on its hypotheses | that theorem's hypotheses |
| `hReplay` | `ReplayFacts prog input t` (`ProverAsm/Model/End/Replay.lean`) wherever `Exec.execute` gives `t`: `boundaryOK input t`, `runSteps … = some steps`, `steps.size ≤ 2^30`, and `rowsOf`'s six tables' sizes `countsOf steps` | `ProverEnd.replayFactsOf` (`Proofs/prover_end/ProverEnd/Replay.lean`), from `lean_vm`'s `LeanVM.Prover.execute_replay` | no |
| `hMu` | `MuIsStackLog`: where `execute_with` gives the run `exec`, `layoutOfRun`'s `mu` is `stackLogOf prog t steps`, `placementsOf`'s stack log-size at the execution's sizes | lane A's `layoutOf_eq`, with the run's sizes the execution's (`RunA`) | yes, lane A |

`witness?_isSome_iff_fits` (from `witness?_isSome_iff`, `ProverAsm/Model/End/WitnessFits.lean`) turns `hReplay` and `hMu` into the two facts the bytes need: a run whose stack fits (every transcript the model makes, `prove_ok_fits`) has a witness, so `hScript` applies; a run out of range has none, so the statement's proof is `none` (`specProof_of_outOfRange`). `witness?` refuses an execution on four grounds, none of them a case where `cpu::prove` makes bytes and the statement none:

| Ground | On an execution `Exec.execute` returns | By |
|---|---|---|
| the public boundary fails (`boundaryOK`) | never | `hReplay.boundary` |
| the replay does not end in the final state (`runSteps`) | never | `hReplay.replay` |
| `buildLayout` refuses the sizes | never, for fewer than `2^30` instructions and `2^30` steps | `buildLayout_some` |
| the committed size passes `maxCommitted` | exactly when the stack log-size passes `maxLogStack`, `prove_execution`'s `WITNESS_OUT_OF_RANGE` | `committed_le_iff_stackLog` (the committed size is the stack's placed words), `hMu` |

Merging `proveBytes_spec` into the shim's `ProveSpec` (`ProverAsm/Model/Shim/Output.lean`, branch `prover-fv/b-shim`) waits on the Kraken pin: `b-shim`'s end statement (`Bridge/ProverAsm/Statement`) needs `Kraken.X64.WP`, which `b-orch`'s pin lacks, until `prover-fv/main` takes Bridge's port.

## B2.8

B2.8 proves B1.9's statement, `ProverAsm.Statement.ProveCorrect` (`formal/Bridge/ProverAsm/Statement/Prove.lean`), and joins it with `lean_vm`'s completeness. The composition runs in `formal/Proofs/prover_end`, the package that requires both `lean_prover_asm` and `lean_vm`. Its draft, `ProverEnd.specSide` (`Proofs/prover_end/ProverEnd/End.lean`), gives, for every execution `Exec.execute` returns to a program of fewer than `2^30` instructions, the inputs `lean_vm` owns: `ReplayFacts`, `ReplayKeccaks`, the witness's existence exactly at a stack that fits (`witness?_isSome_iff`), and the WHIR opening's guard `Accepts` at the leanISA instance (`accepts_opening_leanIsa`). The end theorem itself is not stated there yet: its statement loads Kraken, which cannot be imported beside `lean_vm` (first row below).

What the composition still takes, by owner:

| Input | Statement | Owner | Status |
|---|---|---|---|
| Kraken beside `lean_vm` | Kraken's root-level `Operation` (`Kraken.X64.Syntax`) clashes with Clean's (`Clean.Circuit.Operations`, which `LeanVM.Prover.Witness` reaches): no module imports the end statement and `lean_vm` together | lane A (Kraken pin) | open |
| The executor's model beside `lean_vm` | `ProverAsm/Model/Execute/SpecMem.lean`'s `WF` and the lemmas `lean_vm`'s `LeanVM.Prover.ExecuteMem` declares too are under `ProverAsm.SpecMem`; `ProverEnd/ExecTogether.lean` imports every module of `ProverAsm.Model.Execute` and `ProverAsm.Model.Segments` beside `lean_vm`'s executor proofs | lane B | done |
| `ExecutesAs` | `execute_with` is `execute_once`'s serial run (the open-work table above) | lane B, Machine / ExecModel | open |
| `FixupsInv.segs`'s `RawTable.Rep` | the segment run's hashbrown inserts keep `RawTable.Rep` (`ProverAsm/Model/Segments/RawTable.lean`) of each segment's overlay table: the fixups' site invariant (`FixupsInv`, `ProverAsm/Runtime/FinishSite.lean`) takes the overlay's bytes as a table holding `Segment.overlay` with hashbrown's `Reach` | lane B; discharge: machine proof of the segment run's inserts | open |
| `ModelsA`, `LayoutFits`, `RunARest`, `KeccakBuildA` | lane A's models and run facts (the open-work table above); `LayoutFits` holds of every transcript the model makes (`prove_ok_fits`) | lane A, OrchGlueA | open |
| `ProgramIsStart` | the `program` of `ExecutesAs` is the one the model `start` returns for the input ("The shim's program") | lane B, HintsModel | open |
| `hScript` | `proveBytes_spec`'s transcript equation at a witness: `modelProve_eq_specProve_all`'s second conclusion, on the rows above | composition | follows from the rows above |
| `hReplay` | `ReplayFacts prog input t` | `lean_vm` | discharged: `ProverEnd.replayFactsOf` |
| `hkec` | `ReplayKeccaks prog input adv t` | `lean_vm` | discharged: `ProverEnd.replayKeccaks_of_execute` |
| `hMu` | `MuIsStackLog`: `prove_execution`'s `mu` is `placementsOf`'s stack log-size at the execution's sizes | lane A, `layoutOf_eq` on the run's sizes | open |
| C10's `Accepts` guard | the WHIR opening's bytes are the specification's where the verifier's ring switching and stacked opening accept along the executable opening | `lean_vm` | discharged at the leanISA instance: `ProverEnd.accepts_opening_leanIsa`, on the next three rows |
| `Accepts`, `openingProgram`, `openingScript` | lane A's definitions (`ProverAsm.Statement.Whir.*`) in the Kraken-free `Bridge/ProverAsm/Statement/Whir/Follows.lean`, which `ProverEnd.Opening` imports | lane A | done: the end package's copy is deleted |
| `TreesAgree [stackCommit μ ρ q] ts` | the opening's trees (`stackTree`, of `Commit.X64.committedWord`) have the height and the word of `lean_vm`'s `stackWord μ ρ q` | lane A (commit, C8) | discharged: `ProverEnd.treesAgree_stackTree`, in `specSide` for the tree `[(stackTree μ ρ stack, n)]` of a stack with `stack.toArray = q.values.toArray` (the contract's stack is the opening's `q`) |
| `OpeningInputs prog s q point slices cols z` | the deployed run's Keccak point and slices are true slices of `q_keccak`, its column claims are true and on no virtual column, its out-of-domain point has `μ` coordinates, and the claims count at most `maxStackedClaims`; `lean_vm` derives each for its honest phases (`follows_verifyExecution`, `leanVmPhases_honest`), so what remains is that the model's phases before the opening are those phases. The deployed opening receives `restClaims` with `cols := (b.claims ++ tableColumnClaims ev ++ publicClaimsAt W.layout publicInput r).filter (·.column ∉ keccakVirtualColumns)` (`ProverAsm.Model.Orch.tail_eq`, `ProverAsm/Model/Orch/Equiv.lean`, which is `honestScript`'s, `Spec/Prover/Prove.lean`), once `W.layout = verifierLayout prog s` (from `lean_vm`'s witness build) and its out-of-domain value `mleK W.stack z` is `oodValue q z` (`ProverEnd.restClaims_eq`, from `mleK_stack`, at `W.stack = q.values.toArray` and `z` of `μ` coordinates); `claims` and `count` are owed for that `cols` | lane A (phase models), lane B (composition) | open |
| The machine code refines the model | `ProveCorrect`'s run of `leanvm_prover_prove` returns the model's status and bytes (`Shim.ProveSpec`, `ProverAsm/Model/Shim/Output.lean` on `prover-fv/b-shim`), under the runtime's contracts, `placed` and `stackSize` | lanes A and B (the assembly's contracts), the runtime | open |
| Completeness of the shipped tier | the model's proof of a valid choice is accepted except with probability `completenessBound Q`: `ProverEnd.modelCompleteness` (`Proofs/prover_end/ProverEnd/Complete.lean`), from `LeanVM.Completeness` (`completeness_of_vcv completeness_holds_vcv`), given `ModelComputesProve S` (on every valid choice, `LeanVM.Prover.prove` over every permutation in every monad is the run of the model's script `S c` from the seed: `modelProve_eq_specProve_all`'s second conclusion); the machine's bytes are then the statement's proof (`ProverEnd.machineBytes_eq_proof`) given `MachineRefines bytes S` | `lean_vm` (proved); the model's end theorem (`ModelComputesProve`); the machine-code side (`MachineRefines`, from `ProveCorrect`'s `OK` status through `Shim.ProveSpec`) | proved, on the two named hypotheses; a valid input's execution at a rate in `1..=4` is a valid choice (`ProverEnd.validChoice_of_execute`) given `StackFits prog t` (`ProverAsm/Model/End/Replay.lean`), which `stackFits_of_mu` (`ProverAsm/Model/End/Bytes.lean`) gives from `MuIsStackLog` (lane A) and `LayoutFits` (every run `prove_execution` makes bytes of, `prove_ok_fits`) |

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
- B2.8's specification side: `ProverEnd.specSide` (`Proofs/prover_end/ProverEnd/End.lean`).
