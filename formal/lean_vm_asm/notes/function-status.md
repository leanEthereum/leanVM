# Function status of the leanVM verifier's assembly

Every function of `rustc/vm/asm/vm-{x86_64,aarch64}.s` compared with the assembly at commit `aa88f99ee4` (PR #837). Bodies are compared after dropping comments and `.cfi_*` lines, renumbering local labels per function and replacing symbols by their Lean short names (`rustc/ingest/vm-names.txt`, old and current). Status: **same** (identical normalized body), **changed**, **new** (absent from the old assembly), **gone** (absent from the current one). Proof modules: files under `NativeRustcVm{X64,Arm}/` outside `Code/` that import `Code.Vm.<Name>`. The `open` column is ticked by the repair. Produced by `python3 /tmp/fs.py` in `formal/lean_vm_asm`.

## x86_64

130 current functions: 75 same, 41 changed, 14 new; 21 gone.

| function (Lean name) | status | x64 proof modules | note | open |
|---|---|---|---|---|
| AccumulateSide | changed | Bus/AccumulateSide, Bus/AccumulateSide/Entry, Bus/AccumulateSide/Exec, Bus/AccumulateSide/FactsK (+18) | +0 instructions; callees: -EqEvalFnOfEqAbove +EqEvalFnOfProgramEvaluate | open |
| BasisWEval | changed | Spec/Whir, Top/Assembly/Whir, Whir/BasisWEval, Whir/BasisWEval/Exec (+3) | +0 instructions | open |
| BitLength | same | Bus/GkrStep, Bus/GkrStep/Exec, Bus/GkrStep/Head, Bus/GkrStep/Tl (+30) |  | open |
| BlockForm | same | Bus/AccumulateSide, Bus/AccumulateSide/FactsT, Bus/AccumulateSide/TableLoop, Bus/AccumulateSide/TurnB (+4) |  | open |
| BufEW230Extend | same | Arrays/BufEW230Extend, Spec/Arrays, Top/Assembly/Base, Whir/GlueLevel/Spec (+1) |  | open |
| BufEW30Extend | same | Arrays/BufEW30Extend, KeccakGkr/FirstClaim, KeccakGkr/FirstClaim/Exec, KeccakGkr/FirstClaim/Tail (+15) |  | open |
| BufEW36Extend | same | Arrays/BufEW36Extend, KeccakGkr/Phase, KeccakGkr/VerifyKeccak, KeccakGkr/VerifyKeccak/Back/Claim (+11) |  | open |
| BufEW63Extend | same | Arrays/BufEW63Extend, Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsC, Bus/VerifyBusBalance/ClaimsPre (+9) |  | open |
| BufEW67Extend | new | - | 31 instructions | open |
| BufU64x230Extend | same | Arrays/BufU64x230Extend, Spec/Arrays, Top/Assembly/Base, Whir/GlueLevel/Second (+1) |  | open |
| BuildLayout | changed | Layout/BuildLayout, Layout/BuildLayout/Checks, Layout/BuildLayout/Exec, Layout/ReadAnnouncedSizes (+4) | +4 instructions | open |
| BusLayout | changed | Bus/BusLayout, Bus/BusLayout/Exec, Bus/VerifyBusBalance/Exec, Bus/VerifyBusBalance/Head (+4) | +0 instructions | open |
| BytecodeShare | same | Bus/BytecodeShare, Bus/BytecodeShare/Check, Bus/BytecodeShare/Exec, Bus/VerifyBusBalance/ClaimsA (+7) |  | open |
| Climb | gone | Spec/Sumcheck, Sumcheck/Climb, Sumcheck/Climb/Exec, Sumcheck/OpenPhase (+3) |  | n/a |
| ClimbLevel | gone | - |  | n/a |
| ColumnKappas | same | Layout/BuildLayout, Layout/BuildLayout/Exec, Layout/BuildLayout/Kappas, Layout/ColumnKappas (+3) |  | open |
| ColumnWeight | same | Ring/Column, Ring/Column/Exec, Spec/Ring, Top/Assembly/Ring (+4) |  | open |
| CommitStack | changed | Layout/CommitStack, Layout/CommitStack/Exec, Spec/Layout, Top/Assembly/Layout (+2) | +6 instructions | open |
| ComputedBytecodeValue | gone | Bus/ComputedBytecodeValue, Bus/ComputedBytecodeValue/Exec, Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsC (+6) |  | n/a |
| ConstraintsW | same | Layout/ConstraintsW, Layout/ConstraintsW/Exec, Spec/Layout, Tables/TableTerms (+3) |  | open |
| Decode | gone | Top/Correct, Top/Leanvm, Top/Leanvm/Decode, Top/Leanvm/Stage2 |  | n/a |
| DecodedPhase | gone | Spec/Transcript, Sumcheck/QueryOpenings, Sumcheck/QueryOpenings/Exec, Top/Assembly/Base (+2) |  | n/a |
| DecodedPhaseCount | gone | Spec/Transcript, Top/Assembly/Base, Top/Verify, Top/Verify/Exit (+3) |  | n/a |
| DecodedStreamElement | gone | Spec/Transcript, Top/Assembly/Base, Transcript/NextScalar, Transcript/StreamElement (+1) |  | n/a |
| Dot | same | Arrays/Dot, Arrays/Dot/Exec, Bus/BytecodeShare, Bus/BytecodeShare/Check (+21) |  | open |
| EWMul | same | Arrays/Common, Arrays/Dot, Arrays/EqEval, Arrays/EqEvalFn (+128) |  | open |
| EWSqIter | changed | Field/EWSqIter, Field/EWSqIter/Exec, Ring/Coeff, Ring/Coeff/Steps (+10) | -4 instructions; callees: -EWMul +EWSquare | open |
| EWSquare | new | - | 18 instructions | open |
| EachRowOfFinalLevel | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/Basic, Whir/EachRowOfFinalLevel/Clear (+8) | -13 instructions; callees: -RowsRow +*memset@GOTPCREL(%rip),RowsLeaf | open |
| EachRowOfNextLevel | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfNextLevel/Basic, Whir/EachRowOfNextLevel/Clear (+10) | +2 instructions; callees: -RowsRow +*memset@GOTPCREL(%rip),RowsLeaf | open |
| EqEval | same | Arrays/EqEval, Arrays/EqEval/Exec, Ring/Column, Spec/Arrays (+5) |  | open |
| EqEvalFnOfEqAbove | gone | Arrays/EqEvalFn, Arrays/EqEvalFn/Exec, Bus/AccumulateSide, Bus/AccumulateSide/FactsK (+11) |  | n/a |
| EqEvalFnOfProgramEvaluate | new | - | 40 instructions | open |
| EqKernel | same | Arrays/EqKernel, Arrays/EqKernel/Basic, Arrays/EqKernel/Exec, Bus/BytecodeShare (+17) |  | open |
| Evaluate | same | Bus/AccumulateSide, Bus/AccumulateSide/FactsT, Bus/AccumulateSide/TableLoop, Bus/AccumulateSide/TurnF (+9) |  | open |
| FieldEqKernelScaled | new | - | 83 instructions | open |
| FieldKsquare | new | - | 57 instructions | open |
| FinalLevel | changed | Spec/Whir, Top/Assembly/Whir, Whir/FinalLevel, Whir/FinalLevel/Exec (+4) | +2 instructions | open |
| Find | gone | - |  | n/a |
| Fingerprints | same | Bus/Fingerprints, Bus/Fingerprints/Exec, Bus/VerifyBusBalanceClosure0, Bus/VerifyBusBalanceClosure0/Exec (+2) |  | open |
| FirstClaim | same | KeccakGkr/FirstClaim, KeccakGkr/FirstClaim/Exec, KeccakGkr/Phase, KeccakGkr/VerifyKeccak (+4) |  | open |
| FoldRound | changed | Spec/Whir, Top/Assembly/Whir, Whir/FoldRound, Whir/FoldRound/Check (+3) | +0 instructions; callees: - +EWSquare | open |
| FoldRounds | same | Spec/Whir, Top/Assembly/Whir, Whir/FoldRounds, Whir/FoldRounds/Exec (+4) |  | open |
| FoldRow | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/IterC, Whir/EachRowOfFinalLevel/Spec (+4) | -1 instructions | open |
| FormBufAddScaled | same | Bus/AccumulateSide, Bus/AccumulateSide/FactsT, Bus/AccumulateSide/TableLoop, Bus/AccumulateSide/TurnC (+5) |  | open |
| FormBufAddTerm | same | Layout/FormBufAddScaled, Layout/FormBufAddTerm, Layout/FormBufAddTerm/Exec, Spec/Layout (+1) |  | open |
| FormTerms | same | Bus/BlockForm, Layout/FormTerms, Layout/FormTerms/Exec, Spec/Layout (+1) |  | open |
| GkrLayers | same | Bus/GkrLayers, Bus/GkrLayers/Exec, Bus/VerifyGkr, Bus/VerifyGkr/Exec (+2) |  | open |
| GkrStep | same | Bus/GkrLayers, Bus/GkrLayers/Exec, Bus/GkrStep, Bus/GkrStep/Exec (+2) |  | open |
| GlueLevel | changed | Spec/Whir, Top/Assembly/Whir, Whir/GlueLevel/Exec, Whir/GlueLevel/Spec (+3) | +0 instructions; callees: - +EWSquare | open |
| GluedEval | same | Spec/Whir, Top/Assembly/Whir, Whir/FinalLevel, Whir/FinalLevel/Exec (+4) |  | open |
| HashPair | changed | Keccak/HashPair, Keccak/HashPair/Blocks, Spec/Keccak, Sumcheck/Climb (+4) | -3 instructions | open |
| IndexMleFrom | changed | Arrays/IndexMleFrom, Arrays/IndexMleFrom/Exec, Bus/Fingerprints, Spec/Arrays (+1) | -2 instructions; callees: - +EWSquare | open |
| InducedWeight | same | Spec/Whir, Top/Assembly/Whir, Whir/GluedEval, Whir/InducedWeight (+1) |  | open |
| InsD | gone | - |  | n/a |
| InsertionSortOfStackOffsets | same | Layout/InsertionSort, Layout/InsertionSort/Exec, Layout/StackOffsets, Layout/StackOffsets/Exec (+3) |  | open |
| InstanceWeights | same | KeccakGkr/InstanceWeights, KeccakGkr/InstanceWeights/Exec, KeccakGkr/VerifyLayer, KeccakGkr/VerifyLayer/Back (+3) |  | open |
| IvWord | gone | Keccak/IvWord, Keccak/IvWord/Blocks, Keccak/WordsIv, Keccak/WordsIv/Full (+5) |  | n/a |
| Keccak256WordsOfFiatShamirIv | gone | Keccak/WordsIv, Keccak/WordsIv/Blocks, Spec/Keccak, Top/Assembly/Base (+2) |  | n/a |
| Keccak256WordsOfHashWords | changed | Keccak/HashPair, Keccak/WordsHash, Keccak/WordsHash/Blocks, Spec/Keccak (+4) | -342 instructions; callees: -*memset@GOTPCREL(%rip) + | open |
| Keccak256WordsOfQueryOpenings | new | - | 200 instructions | open |
| KeccakF | same | Keccak/KeccakF, Keccak/KeccakF/Blocks, Keccak/KeccakF/Round, Keccak/WordsHash (+11) |  | open |
| KeccakOpen | changed | KeccakGkr/KeccakOpen, KeccakGkr/KeccakOpen/ExecE, KeccakGkr/KeccakOpen/ExecL, KeccakGkr/KeccakOpen/ExecR01 (+13) | -4 instructions; callees: -*%r15,*%rbp,EWMul +*%r13,ScaledFill,ScaledMul | open |
| KeccakPhase | changed | KeccakGkr/KeccakPhase, KeccakGkr/KeccakPhase/Exec, KeccakGkr/Phase, Spec/KeccakGkr (+8) | +2 instructions | open |
| KeccakPi | same | KeccakGkr/KeccakPi, KeccakGkr/KeccakPi/Exec, KeccakGkr/LinearTranspose, KeccakGkr/LinearTranspose/Exec (+4) |  | open |
| Kinv | same | Field/Kinv, Field/Kinv/Exec, Spec/Field, Top/Assembly/Base (+3) |  | open |
| KinvSq | changed | Field/Kinv, Field/KinvSq, Field/KinvSq/Exec, Spec/Field (+1) | -1 instructions; callees: -Kmul +FieldKsquare | open |
| Kmul | same | Field/Kinv, Field/KinvSq, Field/Kmul, Field/Kmul/Exec (+18) |  | open |
| Kpow | changed | Bus/Fingerprints, Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsC, Bus/VerifyBusBalance/ClaimsPre (+8) | -1 instructions; callees: - +FieldKsquare | open |
| Ladder | same | Layout/CommitStack, Layout/CommitStack/Exec, Layout/Ladder, Layout/Ladder/Exec (+5) |  | open |
| LanesOf | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/IterB, Whir/EachRowOfFinalLevel/Spec (+4) | -12 instructions | open |
| LayoutWPlacement | changed | Layout/LayoutWPlacement, Layout/LayoutWPlacement/Exec, Spec/Layout, Tables/PublicInputPhase (+4) | +0 instructions | open |
| LeanvmVerify | changed | Spec/Top, Top/Assembly, Top/Correct, Top/End (+3) | -46 instructions; callees: -Decode + | open |
| LinearTranspose | same | KeccakGkr/LinearTranspose, KeccakGkr/LinearTranspose/Cols, KeccakGkr/LinearTranspose/Exec, KeccakGkr/VerifyLayer (+5) |  | open |
| Memcpy | same | Bus/AccumulateSide, Bus/AccumulateSide/FactsZ, Bus/AccumulateSide/Zero, Bus/BusLayout (+59) |  | open |
| Memset | same | Bus/BusLayout, Bus/BusLayout/Offsets, Bus/BusLayout/SizesRun, Keccak/WordsHash (+19) |  | open |
| MultilinearEvalByOfComputedBytecodeValue | gone | Arrays/MultilinearEvalByOfComputedBytecodeValue/Exec, Arrays/MultilinearEvalByOfComputedBytecodeValue/Spec, Bus/ComputedBytecodeValue, Spec/Arrays (+1) |  | n/a |
| MultilinearEvalByOfMultilinearEval | same | Arrays/MultilinearEvalByOfMultilinearEval/Exec, Arrays/MultilinearEvalByOfMultilinearEval/Spec, Bus/GkrStep, Bus/GkrStep/Exec (+14) |  | open |
| NextLevel | changed | Spec/Whir, Top/Assembly/Whir, Whir/NextLevel, Whir/NextLevel/Exec (+3) | +8 instructions | open |
| NovelEval | same | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/IterD, Whir/EachRowOfFinalLevel/Spec (+4) |  | open |
| OpenPhase | gone | Spec/Sumcheck, Sumcheck/OpenPhase, Sumcheck/OpenPhase/Exec, Sumcheck/OpenPhase/Round (+4) |  | n/a |
| PaddingWeight | same | Arrays/PaddingWeight, Arrays/PaddingWeight/Exec, Bus/AccumulateSide, Bus/AccumulateSide/FactsT (+4) |  | open |
| PhaseM | gone | - |  | n/a |
| PlacementsOf | changed | Layout/BuildLayout, Layout/BuildLayout/Exec, Layout/BuildLayout/Finish, Layout/PlacementsOf (+4) | +23 instructions; callees: -*%r12 +*%r13 | open |
| PolyEval | same | Arrays/PolyEval, Arrays/PolyEval/Exec, Bus/GkrStep, Bus/GkrStep/Exec (+22) |  | open |
| Powers | same | Arrays/Powers, Arrays/Powers/Exec, KeccakGkr/InstanceWeights, KeccakGkr/InstanceWeights/Exec (+9) |  | open |
| ProdE | same | Arrays/ProdE, Arrays/ProdE/Exec, Bus/GkrStep, Bus/GkrStep/Exec (+3) |  | open |
| ProgramBlockValue | new | - | 104 instructions | open |
| ProgramEvaluate | new | - | 94 instructions | open |
| PublicInputPhase | same | Spec/Tables, Tables/PublicInputPhase, Tables/PublicInputPhase/Exec, Top/Assembly/Tables (+6) |  | open |
| PushClaim | same | Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsB, Bus/VerifyBusBalance/ClaimsC, Bus/VerifyBusBalance/ClaimsPre (+15) |  | open |
| QueryBits | same | Spec/Whir, Top/Assembly/Whir, Whir/QueryBits, Whir/QueryBits/Exec (+3) |  | open |
| RdRows | gone | - |  | n/a |
| ReadAnnouncedSizes | same | Layout/ReadAnnouncedSizes, Layout/ReadAnnouncedSizes/Body, Layout/ReadAnnouncedSizes/Exec, Spec/Layout (+2) |  | open |
| ReadOod | same | Layout/ReadOod, Layout/ReadOod/Exec, Spec/Layout, Top/Assembly/Layout (+2) |  | open |
| ReaderDigest | gone | - |  | n/a |
| ReaderLe | gone | - |  | n/a |
| ReaderWords | gone | - |  | n/a |
| RingClaimWeight | changed | Ring/Claim, Ring/Claim/Exec, Spec/Ring, Top/Assembly/Ring (+3) | +0 instructions; callees: -EqEvalFnOfEqAbove +EqEvalFnOfProgramEvaluate | open |
| RingCoefficients | same | Ring/Coeff, Ring/Coeff/Exec, Ring/Coeff/Turn, Ring/Switch (+2) |  | open |
| RingPsi | changed | Ring/Psi, Ring/Psi/Exec, Ring/Target, Ring/Target/Loop (+3) | -14 instructions; callees: - +EWSquare | open |
| RingSwitch | same | Ring/Switch, Ring/Switch/Exec, Spec/Ring, Top/Assembly/Ring (+8) |  | open |
| RingTarget | same | Ring/Switch, Ring/Target, Ring/Target/Exec, Ring/Target/LoopExec (+2) |  | open |
| RingWeight | changed | Ring/Claim, Ring/Weight, Ring/Weight/Exec, Ring/Weight/Facts (+5) | -4 instructions; callees: - +EWSquare | open |
| RowsLeaf | new | - | 165 instructions | open |
| RowsRow | gone | Spec/Sumcheck, Sumcheck/RowsRow, Sumcheck/RowsRow/Exec, Top/Assembly/Sumcheck (+4) |  | n/a |
| SampleQueries | same | Spec/Whir, Top/Assembly/Whir, Whir/FinalLevel, Whir/FinalLevel/Exec (+6) |  | open |
| ScaledFill | new | - | 301 instructions | open |
| ScaledMul | new | - | 120 instructions | open |
| Seed | changed | Spec/Top, Top/Seed, Top/Seed/Exec, Top/Verify (+1) | +0 instructions; callees: -Keccak256WordsOfFiatShamirIv + | open |
| SelectorPoint | same | Arrays/SelectorPoint, Arrays/SelectorPoint/Exec, Layout/StackPoint, Spec/Arrays (+1) |  | open |
| SlotWeights | changed | KeccakGkr/KeccakOpen, KeccakGkr/KeccakOpen/Entry1, KeccakGkr/KeccakOpen/ExecE, KeccakGkr/SlotWeights (+3) | -2 instructions; callees: -EWMul +ScaledFill,ScaledMul | open |
| SpongeWAbsorb | same | Spec/Transcript, Top/Assembly/Base, Transcript/Absorb, Transcript/Absorb/Exec (+2) |  | open |
| SpongeWAbsorbNonce | same | Spec/Transcript, Top/Assembly/Base, Transcript/AbsorbNonce, Transcript/AbsorbNonce/Exec (+1) |  | open |
| SpongeWDuplex | same | Spec/Transcript, Top/Assembly/Base, Transcript/Absorb, Transcript/AbsorbNonce (+3) |  | open |
| SpongeWDuplexInput | same | Spec/Transcript, Top/Assembly/Base, Transcript/Duplex, Transcript/DuplexInput (+1) |  | open |
| SpongeWSqueeze | same | Bus/GkrStep, Bus/GkrStep/Exec, Bus/GkrStep/Head, Bus/VerifyBusBalance/Exec (+36) |  | open |
| StackOffsets | same | Bus/BusLayout, Bus/BusLayout/Offsets, Layout/PlacementsOf, Layout/PlacementsOf/Exec (+6) |  | open |
| StackPoint | same | Layout/StackPoint, Layout/StackPoint/Exec, Ring/Column, Spec/Ring (+1) |  | open |
| SubspaceAtTable | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/IterC, Whir/EachRowOfFinalLevel/Spec (+7) | -1 instructions; callees: - +FieldKsquare | open |
| SubspaceTable | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/Entry, Whir/EachRowOfFinalLevel/Spec (+6) | -1 instructions; callees: - +FieldKsquare | open |
| SumE | same | Arrays/SumE, Arrays/SumE/Exec, KeccakGkr/VerifyLayer, KeccakGkr/VerifyLayer/Back (+10) |  | open |
| SumcheckOfGkrStep | same | Bus/GkrStep, Bus/GkrStep/Exec, Bus/GkrStep/Sc, Spec/Sumcheck (+5) |  | open |
| SumcheckOfSumcheckPlain | same | Bus/BytecodeShare, Bus/BytecodeShare/Exec, KeccakGkr/KeccakOpen, KeccakGkr/KeccakOpen/Entry0 (+20) |  | open |
| SumcheckOfVerifyLayer | same | KeccakGkr/VerifyLayer, KeccakGkr/VerifyLayer/Back, KeccakGkr/VerifyLayer/Back/Layer, Spec/Sumcheck (+5) |  | open |
| TStateBackDigest | new | - | 20 instructions | open |
| TStateClimbLevel | new | - | 105 instructions | open |
| TStateGrind | same | Bus/GkrStep, Bus/GkrStep/Exec, Bus/GkrStep/Head, Bus/GkrStep/Tl (+35) |  | open |
| TStateNextScalar | changed | Spec/Transcript, Top/Assembly/Base, Transcript/Grind, Transcript/NextScalar (+2) | -12 instructions; callees: -DecodedStreamElement + | open |
| TStateQueryOpenings | changed | Spec/Sumcheck, Sumcheck/QueryOpenings, Sumcheck/QueryOpenings/Exec, Top/Assembly/Sumcheck (+6) | +116 instructions; callees: -DecodedPhase,OpenPhase +Keccak256WordsOfQueryOpenings,TStateClimbLevel,TranscriptInsD | open |
| TStateReadCommitment | changed | Layout/CommitStack, Layout/CommitStack/Exec, Spec/Transcript, Top/Assembly/Base (+5) | +3 instructions | open |
| TStateReadScalar | same | Bus/BytecodeShare, Bus/BytecodeShare/Exec, Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsPre (+28) |  | open |
| TStateReadScalars | same | Bus/GkrStep, Bus/GkrStep/Ch, Bus/GkrStep/Exec, Bus/VerifyBusBalance/ClaimsPre (+30) |  | open |
| TStateSampleChallenges | same | Bus/GkrStep, Bus/GkrStep/Exec, Bus/GkrStep/Tl, Bus/VerifyBusBalance/Exec (+16) |  | open |
| TStateSumcheckRoundPoly | same | Spec/Sumcheck, Sumcheck/Gkr, Sumcheck/Gkr/Exec, Sumcheck/Gkr/Head (+12) |  | open |
| TableColumnClaims | same | Spec/Tables, Tables/ColumnClaims, Tables/ColumnClaims/Exec, Tables/ColumnClaims/Exit (+6) |  | open |
| TablePhase | changed | Spec/Tables, Tables/TablePhase, Tables/TablePhase/Exec, Top/Assembly/Tables (+4) | +0 instructions | open |
| TableSumcheck | same | Spec/Tables, Tables/TablePhase, Tables/TablePhase/Mid, Tables/TablePhase/Tail (+4) |  | open |
| TableTerms | same | Spec/Tables, Tables/TableSumcheck, Tables/TableSumcheck/Exec, Tables/TableSumcheck/Terms (+4) |  | open |
| TableWeights | same | Spec/Tables, Tables/TableSumcheck, Tables/TableSumcheck/Exec, Tables/TableSumcheck/Wts (+4) |  | open |
| TranscriptInsD | new | - | 103 instructions | open |
| Verify | changed | Spec/Top, Top/Leanvm, Top/Leanvm/Stage3, Top/Verify (+3) | -21 instructions; callees: -DecodedPhaseCount + | open |
| VerifyBusBalance | changed | Bus/VerifyBusBalance/Common, Bus/VerifyBusBalance/Exec, Bus/VerifyBusBalance/LoopExec, Bus/VerifyBusBalance/Main (+5) | +4 instructions; callees: -ComputedBytecodeValue +BufEW67Extend | open |
| VerifyBusBalanceClosure0 | same | Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsC, Bus/VerifyBusBalance/ClaimsPre, Bus/VerifyBusBalance/Exec (+9) |  | open |
| VerifyExecution | changed | Spec/Top, Top/Assembly/VerifyExecution, Top/Correct, Top/Verify (+4) | +22 instructions; callees: - +ProgramEvaluate | open |
| VerifyGkrGrandProducts | same | Bus/VerifyBusBalance/Exec, Bus/VerifyBusBalance/Grind, Bus/VerifyBusBalance/Main, Bus/VerifyGkr (+3) |  | open |
| VerifyKeccak | changed | KeccakGkr/KeccakPhase, KeccakGkr/KeccakPhase/Exec, KeccakGkr/VerifyKeccak, KeccakGkr/VerifyKeccak/Back/Ext (+9) | +18 instructions; callees: -*%r13 +*%rbp | open |
| VerifyLayer | changed | KeccakGkr/Phase, KeccakGkr/VerifyKeccak, KeccakGkr/VerifyKeccak/Layers, KeccakGkr/VerifyKeccak/LayersAll (+7) | -8 instructions; callees: - +FieldEqKernelScaled,ScaledFill,ScaledMul | open |
| VerifyStackedOpening | changed | Spec/Whir, Top/Assembly/Whir, Top/VerifyExecution, Top/VerifyExecution/Bus (+9) | +0 instructions | open |
| WhirLevels | same | Spec/Whir, Top/Assembly/Whir, Whir/VerifyStackedOpening, Whir/VerifyStackedOpening/Final (+2) |  | open |
| WriteOpenings | gone | - |  | n/a |

## aarch64

130 current functions: 80 same, 36 changed, 14 new; 21 gone.

| function (Lean name) | status | arm proof modules | note | open |
|---|---|---|---|---|
| AccumulateSide | changed | Bus/AccumulateSide, Bus/AccumulateSide/Exec, Bus/AccumulateSide/Exit, Bus/AccumulateSide/Loop5 (+13) | +0 instructions; callees: -EqEvalFnOfEqAbove +EqEvalFnOfProgramEvaluate | open |
| BasisWEval | same | Spec/Whir, Top/Assembly/Whir, Whir/BasisWEval, Whir/BasisWEval/Exec (+2) |  | open |
| BitLength | same | Bus/GkrStep, Bus/GkrStep/Head, Bus/GkrStep/Tail, Bus/VerifyBusBalance (+22) |  | open |
| BlockForm | same | Bus/AccumulateSide, Bus/AccumulateSide/Body, Bus/AccumulateSide/Loop2, Bus/AccumulateSide/TableLoop (+4) |  | open |
| BufEW230Extend | same | Arrays/BufEW230Extend, Spec/Arrays, Top/Assembly/Base, Whir/GlueLevel/Spec (+1) |  | open |
| BufEW30Extend | same | Arrays/BufEW30Extend, KeccakGkr/FirstClaim, KeccakGkr/FirstClaim/Tail, KeccakGkr/VerifyLayer (+12) |  | open |
| BufEW36Extend | same | Arrays/BufEW36Extend, KeccakGkr/VerifyKeccak, KeccakGkr/VerifyKeccak/Out1, KeccakGkr/VerifyKeccak/Out2 (+6) |  | open |
| BufEW63Extend | same | Arrays/BufEW63Extend, Bus/VerifyBusBalance, Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsB (+7) |  | open |
| BufEW67Extend | new | - | 26 instructions | open |
| BufU64x230Extend | same | Arrays/BufU64x230Extend, Spec/Arrays, Top/Assembly/Base, Whir/GlueLevel/Second (+1) |  | open |
| BuildLayout | changed | Layout/BuildLayout, Layout/BuildLayout/Checks, Layout/BuildLayout/Exec, Layout/ReadAnnouncedSizes (+3) | +1 instructions | open |
| BusLayout | same | Bus/BusLayout, Bus/BusLayout/Common, Bus/BusLayout/Exec, Bus/VerifyBusBalance (+4) |  | open |
| BytecodeShare | same | Bus/BytecodeShare, Bus/BytecodeShare/Exec, Bus/VerifyBusBalance, Bus/VerifyBusBalance/ClaimsA (+4) |  | open |
| Climb | gone | Spec/Sumcheck, Sumcheck/Climb, Sumcheck/Climb/Call, Sumcheck/Climb/Entry (+5) |  | n/a |
| ClimbLevel | gone | - |  | n/a |
| ColumnKappas | same | Layout/BuildLayout, Layout/BuildLayout/Kappas, Layout/ColumnKappas, Layout/ColumnKappas/Exec (+2) |  | open |
| ColumnWeight | same | Ring/Column, Ring/Column/Exec, Spec/Ring, Top/Assembly/Ring (+3) |  | open |
| CommitStack | changed | Layout/CommitStack, Layout/CommitStack/Exec, Spec/Layout, Top/Assembly/Layout (+2) | +3 instructions | open |
| ComputedBytecodeValue | gone | Bus/ComputedBytecodeValue, Bus/ComputedBytecodeValue/Exec, Bus/VerifyBusBalance, Bus/VerifyBusBalance/ClaimsA (+4) |  | n/a |
| ConstraintsW | same | Layout/ConstraintsW, Layout/ConstraintsW/Exec, Spec/Layout, Tables/TableTerms (+3) |  | open |
| Decode | gone | Top/Correct, Top/Leanvm, Top/Leanvm/Calls, Top/Leanvm/Calls2 (+1) |  | n/a |
| DecodedPhase | gone | Spec/Transcript, Sumcheck/QueryOpenings, Top/Assembly/Base, Transcript/Phase (+1) |  | n/a |
| DecodedPhaseCount | gone | Spec/Transcript, Top/Assembly/Base, Top/Verify, Top/Verify/Check (+3) |  | n/a |
| DecodedStreamElement | gone | Spec/Transcript, Top/Assembly/Base, Transcript/NextScalar, Transcript/StreamElement (+1) |  | n/a |
| Dot | same | Arrays/Dot, Arrays/Dot/Exec, Bus/BytecodeShare, Bus/BytecodeShare/Check (+15) |  | open |
| EWMul | same | Arrays/Common, Arrays/Dot, Arrays/EqEval, Arrays/EqEvalFn (+122) |  | open |
| EWSqIter | changed | Field/EWSqIter, Field/EWSqIter/Exec, Ring/Coeff, Ring/Coeff/Steps (+7) | -2 instructions; callees: -EWMul +EWSquare | open |
| EWSquare | new | - | 14 instructions | open |
| EachRowOfFinalLevel | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/Basic, Whir/EachRowOfFinalLevel/Exec (+7) | +1 instructions; callees: -RowsRow +RowsLeaf,memset | open |
| EachRowOfNextLevel | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfNextLevel/Exec, Whir/EachRowOfNextLevel/IterA (+6) | +2 instructions; callees: -RowsRow +RowsLeaf,memset | open |
| EqEval | same | Arrays/EqEval, Arrays/EqEval/Exec, Ring/Column, Spec/Arrays (+4) |  | open |
| EqEvalFnOfEqAbove | gone | Arrays/EqEvalFn, Arrays/EqEvalFn/Exec, Bus/AccumulateSide, Bus/AccumulateSide/Body (+10) |  | n/a |
| EqEvalFnOfProgramEvaluate | new | - | 31 instructions | open |
| EqKernel | same | Arrays/EqKernel, Arrays/EqKernel/Basic, Arrays/EqKernel/Exec, Bus/BytecodeShare (+12) |  | open |
| Evaluate | same | Bus/AccumulateSide, Bus/AccumulateSide/Body, Bus/AccumulateSide/Loop6, Bus/AccumulateSide/TableLoop (+8) |  | open |
| FieldEqKernelScaled | new | - | 207 instructions | open |
| FieldKsquare | new | - | 29 instructions | open |
| FinalLevel | changed | Spec/Whir, Top/Assembly/VerifyExecution, Top/Assembly/Whir, Whir/FinalLevel (+5) | -2 instructions; callees: - +memcpy | open |
| Find | gone | - |  | n/a |
| Fingerprints | same | Bus/Fingerprints, Bus/Fingerprints/Exec, Bus/FpClosure, Spec/Bus (+1) |  | open |
| FirstClaim | same | KeccakGkr/FirstClaim, KeccakGkr/FirstClaim/Exec, KeccakGkr/VerifyKeccak, KeccakGkr/VerifyKeccak/First (+2) |  | open |
| FoldRound | changed | Spec/Whir, Top/Assembly/Whir, Whir/FoldRound, Whir/FoldRound/Exec (+3) | -3 instructions; callees: - +EWSquare | open |
| FoldRounds | same | Spec/Whir, Top/Assembly/Whir, Whir/FoldRounds, Whir/FoldRounds/Exec (+5) |  | open |
| FoldRow | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/Iter, Whir/EachRowOfFinalLevel/IterB (+13) | -36 instructions | open |
| FormBufAddScaled | same | Bus/AccumulateSide, Bus/AccumulateSide/Body, Bus/AccumulateSide/Loop8, Bus/AccumulateSide/TableLoop (+5) |  | open |
| FormBufAddTerm | same | Layout/FormBufAddScaled, Layout/FormBufAddTerm, Layout/FormBufAddTerm/Exec, Spec/Layout (+1) |  | open |
| FormTerms | same | Bus/BlockForm, Layout/FormTerms, Layout/FormTerms/Exec, Spec/Layout (+1) |  | open |
| GkrLayers | same | Bus/GkrLayers, Bus/GkrLayers/Exec, Bus/VerifyGkr, Spec/Bus (+1) |  | open |
| GkrStep | same | Bus/GkrLayers, Bus/GkrStep, Bus/GkrStep/Exec, Spec/Bus (+1) |  | open |
| GlueLevel | changed | Spec/Whir, Top/Assembly/Whir, Whir/GlueLevel/Exec, Whir/GlueLevel/Exit (+3) | -2 instructions; callees: - +EWSquare | open |
| GluedEval | same | Spec/Whir, Top/Assembly/Whir, Whir/FinalLevel, Whir/FinalLevel/Glued (+3) |  | open |
| HashPair | changed | Keccak/HashPair, Keccak/HashPair/Blocks, Spec/Keccak, Sumcheck/Climb (+3) | -3 instructions | open |
| IndexMleFrom | changed | Arrays/IndexMleFrom, Arrays/IndexMleFrom/Exec, Bus/Fingerprints, Spec/Arrays (+1) | -2 instructions; callees: - +EWSquare | open |
| InducedWeight | same | Spec/Whir, Top/Assembly/Whir, Whir/GluedEval, Whir/InducedWeight (+4) |  | open |
| InsD | gone | - |  | n/a |
| InsertionSortOfStackOffsets | same | Layout/InsertionSort, Layout/InsertionSort/Exec, Layout/StackOffsets, Spec/Layout (+1) |  | open |
| InstanceWeights | same | KeccakGkr/InstanceWeights, KeccakGkr/InstanceWeights/Exec, KeccakGkr/VerifyLayer, KeccakGkr/VerifyLayer/FrontD (+2) |  | open |
| IvWord | gone | Keccak/IvWord, Keccak/IvWord/Blocks, Keccak/WordsIv, Keccak/WordsIv/Call (+4) |  | n/a |
| Keccak256WordsOfFiatShamirIv | gone | Keccak/WordsIv, Keccak/WordsIv/Blocks, Spec/Keccak, Top/Assembly/Base (+2) |  | n/a |
| Keccak256WordsOfHashWords | changed | Keccak/HashPair, Keccak/WordsHash, Keccak/WordsHash/Blocks, Spec/Keccak (+3) | -461 instructions; callees: -memset + | open |
| Keccak256WordsOfQueryOpenings | new | - | 1174 instructions | open |
| KeccakF | same | Keccak/KeccakF, Keccak/KeccakF/Blocks, Keccak/KeccakF/Round, Keccak/WordsHash (+14) |  | open |
| KeccakOpen | changed | KeccakGkr/KeccakOpen, KeccakGkr/KeccakOpen/Exec0, KeccakGkr/KeccakOpen/Exec1, KeccakGkr/KeccakOpen/Exec2 (+7) | -8 instructions; callees: -EWMul +ScaledFill,ScaledMul | open |
| KeccakPhase | changed | KeccakGkr/KeccakPhase, KeccakGkr/KeccakPhase/Exec, Spec/KeccakGkr, Top/Assembly/Tables (+8) | +2 instructions | open |
| KeccakPi | same | KeccakGkr/KeccakPi, KeccakGkr/LinearTranspose, KeccakGkr/LinearTranspose/Lane, KeccakGkr/LinearTranspose/Lanes (+2) |  | open |
| Kinv | same | Field/Kinv, Field/Kinv/Exec, Spec/Field, Top/Assembly/Base (+3) |  | open |
| KinvSq | changed | Field/Kinv, Field/KinvSq, Field/KinvSq/Exec, Spec/Field (+1) | -1 instructions; callees: -Kmul +FieldKsquare | open |
| Kmul | same | Field/Kinv, Field/KinvSq, Field/Kmul, Field/Kmul/Exec (+25) |  | open |
| Kpow | changed | Bus/Fingerprints, Bus/VerifyBusBalance, Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsB (+6) | -1 instructions; callees: - +FieldKsquare | open |
| Ladder | same | Layout/CommitStack, Layout/Ladder, Layout/Ladder/Exec, Spec/Layout (+3) |  | open |
| LanesOf | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/Iter, Whir/EachRowOfFinalLevel/Spec (+4) | -12 instructions | open |
| LayoutWPlacement | same | Layout/LayoutWPlacement, Layout/LayoutWPlacement/Exec, Spec/Layout, Tables/PublicInputPhase (+3) |  | open |
| LeanvmVerify | changed | Spec/Top, Top/Assembly, Top/Correct, Top/End (+3) | -35 instructions; callees: -Decode + | open |
| LinearTranspose | same | KeccakGkr/LinearTranspose, KeccakGkr/LinearTranspose/Exec, KeccakGkr/VerifyLayer, KeccakGkr/VerifyLayer/Tail (+3) |  | open |
| Memcpy | same | Bus/AccumulateSide, Bus/AccumulateSide/Start, Bus/BusLayout, Bus/BusLayout/Finish (+47) |  | open |
| Memset | same | Bus/BusLayout, Bus/BusLayout/Offsets, Bus/BusLayout/SizesRun, Keccak/WordsHash (+16) |  | open |
| MultilinearEvalByOfComputedBytecodeValue | gone | Arrays/MultilinearEvalByOfComputedBytecodeValue, Arrays/MultilinearEvalByOfComputedBytecodeValue/Exec, Arrays/MultilinearEvalByOfComputedBytecodeValue/Loop, Bus/ComputedBytecodeValue (+2) |  | n/a |
| MultilinearEvalByOfMultilinearEval | same | Arrays/MultilinearEvalByOfMultilinearEval, Arrays/MultilinearEvalByOfMultilinearEval/Exec, Arrays/MultilinearEvalByOfMultilinearEval/Loop, Bus/GkrStep (+12) |  | open |
| NextLevel | changed | Spec/Whir, Top/Assembly/VerifyExecution, Top/Assembly/Whir, Whir/NextLevel (+5) | +0 instructions | open |
| NovelEval | same | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/Iter, Whir/EachRowOfFinalLevel/IterC (+9) |  | open |
| OpenPhase | gone | Spec/Sumcheck, Sumcheck/OpenPhase, Sumcheck/OpenPhase/Check, Sumcheck/OpenPhase/Entry (+6) |  | n/a |
| PaddingWeight | same | Arrays/PaddingWeight, Arrays/PaddingWeight/Exec, Bus/AccumulateSide, Bus/AccumulateSide/Body (+4) |  | open |
| PhaseM | gone | - |  | n/a |
| PlacementsOf | changed | Layout/BuildLayout, Layout/BuildLayout/Finish, Layout/PlacementsOf, Layout/PlacementsOf/Exec (+3) | +34 instructions | open |
| PolyEval | same | Arrays/PolyEval, Arrays/PolyEval/Exec, Bus/GkrStep, Bus/GkrStep/Head (+16) |  | open |
| Powers | same | Arrays/Powers, Arrays/Powers/Exec, KeccakGkr/InstanceWeights, Spec/Arrays (+7) |  | open |
| ProdE | same | Arrays/ProdE, Arrays/ProdE/Exec, Bus/GkrStep, Bus/GkrStep/Prods (+2) |  | open |
| ProgramBlockValue | new | - | 97 instructions | open |
| ProgramEvaluate | new | - | 83 instructions | open |
| PublicInputPhase | same | Spec/Tables, Tables/PublicInputPhase, Tables/PublicInputPhase/Exec, Top/Assembly/Tables (+6) |  | open |
| PushClaim | same | Bus/VerifyBusBalance, Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsB, Bus/VerifyBusBalance/ClaimsPre (+13) |  | open |
| QueryBits | same | Spec/Whir, Top/Assembly/Whir, Whir/QueryBits, Whir/QueryBits/Exec (+3) |  | open |
| RdRows | gone | - |  | n/a |
| ReadAnnouncedSizes | same | Layout/ReadAnnouncedSizes, Layout/ReadAnnouncedSizes/Checks, Layout/ReadAnnouncedSizes/Exec, Layout/ReadAnnouncedSizes/Tail (+3) |  | open |
| ReadOod | same | Layout/ReadOod, Layout/ReadOod/Exec, Spec/Layout, Top/Assembly/Layout (+2) |  | open |
| ReaderDigest | gone | - |  | n/a |
| ReaderLe | gone | - |  | n/a |
| ReaderWords | gone | - |  | n/a |
| RingClaimWeight | changed | Ring/Claim, Ring/Claim/Exec, Spec/Ring, Top/Assembly/Ring (+2) | +0 instructions; callees: -EqEvalFnOfEqAbove +EqEvalFnOfProgramEvaluate | open |
| RingCoefficients | same | Ring/Coeff, Ring/Coeff/Ends, Ring/Coeff/Exec, Ring/Switch (+3) |  | open |
| RingPsi | changed | Ring/Psi, Ring/Psi/Exec, Ring/Target, Ring/Target/Images (+3) | -14 instructions; callees: - +EWSquare | open |
| RingSwitch | same | Ring/Switch, Ring/Switch/Entry, Ring/Switch/Exec, Spec/Ring (+9) |  | open |
| RingTarget | same | Ring/Switch, Ring/Switch/Tail, Ring/Target, Ring/Target/Exec (+4) |  | open |
| RingWeight | changed | Ring/Claim, Ring/Claim/Call, Ring/Weight, Ring/Weight/Copy (+6) | -4 instructions; callees: - +EWSquare | open |
| RowsLeaf | new | - | 117 instructions | open |
| RowsRow | gone | Spec/Sumcheck, Sumcheck/RowsRow, Sumcheck/RowsRow/Exec, Top/Assembly/Sumcheck (+4) |  | n/a |
| SampleQueries | same | Spec/Whir, Top/Assembly/Whir, Whir/FinalLevel, Whir/FinalLevel/Queries (+4) |  | open |
| ScaledFill | new | - | 371 instructions | open |
| ScaledMul | new | - | 130 instructions | open |
| Seed | changed | Spec/Top, Top/Seed, Top/Seed/Basic, Top/Seed/Exec (+2) | -3 instructions; callees: -Keccak256WordsOfFiatShamirIv + | open |
| SelectorPoint | same | Arrays/SelectorPoint, Arrays/SelectorPoint/Exec, Layout/StackPoint, Spec/Arrays (+1) |  | open |
| SlotWeights | changed | KeccakGkr/KeccakOpen, KeccakGkr/KeccakOpen/Entry1, KeccakGkr/SlotWeights, KeccakGkr/SlotWeights/Exec (+2) | +1 instructions; callees: -EWMul +ScaledFill,ScaledMul | open |
| SpongeWAbsorb | same | Spec/Transcript, Top/Assembly/Base, Transcript/Absorb, Transcript/Absorb/Exec (+2) |  | open |
| SpongeWAbsorbNonce | same | Spec/Transcript, Top/Assembly/Base, Transcript/AbsorbNonce, Transcript/AbsorbNonce/Exec (+1) |  | open |
| SpongeWDuplex | same | Spec/Transcript, Top/Assembly/Base, Transcript/Absorb, Transcript/AbsorbNonce (+3) |  | open |
| SpongeWDuplexInput | same | Spec/Transcript, Top/Assembly/Base, Transcript/Duplex, Transcript/DuplexInput (+1) |  | open |
| SpongeWSqueeze | same | Bus/GkrStep, Bus/GkrStep/Frame, Bus/GkrStep/Head, Bus/VerifyBusBalance (+30) |  | open |
| StackOffsets | same | Bus/BusLayout, Bus/BusLayout/Offsets, Layout/PlacementsOf, Layout/PlacementsOf/Mid (+5) |  | open |
| StackPoint | same | Layout/StackPoint, Layout/StackPoint/Exec, Ring/Column, Ring/Column/Basic (+2) |  | open |
| SubspaceAtTable | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/Iter, Whir/EachRowOfFinalLevel/IterB (+9) | -1 instructions; callees: - +FieldKsquare | open |
| SubspaceTable | changed | Spec/Whir, Top/Assembly/Whir, Whir/EachRowOfFinalLevel/Entry, Whir/EachRowOfFinalLevel/Spec (+12) | -1 instructions; callees: - +FieldKsquare | open |
| SumE | same | Arrays/SumE, Arrays/SumE/Exec, KeccakGkr/VerifyLayer, KeccakGkr/VerifyLayer/FrontC (+7) |  | open |
| SumcheckOfGkrStep | same | Bus/GkrStep, Bus/GkrStep/Head, Spec/Sumcheck, Sumcheck/Gkr (+5) |  | open |
| SumcheckOfSumcheckPlain | same | Bus/BytecodeShare, KeccakGkr/KeccakOpen, KeccakGkr/KeccakOpen/Entry0, KeccakGkr/VerifyKeccak (+14) |  | open |
| SumcheckOfVerifyLayer | same | KeccakGkr/VerifyLayer, KeccakGkr/VerifyLayer/FrontD, Spec/Sumcheck, Sumcheck/Layer (+5) |  | open |
| TStateBackDigest | new | - | 91 instructions | open |
| TStateClimbLevel | new | - | 81 instructions | open |
| TStateGrind | same | Bus/GkrStep, Bus/GkrStep/Head, Bus/GkrStep/Tail, Bus/VerifyBusBalance (+30) |  | open |
| TStateNextScalar | changed | Spec/Transcript, Top/Assembly/Base, Transcript/Grind, Transcript/NextScalar (+2) | +19 instructions; callees: -DecodedStreamElement +; frame size changed | open |
| TStateQueryOpenings | changed | Spec/Sumcheck, Sumcheck/QueryOpenings, Sumcheck/QueryOpenings/Exec, Top/Assembly/Sumcheck (+4) | +105 instructions; callees: -DecodedPhase,OpenPhase +Keccak256WordsOfQueryOpenings,TStateClimbLevel,TranscriptInsD,memcpy | open |
| TStateReadCommitment | changed | Layout/CommitStack, Spec/Transcript, Top/Assembly/Base, Transcript/ReadCommitment (+4) | +5 instructions | open |
| TStateReadScalar | same | Bus/BytecodeShare, Bus/VerifyBusBalance, Bus/VerifyBusBalance/ClaimsA, Bus/VerifyBusBalance/ClaimsPre (+21) |  | open |
| TStateReadScalars | same | Bus/GkrStep, Bus/GkrStep/Calls, Bus/GkrStep/Children, Bus/VerifyBusBalance (+22) |  | open |
| TStateSampleChallenges | same | Bus/GkrStep, Bus/GkrStep/Tail, Bus/VerifyBusBalance, Bus/VerifyBusBalance/Grind (+12) |  | open |
| TStateSumcheckRoundPoly | same | Spec/Sumcheck, Sumcheck/Gkr, Sumcheck/Gkr/Head, Sumcheck/Layer (+11) |  | open |
| TableColumnClaims | same | Spec/Tables, Tables/ColumnClaims, Tables/ColumnClaims/Blocks, Tables/ColumnClaims/Exec (+7) |  | open |
| TablePhase | same | Spec/Tables, Tables/TablePhase, Tables/TablePhase/Exec, Top/Assembly/Tables (+4) |  | open |
| TableSumcheck | same | Spec/Tables, Tables/TablePhase, Tables/TablePhase/Tail, Tables/TableSumcheck (+3) |  | open |
| TableTerms | same | Spec/Tables, Tables/TableSumcheck, Tables/TableSumcheck/Terms, Tables/TableTerms (+3) |  | open |
| TableWeights | same | Spec/Tables, Tables/TableSumcheck, Tables/TableSumcheck/Weights, Tables/TableWeights (+3) |  | open |
| TranscriptInsD | new | - | 58 instructions | open |
| Verify | changed | Spec/Top, Top/Leanvm, Top/Leanvm/Stage3, Top/Verify (+2) | -24 instructions; callees: -DecodedPhaseCount + | open |
| VerifyBusBalance | changed | Bus/VerifyBusBalance, Bus/VerifyBusBalance/Exec, Bus/VerifyBusBalance/SharePre, Spec/Bus (+5) | +0 instructions; callees: -ComputedBytecodeValue +BufEW67Extend | open |
| VerifyBusBalanceClosure0 | same | Bus/FpClosure, Bus/FpClosure/Exec, Bus/VerifyBusBalance, Bus/VerifyBusBalance/ClaimsA (+7) |  | open |
| VerifyExecution | changed | Spec/Top, Top/Assembly/VerifyExecution, Top/Correct, Top/Verify (+4) | +25 instructions; callees: - +ProgramEvaluate | open |
| VerifyGkrGrandProducts | same | Bus/VerifyBusBalance, Bus/VerifyBusBalance/Grind, Bus/VerifyGkr, Bus/VerifyGkr/Exec (+2) |  | open |
| VerifyKeccak | changed | KeccakGkr/KeccakPhase, KeccakGkr/VerifyKeccak, KeccakGkr/VerifyKeccak/Branch, KeccakGkr/VerifyKeccak/Exec (+8) | +12 instructions | open |
| VerifyLayer | changed | KeccakGkr/VerifyKeccak, KeccakGkr/VerifyKeccak/Layer, KeccakGkr/VerifyKeccak/Layers, KeccakGkr/VerifyLayer (+9) | +7 instructions; callees: - +FieldEqKernelScaled,ScaledFill,ScaledMul | open |
| VerifyStackedOpening | same | Spec/Whir, Top/Assembly/Whir, Top/VerifyExecution, Top/VerifyExecution/Call10 (+19) |  | open |
| WhirLevels | same | Spec/Whir, Top/Assembly/Whir, Whir/VerifyStackedOpening, Whir/VerifyStackedOpening/B34 (+4) |  | open |
| WriteOpenings | gone | - |  | n/a |
