# The pinned prover's statements

This directory holds the trusted statements about the pinned prover (`formal/Bridge/rustc_prover`, tier `x86v3clmul`): the end statements of its two C entry points (`Prove.lean`, over the layouts of `Layout.lean`) and the contracts of the runtime they call (`Runtime.lean`, `Runtime/`). It holds definitions only. `Stages.lean` lays out the prover's internal values for the proofs and is not read by the end statements.

## End statements (`Prove.lean`)

- `Theorems placed S Sw frames`: `ProveCorrect` and `ExecuteCorrect` together, for the hosts that place the pinned functions (`placed`), with the runtime's contracts at the stack budget `S` (`drain`'s up to the workers' `Sw`) and `S + frames` bytes of stack for the entries. `placed` and `frames` are parameters until the ingested code lands and a proof bounds the entries' frames; the final instance fixes `S` and `Sw` at values `TCB-runtime.md` justifies, with `S ≤ Sw` and a feasible `S + frames`, with witnesses (owed). No real runtime meets `RuntimeOk` at `S = 0`, as its C library's functions use stack: a fact about real runtimes, not a proved impossibility.
- `ProveCorrect`: `leanvm_prover_prove` on an input that spells a valid `x` with a rate below `2^32` returns a status that `ProveOutcome` allows, or stops at an allocation failure's entry.
- `ExecuteCorrect`: `leanvm_prover_execute` on an input that spells a valid `x` and a buffer of fewer than `2^32` words returns a status that `ExecuteOutcome` allows, or stops at an allocation failure's entry.
- `ProveOutcome`: the statuses `prove` may return and the output they come with: `OK` with `Input.proof`'s bytes, `BUFFER_TOO_SMALL` with their length, `ALLOC_FAILED`, `INVALID_RATE` exactly for a rate outside `1..4`, `UNCONSTRAINED_READS`, `WITNESS_OUT_OF_RANGE` or `GRIND_FAILED` as the statement's executor and prover fail, a `FAULT_*` as `Input.FaultsWith`; never `BAD_INPUT` or `BAD_PROGRAM`.
- `ExecuteOutcome`: the statuses `execute` may return: `OK` with `executionWords` of `Exec.execute`'s execution (or, on an unwritten read, words that record one), `BUFFER_TOO_SMALL` with the words needed, `ALLOC_FAILED`, or a `FAULT_*`; never `BAD_INPUT` or `BAD_PROGRAM`.
- `ValidInput`: the inputs on which the statement's executor and the deployed one agree: fewer than `2^30` instructions, all of which decode, hints at pcs in the program, one list a pc, each `Hint.Shaped`, and streams of distinct names.
- `Hint.Shaped`: a hint of a shape the compiler emits: bit and digit counts the deployed executor handles, and one to three limbs.
- `Input.execution`: `Exec.execute` on the input's program, public input and advice.
- `Input.proof`: `LeanVM.Prover.prove` with Keccak-f[1600] in `Id` on that execution, `none` if either fails.
- `Input.RateOk`: the rate is `1` to `4`.
- `Input.ReadsUnwritten`: `Exec.execute` fails on a cell read before any write.
- `Input.FaultsWith`: a status `32..41` whose fault and pc are `Exec.execute`'s (`faultStatus`), or an unwritten read.
- `faultStatus`: each fault of `Exec.execute` to its `FAULT_*` status, none for an unwritten read or an instruction that does not decode.
- `status`: the low 32 bits of RAX, the entries' `uint32_t` result.
- `EntryPre`: the entries' premises: the input at RDI spells `x` (`InputAt`), the output's struct at RSI names a buffer (`OutputAt`), the stack and the return address are in place, the runtime's contracts hold (`RuntimeOk`), and the input, output, buffer, stack and runtime's memory are apart, and the hole `[2^62, 2^63)` is unmapped (`HoleUnmapped`, user decision 11).
- `Returns`: the run returns to the caller with the callee-saved registers and mapped memory kept, memory changed only in the output's written words, the buffer, the stack, the runtime's memory and memory unmapped at entry, and `post` holding; or it stops at an allocation failure's entry.
- `OutRegion`: the output's words `2` and `3` and the buffer.
- `RuntimeOk S Sw`: at the stack budgets `S` and `Sw`, some runtime, thread-local block, worker-id cell and `SCRATCH` `@DTPOFF` for which `ProverAsm.Runtime.RuntimeContracts` hold and the entry state meets `RtPre`.
- `allocFailureEntries`, `AtAllocFailure`: the allocation error handler's entries, and the machine at one.
- `proveLabel`, `executeLabel`: the entries' labels.

## Layouts (`Layout.lean`)

- `InputAt`: the 24 words of `struct leanvm_prover_input` and its eight areas spell `x`, every byte read in the region `R`.
- `Input`: a program, its advice, a public input and a rate.
- `Areas`, `Encodes`: the areas' contents, and that they spell an input: instruction records, hint records by pc ascending, `AllocArm` sizes, names, streams, entries' value counts and values.
- `OpRec`: an instruction's 12-word record: tag, offsets as exponents of `g`, the `SET` immediate, the `DEREF` mode, the `KECCAK` flags' word, zeros.
- `HintRec`, `HintFields`, `hintKind`, `hintWideField`, `bitsDestWords`: a hint's 11-word record: pc, kind, fields in `isa::RHint`'s order (`BitsDest` two words, names as indices, `start_inverse` whole), zeros.
- `hintArmSizes`, `hintList`, `AllPairs`: an `AllocArm` hint's sizes, the hints in record order, and a pointwise relation of two lists.
- `WordArea`, `ByteArea`: an area's count below `2^32` and, if nonzero, its nonzero aligned pointer to its contents.
- `publicInputWords`, `nameBytes`, `limbWords`, `zeros`, `OffWord`, `derefModeWord`: the public input's six words, the names' bytes, an `E` word's three words, zero words, an offset's exponent, a `DEREF` mode's word.
- `OutputAt`, `OutputWritten`: the output's struct (buffer, capacity) and buffer, and the length and fault pc the entries write.
- `executionWords`: an execution as `execute` writes it: step count, cell count, read count `0`, each cell's three words.
- `NatAt`, `WordAt`, `WordsAt`, `U32At`, `BytesIn`, `at'`, `leBytes`, `KAt`, `F192At`: little-endian numbers, words, bytes and field words in memory.
- `ElemsAt`, `SliceAt`, `VecAt`, `MemoryAt`, `pageCells`: Rust's vectors and `cpu::Memory`, used by `Stages.lean` only.

## Runtime (`Runtime.lean`, `Runtime/`)

- `Contracts`: the runtime's contracts together: the C library's memory functions, the allocator, a futex wake, `__tls_get_addr`, `log10`, and the thread pool's setup and dispatch.
- `RuntimeContracts`: `Contracts` at the budget `S`, `drain`'s at every budget from `S` to the workers' `Sw`, and `Once::call`'s at every budget: what `RuntimeOk` asks.
- `RtState`, `Runtime`, `LiveApart`, `RtPre`, `RtPost`, `KeepsLive`: the runtime's ghost state, its invariant, and the frame of a call into it.
- `InHole`, `HoleUnmapped`, `HoleKept`: the hole `[2^62, 2^63)`, no byte of it data memory, and a call that maps or takes none of its bytes, which every runtime contract that may write or take unmapped bytes states.
- `wordOf`, `WordAt`, `scratch`, `UpToScratch`: words in memory and the scratch stack a callee may overwrite.
- `stopEntries`, `AtStop`, `SpecOrStop`: the panic and abort entries, and a contract whose run may end at one.
- `MemcpySpec`, `MemsetSpec`, `MemmoveSpec`, `BcmpSpec`, `FutexWakeSpec`, `TlsGetAddrSpec`, `Log10Spec` (with their `Pre`/`Post`): the C library's and loader's contracts.
- `MallocSpec`, `CallocSpec`, `ReallocSpec`, `PosixMemalignSpec`, `FreeSpec`, `Handed`, `MallocAligned`, `Allocated`: the allocator's contracts; an allocation may fail.
- `RustAllocSpec`, `RustAllocZeroedSpec`, `RustReallocSpec`, `PowTwo` and their labels: Rust's allocation entries in `GlobalAlloc`'s shape, not assumed: `RustAllocSpec` and `RustReallocSpec` are proved from the C library's; `__rust_alloc_zeroed` is ingested, and its corrected contract and its proof are pending (held `0469b9a6d2`).
- `OnceCallSpec`, `OncePre`, `OncePost`, `OnceCallback`, `OnceReturn`: std's `Once::call` for a closure meeting its own contract, linearizable.
- `DrainSpec`, `TopologyInitSpec`, `PoolInitSpec` and the pool's layout (`PoolAt`, `PoolMem`, `TopologyAt`, `JobAt`, `VtableSlotAt`, the offsets and labels): the thread pool's contracts.
- `Claim`, `Tiles`, `Reorder`, `runClaims`, `Job`, `ClaimPre`, `ClaimPost`, `JobSpec`, `Confined`, `Concurrent`, `RaceFree`, `AtomicWords`, `Commute`: a dispatch's claims and the conditions under which its effect is the sequential one.

## Open review points

1. Unwritten reads: the deployed executor reads an unwritten cell as zero and runs on, the statement's executor stops there, so `UNCONSTRAINED_READS`, an `execute` `OK` with a nonzero read count, and a later `FAULT_*` are each tied only to the statement's unwritten-read failure, not to its fault and pc.
2. `WITNESS_OUT_OF_RANGE` and `GRIND_FAILED` are not told apart: both are stated as an execution with no proof.
3. A `FAULT_*` status is claimed to carry the statement's executor's fault and pc, a stronger agreement than `Spec/Prover/Execute.lean`'s module doc states (the same execution or none).
4. Facts the proofs must establish rather than assume: Rust's `KeccakFlags::word` is `keccakFlagWord`, `isa::Program::new` accepts every valid program, `cycles` is `stepCount`, and the memory's cell count is `2^κ`.
5. An input whose fields do not fit their words has no `InputAt`, so the statements say nothing of it; `BAD_INPUT` and `BAD_PROGRAM` are proved absent for valid inputs, not present for invalid ones.
