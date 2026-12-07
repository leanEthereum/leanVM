# Running the end statement's own machine

The end theorems (`Rv64mc.headline`, `Rv64mc/Final/Headline.lean`) quantify over every loaded state of every input of fewer than `maxInputWords` words (`Rv64mc/EndStatement.lean`). Two things could make them say less than they seem to. If no state satisfied `Loaded image words`, every verdict would hold vacuously; the kernel rules this out for every input that fits (`Rv64mc.Gen.loaded_nonempty`, `Rv64mc/Final/Image.lean`), and every code word is proved to decode (`Rv64mc.Gen.allDecode`). And if no real input met `CompleteVerdict`'s hypotheses (an input that decodes to a program's bytecode and a proof the statement's verifier accepts), completeness would be empty in practice. Running the statement's definitions on real inputs shows that it is not, and shows all three verdicts: `0` on an honest proof, `1` on a mutated one, `2` on a truncated one.

## The runner

`lake exe rv64mc-run ELF WORDS [--verify] [--fuel N]` (`RunImage.lean`):

1. reads the ELF into the statement's `Image` with `Rv64mc.readImage` (`Rv64mc/ImageOfElf.lean`), the reader that also defines the end theorems' `image` (`Rv64mc/Gen/Image.lean`), so the two cannot differ;
2. prints `AllDecode` computed on those words with riscv-zkvm's `decode`, the definition the statement uses;
3. builds a state with the data words, the input words at `inputBase`, `a0` their number and every other register and word zero, and checks every clause of `Loaded` on it: `pc`, the code map against `Image.codeAt` at every code address and one past the end, every data word, every input word, `a0`, the capacity;
4. prints `decodeInput words` and, with `--verify`, the statement's `verify` on what it decodes;
5. runs the statement's `step` until it returns `none`, and prints whether the state it stopped in satisfies `Halts`'s last clauses (an `ECALL` at `pc`, `t0 = 0`) and its `a0`.

The state is held in a hash map and an array (riscv-zkvm's `ExecState`), and each step applies `Rv64mc.step` to the `MachineState` they stand for (`ExecState.toMachineState`), then copies back the 32 registers, the `pc` and the doublewords the instruction can write (`ExecState.writtenAddrs`: the one containing doubleword of a store; `step` executes no `ECALL` or `CSRS`). This is extensionally the statement's `steps`, by the argument riscv-zkvm's `Interpreter/State.lean` gives for its own loop, not by a theorem: a dropped write would show up as a wrong verdict, not as a silent success.

## Inputs

`scripts/input-words.py FIXTURE OUT [--flip | --truncate]` writes the guest's input words for a fixture of `formal/lean_vm/scripts/export-verifier-fixtures-rust.sh` (`bytecode.bin`, `public_input.bin`, `stream.bin`, `merkle_phases.bin`, the honest proofs of the Rust prover). `--flip` flips bit 0 of the first stream scalar, `--truncate` drops the last word.

```bash
formal/lean_vm/scripts/export-verifier-fixtures-rust.sh FIX
cd formal/rv64mc && lake build rv64mc-run rv64mc-model
python3 -I scripts/input-words.py FIX/fibonacci-rate4 out/fib.words
python3 -I scripts/input-words.py FIX/fibonacci-rate4 out/fib-flip.words --flip
python3 -I scripts/input-words.py FIX/fibonacci-rate4 out/fib-trunc.words --truncate
.lake/build/bin/rv64mc-run out/gen.elf out/fib.words --verify        # run: halted, a0 = 0; verify: true
.lake/build/bin/rv64mc-run out/gen.elf out/fib-flip.words --verify   # run: halted, a0 = 1; verify: false
.lake/build/bin/rv64mc-run out/gen.elf out/fib-trunc.words           # run: halted, a0 = 2; decodeInput: none
```

The expected lines are what the guest's verdicts mean (`guest/src/main.rs`). On every input `AllDecode` and every clause of `Loaded` should hold.

## The Model mirror

`lake exe rv64mc-model WORDS` (`RunModel.lean`) decodes the input with the statement's `decodeInput` and prints `mainVerdictRust` (`Rv64mc/Model/Walk.lean`, the Lean mirror of `main`'s verdict, `ACCEPT` as `true`) next to the statement's `verify`. `Model.mainVerdictRust_sound` proves that the first implies the second; running both on real inputs shows that the mirror is not vacuous: it accepts honest proofs as the guest does. On the inputs above, an honest input gives `mainVerdictRust: true` and `verify: true`, a flipped one `false` and `false`, and a truncated one `decodeInput: none`.

**`CompleteVerdict`'s hypotheses on these inputs.** `CompleteVerdict` (`EndStatement.lean`) asks that the input decode to `bytecodeWords program` for some `LeanIsaProgram`. `Model.bytecodeWords_of_newRust` (`Rv64mc/Model/Bytecode.lean`) proves that every word list `Bytecode::new` accepts is such a bytecode (with `Model.validEncodingRust_bytecodeWords`, the two are the same set), and `mainVerdictRust: true` means `Bytecode::new` accepted the decoded bytecode. So an honest input of fewer than `maxInputWords` words decodes to a program's bytecode and a proof `verify` accepts: it meets every hypothesis of `CompleteVerdict`, and the run halting with `a0 = 0` is the instance `CompleteVerdict` asserts. This rests on the runs, not on a theorem about the fixtures. Restricting completeness to programs' bytecodes loses nothing the guest could accept: on any other bytecode `Bytecode::new` fails and the guest answers `1` whatever the proof.

## What it does not show

The runs show that the hypotheses of the verdicts are met by real inputs and that the statement's `decodeInput` and `verify` agree with the guest on them. The state the runner builds is one loaded state; the verdicts quantify over all of them, which only makes them stronger.
