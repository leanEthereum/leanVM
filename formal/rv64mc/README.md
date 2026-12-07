# rv64mc: the RV64IM image of the verifier, decompiled into Lean

`crates/verifier` compiled to an RV64IM guest (`guest/`), every function of the binary lifted into Lean by [machine-checked](https://github.com/Verified-zkEVM/machine-checked)'s proved decompiler, and the lifted code proved to implement the statement's verifier (`../Statement/LeanVmVerifier.lean`). The proofs go one function at a time, over relocatable templates that name no address, so that a change to the Rust re-proves only the functions it touches.

## The end theorems

`Rv64mc.headline` (`Rv64mc/Final/Headline.lean`), with no hypothesis:

```lean
theorem headline : AllDecode image ∧ SafeVerdict image ∧ BoolVerdict image ∧ CompleteVerdict image ∧
    HaltsSafely image ∧ ∀ words s n, words.length < maxInputWords → Loaded image words s → Halts s n 0 →
      ∃ bytecode publicInput proof, decodeInput words = some (bytecode, publicInput, proof) ∧
        verify bytecode publicInput proof = true
```

`image` is the guest's ELF `out/gen.elf` as `Rv64mc/ImageOfElf.lean` reads it. Every code word decodes to an instruction the machine runs (`AllDecode image`), and each verdict below covers every input of fewer than `maxInputWords = 2^24` words:

- `SafeVerdict image` (`Final.safeVerdict_image`, `Rv64mc/Final/Safe.lean`): the loaded image runs to the halting `ECALL` with `a0` equal to `0`, `1` or `2`, and `0` only when the input decodes to a bytecode, a public input and a proof the statement's verifier accepts.
- `BoolVerdict image` (`Final.boolVerdict_image`, `Rv64mc/Final/Bool.lean`): `SafeVerdict`, and `2` (abort) only on an input that does not decode.
- `CompleteVerdict image` (`Final.completeVerdict_image`, `Rv64mc/Final/Complete.lean`): on an input that decodes to a program's bytecode and a proof the verifier accepts, the run halts with `0`.
- `HaltsSafely image` (`SafeVerdict.haltsSafely`): every run ends at the halting `ECALL` with one of the three verdicts.
- The last conjunct is `Sound image` (`EndStatement.lean`) at every input under the bound (`SafeVerdict.sound_below`): a run that halts with `0` read an input the verifier accepts. `Sound` itself quantifies over every input the loader accepts, up to `inputCapacity = 2^25` words, and is not proved beyond the bound.

Each has a form with the bound a parameter `W ≤ 2^24` (`Final.safeVerdictW_image`, `Final.boolVerdictW_image`, `Final.completeVerdictW_image`, over `SafeVerdictW`, `BoolVerdictW`, `CompleteVerdictW`). `Headline.lean` also proves what the verdicts give on a run: a halting run is the only run (`Halts.unique`), and on an input under the bound every run that stops, stops at the halting `ECALL` (`SafeVerdict.stops_at_halt`). The build checks that each end theorem depends on the standard axioms only.

## What is trusted

- `Rv64mc/EndStatement.lean`: the machine, the loader, the input format (`decodeInput`) and the verdicts. Its docstring lists where the statement is weaker than intended: every `ECALL` stops the machine, the memory windows are narrower than riscv-zkvm's zones, 32-bit word operations outside riscv-zkvm's `Instr` stop it, inputs of `maxInputWords` words or more are covered by no verdict, and no verdict bounds the number of steps.
- `Rv64mc/ImageOfElf.lean`: the ELF reader that defines `image` when `Rv64mc/Gen/Image.lean` is built.
- `../Statement`: the verifier the verdicts name.
- riscv-zkvm's decoder (`decode`) and machine (`execInstrBr`, `memOkSp1`), through machine-checked.

No Lean fact ties `out/gen.elf` to `image.sha256`: `scripts/regen.sh --check` rebuilds the guest and compares the ELF and every generated file with the recorded ones. Everything else is checked by the kernel.

## Layout

- `guest/`: the guest crate, `crates/verifier` itself behind an entry (`src/main.rs`) that decodes the input, runs the verifier and halts with the verdict; `ADAPTATIONS.md` lists what the build adapts and why.
- `image.sha256`: the sha256 of the guest's ELF.
- `layouts.txt`: the types whose layouts `scripts/type-layouts.sh` writes to `Rv64mc/Gen/Layouts.lean`.
- `link-batches.txt`: the module prefixes that group the link step into modules (`notes/link-step.md`).
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`: the Lake package.
- `RunImage.lean`, `RunModel.lean`: the executables `rv64mc-run` (the statement's machine on an image and an input) and `rv64mc-model` (the Model mirror of `main` beside the statement's `verify`), `notes/non-vacuity.md`.
- `scripts/`: `regen.sh` (build the guest, check its relocations with `check-relocs.py`, lift it, write `Rv64mc/Gen/` with `gen.py` and `v0demangle.py`), `type-layouts.sh` and `type-layouts.py` (rustc's layouts of the types `layouts.txt` names), `input-words.py` (a fixture as the guest's input words), `liveness.py` (live registers and frame slots at a template's labels, for writing loop invariants), `elf-diff.py` (a per-function diff of two ELFs), `lean-slot.sh` (run a Lean build in a host-wide slot under a memory cap).
- `notes/`: design notes (below).
- `Rv64mc/EndStatement.lean`: the trusted statement.
- `Rv64mc/ImageOfElf.lean`: the trusted ELF reader.
- `Rv64mc/StepMeet.lean`: a step of the statement's machine is a step of SP1's and of riscv-zkvm's generic machine (`notes/step-meet.md`).
- `Rv64mc/Bridge.lean`: what an accepting run shows of its input, and machine-checked's lifted functions in a loaded image's code.
- `Rv64mc/Total/`: total correctness at Lprog for any instruction set (`Ascent.Total`, `Isa.TContract`), on machine-checked's `lprog` alone.
- `Rv64mc/Core/`: the contracts `Holds` and `HoldsT` over a bump-allocator environment, and the representation predicates of values in memory.
- `Rv64mc/CoreH/`: the contracts over the image's environment with `linked_list_allocator` (`HoldsH`, `HoldsTH`, `ContractH`, `ContractTH`), `notes/heap-framework.md` section 5.
- `Rv64mc/Heap/`: the allocator's model, its canonical form, its bounds and the heap budget (`notes/heap-framework.md`).
- `Rv64mc/Link/`: what a relocatable template knows of its callees, call sites and data references.
- `Rv64mc/Tactic/`, `Rv64mc/TacticH/`: the symbolic executor `rv_sym`/`rv_auto` and its total form `rv_symT`/`rv_autoT`, and its closer over `HoldsTH`.
- `Rv64mc/Model.lean`, `Rv64mc/Model/`: Lean mirrors of the Rust verifier's functions, each proved equal to the statement's, and the mirrors' completeness (`Model/Complete/`).
- `Rv64mc/Spec/`: postconditions and representation predicates that several contracts share (how values sit in registers and memory).
- `Rv64mc/Proof/`: each function's contract proved over its template, from its callees' contracts, and instantiated at the image.
- `Rv64mc/Final/`: the image's environment and the kernel's checks on it, `_start`, the transfer to the statement's machine, the three verdicts and the headline.
- `Rv64mc/Gen/`, `Rv64mc/Gen.lean`: generated by `scripts/regen.sh` and `scripts/type-layouts.sh`, gitignored: per function a template, the link modules, the words, the index, the stack needs, the image and the layouts.
- `out/`: gitignored build output (`out/gen.elf`, `out/canon.elf`).

## Building

The Lake workspace requires `../Statement`, machine-checked at the commit `lakefile.toml` pins, and Mathlib v4.36.0, listed last so that the workspace takes Statement's Mathlib rather than machine-checked's. `lake-manifest.json` pins all three; `lake exe cache get` fetches Mathlib's build, and the other packages build once. `lake build decompile` builds machine-checked's lifter, which `regen.sh` runs.

The guest builds with the nightly `guest/rust-toolchain.toml` names and its `rust-src` (`-Zbuild-std`); `check-relocs.py` uses `riscv64-unknown-elf-readelf` and `-objdump` where they are on the `PATH`, else the toolchain's `llvm-tools`. Then, from this directory:

```bash
scripts/regen.sh          # build guest/, lift it, write Rv64mc/Gen/, out/gen.elf, out/canon.elf and image.sha256
scripts/type-layouts.sh   # write Rv64mc/Gen/Layouts.lean
lake build                # the library Rv64mc, the end theorems included
lake build rv64mc-run rv64mc-model
```

`scripts/regen.sh --check` and `scripts/type-layouts.sh --check` write nothing and fail if anything they generate would change. On a shared host, run Lean through `scripts/lean-slot.sh [--timeout SECS] lake build <module>`, which waits for one of a fixed number of host-wide slots and runs the command under a memory cap; its header lists the settings.

## Repairing proofs after a change

A change to `crates/verifier`, the guest or the toolchain changes the image. Run `scripts/regen.sh`: `gen.py --diff` prints the templates that changed, were added or were removed, and only the proofs over those templates need work; every link module and the instances at the image are rebuilt. `notes/how-to-prove-a-function.md` says how to prove a function's contract over its template, and `notes/link-step.md` how templates, link modules and the stack needs are generated. A change to the Rust that `Rv64mc/Model/` mirrors needs the mirror and its proof brought in step first.

## Notes

- `notes/how-to-prove-a-function.md`: writing a function's contract and proof.
- `notes/link-step.md`: the templates and the link step.
- `notes/relocations.md`: what the generator relies on in the ELF.
- `notes/step-meet.md`: the statement's machine against riscv-zkvm's two.
- `notes/heap-framework.md`: the allocator's model, the heap budget and the heap contracts.
- `notes/non-vacuity.md`: running the statement's machine and the Model on real inputs.
