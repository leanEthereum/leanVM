# The verified emitter

`Emit.emit X cf A` (`apps/aggregation/Guest/Emit/Emit.lean`) lowers a core IR function `cf` to symbolic bytecode the way the Rust compiler does (`crates/zkdsl_compiler/src/lower.rs`, `lower/call.rs`, `opt.rs`), over the cells the choices `A` give. It is written once and proved once (`Emit/Sound*.lean`). Each compiled function is then checked by one kernel evaluation, `decide +kernel`, that the compiled code equals the emitted code at the choices a generator proposes. The proofs downstream (`Sound`, `B2`, `B2Final`, `End`, the core route's assembly) read the interfaces `RunSound`, `StaticOk`, `CplOk` and `ShareOk`, which the emitter's checks give (`Emit/Spec.lean`).

## The Lean side (`apps/aggregation/Guest/Emit/`)

* `Types.lean`: the symbolic immediates (`Imm`) and instructions (`EInstr`), the choices (`Choices`), the function's context (`Ctx`) and the emitter's state (`St`). `Guest/Emit/Emit.lean`: `emit`, with the rule for each statement in its docstring.
* `Check.lean`: the checks, which import no program data. `emitOk` compares the code with the emitted code instruction by instruction (`lockstep`), up to the operand order of `XOR` and `MUL`. `tablesOk` checks the jump-table slots, `freshOk` the freshness walk, and `retOk`, `arityOk`, `entryOk`, `calleesOk`, `cutsOk` the facts the glue needs.
* `Spec.lean`: `EmitAt`, the premise the checks give for function `j`, and `RunSound`. `Glue.lean` and the generated `Emit/Glue/Fn*`, `Emit/All.lean` turn a pack's decided checks into `EmitAt j`, then into the facts of every function.
* The kernel's forms: `Guest/Emit/EmitK.lean` (the same walk with the state's fields evaluated at each statement), `Guest/Emit/EmitK2.lean` (a pack's whole check in one run), `Guest/Emit/EmitKH.lean` (a walk with a companion state beside it), `Fast.lean` with `Guest/KernelCopy.lean` (definitions replaced by faster ones that are equal to them). The companions are `Guest/Emit/CplK.lean` (completeness) and `Guest/Emit/ShareK.lean` (sharing); `emitOkK2CLS` runs both in one walk, and `Guest/Emit/CplGlue.lean` and `Guest/Emit/ShareKLink.lean` give `BytecodeLevel.CplOk` and `BytecodeLevel.ShareOk` from it.
* Soundness: `AtomSim`, `CallSim`, `CtlSim`, `RunSim`, `Sound`, `SoundGlue`, `SelOk`. The choices need no validity proof: memory is write-once, so a choice either gives code whose run satisfies the core relation or code that does not match. Filing less in the scope is sound too: a `const`, `add` or `mul` of site form `4` emits its instruction without filing it (`fileUnless`), where `gen.py` finds that no later read of the scope would find it (`emit.unread`); a filing left out that a test needs fails the check.
* Windows: a function of more than `MAX_FN` instructions (`sp_wots`, `main_loop2`) is checked in pieces, each an equation from a named state to the next, with its output compared slice by slice against the code (`Guest/Emit/Win.lean`, `Guest/Emit/WinC.lean`, `Guest/Emit/WinS.lean`).

## The generators (`apps/aggregation/scripts/emit/`)

* `emit.py` transcribes `Guest/Emit/Emit.lean`. `gen.py` reads the choices off the compiled code. `conform.py` replays them through `emit.py` and compares with the code for every function. `lean_check.py` is a test that runs `emitOk` on the choices.
* `packs.py` writes `Pack/<pack>/Emit*.lean` (each function's choices, context and decided checks), `Emit/Glue/Fn*.lean` and `Emit/All.lean`, and fails if a function is not on the emitter. `win.py` writes the windows, with `sharek.py` and `cplk.py` for the companions. `mkk.py` copies the statement handlers of `Guest/Emit/Emit.lean` into the generated region of `Guest/Emit/EmitK.lean`.
* Nothing the generators write is trusted: a wrong choice fails the kernel's check.

## What the emitter replaced, and what remains

It replaced the soundness local pass and its column layer, the completeness checks and the sharing checks. These stay as they were:

* the heap checks (`CoreMode/GenHL/*`, `HeapCSpec`), the route's semantic fields (`CoreOk.sig`, `.retv`, `.nzrc`, the residual families), the frame walk, the pairing and the route's structural checks;
* the bridge's code-shape and hint checks, the memory checks and the counts;
* the data: the certificates (`Data.certs`: cuts, contracts, `locs`), the plumbing tables, the core IR and the jump table. The emitter reads `certOf j`'s cells (`EmitAt` requires `A.locs = (certOf j).locs`).
* `main_loop2`'s chained `match`es (`BytecodeLevel/Chained`).

The frame walk, the pairing and the bridge's alignment could be taken from the emitter's own run, since its statement offsets are the pairing's positions. That is not done.
