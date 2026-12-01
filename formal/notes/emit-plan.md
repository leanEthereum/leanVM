# The verified emitter: plan

Goal: replace the per-function translation validation of the guest's bytecode against its core IR (several families of generated kernel checks, each re-deriving what the compiler did) with one emitter, `Emit.emit`, written once in Lean, proved once, and checked per function by one lockstep `decide +kernel` of `code = emit core choices`. The proofs downstream (`Sound`, `B2`, `B2Final`, `End`, the core route's assembly) keep their statements: the emitter's theorems target the interfaces they already read.

Interface: `formal/lean_vm/LeanVM/Guest/Emit/` (branch `local-emit`, commit `78742d27e8`, on `f5921ebe87`). It builds, with no `sorry`.

| module | holds | imports program data |
| --- | --- | --- |
| `Emit/Types.lean` | `Imm`, `EInstr`, `Plumb`, `Site`, `Choices`, `Ctx`, `Scope`, `St` | no |
| `Emit/Emit.lean` | `emitAtom`, `emitCall`, `emitTail`, `emitDispatch`, `emitL`/`emitS`/`emitArms`, `run`, `emit`, the freshness bookkeeping `eff` | no |
| `Emit/Check.lean` | `instrOk`, `lockstep`, `emitOk`, `tablesOk`, `freshOk` | no |
| `Emit/Spec.lean` | `CtxOf`, `EmitAt`, `FreshAt`, `RunSound`, `runSound_of_localPass` (proved), the targets `EmitSound`, `EmitStatic`, `EmitCpl`, `EmitShare` | yes (glue level) |

The research prototype the brief cites (`/data/research-compile/`: `emit.py`, `Emit.lean`, `allcov.py`, `ml2f.py`, `w/*`) is on none of h1, h2, h3 or h5. This interface was written from the Rust sources (`lower.rs`, `lower/call.rs`, `opt.rs`) and the existing checkers (`Check.lean`'s `atomOk` and `chkL`). Track A's first job is to measure its conformance.

## 1. Inventory

Instructions are from `/data/lakecap/formal/lean_vm/.lake/lake-build.tsv` on h3 (commit `749a834740`, 42 commits before the tip; `lean_vm` totals 145.8 T, the gate about 218 T). Generated module names are grouped by family. The table can hold stale rows, and its numbers are for planning only; track F measures the real ones.

### Replaced by the emitter

| family | modules (generated) | written by | its theorem | consumers (unchanged statements) | T instr |
| --- | --- | --- | --- | --- | --- |
| Soundness: the local pass | `Pack/*/Local` | `lake exe guest-cert` | `Fn.«k».local_pass` | `Checked/LocalPass*` | 0.31 |
| Soundness: the column layer | `Pack/Cols/*` (`W*`, `K*`, `GP*`, `GK*`, `GC*`, `GW*`, `GU*`) | `guest-cert` | its column checks (`Local/ColPass.lean`) | `Checked/LocalPass*` | 8.87 |
| Soundness: the glue | `Checked/LocalPass*` | `guest-cert` | `Checked.localOk_of : ∀ j, 1 ≤ j → j < nFns → LocalPassAt j` | `End.b2_step`, `End.b2_mainL` (`Guest/Sound.lean`) | 0.16 |
| Soundness: static window checks | `Checked/Static*` | `guest-cert` | `Checked.all_static` (`StaticOk (coreOf j) (certOf j)`) | `End.staticOk_of` (`SoundFacts.lean`), then `B2C/Frame*.lean`, `B2C/Chain.lean`, `B2C/FrameAll.lean`, `B2C/B2Final.lean`, `EndExecCore.lean`, `Bridge/JumpCellsOf.lean`, `CoreMode/Fam/ResT.lean` | 1.14 |
| Soundness: per-function links | `Checked/Fn*`, `Checked/Link*` | `guest-cert` | `code{j}`, `core{j}`, `cert{j}` links | the families above (they become E's glue) | 0.28 |
| Completeness | `Pack/*/Cplc*` (`Cplc`, `CplcOk*`, `CplcSk*`, `CplcSkFn`), `Pack/*/Layout` | `guest-cert` | `cplc…_ok` | `B2C/CplcFn/*`, then `CplcFn.cplOk_all` | 10.62 |
| Completeness: the glue | `B2C/CplcFn/Fn*`, `B2C/Cplw*` | `guest-cert` | `CplcFn.cplOk_all` | `B2C.cplOk_all` (`B2C/CplAll.lean`), then `B2C/B2Final.lean`, `EndExecCore.lean`, `EndExecChain.lean`, `CoreMode/Fam/ResT.lean` | 0.16 |
| `main_loop2`'s chained `match`es | `B2C/Chained/K_main_loop2_*` | `guest-cert` | the chained arms' checks | `B2C/Chain.lean` (`ChainOk`) | 1.19 |
| Sharing (now the emitter's: `emit_cplLS`, `ShareK.shareOk_of_emitOkK2CLS`) | `Pack/*/Shared*`, `B2C/Shared/Fn*` (gone) | `guest-cert` | `ShareChecked j` | `B2C.shareOk_of_checked` (`ShareLink.lean`), then `B2C.shareOk_of` (`KFacts.lean`), then `B2C/FrameAll.lean`, `CoreMode/Fam/ResT.lean` | 4.48 |
| Frame walk | `CoreMode/Pack/*/Frame*` | `scripts/core-mode/frame_gen.py` | `CoreOk.frame` (`envOk`, `armsOk`, `FrameAcc`) | `CoreMode.frameSpec_core` (`CoreSound.lean`), `frameSpec_loopC` | 6.04 |
| Pairing | `CoreMode/Gen/*/Pair`, `CoreMode/Gen/main_loop2/main_loop2/W*`, `SW*` | `scripts/core-mode/pair.py` | `CoreOk.pair` (`pairOk`) | `pairOk_spec` gives `PairSpec`, then `frameSpec_core` | 4.59 |
| The bridge's alignment, from the pairing | `CoreMode/AlignOk/*` | `pair.py` | `aligned_of_pairOk` gives `Bridge.AlignSpec` | `Bridge/ProgAlDefs.lean` | 0.39 |
| Route structural checks | the structural part of `CoreMode/Gen/*/Core`, `CoreW*` and `main_loop2`'s `CW*`, `LW*` | `scripts/core-mode/core.py` | `CoreOk.shape` (`shapeOk`), `.calls` (`jumpCallOk`, `callsB`), `.jtd` (`jtdOk`), `loopShapeOkC`, `loopCodeC`, `.small`, `.faret` | `frameSpec_core`, `frameSpec_loopC` | about 3 of 8.1 |
| The bridge's code-shape checks | `Bridge/Align/*`, `AlignCtx/*`, `ProgAl/*`, `JumpCells/*`, `PairChk/*` | `scripts/bridge-cert/{align,progal,checks}.py` | the alignment and jump cells | `Bridge/*` specs | 1.29 |

Total replaced: about 41 T of `lean_vm`'s 145.8 T. In detail, soundness about 10.8, completeness about 12.0, sharing 4.5, frame 6.0, pairing and alignment about 5.0, route structure about 3, bridge shape about 1.3.

Added:
- The lockstep `emitOk`. Its prototype was measured at about 10 M kernel instructions per bytecode instruction. Over 353 k instructions that is about 3.5 T, against 26 to 115 M per instruction for the families above.
- `freshOk`, which is the same walk, so `emitOk` and `freshOk` share one `run` if decided together (track F).
- `tablesOk`, which is small.

Expected net change: about -35 T on the gate. On the regeneration, `guest-cert`'s certificate step (2m08s of the 9m regeneration measured in `/data/regen-time.log`), `pair.py`, `frame_gen.py`, part of `core.py`, and the bridge's alignment (about 15 s) are replaced by one choices generator.

### Kept

- The heap: `CoreMode/GenHL/*`, `GenW/*`, `Gen/*/DataC`, `DataLC`, `Ok`, `Cert`, and the heap part of `Gen/*/Core` (`HeapCSpec`). About 24 T. The emitter does not reason about heap cells.
- The route's semantic fields: `CoreOk.sig` (`ownOk`), `.retv`, `.nzrc`, the residual families (`Gen/*/Route`'s `resOk`), and `Gen/Down*`.
- B1: 24.1 T of proofs. Nothing in B1 reads a replaced family.
- Memory: `Memory/*`, 4.6 T.
- Count: `Count/*`, 1.3 T, together with the `pmax`/`pathCount` data in `plumbOf`.
- The bridge's hint checks: `Bridge/WitChk/*`, `AllocChk/*`, and their share of `Bridge/Chk/*` (2.1 T). They read the hints, not the code's shape. They could move later, as phase 2.
- The data: the certificates (`Data.certs`: cuts, contracts, `locs`), the plumbing tables (`Data.plumbs`), the core IR, the jump table, and `Checked/Pow*` (`powTree_ok`). The emitter reads `certOf j`'s cells (`EmitAt` requires `A.locs = (certOf j).locs`). The cuts and the obligations (`CutKn`, `oblFns`, `Checked.all_plain`) stay as they are.

## 2. The interface

### Choices

`Choices = {locs, sites, fs}`:
- `locs` is the cell of each value, by `V.idx`. It is the certificate's `locs`.
- `sites` holds one `Site` per statement, in pre-order. A `Site` has these fields:
  - `pre`: plumbing materialized before the statement.
  - `mid`: plumbing inside its sequence.
  - `cells`: its own plumbing cells.
  - `tgts`: the offsets its jumps claim.
  - `form`: its lowering variant.
  - `tbl`: its jump table's first slot.
- `fs` is the frame size.

`Plumb` is one of:
- `const c k0 k1`: a pooled `SET`. The values `1` and `0` become the scope's `one` and `zero`.
- `gp c e`: `SET c g^e`.
- `selfFp q o`: the compiler's `self_fp`. `q` is hinted; `DEREF q 0 0 .fp` then `DEREF q 0 o .cell`.

`Ctx = {entry, main, pows, entries, halt, tblBase}` resolves the symbolic immediates (`Imm.pc t` is `g^(entry+t)`, `Imm.entry f`, `Imm.halt`). It is pinned by `CtxOf j X`.

### The emitter's rules

Each rule follows `Emit.lean`'s docstring. `form` bits by statement:

| statement | `cells` | `tgts` | `form` |
| --- | --- | --- | --- |
| `const` | none | none | `1`: pooled; emits nothing, needs an identical `SET` dominating |
| `add`, `mul` | none | none | `1`: interned; emits nothing, needs an identical instruction dominating |
| `assertNe` | none | none | `1`: `SET` before `MUL` |
| `frameAddr` | `[y]` | none | none |
| `ite` | `[b]`, or `[b, e]` when the nonzero block is non-empty | `[tB]` or `[tB, tJ]` | none |
| `match_` | `[join, entry]` | `[tJ]` | none; `tbl` is the first slot |
| `call` | `[nfp, entry]` | none | bit `1`: a loop callee; bit `2`: a tail call |
| `callIf` | `[scale, nfp, entry]` (loop tail), or `[nfp, entry]` with bit `4` (a conditional call) | none | bit `4` |
| `dispatch` | `[nfp, join, entry]` | `[tJ]` | none; `tbl` is the first slot |
| `ret` in `main` | `[dest]` | none | none |

A claim (a target offset, a dominating cell) is tested where it is reached; a failed test emits `EInstr.fail n`, which matches nothing.

### The checks

- `emitOk X cf A code = lockstep X code (emit X cf A)`. `instrOk` compares an `XOR` up to any permutation, a `MUL` up to an operand swap, `SET` immediates through `PowTree.find` and the entries, and a slot read through `X.tblBase`.
- `tablesOk X jt cf A`: every slot obligation `(slot, target)` is in `glob.jt`, keyed `tblBase + slot`. This is the key `JTHolds` reads.
- `freshOk X cf A`: `(run X cf A).bad = 0`. The walk tracks, in `St.may` and `St.must` (bitsets), the cells some path and every path wrote. Joins take `lor` and `land`. A write is fresh, or an identical `SET` dominates. An `XOR` or `MUL` has at most one unwritten cell. A read is written on every path. Hint destinations are fresh writes.

`emit`'s output does not depend on `may`, `must` or `bad`. Track C owns that bookkeeping (`eff`, `freshW`, the join rules) and may change it, provided it proves `(run X cf A).out` unchanged. Tracks A and B never read it.

### The targets (`Emit/Spec.lean`)

| target | statement | interface it implies | consumer to switch |
| --- | --- | --- | --- |
| `EmitSound` | `∀ j, 1 ≤ j → j < nFns → ∀ X A, EmitAt j X A → RunSound j` | `RunSound j`, which is `Local.localOk_run`'s conclusion under its hypotheses | `End.b2_step`, `End.b2_mainL`: replace `Checked.localOk_of` and `Local.localOk_run` with `RunSound` |
| `EmitStatic` | `… EmitAt j X A → StaticOk (coreOf j) (certOf j)` | `Check.StaticOk` | `End.staticOk_of` |
| `EmitCpl` | `… EmitAt j X A → FreshAt j X A → B2C.CplOk j` | `CplOk` | `B2C.cplOk_all` |
| `EmitShare` | `… EmitAt j X A → FreshAt j X A → B2C.ShareOk j` | `ShareOk` | `B2C.shareOk_of` |
| `EmitRoute` (G; to be stated by G in `Emit/Spec.lean`) | `CoreOkE K Cf → FrameSpec C (refMem img) Y Ct K (CoreAt img Cf K.code)`, under `frameSpec_core`'s hypotheses. `CoreOkE` is `CoreOk` with `pair`, `frame`, `shape`, `calls`, `jtd`, `small`, `faret` replaced by `EmitAt j X A ∧ FreshAt j X A` | `FrameSpec` | `CoreMode/Assemble.lean`'s certificates |
| `EmitAlign` (G) | `EmitAt j X A → Bridge.AlignSpec (Bridge.ctxOf j) (coreOf j).body (fnOf j).code (Bridge.adviceOf j) al` for the emitter's position map `al` | `AlignSpec` | `Bridge/ProgAlDefs.lean` |

`runSound_of_localPass` is proved. It gives `RunSound j` from today's `LocalPassAt j`, so the soundness glue can take either route per function (a hybrid). That is how a function the emitter does not cover yet stays green.

### Interface change protocol

- `Types.lean`, `Check.lean` and `Spec.lean`'s premises are frozen at `78742d27e8`.
- A change is announced to every track and lands as one commit on `local-emit` titled `feat(formal): emit interface …`.
- The only changes expected:
  - (i) Track A adds a `form` bit or a `Site` field (never changes an existing form's output).
  - (ii) B2 adds `selOk` to `EmitAt`.
  - (iii) B3 adds `callOk` to `EmitAt`.
  - (iv) C adds `plumbOk` to `FreshAt`.
  - (v) F adds a kernel-fast `emitOkK` with `emitOkK = emitOk`. It never changes `emitOk` itself.

## 3. The tracks

Each track works on its own branch from `local-emit`, in its own worktree on h3 or h2. Never h4. It touches only its files; integration is E's. "May assume" lists the other tracks' results as named `Prop` hypotheses, which the track takes as arguments (never `axiom`, never `sorry`), discharged at integration.

### A: conformance (lowering rules, whole-program conformance)

- **Scope.** Make `emit` reproduce `crates/zkdsl_compiler`'s output on every function, and build the generator of choices from the Rust compiler.
- **Files:**
  - `Emit/Emit.lean`: its rule bodies. A shape change is a new `form` bit, announced.
  - `Emit/Chain.lean`: new; chained `match`es (`lower_match_dispatch`'s `chain_next`/`chain_in`). It is called from `emitS`'s `match_` case under a new `form` bit.
  - `crates/zkdsl_compiler`: an `emit_choices` export. Choices are best taken from the lowering itself: each `LInstr` tagged with its core statement, the scope's lazily set cells, the backpatched targets.
  - `formal/lean_vm/scripts/emit/choices.py` (or a `guest-export` mode): writes `Guest/Data/Emit/<k>.json`.
  - `formal/lean_vm/cli/EmitConform.lean`: `lake exe emit-conform` runs `emitOk`, `tablesOk` and `freshOk`, compiled (`#eval` speed, not the kernel), on all 1,345 functions. On a mismatch it prints the first differing offset, the statement and its site.
- **Known gaps to close:**
  - chained `match`es (`main_loop2`);
  - `opt.rs`'s leftovers: propagated copies where the core has a copy to a distinct cell (`form` on `copy`), compaction (cells only);
  - the placement of lazily set plumbing inside a statement (`mid`);
  - `expr_into` writing straight into return and argument cells;
  - `addr()` through `fpgChain` (a product chain rather than one `MUL`);
  - range checks' bound cells (`bound_cell`);
  - `keccak` padding runs, through `Plumb.const`;
  - `if` on `x != 0` without an `XOR` (the core's `ite` cell is then the value itself);
  - the order of `assertNe`.
- **May assume:** nothing.
- **Acceptance:**
  - `lake exe emit-conform` reports 1,345 of 1,345 functions passing `emitOk` and `tablesOk`, and passing `freshOk` once C freezes `eff`.
  - A test module `tests/LeanVMTests/Emit/Toy.lean` decides `emitOk` by `decide +kernel` on three small real functions (straight line, `ite`, a call).
  - A CI-able `--check` mode.

### B1: soundness of atoms and straight-line code

- **Files:** `Emit/Sound/Inv.lean`, `Emit/Sound/Atom.lean`, `Emit/Sound/Block.lean`.
- **States:**
  - `Emit.Inv`: the invariant along a run. The code at `X.entry + st.pc` is `emit`'s rest. Every scope cell holds its value: `one` holds `1`, `zero` holds `0`, `fp` holds `fp`, and each `avail` instruction's relation holds, by write-once memory. The core valuation is `valG` at the certificate's cells.
  - `atom_sound`: from `SafeReached` at the atom's first instruction and `Inv`, the atom's relation `Atom.Holds L.read (valG L fp C) a`, `Inv` at the next statement, and `SafeReached` there with fewer steps.
  - `plumbs_sound`.
  - `emitL_sound_straight`: a block of atoms.
  - `lockstep_spec`: `emitOk` gives the instruction at each offset, the `XOR` and `MUL` operand orders being harmless.
- **May assume:** none.
- **Acceptance:**
  - The theorems compile with no `sorry`.
  - `emitL_sound_straight` is stated over any `X cf A` and proved by induction on the atoms.
  - It is used by B2 and B3 by name.

### B2: soundness of `ite`, `match`, `dispatch`

- **Files:** `Emit/Sound/Branch.lean`, `Emit/Sound/Sel.lean`.
- **States:**
  - `ite_sound`, `match_sound`, `arms_sound`, `dispatch_sound` (its callee half from B3's `call_sound`).
  - The selector's bound. A `match` holds only at `x = g^j`, `j < arms`. B2 defines `selOk X cf A : Bool` in `Emit/Sel.lean`, from per-site witnesses, as `Check.boundOk` accepts them: a range check on the selector in scope, booleanity, a table read, or a precondition bound in `certOf j`'s `pre`, `mem` or `known`. It proves `selOk_sound`. Adding `selOk … = true` to `EmitAt` is change (ii).
- **May assume:** `B1.atom_sound`, `B1.Inv`, and `H_call : CallSound` (B3's statement, by name).
- **Acceptance:**
  - The case lemmas compile.
  - `selOk` passes on every function (A's `emit-conform` extended).

### B3: soundness of `call`, `callIf` (loop tails, conditional calls), `ret`; assembly

- **Files:** `Emit/Sound/Call.lean`, `Emit/Sound/Fn.lean`, `Emit/Sound/Callee.lean`.
- **States:**
  - `call_sound`. It uses the callee's `FunSpecLtReached` (`hC`) once its `Pre glob L i` holds at `nfp`.
  - `tail_sound`: through `FunSpecLtReached.tail`.
  - `ret_sound`: the return area, `retRegs`, and the halting jump in `main`.
  - Then `emit_sound : EmitSound` itself, by the walk over the body: B1's, B2's and B3's lemmas.
- **The callee contract.** `Pre` needs:
  - the callee's entry environment (`Sig.env`: the loop's self pointer stored at `2 + n`);
  - its `pre`, `mem` and `sem` on the argument cells.

  B3 defines `callOk X cf A : Bool` in `Emit/Callee.lean`. It reuses `Check.preOk` and `semOk` against the facts the emitted atoms give, which is change (iii).
- **Phase 1.** Where `callOk` is too weak, the function stays on today's local check through `runSound_of_localPass`. These are the functions in `Checked.oblFns`, those calling a callee with a non-empty `pre`, `mem` or `sem`, and `main`. Track F reports how many.
- **May assume:** B1's and B2's lemmas.
- **Acceptance:** `theorem emit_sound : EmitSound` (or its restriction to `callOk`'s functions) with axioms `[propext, Classical.choice, Quot.sound]`.

### C: completeness and freshness

- **Files:**
  - `Emit/Emit.lean`'s freshness bookkeeping only (`eff`, `wArith`, `wSet`, `wDeref`, `freshW`, `rdC`, `fork`, `join2`, `init`), proving `run_out_eq` (the output does not depend on it).
  - `Emit/Cpl/*.lean`.
  - `Emit/Plumb.lean`: `plumbOk X cf A P : Bool`, which ties the choices to the `B2C.Plumb` the statements read: `stat`, `sites`, `arms`, `tmps`, `runs`, `pmax`, `chains`, `nxt`.
- **States:**
  - `emit_cpl : EmitCpl`. It goes through `CplRun j`: the run from entry to return within `pathCount j σ op`, on the honest frame (`FrameHolds`) and the callees' runs (`KidsRun`). The `MUL` back-solve needs its divisor nonzero, which C takes from the residual families (`nz`, `CRes`), as the frame walk does.
  - `CplOk.last` (`lastOkC`) is a check of the body alone; it may stay a `decide`.
  - `CplOk.sites`.
- **May assume:** `B1.lockstep_spec`, `B1.Inv`'s layout lemmas (not their semantic parts).
- **Acceptance:**
  - `theorem emit_cpl : EmitCpl` (with `plumbOk` in `FreshAt`).
  - `freshOk` and `plumbOk` pass on every function.
  - `scripts/cplc-mut/run.py`'s mutants rerun against the emitter: none accepted.

### D: sharing

- **Files:** `Emit/Share/*.lean`.
- **States:** `emit_share : EmitShare`. The fields are:
  - `path`: one word per cell, from write-once memory and `St.may` (a cell written once per path).
  - `vals`, `param`: from `locs` and `fs`.
  - `static`, `apart`, `lists`: from `plumbOk`, C's.
- **May assume:** C's `plumbOk_spec` and `freshOk_spec` by name.
- **Acceptance:** `theorem emit_share : EmitShare`.

### E: generator, glue, deletions

- **Files:**
  - The generator (`guest-cert --emit`, or `scripts/emit/gen.py` over A's choices) writes:
    - `Pack/*/Emit.lean`: `Fn.«k».choices`, `Fn.«k».ctx`, and `theorem emit_ok : emitOk … = true ∧ tablesOk … = true ∧ freshOk … = true := by decide +kernel`, with `data%` and `nat_hex%` literals as in `kernel-cost.md`;
    - `Emit/Glue/Fn*.lean`: `EmitAt j X A` and `FreshAt j X A` from the packs, as `Checked/Link*` does;
    - `Emit/All.lean`: `emitAt_all`.
  - `main_loop2` in windows: `Emit/Win.lean`, with `emitL_append` (the state after a prefix) and named intermediate `St` literals (only `pc`, `sites` cursor, `sc`, `tbl`, `may`, `must`, `bad`; the output is compared slice by slice). There is one theorem per window of at most about 6.5 GB (`scripts/windows.py`).
  - `Sound.lean`, `SoundFacts.lean`, `B2C/CplAll.lean`, `B2C/KFacts.lean`: switched to `RunSound` and the targets. Statements are unchanged; a hybrid per function while B3 is phase 1.
  - The deletions, once the targets are proved:
    - `GuestCert.lean`'s writers of `Pack/*/Local`, `Pack/Cols`, `Checked/LocalPass*`, `Checked/Static*`, `Pack/*/Cplc*`, `Layout`, `Shared*`, `B2C/CplcFn`, `B2C/Shared`, `B2C/Chained`;
    - `Local/*` and `B2C/Cplc/*`, `ShareL*` where no consumer is left (`tools/Unused.lean`);
    - `lake-build.tsv` pruned.
  - The firewalls: the packs' `Emit.lean` import only `Emit/Check.lean` and the pack's data (`ViewFirewall.lean`, `B2C/CertFirewall.lean` entries).
- **May assume:** `EmitSound`, `EmitCpl`, `EmitShare` as hypotheses of the glue until the tracks land. A glue theorem takes `(hS : EmitSound)` and is instantiated at integration.
- **Acceptance:**
  - `regen-guest.sh --check` and `scripts/check-fresh` green.
  - The gate (`./check-all.sh lean vectors`) green with the replaced families deleted.
  - `formal/Statement/` unchanged.

### F: measurement and kernel cost

- **Files:**
  - `Emit/Fast.lean`: `emitOkK`, the kernel-tuned form (recursors, opcodes as numbers, `instrOk` by one dispatch, the freshness bitsets in chunks), with `emitOkK_eq : emitOkK = emitOk`.
  - `notes/emit-plan.md`'s measurement section.
- **States:** measurements with `perf stat -e instructions:u lake lean FILE`, in the same session, against the replaced modules:
  - per function (instructions per bytecode instruction);
  - `main_loop2`'s windows;
  - the gate's total before and after;
  - `regen-guest.sh`'s wall before and after.

  Also the count of functions B3's phase 1 leaves on the local check.
- **May assume:** E's generated modules (or A's conformance output to write probes).
- **Acceptance:**
  - A table in this note: the removed families' T, the added `Emit` T, and the net.
  - `emitOkK_eq` proved.
  - No module over 7.5 GB.

### G (phase 2, after day 1): the route and the bridge from the emitter

- **Files:** `Emit/Route/*.lean`.
- **States:** `EmitRoute` and `EmitAlign` (section 2). `frameSpec_coreE` has `frameSpec_core`'s conclusion, from `CoreOkE`. The pairing's positions (`Cf.posAt`) are the emitter's statement offsets, which `run` can record.
- **Removes:** `pair.py`, `frame_gen.py`, `core.py`'s structural checks, and the bridge's alignment, about 15 T.
- **May assume:** B1's `Inv`, C's `freshOk_spec` (the frame walk's written cells are `St.must`).

## 4. Risks

- **Conformance below 100%.** The brief's 63% program-wide is the prototype's; this interface's is unmeasured. Mitigation: `form` bits and `Site` fields are additive, and the hybrid glue keeps any function on its old checks.
- **Callee contracts and selector bounds.** These are semantic and the emitter does not see them. B2's `selOk` and B3's `callOk` reuse the checker's `boundOk`, `preOk` and `semOk` on the emitted facts. Phase 1 leaves the contract-heavy functions on the local check.
- **Kernel cost of the reference `emit`.** It uses `match`-based mutual recursion and `List` lookups for `entries`. F's `emitOkK` is where the speed goes; the proofs stay on `emit`.
- **Stale data while building.** `/data/emit` has the generated files of `749a834740` copied from `/data/b2csw`, enough to build `Emit/Spec.lean`. A track that builds generated modules runs `scripts/regen-guest.sh` first.
