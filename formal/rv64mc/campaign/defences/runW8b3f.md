# Defence: wave 8 track B3f, the layout's placements for the bus columns

Base `e7fd8af4c` (`formal/rv64mc-safety`), head `f59c7fbb6`, branch `formal/rv64mc-boolb-b3f`, worktree `/home/devops/leanEthereum/leanVM-t9`. One commit: `f59c7fbb6 feat(formal): rv64mc build_layout's bus columns fit verify_bus_balance's claims (wave 8 track B3f)`. Diff range `e7fd8af4c..f59c7fbb6`: new `formal/rv64mc/Rv64mc/Proof/Layout/BusCols.lean`, `README.md` (`Proof/` bullet), `notes/walk-obligations.md` (one bullet).

## Decisions

### D1. The Model lemma as a structure beside `LayoutOkI`
- **What.** `BusColsOk l`: `3 < l.placements.length`, `l.stackLog < 64`, and for `j < 4` some `q` with `l.placements[j]? = some (some q)`, `q.variableCount = busColLog l j` (`log_bytecode` for `3`, `log_memory` otherwise) and `q.variableCount ≤ l.stackLog`. `buildLayoutRust_busCols (h : buildLayoutRust len lm rows = some l) (hrows : rows.length = 6) : BusColsOk l`.
- **Why.** Adding a field to `LayoutOkI` changes an existing structure that `CtxB` (48's `PreB`) and others take as a hypothesis, so it would change existing statements; a second structure is what the brief allows. It is stronger than `PlFit` needs (the placements are `Some`, not only "off the stack or fitting"), which costs one short lemma and serves later readers of `committed(MEMORY_0)` (`lib.rs:344`).
- **Claims.** Proved in `buildLayoutRust_okI`'s style: the variables and the `stack_log` bound from `LayoutOk` (`buildLayoutRust_ok`: `kappa`, `vars`, `columns`, `stackLog`) and `kappasOf l`'s first four entries (`columnKappasRust_eq`, the statement's `columnKappas` literal prefix `[lm, lm, lm, lb, _]`); the `Some` from unfolding `buildLayoutRust` (`buildLayoutRust_committed`): the placements' `mapM` succeeded (`mapM_getElem?`), and columns `0` to `3` have no Keccak slot and are no output lane (`busCols_plain`, `decide +kernel`), so `placementRust` maps an existing offset to `some`.
- **Rust.** `layout.rs:578-591` (`column_kappas`: `[log_memory; 3], log_bytecode, ...`), `:673-685` (`placement`: `variables: kappa`, `None` only for output lanes, `Err` for a missing offset), `bus.rs:160` (claims of columns `MEMORY_0`, `MEMORY_1`, `MEMORY_FINAL_COUNTERS`, `BYTECODE_FINAL_COUNTERS`).

### D2. The memory bridge, over a restated `PlFit`
- **What.** `PlFitM m M la`: B2c8's `BusBalBC.PlFit` (branch `formal/rv64mc-boolb-b2c8`, `Proof/Bus/BusBalBC/Defs.lean`) word for word with `clLog m la j` unfolded. `plFitM_of_built (hl : BusColsOk l) (hm : Spec.Bus.LayoutAt env m la l bc) (hM : BuiltLayoutAt env M la l bc') : PlFitM m M la`; `buildLayoutRust_plFitM` composes it with D1. `PlWord M la a` (the words `PlFitM` reads at `M`) and `PlFitM.keep : PlFitM m M la → (∀ a, PlWord M la a → M'.getMem a = M.getMem a) → PlFitM m M' la`.
- **Why.** B2c8 is not an ancestor of this branch and the rules forbid merging, so `PlFit` cannot be imported. A definitionally equal copy lets `walk` close `PlFit` by `Iff.rfl` after both land. The logarithms are read at 48's entry `m` (as `clLog` does) from `LayoutAt`, which is `PreB`'s; the placements and `stack_log` at `M` from `BuiltLayoutAt`. `keep` is there because `walk` will more likely carry 48's frame than a full `BuiltLayoutAt` across the call.
- **Claims.** `la + 96 + 8 = la + 104`, `la + 96 + 16 = la + 112` (`BitVec.add_assoc`, then defeq); the count `3 < len` with `len ≤ cap < 2^63` (`VecAt`); element `j`'s `OptPlacementAt` at `ptr + 24 j` gives the `variables` word `ofNat q.variableCount` at `+ (8 + 0)`, defeq to `+ 8#64`; both `toNat`s exact as `q.variableCount ≤ stackLog < 64`. The tag premise is not used (the placement is `Some`).

## Evidence

```
export LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots
timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.BusCols > runW8b3f/final.log 2>&1; echo rc=$?
rc=0
✔ [4395/4396] Built Rv64mc.Proof.Layout.BusCols (1.5s)
Build completed successfully (4396 jobs).
grep -c warning runW8b3f/final.log
0
```

- `campaign/scripts/lean-check.sh Rv64mc/Proof/Layout/BusCols.lean` (warnings as errors): rc 0, 2.4 s, peak 3.2 GB.
- Definitional equality with B2c8: `runW8b3f/DefeqCheck.lean` copies `clLog` and `PlFit` verbatim (`git show formal/rv64mc-boolb-b2c8:.../BusBalBC/Defs.lean | sed`) into `namespace Rv64mc.Proof.Bus.BusBalBC` and checks `example : PlFit m M la ↔ PlFitM m M la := Iff.rfl`: `lean-check.sh` rc 0.
- Axioms pinned by `#guard_msgs`: `buildLayoutRust_busCols`, `buildLayoutRust_plFitM` `[propext, Classical.choice, Quot.sound]`; `plFitM_of_built`, `PlFitM.keep` `[propext, Quot.sound]`.
- `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|maxHeartbeats"` over the new file: empty. No heartbeat raise.
- Python check: no line over 120 characters, no en or em dash in the new file or the added notes lines.

## Finding

None: the claim holds of every layout `buildLayoutRust` returns (proved, no hypothesis beyond `rows.length = 6`, which `walk` has: `x14 = 6`).

## New `Pre`/`Post` conjuncts

No contract changed or added. The bridge's hypotheses at `walk`: `buildLayoutRust … = some l` and `rows.length = 6` from `build_layout`'s post at step 79 (`BuildLayoutF.specWA`, as `buildLayoutRust_okI` already uses); `Spec.Bus.LayoutAt` at 48's entry from `CtxB`; `BuiltLayoutAt` at the memory after 45, then `PlFitM.keep` across the calls to 48's return. The result feeds `PostCl`'s premise for `P48B`'s `ClaimsFit … 4` (`notes/walk-obligations.md`, new bullet).

## Not done

- The agreement `PlFitM.keep` needs at 48's return (or `BuiltLayoutAt` there) is `walk`'s, from 48's frame: the `Layout` in `walk`'s frame (`sp + 0x2c0`), the placements buffer a heap `Vec` live before the call. Recorded in `notes/walk-obligations.md`.
- B2c8's own `walk-obligations.md` bullet (`… (to prove; not done)`) is not on this branch; on merging both, drop that clause and keep this branch's bullet.
- No `walk` work; no separate adversarial review run.

## Where to look hardest

1. `PlFitM` against B2c8's `PlFit`: the `Iff.rfl` check is the evidence; any later edit to either breaks it.
2. `plFitM_of_built`: that `clLog`'s read is at the entry memory `m` (`LayoutAt`), the placements at `M` (`BuiltLayoutAt`), the same `la` for both.
3. `PlWord`'s element addresses use `M`'s pointer word; `keep` first rewrites the pointer (`la + 104`) by agreement, so `M'`'s pointer is the same.
