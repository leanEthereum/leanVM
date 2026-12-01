# Defence: wave 8, track P5 (layout), batch 13

Worktree `/home/devops/leanEthereum/leanVM-t4`, branch `formal/rv64mc-partial-p5m`. Base `51b528ad9`. Head `0bfdecf38`. Seven commits:

* `d5045d300` feat(formal): rv64mc FlushesAbove, a Flushes' value with its regions above a bound, and SpecR from it
* `5a2b537f9` feat(formal): rv64mc Flushes callees' functional contracts at a lower bound
* `d249816fa` feat(formal): rv64mc flushes_set (189) at its entry NEXT
* `70618552b` feat(formal): rv64mc flushes_jump (191) at its entry NEXT
* `7812322dd` feat(formal): rv64mc flushes_deref (190) at its entry NEXT
* `c9ee67208` feat(formal): rv64mc flushes_arith (188) at its entry NEXT
* `0bfdecf38` feat(formal): rv64mc tables (175) with no builder hypothesis

Paths below are relative to `formal/rv64mc/`. The route is the review R1's (e): a lower bound threaded through second F contracts, `FR` only at the builders' top through one generic lemma.

## Summary

| idx | function | new proof | `Table` | hypotheses |
| --- | --- | --- | --- | --- |
| 175 | `tables` | none new: `LayoutP8P5l.tablesF` applied to the four `SpecR`s below | `LayoutP8P5m.tablesF`, `tablesW` | env, clmul, keccak tables, static data words only (no `SpecR`) |
| 188 | `flushes_arith` | `FlushesArithAb.totalN` | `LayoutP8P5m.flushesArithN`, `flushesArithR` | env, data |
| 189 | `flushes_set` | `FlushesSetAb.totalN` | `flushesSetN`, `flushesSetR` | env, data |
| 190 | `flushes_deref` | `FlushesDerefAb.totalN` | `flushesDerefN`, `flushesDerefR` | env, data |
| 191 | `flushes_jump` | `FlushesJumpAb.totalN` | `flushesJumpN`, `flushesJumpR` | env, data |
| callees | `pair`, `counted`, `state_derived`, `state_step`, `bytecode`, `memory`, `memory_if`, `memory_cols` | `PairAb.SpecN.of_pairT`, `<X>Ab.totalN` | `LayoutP8P5mC.<x>N` | env, data |

## Claims common to the batch

* **Files.** `git diff 51b528ad9 --name-status`: `A` for 20 Lean files (18 in `Proof/Layout/`, `Table/LayoutP8P5mC.lean`, `Table/LayoutP8P5m.lean`), `M` for `README.md` (the `Proof/` bullet, the `Table/` list) and `notes/status.md` (row 175). No existing Lean file changed; no statement, spec, `Core/` or `Tactic/` file touched.
* **Forbidden tokens.** A grep of the 20 files for `sorry|admit|native_decide|bv_decide|implemented_by|maxHeartbeats|maxRecDepth|^axiom|trace_state|—|–` finds nothing. No line over 120 characters (Python `len`).
* **Axioms.** `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` on every `totalN`, on `LayoutP8P5mC.{bytecodeN, memoryIfN, memoryColsN, stateStepN}` and on `LayoutP8P5m.{flushesSetR, flushesJumpR, flushesDerefR, flushesArithR, tablesF, tablesW}`.
* **No heartbeat raise.**
* **No no-abort contract** in this batch, so no budget to show satisfiable.
* **Evidence** (from `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`), each with exit status checked before its commit:
  * `timeout 2000 campaign/scripts/lean-slot.sh --timeout 1900 lake build Rv64mc.Table.LayoutP8P5m Rv64mc.Table.LayoutP8P5mC`: rc=0, `Build completed successfully (6066 jobs).` (log `runW8p5m/final-build.log`). Only warnings are the existing module-system notes in `Proof/Field/Reverse.lean` and `ESumBlockT.lean`.
  * Per-commit builds: callees (8 modules) rc=0 (`callees-build.log`); `FlushesSetAb FlushesJumpAb LayoutP8P5mC` rc=0 (`sj-build.log`); `FlushesDerefAb FlushesArithAb` rc=0 (`da-build.log`). Largest module `FlushesArithAb` about 34 s; `lean-check.sh` peaks about 5 GB.

## D1. The vocabulary and the generic lemma (`FlushesAbove`)

* **What.** `HeldAb env N m a s fs` is `PairW.HeldIn` with `N ≤ lo`; `FlushesAb` is `FlushesIn` with `HeldAb`; `FormAb`; `FlAb env N0 N` is `FlIn env N` holding `FlushesAb N0`. Lemmas: `toIn` (forget), `mono`, `FlushesAb.transport` (one carrying lemma: six header words copied, agreement on `[N, NEXT m)` and on both outer buffers), `flushesAb_keep`, `flushesAb_move`, `flushesAb_default`, `FlAb.of/keep/get/toIn`.
* **`FR.ofAb`** (the generic lemma, proved first so the target was fixed): `FlushesAb env N m a fl` + `FlushesFormT env m a` + `∀ x, FFoot m a x → N ≤ x` gives `FR env (fun x => N ≤ x.toNat) (NEXT m) m a fl`. Proof by `transport`: regions in `[N, NEXT m)` are kept by `FR`'s agreement; element headers lie in the outer buffers, which are in `FFoot` (so `≥ N`) and below `NEXT` (`buf_lt`).
* **`SpecR.of`**: a `HoldsT Pre (PostF ∧ FlushesAb (NEXT m) m' (x10) (fl regs))` plus "PostF gives the T post" yields `SpecR`. With `N = (env.next m).toNat`, `fun x => N ≤ x.toNat` is `FlushesRobust.Above env m` by definition, so no conversion lemma is needed. Each builder's `PostF` begins with its `PostT = FlushesFormT ∧ FFoot ≥ NEXT at entry`, so `hT` is `fun _ _ _ _ h => h.1`.
* **Non-vacuity.** `FlushesAb` is satisfiable (default flushes at any bound, and every `totalN` produces it from a real run). `FR.ofAb` needs only facts the T posts already state.

## D2. The callees at a bound

* **Shape** (uniform): `PreN env N args := PreF args ∧ FlushesAb env N m (x10) fl ∧ N ≤ NEXT m`, `PostN := PostF ∧ FlushesAb env N m' (x10) <PostF's value>`, `SpecN := ∀ N args, HoldsT (PreN N) (PostN N) OutT AbortStop`. Each `totalN` has `totalF`'s hypotheses with the Flushes-changing callees by their `SpecN`.
* **Argument bounds.** Only where a `Form` is moved into the `Flushes` uncopied:
  * `pair`: `push`/`pull` `HeldAb N` (they are moved). `SpecN.of_pairT` with no new run (`keepN`, as `PairW.SpecF.of_pairT`).
  * `state_derived`: `ArgsAbN` (`ArgsIn` with `N ≤ lo`): `npc`/`nfp`'s headers become the pushed vector `[constant(1), npc, nfp]`, whose region starts at their `lo` (`blk1F`).
  * `counted` and everything through it: none. `concat` copies `pre`, `counter`, `suffix` into fresh buffers (`cPostF_val`: region `[NEXT at the call, ...)`), so the pushed and pulled vectors' `lo` is `counted`'s entry `NEXT ≥ N`.
  * `state_step`: none (no `Form` argument; the `col`s it passes to `state_derived` are built after its entry, `lo` = its entry `NEXT`).
* **Reuse.** Every F lemma that is continuation-passing and does not produce or consume a value is reused unchanged (e.g. `CountedF.midF`, `pre_call1F`, `StateDerivedF.blk2F`, `MemoryIfF.ex1/ex2/kc/kpre`, `BytecodeF.kvals`); only the parts carrying `FlushesIn`/`HeldIn`/`FlIn` were copied with `FlushesAb`/`HeldAb`/`FlAb` (e.g. `pairF_vals -> pairN_vals`, `finF -> finN`, `pairF_pre -> pairN_pre`, sealed callee contracts `KPre2N`, `MPreN`, `SPreN`).
* **Sites** (`sites2.py`): each `SpecN`'s callers are exactly the existing F callers, now in the `…Ab` files; the `Pre` conjuncts are discharged as follows. `PreF`: by the caller's existing discharge (reused lemma). `FlushesAb N`: by the caller's own `FlushesAb` kept by `flushesAb_keep` across its frame (`CountedAb.pairN_vals`, `BytecodeAb.abAt`, `MemoryAb.flN_pre`, ...). `N ≤ NEXT`: the caller's `N ≤ NEXT at its entry` and `NEXT` monotone (frame). `ArgsAbN` at `state_step` and `flushes_jump`: `lo` = caller's entry `NEXT` (`StateStepAb.sdN_pre`, `FlushesJumpAb.p70N`).
* **Posts used.** `PostN`'s `FlushesAb` is consumed by the caller's next step at the same `N` (the builders' final move to `sret`, `fin_flushesN`); `PostF` is used as before.

## D3. The builders at their entry `NEXT`

* **Shape.** `PostN := <B>F.PostF ∧ FlushesAb env (env.next m).toNat m' (x10) <value>`, `SpecN := HoldsT PreT PostN OutT AbortStop` (the existing `PreT`/`OutT`), so `Pre` and the callers' discharges are unchanged (`tables`' one site per builder, as in batch 12).
* **The bound `N0` = entry `NEXT`.** `Flushes::default()` gives `FlushesAb N0` (`flushesAb_default`, or `flushesAb_nil` in jump); each callee runs at `N0` (`N0 ≤ NEXT` by the frame or `FInv`/`Base` monotonicity); `FlIn env N` facts in the parts' continuations became `FlAb env N0 N`.
* **Shared.** `FlushesBuildAb` (`fl_keepP`, `fl_call`, `cpb_valsN`, sealed `BCPreN`, `MCPreN`, `mc_preN`, `fin_flushesN`); deref's own `FlushesDerefValsAb`, arith's `FlushesArithValsAb`.
* **`state_step` inside a part.** Set and arith call `state_step` in `totalF`'s `rv_autoT` prefix, before the entry `m` is bound. Set builds a `HoldsT` whose precondition fixes the bound at the callee's own `NEXT` from `ss_specN` (the `TContract` lambda); arith's `ss_specE` does the same and lowers the result to `N0` by `FlushesAb.mono` (NEXT at the call ≥ entry NEXT, `hB0.1.1.1`). Deref calls it inside `p90N`, where `m` is in scope.
* **Duplicate.** `FlushesDerefValsAb.SSPreD/SSPostD/ss_specD` duplicate `FlushesSetAb.SSPreN/SSPostN/ss_specN` (written concurrently to avoid a wait). Harmless; a golf could merge them.

## D4. `tables` with no hypothesis (`Table/LayoutP8P5m`)

* `flushes<X>R := FlushesAbove.SpecR.of (fun _ _ _ _ h => h.1) flushes<X>N`, at exactly the `SpecR` types `LayoutP8P5l.tablesF` takes (`TablesT.flA` for arith, `TablesT.flC Model.flushes<X>Rust` for the others; both unfold by definitional unfolding inside `SpecR.of`).
* `tablesF := LayoutP8P5l.tablesF … (flushesArithR …) (flushesSetR …) (flushesDerefR …) (flushesJumpR …)`. Its hypotheses are environment facts only: the earlier `hd hk hdk hdb hdc hds`, and the builders' static data (`hdf`; `hd1 hd2 hd3`; `hdd`; `hm0 hm1 ha0 ha1 ha2 ha3`), the same ones `LayoutP8P5i/j`'s builder `Table` theorems take.
* Row 175 is `A`, no longer conditional; its hypotheses column lists those data facts.

## Not done

Nothing in the brief's list. `build_layout` (45) stays as batch 12's plan.

## Where to look hardest

1. **`FR.ofAb`** and **`FlushesAb.transport`**: the element headers' addresses in `[lo m v, hi m v)` (uses `len ≤ cap`), and that `FFoot`'s first two disjuncts are exactly the outer buffers.
2. **`state_derived`'s `ArgsAbN`** and its discharge at `state_step` and `flushes_jump`: the moved operands are the only place a region's `lo` comes from an argument.
3. **Arith's `ss_specE`**: the bound chosen at the call's state and lowered with `FlushesAb.mono`.
4. **Copied parts' drift**: each `…N` part should differ from its `…F` original only in the value lines (`FlushesIn -> FlushesAb N0`, `FlIn N -> FlAb N0 N`); `diff` of `FlushesArithF.lean` against `FlushesArithAb.lean` is the largest (about 800 lines copied).

## Coordinator note (review R1)

Clean. The eight unpinned `Table` theorems (`LayoutP8P5mC.pairN`, `countedN`, `stateDerivedN`, `memoryN`; `LayoutP8P5m.flushes{Set,Jump,Deref,Arith}N`) were pinned before merge. `MemoryIfAb`/`memoryIfN` are unused here: `memory_if`'s only caller is `flushes_keccak`, which needs no robust contract; the claim that every callee's callers sit in `…Ab` files is wrong for it. `ss_specD` duplicates `ss_specN`. Rows 188 to 191 do not name the new `…N`/`…R` theorems.
