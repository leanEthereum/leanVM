# Defence: wave 8, track P6 (the bus), batch 6

Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p6f`. Base `880f60363`. Head `250a6a842`. Diff `880f60363..250a6a842`. Commits:

* `1d2d8a15a` feat(formal): rv64mc dot's lengths equal on return (28), the widths table and constraints' length
* `77eaa6166` feat(formal): rv64mc verify_bus_balance (48) corrected functional statement
* `250a6a842` feat(formal): rv64mc table_sumcheck (54) computes tableSumcheckRust, functional and windowed

Paths are relative to `formal/rv64mc/`. Logs are in this directory. I wrote `Facts`, `DotLenT`, `FDefs` (the statement and the joins), `Pro`, `TableSumcheckW.lean`, `BusBalW/Defs` and the `Table` files. Four sub-agents wrote the parts against `FDefs`: Head (`TableSumcheckW/Head/*`, and later `Proof/Runtime/FromElemOptD`, `Table/RuntimeP8P6f`), Rows (`Rows/*`), Term (`Term/*`) and Mid (`Mid/*`). I resolved their findings, built everything and committed it. All four agents have finished.

## Claims common to the batch

* Only `README.md` and `notes/status.md` were modified; every other file is new. No existing Lean file, statement, spec or proof changed, and no `Core/`, `Tactic/` or `Gen/` file was touched.
* `grep -nE "sorry|admit|native_decide|bv_decide|implemented_by|^axiom|trace_state|count_heartbeats|—|–"` over every new Lean file prints nothing, and no line is over 120 columns.
* `#guard_msgs in #print axioms` pins `[propext, Classical.choice, Quot.sound]` (or fewer) on every `Table` theorem and every part interface theorem:
  * `Table` theorems: `MultilinearP8P6f.dotLen`, `RuntimeP8P6f.fromElemOptionED`, `BusP8P6f.tableSumcheckF`/`W`.
  * Defining modules and lemmas: `DotLenT.total`, `Facts.widths_getD` (`[propext]` only), `constraints_length`, `FDefs.ret_okF`, `Pro.pro_okF`/`fnTB_of`/`specWB.spec`, `TableSumcheckW.totalF`, `BusBalW.ofTB`, `FromElemOptD.total`.
  * Part interface theorems: each part's `*_okF`.
* The `Table` hypotheses are exactly `BusT7c2.tableSumcheck`'s: `hnext`, `hend`, the keccak tables, the clmul table, `vec![None]`'s data word, `n_constraints`' table and the widths table.
* Heartbeat raises: four, each with a reason comment. Each was measured by `#count_heartbeats in` on a scratch copy checked with `lean-check.sh <copy> 1800 6`, with the limit set at about 1.5x the measured use:

  | part | used | limit | scratch copy |
  | --- | --- | --- | --- |
  | `Rows.ra_okF` | 343630 | 520000 | `rows/RA_hb.lean` |
  | `Rows.rb2_okF` | 312873 | 470000 | `rows/RB_hb.lean` |
  | `Mid.tc_okF` | 317350 | 480000 | `mid/TCcount.lean` |
  | `Mid.l7F` | 589271 | 890000 | `mid/TDcount.lean` |

  The measurements are also in the 54 commit message.
* Evidence, from `formal/rv64mc` with `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24 LEAN_SLOT_DIR=/tmp/rv64mc-lean-slots`, each run as `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build … > log 2>&1; echo rc=$?` before its commit:
  * `Rv64mc.Proof.Multilinear.DotLenT Rv64mc.Table.MultilinearP8P6f Rv64mc.Proof.Bus.TableSumcheckW.Facts`: rc=0, 5130 jobs (`build_dot.log`).
  * `Rv64mc.Proof.Bus.BusBalW.Defs`: rc=0, 4829 jobs (`build48.log`).
  * `Rv64mc.Table.BusP8P6f Rv64mc.Proof.Bus.TableSumcheckW Rv64mc.Proof.Bus.TableSumcheckW.Pro` (this imports every 54 module and `FromElemOptD`): rc=0, 6386 jobs (`build54.log`).
  * The only warnings in these logs are the existing module-system notes on `Proof/Field/Reverse.lean` and `ESumBlockT.lean`.
  * The groups' own builds are in `head/build_d.log`, `rows/build_final.log`, `term/build-final.log` and `mid/build_mid.log`, all rc=0.

## D1. `dot` (28) with equal lengths: `Proof/Multilinear/DotLenT`

* **What.** `specT := ∀ xs ys, HoldsT (DotOwnT.PreT) (PostL) AbortStop`, where `PostL := Dot.Post ∧ xs.length = ys.length`. The proof is `DotOwnT.total`'s; the executor splits the conjunction and the length goal closes by `hlen`, which the code's `assert_eq!` gives at both returns. `dotRust_some` turns `PostL` into `Model.dotRust xs ys = some v` with the result's limbs. `specT.own` recovers the second contract.
* **Why.** The p6e finding: in `table_sumcheck`, `dot(form_powers, values)` may receive unequal lengths. There the mirror is `none`, and `Dot.Post` gives no fact on return.
* **Pre at the call sites.** It is `DotOwnT.PreT`, unchanged. In 54 it is discharged in Lean by `Mid.tb_okF` (step 371) and `Term.te_okF` (step 432).
* **Post users.** The same two sites: `Mid.tb_okF` gets `s` and `Term.te_okF` gets `v`.

## D2. The two facts: `TableSumcheckW/Facts`

* `widths_eq`: the static widths table `d_c48_a47cc263_words` is `tableWidthsRust.map ofNat`, by `decide`.
* `widths_getD`: for an opcode below 6, the width word is `Table::width`.
* `constraints_length`: `(t.constraints cs).length = t.nConstraints` for every `TableRust` and every `cs`. It holds generally because `jumpConstraintsRust` always has 2 elements and `N_CONSTRAINTS` is 0 elsewhere, beyond the 6.

## D3. Finding: `table_sumcheck`'s `PreR` admits words that are not the mirror's naturals, so `Defs.FnT` is false

* **What.** `PreR` states the heights as `UsizesAt` (`BitVec.ofNat 64` of the naturals) and the forms' monomial indices through `FormsAt`/`TermIn`/`UsizesAt`. Both are unbounded.
* **Call-site argument (height).** Take a height `2^64`, stored as word `0`.
  * The code's `n_rounds = max` is then over words. With only this table, `n_rounds = 0`, so `sumcheck` runs 0 rounds and the row's point is `point[..0]`.
  * The mirror's `heights.foldl max 0 = 2^64` asks for `2^64` rounds.
  * The code returns (`Ok` or `Err` from the terminal check). The mirror's run differs: it reads the stream `2^64` times and fails. So the code can return `Ok` where the mirror says `none`.
* **Call-site argument (index).** Take an index `2^64`, stored as word `0`.
  * `Form::evaluate` reads column 0, a real value of the row.
  * `formEvaluateRust` reads `xs.getD (2^64) 0 = 0`.
  * The terminal differs, so the check against the claim can accept on one side and reject on the other.
* **Corrected second contract.** `FDefs.FnTB` over `PreB := PreF ∧ Bounds heights forms`, where `Bounds` requires every height and every index of every form of every table below `2^64`. `Defs.FnT` is left as it was: unproved, and now known false.
* **Who owes `Bounds`.** `walk` (42), the only caller (`sites2.py tableSumcheck`: `Verifier/Walk 284`):
  * the heights are the layout's `log_rows`, at most 30;
  * the forms are `bus.forms` built by `add_scaled` from block coordinates, with indices below the table's width (`LayoutOkI.idx`).
* The spec `TableSumcheck.spec`/`specR` stays unprovable, now for this reason as well. `Pro.specWB.spec` gives the windowed contract with the spec's footprint `TableSumcheck.Out` (`out_spec`: the sponge range and the stream-offset word lie in the transcript's 360 bytes). This is the bridge from `specW` to `specR`'s shape, as far as it is true.

## D4. 54's statement and joins: `TableSumcheckW/FDefs`

* **`Arg`.** Bundles the eight arguments. `PreA := PreR ∧ Bounds`. `PostKF := PostK ∧ TableSumcheck.Post`.
* **What every part carries.**
  * `TrF`: the transcript at `tc`, with `tc.proof = a.t.proof`.
  * `ClaimF`: the claim's limbs at `sp + 8` and `sp`, stored at instructions 94 and 121, compared at 460 and 463.
  * `RowsF := ArrayAt 48 EvaluationsAt`: the `Ok` representation itself, so `ok928` reads it directly.
* **Joins.**
  * `E29F` (pc 58): the transcript at `a.t`.
  * `S203F` (406): `afterWeights` with the point and `wts a pt`.
  * `S312F` (624) and `S481F` (962): `afterRows`.
  * `S349F` (698): checked, `termRest` at `acc`, with the spills `sp+0x80`/`0x88` (acc), `sp+0x78`/`x23` (weight), `x20` (cursor), `x21` (`n_constraints`), `x25` (opcode).
  * `S427F` (854): `termTail` at `s`, with the values at `B`, `x25`/`x26` = `s`, and `x18` the next cursor.
  * `MidOkF`.
  * Register and offset choices were read from the template (dump of instructions 312 to 449).
* **Two-sided at every branch** (the parts' reports, which I checked against the code):
  * sumcheck: `Err` gives `none` (`tableSumcheck_run`);
  * `next_scalars`: `Err` at 473 gives `none` (`rowOf`), `Ok` pushes the row;
  * unchecked: `Ok` and `some (rs, tc)` (`afterRows_run`);
  * checked: the terminal equal on both limbs gives `Ok`/`some`, otherwise `Err`/`none`;
  * every other exit is an abort (`AbortStop`).
* **Findings at the joins (agents) and how each was resolved.**
  * Term: instruction 312 is reached only with no pairs. `term_okF` takes `S312F` at `n = 0`, which is what `Rows.r0_okF` produces.
  * Term: with `tables.len() = 0` the rows' capacity is 0, and `RowsOk` gives no pointer bound. `ResultEvaluationsAt`'s `Live` needs one. Both row continuations carry `regs.x12 = 0 → RP ≤ NEXT`. Rows supplies it: the dangling 8, and `NEXT ≥ 2^28` (`Windows.next_ge`); at 481 it holds vacuously.
  * Head: `vec![None; 0]`'s pointer. `sumcheck`'s `PreS` asks `Live ∨ InStatic` even when empty, and `FromElemOptW.FnT` says nothing of it.
    * New contract `FromElemOptD.FnT`: its `PostW` plus `Dang` (`n = 0 → ptr ≤ NEXT`).
    * Proof: `FromElemOptW`'s tail and `total_raw` re-run, with `loopW` reused.
    * `Table` theorem: `RuntimeP8P6f.fromElemOptionED`, with `fromElemOptionEF`'s hypotheses.
    * This is the same shape as p6e's D4 (141).
* **Pre at the call site** (walk 42, step 284; argued only, since walk is not proved):
  * `PreT` comes from walk's total proof;
  * `PreR` from walk's values: the layout's tables, heights and forms, the xi powers' split, `bus.point`, the transcript in walk's frame;
  * `Bounds` as in D3.
* **Post users.** Walk binds `Model.tableSumcheckRust`'s rows and transcript. `Post` gives exactly those, and the `Err` tag exactly where the mirror fails.

## D5. 48: the corrected statement only: `Proof/Bus/BusBalW/Defs`

* **What.** `FnTB := ∀ l bc t, HoldsT (BusBalT.PreT ∧ VerifyBusBalance.PreR ∧ BcBound l bc) (BusBalT.PostT ∧ Post) BusBalT.Out AbortStop`, with `specWB` and `ofTB`. `BcBound` is `bc.len < 2^64` together with `IdxBound` for the push, pull and count blocks (every coordinate monomial index below `2^64`).
* **Why `bc.len`.** This is the coordinator's review finding: `BytecodeAt.len` is unbounded, a ghost `bc'` with `bc'.len = bc.len + 2^64` makes the code write `Ok` while the mirror fails, and 161's `EvalData.len` needs the bound.
* **Why the indices** (my addition, the D3 argument applied to 48). `Model.sideStepRust` evaluates `formEvaluateRust blockForm padding`. `blockForm` is built from the block coordinates (`BusBlockAt`'s `FormsAt`, unbounded indices), and the code (`form_Evaluate` callee) reads column `k mod 2^64`.
* **Status.** Stated, not proved. `walk` owes `BcBound`. When 48 is proved, `EvalData`'s other conjuncts at site 344 are to be discharged there.

## One-directional posts

None. `FnTB`'s post is `TableSumcheck.Post` (a match on the mirror). `DotLenT.PostL` adds an equality to `Dot.Post`, whose `∀ v, some v → result` form is the allowed one for a plain value. `FromElemOptD` adds a fact. Nothing was added to `campaign/scope-completeness.md`.

## Not done

* **Item 3, `verify_bus_balance` (48) functionally.** Only the corrected statement (D5). The proof was not started: 54 used the batch, and 48's total proof has 60 parts.
* Two notes on item 3:
  * Correction to the brief: 48 does not call 54. `sites2.py` shows only walk calling `table_sumcheck`, so 48 depends on 152's `GkrW.FnT` and the bus leaves, not on 54.
  * If 48 needs 161's contract, merge `formal/rv64mc-safety` (`Table/BytecodeP8P3p.bytecodeEvaluateF`), as the coordinator's message allows. I did not merge, because only the statement was written.
* `walk` owes 54's `Bounds` and 48's `BcBound`. I did not add them to `notes/walk-obligations.md`, which is not on this branch; the coordinator should add them at the merge.

## Where to look hardest

* `FDefs.S349F`/`S427F`'s registers and spills against instructions 330 to 449, and `termTail`'s `acc.1 + w * (s + v)` against the code's xor-of-limbs and `E::mul(weight, s + v)` (`Term.step_limbs`/`step_code`).
* `Mid.Vals.termRest_eq`: `termRest t acc = termTail t acc s` from `termsFrom_drop`, `zip4_getElem` and `termStep`, under `t < zip4` length.
* D3's finding and `Bounds` at walk's site.
* `Term`'s two join notes in D4, and `Rows.r0_okF`'s `n = 0` with the dangling pointer.
* `FromElemOptD.tailD`'s `n = 0` branch.

## Coordinator note (review R1)

Clean. Heights are below `2^64` with no hypothesis (each is `max(log2CeilRust ≤ 64, floor)`), not "at most 30" as claimed. The height counterexample fails in the Model because the stream is live memory, shorter than `2^64` reads. `sites2.py` takes link names (`tableSumcheck`). What `walk` owes is in `notes/walk-obligations.md`.
