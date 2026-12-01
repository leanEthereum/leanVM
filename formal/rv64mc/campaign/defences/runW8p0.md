# Defence: wave 8, track P0 (infrastructure for the hybrid route)

Worktree `/home/devops/leanEthereum/leanVM-t1`, branch `formal/rv64mc-partial-p0`. Base `328df523c` (briefs on top of `95018714d`). Head `bff4ac1c6`. Commits:

* `cc9e374e1` feat(formal): hybrid-route bridges (`Total/ToContractStop.lean`, `Core/HoldsOfHoldsTStop.lean`, `Table/RuntimeP8P0.lean`)
* `8f3b04fe1` feat(formal): `MainSpecW` and the end theorems (`Final/MainSpecW.lean`, `Final/StartW.lean`, `Final/HeadlineW.lean`)
* `bff4ac1c6` feat(formal): `powers` and `eq_above` windowed contracts at the image (`Proof/Bridge/PowersW.lean`, `Proof/Bridge/EqAboveW.lean`, `Table/FieldP8P0.lean`, `Table/MultilinearP8P0.lean`), README, `notes/status.md`

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* No existing Lean file changed: `git diff 95018714d --name-status -- formal/rv64mc/Rv64mc | grep -v '^A'` prints nothing. Outside `Rv64mc/`, only `README.md` (four bullets extended) and `notes/status.md` (rows 53 and 101) changed. No trusted statement (`MainSpec`, `MainSpecB`, `MainSpecT`, `Holds`, `HoldsT`, `EndStatement.lean`, `Final/*`) was touched.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, and no `maxHeartbeats`. Every theorem below carries `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`, so a passing build is the axiom audit.
* Evidence (the last build after the final edit), from `formal/rv64mc`:
  `campaign/scripts/lean-slot.sh --timeout 3000 lake build Rv64mc.Total.ToContractStop Rv64mc.Core.HoldsOfHoldsTStop Rv64mc.Final.MainSpecW Rv64mc.Final.StartW Rv64mc.Final.HeadlineW Rv64mc.Proof.Bridge.PowersW Rv64mc.Proof.Bridge.EqAboveW Rv64mc.Table.FieldP8P0 Rv64mc.Table.MultilinearP8P0 Rv64mc.Table.RuntimeP8P0` gives `Build completed successfully (6974 jobs)`. The only warnings are from modules that were already there (`Proof/Field/Reverse.lean`, `Proof/Field/ESumBlockT.lean`, "designed for use with the module system"). None comes from the new modules. No line is over 120 columns, and there are no en-dashes or em-dashes.

## 1. Bridge lemmas

### 1a. `HoldsT.holds` with a stop set (`HoldsT.holds_stop_code`, `holds_abort_code`, `holds_abort`)

* **What**:
  * `Lprog.Total.safeN_append_stop` and `Lprog.Isa.TContract.contract_stop` (`Total/ToContractStop.lean`, generic, written against `lprog` alone). These are `TContract.contract` with the "no stopping state" hypothesis replaced: every accepting state with a nonempty stack in `Stop` must be `SafeN` in the partial context `c'`, under any caller's stack.
  * `sp1_halt_safe` (`Core/HoldsOfHoldsTStop.lean`): a `stmtCtx`-accepting state (an `Lext` with `t0 = 0`) with `a0 ≠ 0` is `SafeN` under `sp1Ctx` for every `G`, budget and `Q`, under any stack below its top frame. It does not accept (`sp1Ctx.accept` asks `a0 = 0`). Its `ECALL` traps (`sp1Ecall_halt`), and it never goes `wrong` (`sp1Ctx_ext_ne_wrong`).
  * `HoldsT.holds_stop_code (h : HoldsT env p f need Pre Post Out Stop) (hs : ∀ regs m r' m', Pre regs m → Stop regs m r' m' → r' .x10 ≠ 0) : HoldsW env p f need Pre Post Out`. `holds_abort_code` is the `AbortStop` instance. `holds_abort` is the same without the code map, i.e. `HoldsT.holds`'s statement at `AbortStop`.
* **What the partial contract says of a run that halts inside the call**: nothing. That halt is SP1's halt with `a0 ≠ 0`, which is a trap and not an acceptance, so it is safe for every continuation `Q`. This is exactly how `Holds` and `rv64_sound` treat halts. Under `sp1Ctx`, only an accepting state (`t0 = 0 ∧ a0 = 0`) must satisfy `Q`; at the end, `Start.ok` makes `Q` the `Verdict`. A total contract cannot stop in an accepting `sp1Ctx` state, because its stops have `a0 ≠ 0`. A stop that could have `a0 = 0` is rejected by `hs`. I did not weaken it.
* **Why**: `HoldsT.holds` needs the stop set empty, and nearly every verifier function's total contract has `Stop := AbortStop`. I rejected the alternative of proving the stops safe in `sp1Ctx` per function: the fact is generic.
* **Claims**: `holds_stop_code`'s pre and post are exactly `Holds.pre` with `Pre ∧ Windows env (regs .x2) m`, and `Holds.post` with `Post ∧ m'.code = m.code`. The `Out` is unchanged.

### 1b. The code map kept (`HoldsW`, `Windows.after_frame`)

* **What**: `abbrev HoldsW env p i need Pre Post Out := Holds env p i need (fun regs m => Pre regs m ∧ Windows env (regs .x2) m) (fun regs m r' m' => Post regs m r' m' ∧ m'.code = m.code) Out`. `Windows.after_frame (h : Windows env top m) (hc : m'.code = m.code) (hf : env.Frame top' out m m') : Windows env top m'` gives the caller its `Windows` back after a call: `Windows.after` with the callee frame's `NEXT` growth.
* **Why `abbrev`**: `lsym … using [h.contract]` and `Holds.call` see a plain `Holds`.
* **Rejected**: a lemma `Holds.code` saying that every windows-free partial contract keeps the code map. `MachineState.code` is a separate field that `setMem` never writes. However, `sp1Ctx`'s `ECALL` steps return the state `sp1Ecall` builds, so the proof would go through every accelerator's `execSp1Accel`. It is not needed: every function now has a total contract, so a windows-free partial contract gets the code map through 1c (`holds_and_out`).

### 1c. Conjunction (`HoldsT.holds_and`, `HoldsT.of_holds_out`, `HoldsT.holds_and_out`)

* **What**:
  * `holds_and (ht : HoldsT … Pre Post Out Stop) (hp : Holds … Pre' Post' Out') (hs) : HoldsW … (Pre ∧ Pre') (Post ∧ Post') Out` is `(ht.of_holds hp).holds_stop_code`.
  * `of_holds_out` is `HoldsT.of_holds` with the partial contract's memory frame `Out'`: the same `and_contract` proof, but the post mapping takes `hf'` from the partial side.
  * `holds_and_out` is `holds_and` with `Out'`.
* **Why two**: a safety-only total contract often has `Out := True` (the coarsest frame), and then the precise frame is the partial one's.
* **Check on real callees**:
  * (a) and (b) on `powers` 53 and `eq_above` 101 (item 4).
  * (c) on `Input::word` at the image: `Table/RuntimeP8P0.inputWordW` gives `HoldsW env (liftProg fns) Idx.VerifierRv64.Input.Word Needs… (WordPreT ∧ WordPre) (True ∧ WordPost) WordOut`. It comes from `HoldsTOfHoldsUse.inputWord_safe` (post `True`, `Out` `True`, `Stop` `WordStop`, which has `a0 = 2`) and `Table.Runtime.inputWord` (the partial contract). The functional post and the precise frame both survive.
* **Also**: `Holds.mono` (stronger pre, weaker post, larger `Out`), `Env.Frame.mono_out`, and `Holds.windowed`: a windows-free contract gives its windowed-precondition form. So every class-A theorem and class-C spec still serves under `Windows`, but without the code map in the post (see 1b).

## 2. `MainSpecW`

* **What**: `Final/MainSpecW.lean`: `MainSpecW env p i need := ∀ words, Holds env p i need (fun regs m => MainPre env words regs m ∧ Windows env (regs .x2) m) (MainPost words)`. `MainSpec.mainSpecW : MainSpec … → MainSpecW …` follows by `Holds.windowed`.
* **Why no code map in `main`'s post**: nothing calls `main` but `_start`, which halts after.
* **Why no input length bound (`words.length < maxInputWords`)**: `rv64_sound_w` must conclude `Sound image`, which covers every loaded input (up to `inputCapacity`). A bound would leave long inputs out, and those are not otherwise covered. The bound also buys nothing for the campaign: `grep -rln maxInputWords Rv64mc/Proof Rv64mc/Total` is empty, so no total contract of a callee assumes it, and `MainSpecTProof` proves `main`'s total contract for every input. Note that the headlines alone (`SafeVerdict`, `BoolVerdict`) only use `Sound` at inputs under `maxInputWords`. So if a future proof needs the bound, a bounded `MainSpecW'` would still give `rv64_safeVerdict_w` and `rv64_boolVerdict_w`, though not `rv64_sound_w`.

## 3. The end theorems

* **What**:
  * `Final/StartW.lean`: `Start.okW` is `Start.ok` over `MainSpecW`, with an extra `hwin : Windows env stackTop m`. The proof is the same `lsym` run, plus the `Windows` conjunct at `sp = stackTop` closed by `hwin`. `sound_of_main_w` is `sound_of_main` plus `henv` and `hcode`, `halts_of_main_with`'s facts about where the windows lie. From them it builds `Windows env stackTop s` at the loaded state exactly as `halts_of_main_with` does.
  * `Final/HeadlineW.lean`:
    * `rv64_sound_w : MainSpecW env (liftProg Gen.fns) Gen.Start.link.main.idx need → AllDecode image ∧ Sound image`. Its hypotheses are discharged as in `rv64_sound`, with `env_windows` and `code_between` from `EndT`.
    * `rv64_safeVerdict_w (hmain : MainSpecW …) : SafeVerdict image` is `safeVerdict_of (rv64_sound_w hmain).2 rv64_haltsSafely_image`.
    * `rv64_boolVerdict_w (hmain : MainSpecW …) (hmainB : MainSpecB …) : BoolVerdict image` is `rv64_boolVerdict`'s proof with `rv64_sound_w`.
* **Claims**: the conclusions are literally `SafeVerdict image` and `BoolVerdict image`. `Final/Start.lean` was enough for this; I did not need more of `_start`.
* **Design note for the coordinator**: these sit beside `rv64_sound` and `rv64_safeVerdict`. The README names them in the `Final/` bullet. I did not change `EndStatement.lean`'s docstring or the README's opening sentence, which still name `MainSpec` as the one hypothesis: per the scoping report, that wording is the user's decision.

## 4. `powers` (53) and `eq_above` (101) to class A, windowed

* **What**:
  * `Proof/Bridge/PowersW.lean`: `specW env p i need := HoldsW env p i need (PowersT.PreT env) (Spec.Field.Powers.Post env) (Spec.Whir.SretOut Layouts.Vec.byteSize)`. `ofT : PowersT.SpecT … → specW …` is `holds_abort_code`, then the post projected from `PostT` to `Powers.Post` (`Holds.mono`).
  * `Proof/Bridge/EqAboveW.lean`: `specW := ∀ pt, HoldsW env p i need (EqAboveT.PreT env pt) (EqAbove.Post pt)`. `ofT` is `holds_abort_code` pointwise.
  * Table: `Table/FieldP8P0.powersW` (hypotheses `hnext`, `hend`, `FieldT.ClmulTable env`, all environment facts that `Final/EnvFacts.lean` discharges at `Rv64mc.env`). `Table/MultilinearP8P0.eqAboveW` (same three).
* **Why the total precondition, not the partial `Pre`**:
  * `powers`: `PreT` adds the sret slot in a window and 8-byte aligned. Alignment does not follow from `Powers.Pre ∧ Windows`.
  * `eq_above`: `PreT` has `OwnSlice` in place of `Live`. That is the corrected contract: `Live` is unsatisfiable at the call sites that pass stack slices (scope 1.3, `dot` row), and the alignment is again not derivable.
  * So these are second contracts beside `Powers.spec` and `EqAbove.spec`. The old specs are untouched.
* **Pre conjuncts at the call sites** (`python3 campaign/scripts/sites2.py powers`, `sites2.py eqAbove`):
  * `powers` is called at `VerifyStackedOpening` 70 (`a0 = sp + 0`), `Walk` 251 (`a0 = sp + 0x3b0`) and `VerifyWhirVerifyStackedOpeningClosure1` 342 (`a0 = sp + 0x240`). `Owned` (`Powers.Pre`), `InWin` and alignment of the sret slot: these are a slot in the caller's frame. They are the same facts the callers' total proofs already discharge for `PowersT.SpecT` through `HoldsT.call`. `InWin` follows from `Windows.stack`, alignment from the 16-aligned `sp` plus a multiple of 16. `Windows` at the callee's `sp` comes from the caller's `Windows` by `Windows.callee`.
  * `eq_above` is called at `VerifyBusBalance` 540 and 592 (point `a2 = x21`, `x20`, a vector's elements) and `StackWeight/Evaluate` 55 (its argument). `SliceArgs` and `OwnSlice` are discharged there by the callers' total proofs today (`EqAboveT`'s docstring names both callers).
* **Post conjuncts and their users**:
  * `Powers.Post` (`FreshVecE` of `Model.powersM`) is for the callers' functional proofs (`walk`, `verify_stacked_opening` and its closure, all C/D). `EqAbove.Post` (the result limbs) is for `StackWeight::evaluate` (A, but stated over the windows-free `EqAbove.spec`) and `verify_bus_balance` (D).
  * The code-map conjunct is what every windowed caller uses to get `Windows` back after the call (`Windows.after_frame`).
* **Ledger**: `notes/status.md` rows 53 and 101 are now A (`Table/FieldP8P0 powersW`, `Table/MultilinearP8P0 eqAboveW`, remaining "env; clmul table"). I left the summary counts to the merge. Row 99 (`StackWeight::evaluate`) still names `eq_above (101)`: its Table theorem takes the windows-free `EqAbove.spec`, which `eqAboveW` does not give. Removing that hypothesis takes a windowed re-proof of `StackWeight::evaluate` against `EqAboveW.specW`.

## Recipe for later tracks: a windowed partial contract that uses total callees

1. **State** `specW := ∀ ghosts, HoldsW env p i need PreW PostW Out`, in a new module `Proof/Bridge/<F>W.lean` or beside the function's new proof.
   * Take `PreW` as the total contract's `PreT` (it already has the window and alignment facts), or the partial `Pre` plus exactly the window and alignment facts the callees' `PreT`s need.
   * `PostW` is the functional post. Keep `Out` as small as the partial spec's.
2. **If the total contract already carries the functional post** (`PowersT`, `EqAboveT`, `ESquareT`, `PolyEvalT`, `KInvT`, `SelectorPointT`, …), `ofT := h.holds_abort_code` (or `holds_stop_code` for another stop whose `a0 ≠ 0`), plus `Holds.mono` to project the post. You are done: add the `Table` theorem.
3. **If a partial functional proof exists (class A, windows-free) and a total one too**, `HoldsT.holds_and_out ht hp hs` gives `HoldsW (PreT ∧ Pre) (PostT ∧ Post) Out'` with the partial frame (`holds_and` for the total frame).
4. **Otherwise prove the partial `HoldsW` with `rv_sym` / `lsym`**, the way the partial proofs are written, taking each callee as a `HoldsW` hypothesis built from 2 or 3. At each call:
   * close the callee's `Windows env (sp') m` by `Windows.callee` from your own entry `Windows`, after `Windows.after_frame` for every earlier call (its code-map post and frame) and `Windows.after` for your own stores (`(m.setMem a v).code = m.code` is `rfl`);
   * close the callee's `PreT` conjuncts with the facts its total call site uses (reuse the total proof's cut-point invariants and keep lemmas, which mention `Windows` and `InWin` and now apply directly);
   * at your return, close `m'.code = m.code` by chaining the callees' code posts.
5. **Table**: `theorem fW … : FW.specW env (liftProg fns) Idx.<F> Needs.<F> := FW.ofT (<total Table theorem>)` (or the symbolic proof's `ok`), with `#guard_msgs in #print axioms`, a status row and README entries.
6. **At `main`**: `MainSpecW` takes `Holds`, not `HoldsW`. A `HoldsW` proof of `main` gives it by `Holds.mono` (drop the code post), and `rv64_safeVerdict_w` closes.

## Not done

Nothing from the list. Left open by design:

* (1b) `Holds.code` for windows-free contracts. The obstacle is `sp1Ecall`'s accelerators. 1c makes it unnecessary.
* The README opening and `EndStatement.lean`'s docstring still name `MainSpec` (a user decision).

## Where to look hardest

* `Isa.TContract.contract_stop`'s `hstop` quantifies over `rest` and states `SafeN` at `fr :: (st ++ rest)`. Check that `safeN_append_stop`'s `done` case at a nonempty stack really is `s.append rest` (it is definitional: `(fr :: st) ++ rest = fr :: (st ++ rest)`).
* `sp1_halt_safe` uses `stmtCtx`'s acceptance (`t0 = 0`) and `a0 ≠ 0`. A stop set with `a0 = 0` would be unsound to admit, and `hs` forbids it.
* `holds_stop_code` maps `he.2 ▸ hw` (`Windows` at `regs .x2`, to `top`), as `HoldsT.holds` does.
* `Start.okW`'s `Windows` goal is at the `sp` that `lsym` computes (`3 <<< 30 - 16`), closed by `exact hwin` up to defeq with `stackTop`.

## Coordinator note (merge)

Review R1-3: recipe step 4 also needs `NEXT` not to decrease across your own stores for `Windows.after`. R1-1: `Windows.after_frame` is now pinned (`[propext, Quot.sound]`).
