# Defence: wave 8, track P13b (verify_keccak's openings fresh)

Worktree `/home/devops/leanEthereum/leanVM-t10`, branch `formal/rv64mc-partial-p13b`. Base `be814aea5`. Head `a7f5580a0` (one commit: `feat(formal): rv64mc verify_keccak's openings fresh (VerifyKeccakFr, Table/KeccakP8P13b) (wave 8 track P13b)`). Diff range `be814aea5..a7f5580a0`. Paths are relative to `formal/rv64mc/`; logs `b0.log` to `b3.log` are in this directory.

I wrote `VerifyKeccakFr/Defs.lean` (the contract and the joins) first, then three forked workers wrote parts against it in parallel: E (`Ent`, `Mid`, `LayLoop`, `LayOpen`), L1 (`Outs`, `InpSc`, `InpNs`), L2 (`InpTA`, `InpTD`). I wrote `InpTC`, `InpTE`, `VerifyKeccakFr.lean` (compositions, `totalS`, `fnFr_of`, `totalFr`) and `Table/KeccakP8P13b.lean`, and reviewed the workers' files.

## Claims common to the item

* **No existing Lean file changed.** New: `Rv64mc/Proof/Keccak/VerifyKeccakFr.lean`, `Rv64mc/Proof/Keccak/VerifyKeccakFr/{Defs,Ent,Mid,LayLoop,LayOpen,Outs,InpSc,InpNs,InpTA,InpTD,InpTC,InpTE}.lean`, `Rv64mc/Table/KeccakP8P13b.lean` (about 2600 lines). Changed: `README.md` (Proof bullet, Table list), `notes/status.md` (row 60's "where" column), `notes/walk-obligations.md` (one bullet). No trusted statement, existing spec or contract, `Core/` or `Tactic/` file changed.
* **No forbidden constructs, no heartbeat raise**: `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|count_heartbeats\|maxHeartbeats"` over the new files prints nothing.
* **Style**: a Python scan (characters) finds no line over 120, no U+2013/U+2014; every file has a module docstring; every theorem of every new file is pinned by `#guard_msgs in #print axioms` (34 pins). `Table` theorem `KeccakP8P13b.verifyKeccakFr`: `[propext, Classical.choice, Quot.sound]`.
* **Evidence** (from `formal/rv64mc`, `LEAN_SLOTS=16 LEAN_SLOT_NOSCOPE=1 LEAN_SLOT_MIN_FREE=24`):
  * `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Keccak.VerifyKeccakFr > b1.log; echo rc=$?` gives `rc=0`, `Build completed successfully (5305 jobs).` (all twelve `VerifyKeccakFr` modules built).
  * After the last edits: `... lake build Rv64mc.Table.KeccakP8P13b Rv64mc.Proof.Keccak.VerifyKeccakFr > b3.log` gives `rc=0`, `Build completed successfully (6390 jobs).`; `grep -iE "error|warning" b3.log` shows only the pre-existing module-system notes of `Proof/Field/Reverse.lean` and `ESumBlockT.lean`.
  * `lean-check.sh` of each new file: 3.4 to 8.4 s, peak 4.3 to 4.7 GB.

## D1. The contract (`VerifyKeccakFr/Defs.lean`)

* **What.** `FnFr env p i need := ∀ t inst output, HoldsT env p i need (PreF env t inst output) (PostFr env t inst output) Out AbortStop`, where `PreF` and `Out` are `VerifyKeccakW`'s and `PostFr = PostF ∧ FreshPost`. The new post conjunct, exactly:

  ```lean
  def FrV (env : Env) (m M : MachineState) (c q : Word) : Prop :=
    c = 0#64 ∨ env.Fresh m M q (Layouts.E.byteSize * c.toNat)
  def FreshAt (env : Env) (m m' : MachineState) (a : Word) : Prop :=
    FrV env m m' (vecCap m' a) (vecPtr m' a)
  def FreshPost (env : Env) (t : Model.TState) (inst output : List E) (regs : Reg → Word) (m : MachineState)
      (_r' : Reg → Word) (m' : MachineState) : Prop :=
    match (Model.verifyKeccakRust (shOf regs) inst output).run t with
    | some (o, _) =>
      FreshAt env m m' (regs .x10 + BitVec.ofNat 64 Layouts.KeccakOpenings.inputs) ∧
        FreshAt env m m' (regs .x10 + BitVec.ofNat 64 (Layouts.KeccakOpenings.inputs + 24)) ∧
        ∀ pw, o.outputs = some pw → FreshAt env m m' (regs .x10 + BitVec.ofNat 64 Layouts.KeccakOpenings.outputs)
    | none => True
  ```
* **Why this form.** Model-guarded like `VerifyKeccak.Post` and at `OpeningsAt`'s offsets, so `walk` reads it beside `OpeningsAt` (`VecAt.ptr_eq`/`cap_eq` identify `vecPtr`/`vecCap` with `LiveVecAt`'s `ptr`, `cap`). `cap = 0 ∨ Fresh` mirrors `Multilinear.FreshVecE` (the callees' freshness): an empty buffer needs no separation, and at `walk` the capacities are not `0` (`len ≤ cap`, lengths `log_steps + 6` and `64`). Freshness of `16 cap` bytes (not `16 len`) is the stronger statement and what `concat` and `next_scalars` give. The `none` branch is `True`: the result holds `Err` there (the first contract's `Post`), and no buffer is returned.
* **Claims.** Non-vacuous: `PreF` is `FnT`'s, satisfiable at `walk` (owed as before); the `some` branch is a real memory statement at the return.

## D2. Why the existing proofs could not be reused as they are

No existing post bounds the openings' pointers from below (`LiveVecAt`/`VecT`/`ResOk` give `Live` and windows only), so freshness had to be carried from the allocating calls to the return, through new joins. The parts are CPS lemmas whose `Err` exits call the epilogue's continuation `hfin : ∀ R M, FInvW … → Total` with nothing more than `FInvW`; a continuation demanding the new post cannot be built from `FInvW` alone (where the run returns openings, an `Err` exit's `FInvW` is derived ex falso and says nothing about the result's words). So every part with an `Err` exit had to be re-run, not only the allocating ones (the brief's "re-run the parts that allocate them" was not enough).

## D3. The split on the mirror's run (`VerifyKeccakFr.lean`)

* `fnFr_of`: unfolds `HoldsT` and splits on `(Model.verifyKeccakRust (shOf regs) inst output).run t = none` at the entry's registers (the same `regs` `Pre` and `Post` are applied to, `Holds.pre`/`Holds.post`). `none`: `VerifyKeccakW.total`'s `FnT`, its post continued with `FreshPost` as `True` (`rw [hr]; trivial`). `some`: `totalS`.
* `totalS : HoldsT … (PreF ∧ RunSome) PostFr …`: `VerifyKeccakW.total`'s prologue verbatim (`hpre_42` is the new `RunSome`; the old `hpre_42`, `hpre_43` become `hpre_43`, `hpre_44`), then `entS`, `midS`, `layS`, `inpS` and `ret_okS` (`ret_okW` with `FInvS = FInvW ∧ FreshPost`).
* **Early parts (worker E)**: `entAS`, `entS`, `nsS`, `midS`, `p264S`, `ly_loopS`, `o371S`, `o386S`, `o415S`: each the `W` original's statement with `hfin` replaced in place by `(hsome : RunSome regs t inst output)`, joins unchanged; each `Err` exit `absurd <the run = none fact the original passed to post_none / the error lemma> hsome`. Proofs otherwise verbatim. Parts without `hfin` (`Ent.p81W`, `p103W`, `paW`, `wlW`, `pkW`, `pdW`, `lyW`, `p326W`, `p370W`) are reused.
* **Late parts**: joins `I441F`, `J480F`, `J488F`, `I512F`, `TBF`, `TOkF`, `T558F` (each the `W` join `∧` the freshness of what was allocated since the outputs' `concat`):
  * `XO env top m M x := x = -1 ∨ FrV env m M x M[sp+0x150]` (outputs' capacity in `s0`, pointer at `sp + 0x150`, labels 441 to 488); `XO2` the same with the capacity at `sp + 0x38` (from 512); `XS` (`s3 = -1 ∨ FrV s3 s4`, at 512) then `FrV s3 s4` (573, 543, 558); `T558F` adds `FrV M[a0] M[a0 + 8]` (the inputs' point, `concat` into the result).
  * `o428F` (L1): `concat`'s `FreshVecE` via `frV_of_fresh`. `i441F`, `i480F` (L1): `XO` kept (`s0` restored, the word within `Lo`, `FrV.mono`). `i488F` (L1): `XO2` from `XO` (`s0` stored at `sp + 0x38`), `XS` from `nssKF` (`Inp.nssK` with `next_scalars`' `FreshVecE` kept, `NssKQF`). `pAF`, `pDF` (L2): `XS` resolved to `FrV` where `s3` is not the niche (`muW_ne`), kept with `FrV.mono`. `pCF` (me): `frV_of_freshVecC` from `concat`'s `FreshVecE`. `p558F` (me): the eight stores put `s3`, `s4` at `+ 24`, `+ 32` and `M[sp+0x38]`, `M[sp+0x150]` at `+ 48`, `+ 56` and keep `+ 0`, `+ 8` (`st8_at`, `st8_out`); for committed outputs `OutsAt2` gives `M[sp+0x38] = M[sp+0x148]`, not the niche (`muW_ne`), resolving `XO2`.
  * Every lower bound is `NEXT m ≤ NEXT (call entry)` from `BaseM`'s frame, every upper bound kept by `NEXT` growing (`HeapKept`, `FrV.mono`).

## Pre conjuncts at the call site

`python3 campaign/scripts/sites2.py verifyKeccak`: one site, `Verifier/Walk 540` (`a0 = sp + 0x2c0`, `a1 = sp + 0x98`, `a2` loaded from `sp + 0x2b0`, …). `FnFr`'s precondition is `FnT`'s `PreF` exactly; nothing new is owed. The discharge is `walk-obligations.md`'s existing `verify_keccak` bullet (`depth ≤ 12` from `sp + 0x2b8`, `instance`/`output` `Live` with their values, `output` 25 long, both slots in `walk`'s frame) and `PreT` as `WalkT/S6` discharges it.

## Post users

* `PostF`: as before (`WalkC/S6Call`'s `hvkF`).
* `FreshPost`: `walk`'s `S7` from label 559 (P11's F4): the inputs' point and slices (read by `ring_switch`), the outputs' point (moved into the `QKECCAK` column claim) apart from the column claims' buffer `[q, q + 48 cap)`, which is live at 60's entry (`Env.Fresh.disjoint`), so the outputs' claim written into its spare capacity does not touch them. Recorded in `notes/walk-obligations.md` (Functional, the new `verify_keccak` bullet). `FnFr` replaces `VerifyKeccakW.FnT` in `S6Call`'s `and_both` with `BoolB2b5.verifyKeccakW` unchanged (same precondition, `Out`, `AbortStop`).

**One-directional: none.** `FreshPost` is a property of the result where the run returns openings; the two-sided `Post` is kept whole.

## Not done

* Nothing of the item. Not in scope: the other half of F4 (`F524` with a `Sep5`-like separation of the claims' buffer at `I524`, `walk`'s), and moving `WalkC/S6Call` to `FnFr` (P11's branch, not on this base).
* No no-abort combination was written: `walk` combines `BoolB2b5.verifyKeccakW` with the functional contract by `HoldsT.and_both` at the call already (`WalkC/S6Call`), and `FnFr` drops in there.

## Where to look hardest

1. `Defs.FreshPost`'s offsets against `VerifyKeccak.OpeningsAt` and `p558F`'s stores (`+ 24`/`+ 32` the slices' capacity and pointer, `+ 48`/`+ 56` the outputs').
2. `fnFr_of`: the split is on the same `regs` that `PreF`/`PostFr` see (the entry's, `Holds.pre`).
3. `totalS`'s `hpre_42` (the new `RunSome` conjunct) and the shifted `hpre_43`, `hpre_44` (window facts) passed where `VerifyKeccakW.total` passes `hpre_42`, `hpre_43`.
4. The worker E copies: each `Err` exit closed by `absurd` of the run-none fact the original handed to `post_none` or to the error lemma, and nothing else changed (statements: `hfin` to `hsome` only).
5. `InpNs.nssKF`: the slices' `FrV` taken relative to `next_scalars`' entry memory, then lowered to the entry `m` (`frV_lowerNsF`).

## Coordinator note (review R1)

Clean. `i480F` and `pCF` are re-run only to carry freshness (no `Err` exit). The Table file peaks at 5.0 GB. Duplicated helpers (`xo2_keepF`/`xo2_keepD`, `xo_keepScF`/`xo_keepNsF`, `frV_lowerNsF`) could become one `XO.mono` and one `FrV.lower`. `walk`'s S7 should import `VerifyKeccakFr.Defs`, not copy it.
