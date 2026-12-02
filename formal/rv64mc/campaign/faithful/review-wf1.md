# Review of wave F1 (`formal/rv64mc-faithful-wf1`, `51668e0ce..0234db543`)

Reviewer's round 1. Scope: the F1 commits only (`ed4b1d0c9`, `88747d58a`, `6ef454231`, `2768d7a34`, `0ac89c6a0`, `0fce2b8c8`, `3e1d94ccf`, `99bfa3e09`, `472eb914e`, `5a30dbf0a`, `8bcdffeba`, `0234db543`); the merges `3b546d673`, `f93496115` skipped. Nothing in the worktree was edited.

## Verdict

**The proofs are sound and the seven statements are faithful and two-sided. Not clean yet: one major finding on `ESliceH` (R1-1), which is an interface decision for the lead, and ten nits.** No critical finding.

## What I checked, and how

- **Rebuild from HEAD.** The worktree is not at HEAD (see R1-11), so I exported HEAD's `ProofF/Field`, `ProofF/Multilinear`, `ProofF/Shared` with `git archive` into the scratch directory and elaborated the 14 F1 modules in dependency order into a scratch lib (`lean -o`, the lakefile's options, `warningAsError`), against the worktree's oleans for everything outside F1. All 14: rc 0, empty output (no warning). The seven `#guard_msgs` axiom pins therefore pass at HEAD.
- **Axioms.** `#print axioms` on the seven `total`, and on `keepAbove`, `total_upd`, `stackW_sub`, `getMem_data`, `eMul_eq_halves'`, `hi128_clmul_shr63`, `eSquare_fst`, `eSquare_snd`: only `propext`, `Classical.choice`, `Quot.sound` (or fewer).
- **Hygiene.** No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the F1 modules. `IndexMleBlocks.lean` uses `decide +kernel` five times on closed terms (allowed, no extra axiom). No line over 120 characters in the F1 Lean and Python files (counted in characters). No dash in them or in the defence. No measurement in a comment.
- **Image theorems' hypotheses.** Each `total_image` takes only `hd` (`(0xa0000348, 0x8888888888888888) ∈ env.data`), for `E::pow` also `hd'` (`(0xa00003e0, 0xaaaaaaaaaaaaaaaa)`), for `dot` and `eq_eval` also `AbortsH … AssertFailedUsizeUsize 0`, and `need` at least the function's `GenF.Needs` value (160, 240, 288, 272, 288, 272, 304: all match `GenF/Needs.lean`). I read both data words out of `out/genF.elf`: they are there. `AbortsH` at need 0 is the right strength: in the image `assert_failed::<usize, usize>` is three moves and a call to `assert_failed_inner`, which calls `panic_fmt`, which calls `halt`; none has a frame.
- **Fidelity.** Read `crates/verifier/src/field.rs` and `multilinear.rs` against `Model.clmul`, `reduce`, `eMul`, `eSquare`, `ePowLoop`, `polyEvalRust`, `dotRust`, `eqEvalRust`, `indexMleRust`: each mirrors the Rust's operation order. The legacy posts reused (`Clmul.Post`, `EMul.Post`, `PolyEval.Post`, `IndexMle.Post`) are Env-free.
- **`EPowC`'s argument order.** Disassembled `out/genF.elf`: `E::pow` at `8000e45c` tests `a2` for zero, then `s0 := a2`, `s2 := a1`, `s4 := a0`. `self` is in `a0`, `a1`, the exponent in `a2`, as `EPowPost` says.
- **Two-sidedness.** `DotPost`, `EqEvalPost` are `∃ v, Model = some v ∧ …`; `DotStop`, `EqEvalStop` are `a0 = 2 ∧ Model = none`, in the form of `WFcommon` R1-4. In the image `dot` branches to the panic on `bne a1, a3` only; `Dot.total` derives `Model.dotRust = none` from that branch and `xs.length = ys.length` from the other, using `EListAt`'s bound (both lengths below `2^60`). The other five Models are `Option`-free.
- **Can `poly_eval` and `index_mle` panic?** No. The Rust has no bounds check or assertion in either (iterator folds), and the image theorems prove `HoldsTH` with the default stop `False`, so the machine code reaches no halting `ECALL` under `Pre`.
- **The `clmul` probe.** `total_upd` takes a proof of `R r = v`; at pc 50 it is `getMem_data hd` under `env.Static` of the current memory, at 314 `reverse_net` with `simp only [swapBits, bswap]`, at 418 `simp only [Model.clmulLow, classMask_*]; ac_rfl`. Each naming is proved where it is used; none is assumed.
- **Block lemmas.** `reduce_eq_reduce64` is `rfl`; `hi128_clmul_shr63` follows from `Model.clmul`'s `>>> 1`; `eMul_eq_halves` and `'` are `simp only` rewrites of `Model.eMul`. `EPowBlocks` and `IndexMleBlocks` are closed `BitVec 64` identities proved bit by bit. All are statements about the Model only, with no hypothesis.
- **Heartbeats.** Measured with `#count_heartbeats in` under `Elab.async false` in scratch copies: `EPow.total` 383,336 (defence 384,343; limit 600,000, 1.57 times), `IndexMle.body` 199,802 (defence 200,457; limit 300,000, 1.50 times). Both carry the reason on the next line. `IndexMle.body` is within 0.1% of the default limit, so its raise is needed.
- **Fuzz logs.** `run_capture_f1_9203.log`'s summary line is as the defence quotes it; `run_capture_f1_mutation_9202.log` likewise. I re-ran the unit fuzzer (below).

## Findings

### R1-1 (major): `ESliceH` asks alignment of an empty slice, which `EVecAtH` cannot give

`Shared/Contracts/Multilinear.lean`:

```lean
def ESliceH (env : EnvH) (sp ptr len : Word) (xs : List E) (m : MachineState) : Prop :=
  SliceArgs EListAt m ptr len (xs.map Model.limbs) ∧ ptr.toNat % 8 = 0 ∧
    (xs = [] ∨ (inWindow ptr (16 * xs.length) = true ∧ …))
```

`ptr.toNat % 8 = 0` is outside the `xs = [] ∨ …` disjunction. T's shared `VecAtH` (`Shared/Repr/Vec.lean`) says nothing of `ptr` when `cap = 0` (`BufH ptr 0 buf` is `buf = []`), so a caller holding `EVecAtH` of an empty, capacity-0 `Vec<E>` (what `Vec::new()` or an empty `collect` leaves, pointer `8`) cannot prove `ESliceH` for it, at any of `PolyEvalC`, `DotC`, `EqEvalC`, `IndexMleC`. The conjunct is true at every dynamic call (capture, 0 `Pre` failures), but true is not provable from the frozen representation.

The proofs do not need it: `ESliceH.al` is its only reader and is applied only at `j < xs.length`; in the image every function tests the length before its first load. The unit fuzzer's `place` only ever picks aligned pointers for an empty slice, so it never tested the weaker form either.

Whether a fixture call passes an empty slice I could not tell from the logs (the site keys say `len >0` for every `poly_eval` and `index_mle` site, and only `lengths equal` for `dot` and `eq_eval`).

Suggested fix, one of: (a) move `ptr.toNat % 8 = 0` inside the nonempty disjunct (a weaker `Pre`; `ESliceH.al` reads it from there; `field_f1.py`'s `eslice` and `field.py`'s `place` follow, with unaligned empty pointers added); or (b) the lead adds pointer alignment to `VecAtH`. (a) is local to F1 and I expect the proofs to survive it, by reading, not by a build.

### R1-2 (nit): mutation evidence is missing for four of the seven contracts

`WFcommon` section 5 asks one caught mutation per contract. Committed: `emul` and `poly_eval` (unit), `DotC` and `PolyEvalC` (capture). Not committed: `ClmulC`, `EPowC` (capture caught 0 of 1,376), `EqEvalC`, `IndexMleC`.

On the brief's question, **`EPowC` is not under-tested, but the committed logs do not show it.** The capture run is insensitive because the fixtures' `pow` calls never set a bit the dropped `>>> 60` term reads; that says the mutation is a poor one for `pow` on the fixtures, nothing about the contract. I ran `python3 -I field.py $PWD ../../../out/genF.elf <mode> 150 9102 mutate`:

| mode | caught of 150 |
| --- | --- |
| `epow` | 99 |
| `index_mle` | 60 |
| `dot` | 78 (of 129 with a Model value) |
| `eq_eval` | 60 (of 129) |
| `clmul` | 0 |

and `epow 300 4242` unmutated: 300 `ok`. So random `self` and exponents do see the mutation. `clmul` has no mutation at all: `reduce` is not on its path. Fix: commit the four unit mutation logs, and give `clmul` a mutation of its own (a class mask, or the `>> 1` of the high word).

### R1-3 (nit): `EMulC` is not in F1's capture runs

`contracts/field_f1.py`'s `ALL` has `clmul`, `epow`, `poly_eval`, `dot`, `eq_eval`, `index_mle`, no `emul`. `EMulC`'s only capture evidence is batch I's `run_capture_emul_model_903.log`: one run, 68 calls, before `capture.py` checked frames and stops. The defence's section 3 reads as if all seven were captured over the 72 runs. Fix: add batch I's `EMulC` to the 72-run command, or say so.

### R1-4 (nit): the defence names two of `PolyEvalC`'s five call sites

Section 2 gives "`PolyEvalC`'s callers `verify_bus_balance` and `keccak::verify_layer` (sites `8001ae30`, `80021990`)". `run_capture_f1_9203.log` has five: `Transcript.Sumcheck` `80013230` (5,169 calls, the most), `RingSwitch` `800174b0`, `VerifyBusBalance` `80019d34` and `8001ae30`, `Keccak.VerifyLayer` `80021990`. `Pre` held at all five, so only the text is wrong.

### R1-5 (nit): axiom pins only on `total_image`

`WFcommon` section 7 asks a pin on every theorem of a frozen contract's type. The seven `total` (type `ClmulC env p i need` and so on) and the `Shared/Lemmas` helpers have none. I printed them: all standard. Fix: add the pins, at least on `keepAbove` and `total_upd`, which other tracks will use.

### R1-6 (nit): `status.md` understates five rows

`clmul`, `E::mul`, `E::pow`, `index_mle`, `poly_eval` are `image` with `open` = `env`. By section 10 that is `closed` (only environment facts open); `image` fits `dot` and `eq_eval`, which still take `AbortsH`. The rows were also filled by the last docs commit, not by each function's commit (section 9).

### R1-7 (nit): undisclosed imports of legacy proof modules

`Clmul.lean` imports `Rv64mc.Proof.Field.U128`, `Reverse`, `ClmulLow`; `EPow.lean` imports `Rv64mc.Proof.Field.EPow`; `PolyEval.lean` imports `Rv64mc.Proof.Multilinear.PolyEval`; `FieldBlocks.lean` imports `Proof.Field.U128`. Three of these import `Rv64mc.Gen.Tmpl.…` (the legacy image's templates) and `Rv64mc.Tactic.Sym`, so the faithful proofs now depend on the legacy lift. `WFcommon` section 7 allows importing a legacy lemma but asks the defence to say so; it does not list them. What is used is pure Model material (`classMask_*`, `reverse_net`, `ePowLoop_step`, `bit_eq`, `half_lt`, the `hor` fold). Suggest moving those lemmas to a `Shared/Lemmas` module before the legacy tree goes.

### R1-8 (nit): `ESliceH` is stated over the legacy layout, and has no bridge from `EVecAtH`

It uses `Core/Repr.lean`'s `EListAt` and `EAt`, over `Rv64mc.Layouts.E` (the legacy image's `Gen/Layouts.lean`), where T's `EAtH` uses `GenF.Layouts.E`. Both say `c0 = 0`, `c1 = 8`, size 16 today, so nothing is wrong, but `waves.md` risk 4 wants faithful representations to cite `GenF/Layouts.lean`. Every consumer will also need `EVecAtH … → ESliceH …`; no such lemma exists. The defence flags the reconciliation; I add that the bridge lemma is the thing to write, once, in `Shared/`, and that R1-1 decides its empty case.

### R1-9 (nit): shared helpers

- `frameW_of` is the identity (`FrameW W m m'` unfolds to its hypothesis); a `show FrameW _ _ _ from h` does the same without a lemma.
- `keepAbove` is stated only for `Out := fun _ => False`; `MemsetGH`-shaped callees will want it for any `Out` that misses `[sp, ∞)`. Not needed by F1.
- `getMem_data`, `total_upd`, `stackW_mono`, `stackW_sub` are correct, general, and not duplicates: I found no equivalent in `CoreH`, `Heap`, `ProofF/Heap` or `TacticH` (`HoldsTH.call_keep` is about `AllocAt`, not about the stack above `sp`).
- `IndexMleBlocks.eSquare_fst_zero` is unused (the defence says so).

### R1-10 (nit): what the fuzzers do not check

- `field_f1.py`'s `elems` returns `None` above `2^16` elements and the post is then silently passed; no count of skipped calls is printed.
- `field.py` skips `dot` and `eq_eval` cases whose slices overlap (56 of 3,000), though the contract allows aliasing. The proof covers it.
- The reference for six of the seven is `f1model.py`, a Python port; only `EMulC` went through batch I's Lean Model route. I read the port against `Model/Field.lean` and `Model/Multilinear.lean` and found no difference.
- `ESliceH` is otherwise checked as stated (alignment, window, below `stackLimit` or at or above `sp`).

### R1-11 (nit, for the lead): the worktree is not at HEAD

`leanVM-t9` has uncommitted wave F2 edits to the frozen `Shared/Contracts/Field.lean` (`KInvC`, `ESumChainC`), to `capture_f1.py`, `f1model.py` and (from partway through this review) `field.py`, and untracked `contracts/field_f2.py` and F2 logs; my unit-fuzz runs used `field.py` while it was still HEAD's; about 66 Lean processes were running on the host. The worktree's oleans therefore do not vouch for HEAD, which is why I rebuilt from `git archive`. Not a defect of F1, but F2 is editing a frozen `Shared/` file directly, which `WFcommon` section 1 reserves for the lead.

## Defence claims, checked

| claim | result |
| --- | --- |
| all seven at `image`, hypotheses only `env.data` words and `AbortsH` | true |
| each module builds rc 0 with no warning, axiom pins pass | reproduced at HEAD |
| `EPowC`'s order from the disassembly | true |
| `DotC`, `EqEvalC` two-sided, `Fail` the Model's failure, listed in `status.md` | true |
| heartbeats 384,343 and 200,457 | reproduced (383,336 and 199,802) |
| capture 9203: 2,919,770 calls, 0 failures | true (log) |
| mutation counts | true (logs); incomplete per contract, R1-2 |
| `PolyEvalC`'s callers | incomplete, R1-4 |
| "every caller passes heap or caller-stack slices, 8-aligned" | true dynamically; not provable from `EVecAtH` for an empty `Vec`, R1-1 |

## Left in the scratch directory

`/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wf1/`: `genF.dis` (the image's disassembly), `src/` (HEAD's F1 sources), `lib/` (their oleans), `hb/` (the heartbeat and axiom probes), `build.sh`, `build.out`. Nothing is running.

# Round 2 (`0234db543..b9be43ce5`, one commit; the amendment is section 10 of `wf1-defence.md`)

## Verdict

**F1 is clean enough to merge into the faithful branch.** The major finding R1-1 is resolved, nothing new of importance was introduced, and three nits remain for the lead at merge (R2-1 to R2-3 below), one of which is a certain merge conflict with track T.

## What I checked, and how

- **Rebuild.** `git archive b9be43ce5` of `ProofF/Field`, `Multilinear`, `Shared` into a scratch copy; the 16 modules (now with `Shared/Repr/Vec`, `Lemmas/FieldModel`, `Lemmas/Slice`) elaborated in order under `lean-slot.sh` (`LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 LEAN_SLOT_NOSCOPE=1`, timeout 900 each) with `warningAsError`: all rc 0, empty output. Every `#guard_msgs` pin passes.
- **Statements unchanged.** `#check` of the seven `total_image` and seven `total` against round 1's oleans and round 2's: the printed types are identical. The diff of the proof files touches no theorem signature. The only statement that changed is `ESliceH` itself (R1-1, R1-8), as intended.
- **Hygiene.** No forbidden keyword, no line over 120 characters, no dash, no `Rv64mc.Proof.*` import, no mention of the legacy `Layouts` in any F1 module. The two heartbeat raises are unchanged.
- **Fuzz.** Read the committed logs, and re-ran `field.py` from the archived head (not the worktree's copy): `dot`, `eq_eval`, `poly_eval`, `index_mle` at 400 cases, seed 7711, all ok (33 overlapping cases each for `dot` and `eq_eval`); `clmul 100 7712 mutate`: 88 caught.

## Dispositions

| finding | status | evidence |
| --- | --- | --- |
| R1-1 (major) | **resolved** | `ptr.toNat % 8 = 0` is inside the nonempty disjunct. `ESliceH.ne` is the one reader of the disjunct, used by `al`, `win`, `load` at `j < xs.length` only. All seven proofs rebuilt with unchanged statements; the edits are hypothesis regrouping (`⟨hpre_5, ⟨hpre_6, hpre_7⟩, hpre_8⟩`) and dropped `List.length_map` rewrites. `field_f1.eslice` checks alignment only when `n > 0`; `field.py`'s `place` gives empty slices arbitrary and odd pointers. Capture 9403: 2,792,326 calls, 0 failures. |
| R1-2 | **resolved** | Mutation logs committed: `clmul` 183, `epow` 138, `eq_eval` 64, `index_mle` 89 of 200. `clmul` has its own mutation (`b ^ 1`). |
| R1-3 | **resolved** | `emul` in `field_f1.ALL` (batch I's `EMulC` class); 1,073 calls on the 72 runs, 0 failures. |
| R1-4 | **resolved** | The amendment lists the five sites; they match `run_capture_f1_9403.log` lines 259 to 263. |
| R1-5 | **resolved** | Pins on the seven `total`, on `getMem_data`, `total_upd`, `keepAboveOut`, `keepAbove`, `stackW_sub`, `hi128_clmul_shr63`, `eMul_eq_halves`, `eMul_eq_halves'`, `reverse_net`, `hi128_shl1`, `ESliceH.load`, `ESliceH.of_eVecAtH`. |
| R1-6 | **partly** | The five rows are `closed`. The rows' `commit` column still names the original commits, though the statement those theorems prove (`ESliceH`) changed in `b9be43ce5`; cosmetic. |
| R1-7 | **resolved** | See below. |
| R1-8 | **resolved** | See below. |
| R1-9 | **resolved** | `frameW_of` and `eSquare_fst_zero` are gone; `keepAboveOut` takes any `Out` with `Pre → Out a → a < sp`, and `keepAbove` is its `False` case. The new proof reads `Pre` out of `HoldsTH.pre` by position (`hpre.1.2.2.2.1`), which is fragile but checked. |
| R1-10 | **resolved** | `elems` raises above `2^16`. Overlapping slices are generated (198 of 2,000 per mode in the committed logs). I read the overlap code: `xs` is re-written first, `ys` is re-read from the shared words before being written back, so neither list's reference value is corrupted. The Python port is still the reference for six of seven; unchanged, acceptable. |
| R1-11 | **not F1's** | The worktree still carries F2's uncommitted work, including the edit to the frozen `Shared/Contracts/Field.lean`. For the lead. |

## The three points the coordinator asked about

**R1-8: is the bridge's hypothesis available to callers holding T's `EVecAtH`?** Yes.

- `ESliceH.of_eVecAtH` asks `∀ b ∈ bs, env.alloc.bottom ≤ b.addr ∧ b.addr + b.size ≤ env.alloc.top ∧ b.addr % 8 = 0` and `0x10000000 ≤ env.alloc.bottom ∧ env.alloc.top ≤ 0x78000000`.
- I proved both from what a caller has, in a scratch file against round 2's oleans (rc 0): the first from `AllocAt env.alloc M h live` and `∀ b ∈ bs, b ∈ live`, through `GhostOk`'s `Canon.block` (which gives `8 ∣ b.addr`, `bottom ≤ b.addr`, `b.stop ≤ top` for every live block) and `omega`; the second from `env.alloc = AllocEnv.image` by `decide`, the environment fact the P1 rows already take.
- I also built F1's `Contracts/Multilinear.lean` and `Lemmas/Slice.lean` against T's `Vec.lean` from `9d6564b5a` (in place of F1's copy): rc 0. T did not change `VecAtH`'s definition, only added accessors, so the bridge's destructuring still fits.
- Limits, none blocking: the bridge covers a whole `Vec<E>` only. The capture log shows many `dot` callers passing closures' and frames' slices (13 sites), and sub-slices exist in the Rust (`&point[..k]`); those callers build `ESliceH` from its three conjuncts directly, which is short.

**R1-7: is what remains of the legacy tree in the cone acceptable?** Yes for this merge; `Gen.Layouts` is the lead's item for the switch, not F1's.

- `FieldModel.lean` is a faithful copy of the pure lemmas, in `Rv64mc.ProofF.Shared`, importing only `Spec.Field.Basic`, `Model.Multilinear` and `IntervalCases`. I read it through: every lemma is a hypothesis-free Model or `BitVec` identity (or carries only arithmetic side conditions), and the definitions `bswap`, `swapBits`, `hor` are restated, not altered. It is a copy against `WFcommon` section 7's "never a copied helper", justified here because the originals sit in modules that import `Gen.Tmpl`; the legacy originals should be deleted, or re-pointed at this file, when the legacy tree goes.
- No F1 statement mentions the legacy `Rv64mc.Layouts` any more. `Gen.Layouts` is still in the cone, but not through F1: `Core/Repr.lean` imports it, and the executor itself imports `Core.Repr` (`TacticH.SymTH` → `Tactic.Sym` → `Core.ReprLemmas`, `ReprBytes`), as do the reused `Spec.Multilinear.*` modules. Every faithful proof on every track has it. It is a small generated constants file, not templates, so it costs nothing now; but `Rv64mc/Gen/` is generated from the legacy ELF, so before the switch the lead must either keep generating that one file or move `Core.Repr`'s predicates onto `GenF.Layouts`. That is one campaign-wide change and should not hold F1.

**R1-10: the fuzzer's new cases.** Sound, as in the table. One residue: `overlap skipped` (50 of 2,000) still exists for accidental overlaps from `place`; harmless now that deliberate overlaps are tested.

## New findings (all nits)

**R2-1 (nit, certain merge conflict): two different `Shared/Lemmas/Exec.lean`.** F1's holds `getMem_data`, `total_upd`, `keepAboveOut`, `keepAbove`, `stackW_mono`, `stackW_sub`. Track T's, at `9d6564b5a` on `formal/rv64mc-faithful-wt1` (commit `ebf7e0a7d`), is a different file at the same path and in the same namespace: the `hide` and `body_at` tactics, `slot_store`, `slot_load`. The names do not collide, so the lead can concatenate them or rename one file, but git will report an add/add conflict.

**R2-2 (nit): `of_eVecAtH` should lean on T's accessors once merged.** It destructures `VecAtH`'s ten-fold existential by position and inlines `le_alignSize`, which T's `Vec.lean` now exports along with `VecAtH.header`, `PVecAtH.elem`, `PVecAtH.blocks`. It compiles against T's file today; a later reordering of `VecAtH` would break it. A corollary taking `AllocAt` and `bs ⊆ live` directly would also save every caller the three lines I wrote. Its docstring cites `WinFacts`, which I did not find as a declaration.

**R2-3 (nit): duplicate names across namespaces.** `FieldModel` redefines `bswap`, `swapBits`, `hor`, `reverse_net`, `classMask_*`, `ePowLoop_step` and others in `Rv64mc.ProofF.Shared`, beside the legacy ones in `Rv64mc.Proof.Field.*`. A faithful module that opens both namespaces gets ambiguity errors. No F1 module does; a note in `PROVING.md` would spare another track the surprise.

## Left in the scratch directory

`/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wf1r2/`: `src/` and `lib/` (round 2's sources and oleans), `chk/` (the type comparison and the bridge-hypothesis probe), `t/` (the build against T's `Vec.lean`), `fuzz/` (the archived fuzzer). Nothing is running; the worktree was not touched.
