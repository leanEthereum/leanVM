# Defence: wave E0 (`walk` and `main`, the statements and the cuts)

- **Worktree / branch:** `leanVM-t14`, `formal/rv64mc-faithful-we0`.
- **Base:** faithful `1b56286df9` (merged).
- **Statements:** `WalkC` and `MainC` (`ProofF/Walk/Defs.lean`, `ProofF/Main/Defs.lean`), `walkP`, `walkCosts`, `walkFail` and the stages (`ProofF/Walk/Stages.lean`), the allowances (`ProofF/Walk/Budget.lean`), the obligations (`ProofF/Walk/Obligations/{Safe,Bool,Complete}.lean`).
- **Cuts:** `ProofF/Walk/Cut.lean` (`walk`'s), `ProofF/Main/Cut.lean` (`main`'s).
- **Twins:** `contract-fuzz/contracts/walk.py` and `main.py` (the contracts), `walk_cuts.py` and `main_cuts.py` (the cuts), with the liveness inputs under `contract-fuzz/liveness/`.

## Decisions

### E0-1. `WalkPost`'s `none` arm states the `Err` niche alone

**What.** `WalkPost`'s `none` arm is the live set as at entry and the slot's first word `ResultSummary.Err.tag`; it no longer states the error variant's discriminant (`ErrWordOk` at the slot's second word). `VkPost` and `VsoPost` are unchanged.

**Why.** No verdict reads the error variant: `MainC`'s `a0` depends only on `Ok` versus `Err` (`main` loads the slot's first word at label 414 and branches on the niche at 416; the only load of `sp + 0xf0` is at 418, on the `Ok` path, and `sp + 0xf8` is never loaded after the call). Stating the variant would need `verify_keccak`'s and `verify_stacked_opening`'s `none` arms to pin the discriminant they forward, which would reopen K's `VerifyKeccak` proof, W's `verify_stacked_opening` proof and the `Err`-forwarding chains, for a fact nothing consumes.

**Evidence.** `maps/main_listing.txt` labels 413 to 438; the twin (`walk.py`) counts the codes it sees without checking them; the cut reviewer checked the listing independently.

### E0-2. The walk cuts' shape

**What.** Every cut is a structure of named fields, as B's `VerifyBusBalance/Cut.lean`. The Model's values a cut fixes sit in one record `V`, the blocks in `Bk`; the run equalities passed so far in nested records `RunA` (step 1), `RunB` (steps 2, 3), `RunG` (the grind, `xi`, the target), `RunC` (`table_sumcheck`), `RunP` (the public input), `RunK` (`verify_keccak`), `RunR` (`ring_switch`, `QKECCAK`), each with the callees' `¬ Fail` facts at the state their call was made in. The cuts after a call with two results (`C1`, `C2`, `C4`, `C5`, `C9`, `C10`) match on the Model's run as the callee's post does, so each arm is the post's arm.

**Why.** A part reads each conjunct by name; the twin checks the same names. Nesting the runs makes each later cut's `model` field one record, and keeps a fact proved once.

### E0-3. The `Err` ladder

**What.** The `Err` exits join at eleven labels (`E522`, `E511`, `E501`, `E498`, `E488`, `E477`, `E479`, `E437`, `E1053`, `E1068`, `E1079`). Each carries `ErrFin`: the frame, the slot's `Err` niche, and `verifyExecutionRust = none ∧ ¬ walkFail`, and the blocks not yet freed. The budget's index and charge are existential at the joins: the ladder only frees.

**Why `ErrFin` is derivable.** At a failing step the callee's post gives its `none` and its `¬ Fail` (or a check on the path gives the Model's `none` directly, with no `Fail` disjunct for that step); the steps before it gave their `some` and their `¬ Fail`. `walkFail`'s later disjuncts sit under `Then` of the failed step, so they are false.

### E0-4. The budget at the cuts

**What.** `HeapAt.budget` is `τ + walkOwnP ≤ τ0 + spentTo j + oc` with `oc ≤ walkOwnP`, where `spentTo j` sums the drifts of `walkCosts`' first `j` entries (entry 0 is `walkOwnP` itself) and `oc` what the own buffers allocated so far charge (`ocTables`, `ocPub`, `ocOpen`). `budget_call` gives a call's room `τ + P_j ≤ τ0 + walkP` and `budget_own` an own allocation's, from `seqP_take_drop`.

**Why.** `walkP` charges the own buffers in full from the start, so an own allocation needs only that what it charges stays within `walkOwnP`, and a call only that the drifts before it are paid.

### E0-5. The main cuts

**What.** `M1` to `M5V` follow `maps/main.md` section 3. The reader is restated in `Main/Cut.lean` (`Rd`, the legacy `DecodeAt` without the legacy import): the decoder's state at word `pos`, the reader's pointer and the words left, `Tracks`. The heap's budget is `τ ≤ bottom + spent`, `spent` `Bytecode::new`'s share and what decoding allocated so far (`phasesSpent`, `pathsSpent`, prefixes of `decodeAllocs`). After `walk` no budget is carried: the rest only frees.

### E0-6. The cut review

A fresh statement reviewer, who had not seen this defence, checked derivability, callee preconditions, budget sufficiency, vacuity and two-sidedness, and the `ErrWordOk` decision against `main`'s listing.
- **Round 1: seven majors, all fixed.**
  - `E437` had two heap fields, which forced its bus blocks empty.
  - Three walk `Err` joins read `table_rows` from a frame slot before the slot is written.
  - `ALLOC + 8` was missing at the joins that free.
  - The late joins dropped the registers their frees read (now `LateRegs`).
  - `BusRest` had the bus point and the totals swapped.
  - `M3P` stated two frame words that are not written on its first entry.
  - `M5P` and `M5Q` assumed capacity equals length for the openings, which `M4` does not carry. They now state the capacity words.
- **Round 2: one major, fixed.** `E437` read `s8` one instruction before label 437 loads it.
- **Round 3: clean.**
- **Tautology probe.** `goal-taut-probe.sh --selftest` passes. The probe with `THEOREMS=1` over `Walk/Cut.lean` finds no tautology. E0 states no part goals.

### E0-7. The cut twins

**What.** `contract-fuzz/contracts/walk_cuts.py` and `main_cuts.py` check every field of every cut of `Walk/Cut.lean` and `Main/Cut.lean` at its label, driven by `fuzz_walk_cuts.py` (the corpus, its flips and truncations, `--err`, `--stages` for a flip where each stage ends, `--bound`). The `Err` joins are checked on runs whose result is `Err` only: the `Ok` path runs through the epilogue at 522 inside its own part.

**Evidence.**
- Every field held on real runs (`run_cuts_full.log`, `run_cuts_stages.log`), and every join was reached by one: `E477`, `E479` and `E437` by flips in the bus and table phases, `E1053` by a `ring_switch` `Err`, `E1068` and `E1079` by `verify_keccak`'s and `verify_stacked_opening`'s.
- The twins found one false field, `C10`'s root, which `verify_stacked_opening` overwrites. The root now sits in `C6` to `C9` only, reviewed in `review-e0-root.md`.
- Mutations: one per cut, `wc-C1` to `wc-E1053` and `mc-M1` to `mc-M5V`, plus a budget mutation (`mc-budget`) and the capacity mutations (`wc-C6`, `wc-CT`, `wc-C8x`). Each was caught against an unmutated baseline on the same inputs (`logs/cuts-mut*/`).
- Liveness has no gaps (`liveness/walk_cuts.log`, `main_cuts.log`). Bound mode found no failure over 34 fields (`logs/cuts-bound.log`).
- `walkFail`'s disjuncts are reached by no corpus input. `walk-inject` constructs 11 of the 14, and each yields `walkFail` by its own disjunct (`logs/walk-inject*.log`). Three are not constructed:
  - the grind's: `grinding_bits` of the layout's constraint count is `0`, so `grindFail` cannot hold;
  - `vkFail` and `vsoFail`: panics inside `verify_keccak` and `verify_stacked_opening`, whose own twins exercise them.

### E0-8. The code and the static data in `Fr`

**What.** Every walk and main cut's `Fr` gained `static : env.Static m` and `code : m.code = m0.code`, as L's `Layout/Frame/Base.lean` and W's `StackedOpening/Cuts.lean` carry.

**Why.** `FrameW` constrains `getMem` only, so without `code` no part derives `WindowsH` at a cut. A store's `noCodeAt` and every callee's `HoldsTH` precondition need `WindowsH`. A state of `C1` with an instruction placed at `sp + 0xc8` satisfies every other field and gets stuck at label 167. `static` also follows from `frame`, the entry's `env.Static m0` and `HeapW.static_apart`; the field keeps the cuts in L's form.

**Derivable.** At the entry from `HoldsTH.pre` (`HoldsH.pre`'s `env.Static`, `m = m0`). After a call from `HoldsTH.post` (`env.Static m'`, `m'.code = m.code`). Across an own store from `MachineState.code_setMem`, and from `static_apart`, since `WalkOut`'s slot lies on the caller's stack above `staticHi` and main's `Out` is empty. The allocator's static words lie outside `[staticLo, staticHi)` (`AllocEnv.Ok`). Reviewed diff only: no major finding. The minors (the module docstrings, the twins' list of fields checked elsewhere) are fixed. `main` takes its windows, stack room and alignment from an `Fx` like walk's, in its parts (E2).

## Owed

Listed in `status.md`'s notes, with the owners.
