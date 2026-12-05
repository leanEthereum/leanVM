# Review of part B33 for the wb2 merge (`1f898bac51`)

Scope: `git show 1f898bac51`. It adds seven new modules, `BfInModel`, `BfInRead`, `BfInBk`, `BfInHead`, `BfInLoop`, `BfInExit` and `BfInGoal`, under `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/`. The part covers labels 2930 to 3013: `BInv j` at pc 5860 to `AsForm` at label 3014 (pc 6028).

## Verdict

**Merge after fixes.** No finding blocks. `goalB33` proves the frozen `GoalB33` exactly. The three stop sites and the three grow sites take their inequalities from `BInv.budget` and `spentTo_le`, with no extra premise. Every Model fact goes through `in_blk_fail` (`vbbFail_split`, `sideFail_iff`). All the fixes are bookkeeping, as they were for B34: the defence has no B33 section and the commit has no measurements, `total_image` still takes `GoalB33` as open, one heartbeat raise is not needed, and there are a few writing nits.

## Checks run

- **Frozen statements.**
  - `git diff 119a2e034c HEAD -- '*/VerifyBusBalance/Cut.lean' '*/VerifyBusBalance/Defs.lean' '*/VerifyBusBalance/Common.lean' '*/Shared/*'` is empty, and the delta touches no file outside the seven new modules.
  - `TotalOfParts.lean`'s `GoalB33` is unchanged since `119a2e034c` (only `3bdb96a7c1` touched the file, before this delta).
  - `theorem goalB33 : GoalB33` states the def itself, and the scratch `example : GoalB33 := BfIn.goalB33` checks (rc 0).
  - The proofs use the two amendments as their sections describe them:
    - wloc3: `in_wts` takes side `2`'s window and alignment from `hL.sw_loc.2 rfl` and side `0`'s and `1`'s from `Rest`'s weights buffer through `ebuf_win`.
    - x1: the exit is `AsForm` at 3014, before the `set x1` at 3014's instruction and the call at 3015.
- **Build.** `lake build --no-build Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfInGoal` reports all targets up to date (rc 0) and prints no warning for a `BfIn` module. The modules are in the `Rv64mcFaithful.+` glob.
- **Axioms.** A scratch file importing `BfInGoal`, run through `lean-slot.sh --timeout 1800` (rc 0), gives `[propext, Classical.choice, Quot.sound]` for `goalB33`, `Vx.in_init`, `Vx.in_head`, `Vx.in_iter`, `Vx.in_exit` and `in_blk_fail`. In-file `#guard_msgs` guards cover `goalB33`, `Vx.in_head`, `Vx.in_enter`, `Vx.in_post`, `Vx.in_iter`, `Vx.in_loop`, `Vx.in_block` and `Vx.in_exit`. `Vx.in_init` has no guard of its own, but `in_head`'s guard covers it.
- **Hygiene.**
  - The seven files contain no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, em dash or en dash. `addr_a` and `addr_b` use `bv_omega`, which is allowed.
  - No line runs over 120 characters (counted in characters).
- **Boundary gate.** `python3 -I campaign/scripts/boundary_check.py --tmpl Rv64mc/GenF/Tmpl/Verifier/Bus/VerifyBusBalance.lean --proofs Rv64mcFaithful/ProofF/Bus/VerifyBusBalance --dead campaign/faithful/contract-fuzz/vbb_liveness.dead` reports 154 gap labels, 14 exempt, 135 files, 0 violations. The part's pcs are not gap labels:
  - entry: 5860 (label 2930);
  - internal boundaries: 5956 (2978), 5990 (2995) and 6014 (3007);
  - exit: 6028 (3014).
- **Labels against the template.** I checked each site against the template's instructions:
  - 2960 is the indirect call to `allocate_first_fit` after `set x1 L.s106.hi`.
  - 3003 is the call to `add_scaled` after `set x1 L.s107.hi`, with `x10 = sp + 0x520`.
  - 3556, 3569 and 3574 load the `panic_bounds_check` messages.
  - 3562 is `set x1 L.s146.hi` followed by the halt call.
  - 3007 to 3013 build `x10 = x9 + m(sp + 0x170) + 8 x24`, `x11 = sp + 0x520`, and `x12`, `x13` from `sp + 0x1a8`, `sp + 0x1a0`. 3014 is the `set x1 L.s108.hi`.
- **Vacuity.**
  - The entry cut `BInv` is frozen, and its twin `vbb-binv` hits on the fuzz runs.
  - The local structures `Bk`, `Cd` and `Fe` are never premises of the goal. `in_init` builds `Bk 0` from `BInv`, `in_enter` and `in_iter` build `Cd` and `Fe`.
  - `in_loop`'s `d = 0` case is closed by `h.lt.1 : n < |coords|` against `|coords| - n = 0`, a real contradiction.
  - 3569 is closed by `exfalso`: the row's length word is `3` (`in_row`, from `FormsAt` and `Shp`), and `k < 3` comes from `BlocksModel`. This is a dead branch derived from the cut, not a vacuous premise.
  - `goalB33` takes no premise beyond `GoalB33`'s and ignores `EnvData`.
- **Continuations.**
  - `GoalB33`'s continuation is universal in `live' regs' m' bfm' bfb b`, and `goalB33` passes `hk · · · · · ·`. `in_exit` supplies `bfm` (unchanged), the block's `bfb` and `b`, which `AsForm.block` pins.
  - `in_iter`'s `Cd (n + 1)` continuation recurses through `in_loop`. Its `Fe` exits (the last coordinate, and `in_enter`'s empty block) both reach `in_exit`.
  - `AsForm`'s fields are built one by one in `in_exit`:
    - `self` from `formVecs_modify` and `FormsAt.caps`;
    - `pre` (`AddScaledPre`) from the row's block `rb`, disjoint from `bfb` by `live_disj`;
    - `blk_coords` from `Fe`.
- **Model facts.** Every abort derives `VerifyBusBalanceFail` from the Model's definitions through `in_blk_fail` (`vbbFail_split` with `BlocksModel`'s `Chkd`, `sideFail_iff`'s block disjunct, `BlockFail`'s disjuncts):
  - 3574 uses `l.tables.length ≤ owner`;
  - 3556 uses `|sw| < |coords|`, from `x19_eq` (`|sw| = n < |coords|`).
- **Heartbeats.** I measured each raise with `#count_heartbeats in` under `set_option Elab.async false` in scratch copies of `BfInHead` and `BfInLoop`, each through `lean-slot.sh --timeout 1800`, rc 0:

| declaration | limit | measured use | ratio |
| --- | --- | --- | --- |
| `Vx.in_init` | 470000 | 311130 | 1.51 |
| `Vx.in_head` | 540000 | 358668 | 1.51 |
| `Vx.in_iter` | 240000 | 159634 | 1.50, under the default 200000 (F3) |

Every other declaration runs at the default.

## Stop and grow sites

The budget chain: `BInv.budget` gives `τ + blocksP k fc (drop j) + align(4 E) ≤ τ0 + spentTo l bc (18 + k)`. `blocksP_split` rewrites this as `τ + 40 + (restP b 0 + asX l k j b) ≤ ..`. Here `restP b n` is `(blockBuildP b).1 - (bbP b n).1`, and `asX` is `asFormP .. + align(4 E)`. `spentTo_le` gives `spentTo l bc (18 + k) ≤ vbbP l bc`.

| site | label (pc) | kind | inequality | lemmas | from the cut |
| --- | --- | --- | --- | --- | --- |
| form's allocation fails, halt | 2960, halt at 3562 (`Vx.in_head`, the `3562` case) | stop through `V.hstop` with `.inl` | `galloc_none_not_room` gives `¬ Room alloc τ 40`. From `Room alloc τ0 (vbbP l bc)`: `τ + 40 ≤ τ + 40 + restP + asX ≤ τ0 + spentTo (18 + k) ≤ τ0 + vbbP` | `galloc_none_not_room`, `AffErr.of_eq`, `blocksP_split` (`restP_zero`), `spentTo_le`, `Room` unfolded, `omega` | `BInv.budget` (`τ`, `HeapPre`, `g.list.hi ≤ τ`), `BInv.model` (`k < 3`) |
| form's allocation succeeds (growth) | 2960 to 2978 (`Vx.in_init`, `hX`, `core_of_k`) | growth carried into `Bk 0`'s `Core.budget` | new top `τ + 40` (`AllocNew.keep`, `.top`), and `τ + 40 + (restP b 0 + asX) ≤ τ0 + spentTo (18 + k)` | `AllocNew.keep`, `blocksP_split`, `core_of_k` | `BInv.budget` |
| `add_scaled` callee `HeapStop` | 3003 (`Vx.in_iter`, the `3003` case) | stop through `V.hstop` with `.inl` | `¬ Room alloc τ (addScaledP pf_n c_n (memNat m x10))`, where `memNat m x10 = partialCap b n` (`hmem`, from `Bk.form`). Then `τ + addScaledP .. ≤ τ + addScaledP .. + restP b (n + 1) + asX = τ + restP b n + asX ≤ τ0 + spentTo ≤ τ0 + vbbP` | `restP_succ` (`charge_succ`, `addScaledP_congr`, `mn_partialForm`), `spentTo_le`, `Room` unfolded, `omega` | `Cd.bk.core.budget`, which `in_init` establishes at `n = 0` from `BInv` and `in_post` carries |
| `add_scaled` growth | 3003 to 3004 (`Vx.in_post`, `hX`) | growth carried into `Bk (n + 1)` | `τ' ≤ τ + addScaledP ..` (`call_hi`), and `τ + addScaledP .. + (restP b (n + 1) + asX) ≤ τ0 + spentTo (18 + k)` | `call_hi`, `restP_succ`, `core_of_k` | the same budget, with the contract's post (`hPR`, `hA'`) |
| exit | 3007 to 3013 (`Vx.in_exit`, last field) | no allocation: the budget restated | `restP_all` gives `τ + asX ≤ ..`, which is `AsForm.budget`'s `τ + asFormP .. + align(4 E) ≤ τ0 + spentTo (18 + k)` | `restP_all`, `asX` unfolded, `omega` | `Fe.bk.core.budget` |
| panics `panic_bounds_check` | 3574 (owner), 3556 (weights) | aborts, not allocator stops | not a `Room` site | `in_blk_fail`, `vbbFail_split`, `sideFail_iff` | `BlocksModel`, `Bk.block` |
| panic 3569 (side) | 3569 | dead branch | the row's length is `3` and `k < 3` | `in_row`, `bm_shp` | `FormsAt`, `BlocksModel` |

The charge per coordinate matches the Model's chain. `blockBuildP` charges `add_scaled` on weight `0`'s chain at `capTo`'s capacities. The code's form `partialForm b sw sb n` has the same monomials (`mn_pf`) and the same capacity (`partialCap_succ`, through `len_addScaled`), so the code's charge equals the chain's (`charge_succ`). No step assumes the code's capacity equals the budget's: `hmem` reads it from `Bk.form.2.1`.

Stack: `add_scaled` uses `0x5d0 + nA ≤ need` (`hnA`, from `Callees.addScaled`). `allocate_first_fit` goes through `AffSpecT.site`.

## Findings

### F1 (non-blocking): no defence section for B33, and no measurements in the commit
- Files: `campaign/faithful/wb2-defence.md`, "`verify_bus_balance`'s parts" (B34's section is at line 680, and there is none for B33), and the commit message of `1f898bac51`.
- WFcommon sections 6, 9 and 11 ask for each heartbeat raise's measured use in the commit message and the defence, plus the What, Claims and Evidence. The commit body has neither, and the defence's `AsForm` producer row (line 245) is the only text on B33.
- Failure scenario: a later heartbeat pass has no baseline, and no reviewer can check the claims against a written defence. Defence drift cannot be checked for this group.
- Fix: add a "Part B33 (`1f898bac51`)" section with:
  - the parts (`in_head`, `in_init`, `in_enter`, `in_iter`, `in_post`, `in_loop`, `in_exit`), and the local cuts `Bk`, `Cd`, `Fe`, built from `BInv` and never premises;
  - the stop and grow table above;
  - the measurements above (311130, 358668, 159634);
  - the evidence (build rc 0, guards, `example : GoalB33`, `boundary_check` 0 violations).

### F2 (non-blocking): `total_image` still takes `GoalB33` as open
- File: `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/TotalImage.lean`, line 5 (the docstring "still open (`GoalB33`, ...)") and line 119 (`theorem total_image (gB33 : GoalB33) ...`). Also `wb2-defence.md` line 669.
- `BfIn.goalB33` now proves it, but nothing instantiates it. B34's review has the same F2.
- Failure scenario: the end theorem keeps an unneeded premise, and the docstring and the defence call a proved part open.
- Fix: import `BfInGoal` in `TotalImage`, pass `BfIn.goalB33`, drop `gB33`, and update both texts. `BfInGoal` imports only `TotalOfParts` and the B33 chain, so this adds no cycle.

### F3 (non-blocking, nit): `Vx.in_iter`'s raise is not needed
- File: `BfInLoop.lean` line 262, `set_option maxHeartbeats 240000 in`.
- Its use with async off is 159634, under the default 200000. The limit is 1.5 times the use, as the brief's rule asks. But the heartbeat sweep (`wb2-defence.md` line 686) removed raises that the default covers.
- Failure scenario: none for soundness. It is an inconsistency with the sweep's policy.
- Fix: drop the line, or keep it and say in the defence why (the default leaves 25% margin).

### F4 (non-blocking, nit): the module headers disagree on the label range
- `BfInModel.lean` line 4 and `BfInRead.lean` line 4 say "labels 2930 to 3014", and `BfInBk.lean` line 4 says "2978 to 3014". `BfInGoal` and `goalB33`'s docstring say "2930 to 3013", with `AsForm` at 3014.
- Failure scenario: a reader cannot tell whether 3014's instruction (the `set x1`) is in the part. It is not.
- Fix: say "2930 to 3013" (or "to `AsForm` at 3014") throughout.

### F5 (non-blocking, nit): awkward line breaks
- Examples:
  - `BfInRead.lean` lines 152 and 153 (`{fj : List (List` / `Form)}`), 197 and 198 (`{wb bp bm bk bb` / `: List Hole}`), 217 and 218;
  - `BfInLoop.lean` lines 44 and 45 (`:=` / `by`);
  - `BfInExit.lean` lines 28 and 29;
  - the dangling `pr` / `n)` breaks in `BfInBk.lean` lines 153 and 154 and in `BfInLoop.lean` lines 91, 92, 164, 165, 274 and 275.
- Failure scenario: readability only. Leave them for the final golf.

## Writing

- The docstrings state what the proofs do. The head's stop and its halt (2960, 3562), the panics (3574, 3569, 3556), the grow site at 3003 and the exit's `restP_all` match the code.
- The `-- one executor run: ..` reasons beside the raises carry no numbers.
- I found no stale comment beyond F4.
