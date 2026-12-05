# Review of part B34 for the wb2 merge (`fa2cf688fc`)

Scope: `git show fa2cf688fc`, the six new modules `BfAsBase`, `BfAsCall`, `BfAsLow`, `BfAsPre`, `BfAsIter`, `BfAsGoal` under `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/`, labels 3014 to 3155 (`AsForm` to `Pw` at 3156).

## Verdict

**Merge after fixes.** No blocking finding. The proofs are sound, prove the frozen `GoalB34` exactly, and take their single stop and growth from the entry cut. The fixes are bookkeeping: the defence has no B34 section, and `total_image` still takes `GoalB34` as an open premise.

## Checks run

- Frozen statements: `git diff 119a2e034c HEAD -- '*/VerifyBusBalance/Cut.lean' '*/VerifyBusBalance/Defs.lean' '*/VerifyBusBalance/Common.lean' '*/Shared/Contracts*'` is empty. The delta touches no frozen file. `TotalOfParts.lean` changed since `119a2e034c` only in `3bdb96a7c1` (docstrings, and `EnvData`'s `d96`/`d96_nb` docstring), and `GoalB34` is unchanged. `theorem goalB34 : GoalB34` states the def itself, and the scratch file's `example : GoalB34 := Bf.goalB34` checks.
- Build: `lake build --no-build Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.BfAsGoal` reports all targets up to date (rc 0), so the oleans come from the committed sources. A scratch file importing `BfAsGoal` (through `lean-slot.sh --timeout 1800`) gives rc 0 and `[propext, Classical.choice, Quot.sound]` for `goalB34`, `Vx.as_call`, `Vx.as_pre`, `Vx.as_iter`.
- Hygiene: there is no `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, em dash or en dash in the six files. No line runs over 120 characters (counted in characters). Every main theorem (`Vx.as_call`, `Vx.as_pre`, `Vx.as_iter`, `Vx.as_loop`, `goalB34`) has a `#guard_msgs` axiom guard with the three standard axioms.
- Boundary gate: `boundary_check.py --tmpl Rv64mc/GenF/Tmpl/Verifier/Bus/VerifyBusBalance.lean --proofs Rv64mcFaithful/ProofF/Bus/VerifyBusBalance --dead campaign/faithful/contract-fuzz/vbb_liveness.dead` reports 154 gap labels, 14 exempt, 133 files, 0 violations. The part's entry is pc 6028 (label 3014, before the `set x1`). Its exits are 6032 (3016, after the call returns), 6068 (3034), 6312 (3156), and the panic stops 6984 and 7158. None of them is a gap label.
- Vacuity: the entry cut `AsForm` is frozen and its twin `vbb-as-form` hits at 3014 on every fuzz run, so it is satisfiable on real traces. The goal probe in the defence ("7 ok, 0 tautologies" over the goal defs) covers `GoalB34`. The new intermediate structures (`Ac`, `Bd`, `Bw`, `Lh`) never appear as premises of the goal. The proofs construct each of them from `AsForm`, so none can make the goal vacuous. In `Vx.as_loop`, the `d = 0` case is closed by `h.idx.2 : n < b.logRows` against `b.logRows - n = 0`, a real contradiction and not a vacuous premise.
- Continuations: `GoalB34`'s `Pw` continuation is universal in `bfm'`. `goalB34` passes `hk · · · bfm'` to both `Vx.as_pre`'s skip exit and `Vx.as_loop`'s exit, with `bfm'` the forms' blocks after the call. `Lh`'s continuation in `as_iter` recurses through `as_loop` at `n + 1`. Every argument the next part needs is covered.
- Model facts: the two panics go through `blk_fail` (in `BfAsBase`), which derives `VerifyBusBalanceFail` from `vbbFail_split` and `sideFail_iff` (`BlockFail`'s `tables.length ≤ owner` and `pt.length < logRows` disjuncts), with `BlocksModel` from the cut. No fact about the Model's result is assumed. `lowTo` is the `zipIdx` fold that `Pw.low` states, and `lowTo_succ`/`step_limbs` connect it to the code's limbs through `Model.eMul_eq`/`eAdd_eq`.

## Stop and grow sites

| site | label | kind | inequality | lemmas | from the cut |
| --- | --- | --- | --- | --- | --- |
| `add_scaled` callee `HeapStop` | 3015 (stop at the call, `Vx.as_call` line 176 to 182) | stop, through `V.hstop` with `.inl` | `¬ Room alloc τ (addScaledP f g c)` gives `¬ Room alloc τ0 (vbbP l bc)` because `τ + addScaledP .. ≤ τ + asFormP .. + align ≤ τ0 + spentTo l bc (18 + k) ≤ τ0 + vbbP l bc` | `asP_eq` (the code's form against the budget's, from `fmn_blocks`), `memNat` to `capsTo` (`hmem`, `caps_lt`), `asFormP_split`, `spentTo_le` (with `k < 3` from `BlocksModel`), `Room` unfolded, `omega` | `AsForm.budget` (`τ`, `HeapPre`, the `asFormP` bound), `AsForm.self` (the capacity word), `AsForm.model` (`k < 3`, the forms' monomials) |
| `add_scaled` growth (the call's net drift) | 3015 to 3016 (`Vx.as_call` line 274 to 276) | growth carried into `Ac.core.budget` | `τ' + blocksP k (fold (j + 1)) (drop (j + 1)) + align ≤ τ0 + spentTo l bc (18 + k)`, from `τ' ≤ τ + addScaledP ..` (`call_hi`) and the split budget | `call_hi`, `asP_eq`, `asFormP_split`, `omega` | `AsForm.budget`, and the contract's post (`hPR`, `hA'`) |
| the loop's five `clmul` calls | 3034 to 3152 | no allocation | none: `ClmulC` has no heap stop, and `Core.budget` is carried unchanged by `Vx.core_keep` | `Vx.core_keep` | `Lh.core` |
| panics `panic_bounds_check`, `slice_index_fail` | 3579, 3492 (pcs 6984, 7158) | aborts, not allocator stops | not a `Room` site: `stub3579`/`stub3492` with `blk_fail` | `blk_fail`, `vbbFail_split`, `sideFail_iff` | `Ac.model`, `Ac.block` |

Stack: the `add_scaled` and `clmul` calls use `0x5d0 + nA ≤ need` and `0x5d0 + nC ≤ need` from `Callees`, and close the stack goal with `V.stk` (`rw [hspc]; have := V.stk; omega`).

## Findings

### F1 (non-blocking): the defence has no section for part B34
- File: `campaign/faithful/wb2-defence.md`, the section "`verify_bus_balance`'s parts" (line 519 on). Label: 3014 to 3155.
- Every committed part has a section (B31 at line 671, and "Parts B32, B35, B37a, ..." at line 663). B34 has none. WFcommon section 6 and the defence's own rules (lines 147 to 149) ask each section for the what, the claims and the evidence: the build rc, the axiom pins and the heartbeat measurements. The commit message gives no measurements either, yet the delta raises `maxHeartbeats` to 130000 (`Vx.as_call`), 80000 (`Vx.as_pre`) and 490000 (`Vx.as_iter`).
- Failure scenario: a reviewer cannot check the raises against the 1.5 times rule, or the claims against the code, and the next heartbeat pass has no baseline.
- Fix: add a "Part B34 (`fa2cf688fc`)" section with the stop and grow table above, the measured use behind each raise, and the build and axiom evidence.

### F2 (non-blocking): `total_image` still takes `GoalB34` as open
- Files: `Rv64mcFaithful/ProofF/Bus/VerifyBusBalance/TotalImage.lean` line 5 (the docstring says "still open (`GoalB33`, `GoalB34`, ...)") and line 119 (`theorem total_image (gB33 : GoalB33) (gB34 : GoalB34) ...`). Also `wb2-defence.md` line 669 ("takes only the open ones (`GoalB33`, `GoalB34`, `GoalB36`, `GoalB37b`)").
- `goalB34` now proves `GoalB34`, but nothing instantiates it. The merge review (S1) set the precedent of feeding proved goals into `total_image` (`goalB26`, `goalB35`, `goalB37a`).
- Failure scenario: the end theorem keeps an unneeded premise, and the docstring and the defence state that a proved part is open.
- Fix: import `BfAsGoal` in `TotalImage`, pass `goalB34`, drop `gB34`, and update both texts. `BfAsGoal` imports only `TotalOfParts` and the B34 chain, so this adds no cycle.

### F3 (non-blocking, nit): `xor_cancel` is a generic `BitVec` lemma in the part's namespace
- File: `BfAsIter.lean` line 35, `Bf.xor_cancel (a b : Word) : a ^^^ (b ^^^ a) = b`.
- It is local, and harmless now. If another part needs it, it belongs in a shared lemma file rather than being copied. Optional.

## Writing

The docstrings match the proofs. The module headers' label ranges (3014 to 3155, with `Pw` at 3156) agree with `GoalB34`'s docstring, and the `-- one executor run: ..` comments beside the raises carry no numbers. I found no stale comment in the delta.
