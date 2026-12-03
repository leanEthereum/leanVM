# Review of wave B1 (rv64mc faithful image, track B), round 1

- **Reviewed:** `aadb65608..f22fe211e` on `formal/rv64mc-faithful-wb1` (worktree `leanVM-t12`), read through `git show`/`git archive` of `f22fe211e`; the merge `48286e775` and `ade1f7dcf` skipped. Nothing in the worktree was edited.
- **Verdict: not clean. No critical finding, three major (R1-1, R1-2, R1-3), eleven nits.** The three image theorems and the six frozen contracts stand. Both major defects that touch Lean are in the partial `Form::evaluate` work: its `MulBlock` hypothesis is false as stated, and its epilogue cut `HX` cannot be reached on the empty-form path. The third is that `TryMapC` was marked `fuzzed` without the random-state run the rule asks for (I ran one; it passes).

## What I checked, and how

- **Machine code.** I disassembled `out/genF.elf` (`llvm-objdump`) and read `try_map` (`0x80001340`), `Table::constraints` (`0x8000f83c`) and `Form::evaluate` (`0x8000bd28`) against the contracts and `crates/verifier/src/{bus,layout}.rs` and `Rv64mc/Model/{Bus,Layout}.lean`.
- **Build.** I compiled the 16 new modules of `f22fe211e` from a `git archive` copy against `leanVM-t12`'s existing oleans (a symlink overlay in the scratchpad, `warningAsError=true`, nothing written to the worktree). The worktree itself has since been edited by the other agent, so its own oleans are not evidence for this commit. Results: every `Defs`, `Shared`, `Pending`, `FormEval.Cut` and `FormEval.Parts` module rc 0; `Bus/Claim` rc 0 in 33 s; `Bus/ClaimsFrom` rc 0 in 16 s; `Bus/Shifted` rc 0 in 104 s. The `#guard_msgs` axiom pins are part of those files, so they pass where the file does.
- **Other tracks.** F's `formal/rv64mc-faithful-wf1` (`ed4b1d0c9`, `88747d58a`, head `b9be43ce5`), T's `formal/rv64mc-faithful-wt1` (`30a4fc972`), L's `formal/rv64mc-faithful-wl1`.
- **Fuzz.** I read `fuzz_b1.py` and `contracts/bus_b1.py` against the Lean, and ran a new `try_map` random-state mode in a scratch copy (R1-3).
- **Not checked:** the 337-line map of `verify_bus_balance` beyond its rows for this wave's six functions and its call-site count (154 rows, as claimed); the capture logs were read, not rerun (593 s); heartbeat figures were not remeasured.
- **`Bus/Shifted` build:** rc 0 in 104 s (7.8 GB peak), pins included.

## 1. The six frozen contracts

All six are faithful to the Rust and the Model, two-sided, and their written regions are covered. Details per contract:

| contract | faithful | two-sided / `Fail` | `P = D` | written regions | provenance |
| --- | --- | --- | --- | --- | --- |
| `ClaimC` | yes: `⟨a1, pt, v⟩`, `to_vec` | `ContractTH`, `HeapStop` only (no panic path; proved) | `alignSize (16 n)`, `0` when empty: right | slot `a0`: `sp ≤ a0`, `+48 ≤ 0xc0000000`, 8-aligned | `bs`, `b ∉ live`, `live' = bs ++ live` |
| `ClaimsFromC` | yes | `ContractTH` (proved) | `alignSize 96`: right, it always allocates | header `a0` on the stack; the array is only read | `bf ∉ live`, `bf :: live`, `bf` first in the `Vec`'s blocks |
| `ShiftedC` | yes: `fs.map (beta + ·)` | `ContractTH` (proved; `capacity_overflow` unreachable) | `alignSize (end - start)`: right | header `a0` on the stack | `bs`, fresh |
| `TryMapC` | yes | `Post` states both columns in range, so `Post → ¬ Fail`; stop exact (below) | `2 · alignSize (16 n)`: right (below) | array `a0` (96 bytes) on the stack; captures and `&memory` only read, stated apart | `b0`, `b1` fresh, `b1 ++ b0 ++ live` |
| `ConstraintsC` | yes: columns 5, 12, 13; `flag + 1` is `lo ^ 1` | `Post` states `¬ (opcode = 4 ∧ len ≤ 13)`; stop exact (below) | `alignSize 32` for `JUMP`, else `0`: right | header `a0` on the stack | `bs`, fresh |
| `FormEvalC` | yes | `Post` states `¬ FormFail`; stop `a0 = 2 ∧ FormFail` in R1-4's exact form | none (no allocator reachable) | none: `W` is `StackW` with `Out = False`, R1-7's form | not applicable |

- **`TryMapC`, from the disassembly.** The order is: bounds check of `a1` against `memory.len` (panic before any allocation); read `memory[a1]`; if `memory_low` is nonempty, allocate `16 n` and `memcpy`; reload `memory.len`, bounds check of `a2` (panic after the first allocation); read `memory[a2]`; allocate and `memcpy` again; twelve stores to `a0`. So the code stops exactly on `¬ (a1 < len ∧ a2 < len)` or a failed allocation. The first failure gives `¬ Room τ (alignSize)`, which implies `¬ Room τ (2 · alignSize)`; the second, entered at top `≤ τ + alignSize`, gives `¬ Room τ (2 · alignSize)` exactly. With `n = 0` nothing is allocated and `P = 0`. `TryMapFail` is the Model's `getD` falling back, on arbitrary columns. Correct.
- **`ConstraintsC`, from the disassembly.** Opcode at `0x48(a1)` (`GenF.Layouts.Table.opcode`). For `JUMP`: `5 ≥ len`, `len < 13` and `len = 13` all branch to `panic_bounds_check`, before the allocation, so the panic is exactly `len ≤ 13`. Then one allocation of `0x20` bytes. Other opcodes write `(0, 8, 0)` and never stop, matching `P = 0`. Correct.
- **Use at the call sites.** The capture run holds `Pre` at every dynamic call (3,916 calls, `Pre` 0 failures). `ClaimsFromPre` follows from `TryMapPost` (`b0`, `b1` in `live'`). `VecAtH`'s capacity is existential in `ClaimsFromPost`, but `2 ≤ cap` forces a singleton buffer, so the later `grow_one` can identify `bf`. `SliceAt`'s `n = 0` arm is read by no `Post`.
- **Non-vacuity.** Peaks are at most two small buffers; no compounding.

Nothing to change in the six statements.

## 2. The three image theorems

- **Hypotheses.** `Bus.Claim.total_image` and `Bus.ClaimsFrom.total_image` take `hae`, `need ≥ GenF.Needs.…` and `MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy GenF.Needs.Memcpy`; `Bus.Shifted.total_image` takes `hae` and the `need` bound only. The allocator, `halt` and `capacity_overflow` are discharged by existing image theorems.
- **`MemcpyGH` at the right index.** `GenF.Idx.Memcpy` is 140, the C wrapper the code calls (`jalr <memcpy>`), not `CompilerBuiltins.Mem.Memcpy` (137). Track T's `Mem/Closure.lean` proves `memcpy_image : 16 ≤ need → MemcpyGH env (liftProg GenF.fns) GenF.Idx.Memcpy need`, and `GenF.Needs.Memcpy = 16`. `MemcpyGH`'s statement is unchanged on T's branch. The hypothesis discharges as is.
- **Pins.** `total` and `total_image` of all three carry `[propext, Classical.choice, Quot.sound]` under `#guard_msgs`.
- **Heartbeats.** `Claim.run` 1,100,000 and `ClaimsFrom.run` 520,000, each with a reason; `Shifted.run` 3,100,000 (measured 2.06M), over the 1M rule, declared in the defence and in `status.md` (R1-4).

## 3. Pending copies

- **`Layout/Pending.lean` (`ClmulC`).** Verbatim from F's `Shared/Contracts/Field.lean` at `ed4b1d0c9`, and that file is unchanged up to F's head. Reconciliation is a re-point.
- **F's `ESliceH` change** (`b9be43ce5`: an empty slice asks nothing of its pointer). It does not affect this wave: nothing in the diff mentions `ESliceH`, `DotC` or `EqEvalC`. B's own slice arguments already have the empty arm. It will matter in B4 at the `dot` sites, and see R1-9.
- **`Layout/FieldPending.lean`.** See R1-5: it is not verbatim from the commit it names, and no committed module imports it or `Pending.lean`.
- **`FormAtH`/`TermAtH`.** L's `Shared/Repr/Layout.lean` on `formal/rv64mc-faithful-wl1` has both with bodies identical to B's (same `VecAtH`, `GenF.Layouts.VecUsizeE.{f0, f1, byteSize}`, `GenF.Layouts.Form.terms`). Reconciliation is a namespace change.

## Findings

### R1-1 (major): `MulBlock` is false as stated, so `mono_step` and `mono_loop` are vacuous over it

- **Where:** `Layout/FormEval/Cut.lean`, `MulBlock`; used by `Parts.lean`'s `mono_step`, `mono_loop`.
- **Issue.** `MulBlock` gives the column element only as `M.getMem (regs .x11 + (r .x14 <<< 4)) = e.1`, the same at `+ 8` for `e.2`, `inWindow … 16` and 8-alignment. It does not say the element lies outside the frame. The block loads the element's high limb after it has stored to two spill slots:

  ```
  88  ld t3, 0x0(a4)      # e.1
  95  sd a6, 0x98(sp)     # spill
  97  sd a2, 0x90(sp)     # spill
  99  ld a0, 0x8(a4)      # e.2, read after the spills
  ```

  With `regs .x11 = sp + 0x90` and `x14 = 0` every hypothesis holds (those slots are in no `Consts` conjunct), yet instruction 99 reads back `x16`, and the block computes `eMul v (e.1, v.2)`. So the statement cannot be proved, and a theorem that assumes it at the image assumes something false.
- **Evidence.** The listing above; a register and memory dataflow of labels 85 to 811 (the only non-`sp` loads are 88 and 99, the stores before 99 are `0x90` and `0x98`). I did not build a kernel-checked counterexample.
- **Fix.** Add to `MulBlock` that both words of the element are outside `[stackLimit, top)`, which is `Rd env top` as `ColAt` already has it; `mono_step` holds `rd0.2.2` and `rd1.2.2` at the point where it applies `hMB`, so its proof changes by two arguments. This is the same obstacle the defence reports for `ConstraintsC`'s column 13 ("loaded after a store to `sp + 8`").
- **Otherwise the block's interface is right:** it reads no register but `sp`, `x11`, `x12`, `x14`, `x15`, `x16`; its stores are exactly `0x48` to `0xa0` and `0xd8`, which is what `Kept` excludes.

### R1-2 (major): the epilogue cut `HX` cannot be established for an empty `Form`

- **Where:** `Layout/FormEval/Cut.lean`, `HX`; `Parts.lean`, `epi`.
- **Issue.** `HX` asks `∃ ptrT nT, Consts top regs ptrT nT M`, and `Consts` includes the terms' pointer slot and the nine mask slots. The prologue branches to label 812 at instruction 21 (`beq a0, zero`) when the form has no terms, before `0x0(sp)` (instruction 23) and the masks (29 to 59) are written. On that path only the thirteen saves, the column's two slots and `nT` are in the frame, so `HX` does not hold and `epi` cannot be applied. Empty forms are real inputs: `vec![vec![Form::default(); N_TREES]; …]` reaches `form.evaluate` in `table_sumcheck`, and `fuzz_b1.py` runs `nt = 0`.
- **Evidence.** Instructions 14 to 23 and 812 of the listing; `maps/form_evaluate.md` itself says "`n = 0` to 812" in the prologue row.
- **Fix.** `epi` uses only the saves (`c1` to `c13`): state `HX` with those thirteen equalities instead of `Consts`. `tail_step` then proves a weaker `HX` unchanged. WFcommon section 5 asks that a cut predicate be checked at its program counter before a part uses it; the defence reports no such run for `HT`, `HM`, `H61`, `HX`, and one at label 812 would have caught this.

### R1-3 (major, process): `TryMapC` is `fuzzed` in `status.md` without a random-state run

- **Where:** `status.md` row of `Core.Array.ArrUsizeN2.TryMapNeverShortCircuitCH2be087e3`; `fuzz_b1.py`.
- **Issue.** WFcommon section 5 counts a contract as fuzzed only after a random-state run of at least 2,000 cases where the function has a leaf's interface, which `try_map` has. Its 22 fixture calls never reach `Fail`, a failed allocation, an empty `memory_low` or a column other than 0 and 1. The defence says so under "Where to look hardest" but the ledger says `fuzzed`.
- **Evidence, and the result.** I added a `try_map` mode to a scratch copy of `fuzz_b1.py` (random canonical and near-full heaps, `n ∈ {0, 1, 2, 3, 8}`, `memory` of 0 to 3 elements with spare capacity, columns in and out of range; checks: both claims, both buffers fresh and distinct and ending at most `τ + P`, `used` grown by exactly `P`, the frame, the exact stop). Seeds 9501 and 9511, 5,000 cases each: 0 failures (about 2,400 returns, 145 stops without room, 2,200 stops with `Fail` per seed). `post-off` caught (149 of 500). The patch is `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wb1/patch.py`.
- **Fix.** Commit that mode with its log. The contract itself needs no change.

### R1-4 (nit, already declared): `Bus.Shifted.run` at 3.1M heartbeats

Over WFcommon's 1M rule; the defence and `status.md` say so and the split at the loop head is under way. No action beyond that split.

### R1-5 (nit): `FieldPending.lean` is not verbatim from the commit it cites, and both pending modules are dead

- `FieldPending.lean` says "verbatim … (commit `88747d58a`)". At `88747d58a` F's files have neither `eMul_eq_halves'` nor `stackW_sub`; both are in the copy (they come from a later F commit). F's head has since dropped `frameW_of`, which the copy keeps, and added `keepAboveOut`.
- No committed module imports `Layout/Pending.lean` or `Layout/FieldPending.lean` (their only user is the uncommitted `wip/TableConstraints.lean`). The docstring's "re-points its users (`Layout/TableConstraints.lean`)" names a file that is not in the tree.
- **Fix.** Either drop both modules until a committed proof needs them, or correct the cited commit. Reconciliation stays mechanical: the lemmas F kept are textually F's.

### R1-6 (nit): `fuzz_b1.py` checks less of the heap post than its header says

- `check_heap`'s `D` parameter and its `new` list are unused. Drift is checked only in `claim` (as `p ≤ τ`); freshness only in `claim` and `claims_from`; nothing checks the allocator's state on return, or that `used` grew by the block's size. `shifted` and `constraints` check no heap post beyond the frame. The file header says "the heap post (new blocks fresh, drift at most `D`)"; the defence's sentence is the accurate one.
- The capture harness does check these against the shadow heap on the fixtures, and three of the five functions are proved, so this is a gap in evidence for `constraints` only.

### R1-7 (nit): two fuzz modes run states outside `Pre`

- `t_claims_from` moves twelve random words, which are not two `ColumnClaimAtH` claims with live buffers, and its `slot` (`SP + 0..56`) can overlap `arr` (`SP + 64..120`) by up to 16 bytes, against `ClaimsFromPre`'s apartness. The checks still pass, so nothing is hidden, but the header's "from a random state that meets its Lean `Pre`" is not true of this mode.
- `t_claim` uses only pointer 8 for the empty point; `t_shifted` varies it.

### R1-8 (nit): the mutations test only the functional reference and the stop

`post-off` and `stop-loose` mean what the defence says. Neither perturbs `out`, the live set or `P`, so no run shows that the frame check or the provenance check would fire. The capture harness has such negative controls (`neg_frame_inject`, `neg_window_store`), so this is cosmetic.

### R1-9 (nit): three private "readable slice" predicates beside F's `ESliceH`

`SliceAt` (`Claim/Defs`), `ReadAtH` (`Shared/Repr/Bus`) and `RdH` (`FormEval/Defs`) each restate "an `&[E]` argument, empty or readable". `ReadAtH` and `SliceAt` are justified (a block in use is needed across an allocation). `RdH` serves a no-heap callee, which is `ESliceH`'s case; consider `ESliceH` for `FormEvalC`'s column at the merge, so that B4 derives one predicate from `EVecAtH`, not two.

### R1-10 (nit): duplicated helpers

- `Bus.Claim.subK` is `Heap/Step.lean`'s `toNat_neg` under another name (its proof is `toNat_neg hc hk`).
- `Shared/Lemmas/Copy.lean`'s `le_alignSize` is the sixth copy in the faithful tree (`Alloc/Deallocate`, `Alloc/GrowCommon`, `BytecodeNew/Front/Outer`, `BytecodeNew/Members/RunStarts`, `Drop/DropGlueVecVecForm/Inner`). The Shared one is the right home; the others should be re-pointed at the merge.
- `mem0`, `mem0_frame`, `affR` and a header-store helper (`fin`, `hdr`) are written three times, once per proof file. The defence lists `readAtH_keep`, `hdr` and `fin` as not yet moved.
- `shl4` (`Claim`) and `shl4_ofNat` (`FormEval/Parts`) join about fifteen legacy variants; none is in `Shared/` or `CoreH`, so no rule is broken.

### R1-11 (nit): `Fail` is not in the `status.md` rows

WFcommon (R1-2 of batch I) asks that every frozen `Fail` be listed in its row. The rows of `TryMapC`, `ConstraintsC` and `FormEvalC` name only the contract. Add `TryMapFail`, `ConstraintsFail`, `FormFail` with one phrase each.

### R1-12 (nit): the worktree's oleans no longer witness this commit

Not a defect of the wave: `Bus/Claim.lean`, `ClaimsFrom.lean` and `Shifted.lean` have been edited in `leanVM-t12` since `f22fe211e` (and `Shared/Lemmas/Store.lean` added), so a later reviewer must build from the commit, as I did.

### R1-13 (nit): defence drift

- Section 2.6 calls `FieldPending.lean` verbatim from `88747d58a` (R1-5).
- Section 3 says a contract is fuzzed for all six; for `try_map` it then says there is no random-state mode (R1-3). The results table should say `fixtures only`.
- Section 1 lists `Form::evaluate` as "parts 3/7 … over `MulBlock` (stated)": with R1-1 and R1-2 two of the four theorems are over a false hypothesis and `epi` over an unreachable cut on one path.

### R1-14 (nit): `FormEvalC` is stated for every `env`, its parts need the image's bounds

`mono_step` takes `cols.length < 2^28`, which follows from `RdH`'s stack arm but, in the heap arm, only from a bound on `env.alloc.top`. `total` will need `hae` (or a bound) as the three proved functions do. No change to the contract.

## Answers to the brief's questions

1. **Six contracts:** faithful, two-sided, `Fail` and `P = D` right (both the `2 · alignSize (16 n)` and the `JUMP` allocation and `Fail` checked against the machine code), every written pointer a `Pre`-stated stack slot or a fresh block, provenance present for all five allocating contracts, non-vacuous and usable at the call sites.
2. **Three image theorems:** hypotheses exactly `hae`, `need`, and `MemcpyGH` at `GenF.Idx.Memcpy` (which T proves at that index and need); pins present; `Shifted.run` over the rule and declared.
3. **Pending copies:** `ClmulC` verbatim and stable; F's `ESliceH` change does not touch this wave; `FormAtH`/`TermAtH` identical to L's. Reconciliation is mechanical. `FieldPending` cites the wrong commit and is unused (R1-5).
4. **`Form::evaluate` parts:** `HT`, `HM`, `H61` match the code; `HX` is too strong for the empty form (R1-2); `MulBlock` is false as stated (R1-1).
5. **Fuzz:** the capture contracts' Python `Pre`s check the Lean conjuncts about addresses and blocks, or stronger ones (`FormEvalC` and `ConstraintsC` ask for a block in use where the Lean asks for the heap or 8 bytes), but not the representation invariants inside `EVecAtH` (`len ≤ cap`), so "Pre held at every call" transfers up to those; references match the Model; mutations mean what is claimed; gaps in R1-3, R1-6, R1-7, R1-8.
6. **Hygiene:** no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the new Lean; pins present; raises carry reasons; duplicates in R1-10.

## Verdict

**Not clean: fix R1-1 and R1-2 before any further `Form::evaluate` part builds on `MulBlock` or `HX`, and commit a `try_map` random-state mode (R1-3).** The three image theorems and the six frozen contracts can merge as they are.
