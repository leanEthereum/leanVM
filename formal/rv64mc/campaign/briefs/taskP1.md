# Faithful image, batch P1: infrastructure and calibration before the proof waves

Read `campaign/faithful/review-p0.md` (majors R1-1 to R1-4, nits R1-5 to R1-12), `p0-defence.md`, `pilot-costs.md`, `heap-framework.md`, `taskP0.md`. Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-faithful` (head `842507faa`). Defence: `campaign/faithful/p1-defence.md` (copy to `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/runP1/DEFENCE.md`), in `REVIEW.md`'s form.

The point of P1: nothing the waves build on stays a hypothesis or a hand-copied helper, and one large function is closed end to end so that the waves' cost is measured, not projected (the review puts it at 300 to 700 agent-hours against the pilot's 150 to 250).

## Tracks

**A. Infrastructure (first; B and C consume it).**
1. One shared heap-step module (`alloc_step`, `dealloc_step`, `allocAt_keep`, `AllocMem`, `GhostOk.used_lt`, …) replacing the pilot's four copies; consolidate the duplicated counting-sort lemmas (P0 open item 4).
2. A contract shape whose precondition names `live` and `own`, and the standard shape for a callee that frees what it allocates and may abort (P0 "missed" item 2); `ContractH`/`ContractTH` used by machine proofs from now on (review R1-2).
3. Executor support for the new names (`Tactic/` or a new `TacticH/` if a change to `Tactic/` would rebuild today's proofs: prefer new modules; if `Tactic/` must change, one full rebuild, and today's proofs must still build): windows from `WindowsH` and the allocator's fields, `noCodeAt`, a callee's `WindowsH`, split `HoldsTH.post`, and the timeouts of `rv_staticH`/`rv_windowsH` on long store chains.
4. Sealed callee posts with `some`/`none` reading lemmas.
5. Re-point the pilot's proofs at the shared modules (no statement changes).

**B. The allocator (F2), after A.1.**
1. `deallocate`'s main theorem (`DeallocSpecTC`): fix the kernel's deep recursion in `backT` (draft `scratchpad/aff/BackT_draft.lean` if it still exists; else redo; cut the template smaller, `decide +kernel` on smaller literals, or restructure per `lean4-build-speed` skill guidance).
2. Prove D2's `RustAllocSpecT`, `FinishGrowSpecT`, `GrowSpecT` (all eight instances), `DoReserveSpecT` against the machine code, each scoped to `env.alloc = AllocEnv.image` (R1-6).
3. Derive `StackedOpening`'s local `DeallocSpecT` from `DeallocSpecTC` (R1-5).
4. Use `campaign/faithful/contract-fuzz/` to test any contract before proving it.

**C. `Bytecode::new` closed end to end (the calibration), after A.**
1. All 951 instructions: the `Filter` collect exporting `h.list.hi` and `c = cap m` and no unconditional abort (R1-1), the grouping loop, `block_members`' region, the loop over blocks, the IV, the entry.
2. Its whole-function contract: `ContractH` with `Room` at `outerBound k + newBound k`, the heap post at `blockBound`-derived bounds connecting to `blockMembersT_spec`/`newT_spec`, the exact result (the Model's `newRust`, two-sided), and the exact stop: none under `Room`.
3. Measure honestly: lines, agent time, heartbeats, per region kind (straight code with computed values, loops with real invariants, allocator call sites), into `pilot-costs.md`; then re-project the waves with the review's critique (R1-3) answered: compare with the previous campaign's 24.5 lines per instruction, include review rounds and exact stops.

**D. Nits** R1-7 to R1-12 (heartbeat raises justified beside each, docstring names, `newT_spec` exporting more than the peak if C needs it, `MemsetH`'s `a0`, `Llff.lean`'s "exact model" header stating the `bottom + 8` exception, the duplicated `HaltH`, template-count drift).

## Rules

As in P0: new modules, today's proofs untouched and building (`lake build Rv64mc Rv64mcFaithful` at every commit), no `sorry`/axioms/`native_decide`/`bv_decide`, axiom pins, heartbeat raises per declaration at about 1.5x measured with the reason beside it, `timeout` and rc on every build, `free -g` checked, at most three heavy builds at once, wait on PIDs (never `pgrep -f`), nothing left running, commits per finished item ending with the Co-Authored-By line (`-c user.name=scaraven -c user.email=sc4raven@gmail.com` if git lacks an identity; never change config; never push), no em or en dashes, lines at most 120 characters. Sub-agents allowed, each with a precise brief and its own modules.
