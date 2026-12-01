# Adversarial review, round 1: batch P1, tracks A and B (and the D nits)

Reviewed: `leanVM-t11`, `git diff 8fcba8f75..e692b0c9d -- formal/rv64mc ':!…/BytecodeNew/Cut.lean' ':!…/Heap/BlockMembers'` (commits 3be2c5ed5, a5d62d426, 57c61bcde, e692b0c9d; the C commits ignored), the brief `taskP1.md`, `DEFENCE-draft-A.md`, `review-p0.md`. Nothing in the worktree was edited and its git state was not touched. Scratch work: `scratchpad/runP1/rAB/` (`diff.patch`, a copy of the fuzzer in `fz/`, logs).

## Verdict

**Clean: no important finding.** Every `Pre` the new proofs consume is discharged inside kernel-checked proofs; the three remaining hypotheses (`MemcpyH`, `HaltH`, `AbortsH` at `capacity_overflow`) are faithful to the code (read against the templates and fuzzed); `alloc_image` gives every allocator contract the pilot's statements take; the R1-6 premise is outermost and only weakens hypotheses; the pilot statements re-pointed in track A are unchanged. Nine nits, the most useful being R1-1 (two of the three remaining hypotheses are a 12-instruction chain that could be proved now) and R1-2 (no machine proof yet consumes the new call lemmas).

## 1. Claims checked

| claim (defence) | check | result |
| --- | --- | --- |
| A: one copy of the heap-step lemmas, the pilot's statements | `alloc_step`/`dealloc_step` signatures diffed against `a5d62d426^:BytecodeNew/Heap.lean` | identical; `allocAt_keep` drops its `hwin` premise (weaker), `GhostOk.used_lt` unchanged |
| A: `ContractH`/`ContractTH` `Pre` reads `live own τ`; `ScopedH`/`ScopedTH`; four call lemmas; `HeapStop.mono`; `HaltH` once | read `CoreH/Contract.lean` | as claimed; `ScopedTH.call` hands back `AllocAt … live` and `hi ≤ τ` via `GhostOk.hi_le_of_same`; `HeapStop.mono` is right way round (`Room τ₀ P₀ → Room τ P` from `τ + P ≤ τ₀ + P₀`) |
| A: no pilot theorem statement changed; `Dup0` identical | diff of every pilot module in `a5d62d426` (`theorem`/`def`/hypothesis lines) | only removed duplicate helpers, a rename (`holesAt_congr` to `holesAt_one`), `HaltH` moved; `dup0`'s statement untouched |
| A: `Rv64mc/{Core,Tactic,Proof,GenF,Model}`, `lakefile.toml` untouched | `git diff --stat 8fcba8f75..e692b0c9d` on them | empty |
| A: P0 item 4 has nothing left | `Radix.lean` header | its one copy is the Model's private lemmas, Model frozen: accepted |
| A, D: R1-7, R1-8, R1-10, R1-11, R1-12 | read the hunks | done, except R1-7 for `Deallocate/Empty.lean` (nit R1-4 below) |
| B1: `Deallocate.total`, `total_image`, no `env.alloc` premise, no heartbeat raise, `DeallocateDefs.lean` unchanged | read; `git grep maxHeartbeats` in `Alloc/Deallocate*`; `DeallocateDefs.lean` absent from the diff | as claimed |
| B1: fuzz `dealloc 20000 11`: 18,758 ok, 1,242 ok at `bottom` | rerun from a scratch copy | reproduced exactly |
| B2: R1-6 premise on `RustAllocSpecT`, `FinishGrowSpecT`, `GrowSpecT` (so `GrowOneSpecT`, `DoReserveSpecT`); summaries and call lemmas take `hae` | `Hyps.lean`, `Calls.lean` hunks | as claimed; premise is outermost (`env.alloc = AllocEnv.image → ∀ h live, HoldsTH …`); every pilot user already had `hae` (`F.hae` in `Collect.lean`) |
| B2: R1-5 `deallocSpecT_of_specTC`, `Fx.hD` derived | `StackedOpening/Defs.lean`, `Region.lean` | proved; `Fx` also gains a `hae` field (nit R1-5) |
| B2: `alloc_image` from `MemcpyH`, `HaltH`, `AbortsH` only | statement of `Alloc/Image.lean`; signatures of every `total`/`total_image` | as claimed; covers every allocator hypothesis named in `BytecodeNew`, `RingSwitch`, `StackedOpening` (`git grep`: `AffSpecT`, `DeallocSpecTC`, `RustAllocSpecT`, `DoReserveSpecT`, `DeallocH`/`DeallocSpecT` derived) |
| B2: eight `grow_one`s are one template up to two constants | `GrowOneTmpl.tmpl_u16 … := rfl` | kernel-checked `rfl` |
| B2: `DropGlueVecVecFormImage.total_image` has no users | `git grep` | none |
| B2: fuzz logs 7101 to 7105 | read; reran `grow_one 5000 9101`, `do_reserve 5000 9102` | no failure |
| Trust | `grep` of the added lines | no `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `skipKernelTC`; every `total_image`, `alloc_image`, `Deallocate.total`, the call lemmas pinned at `[propext, Classical.choice, Quot.sound]` or fewer |
| Build | `lake build Rv64mcFaithful.ProofF.Alloc.Image …DeallocateImage …Heap.Calls Rv64mc.TacticH.SymTH …RingSwitch.Dup0 …StackedOpening.Region …DropGlueVecVecFormImage …Heap.Sealed …RingSwitch.Err --no-build` (HEAD `af56db7b3`, which changes none of these modules since `e692b0c9d`) | `All targets up-to-date (5110 jobs)`, rc 0 |
| Hygiene | every changed Lean file at `e692b0c9d`, by characters | no line over 120, no em or en dash |

**Faithfulness of the remaining hypotheses.**
- `HaltH`: the template is `li a0, 2; li t0, 0; ecall` (`GenF/Tmpl/VerifierRv64/Halt.lean`), no stack: need 0 is right.
- `AbortsH` at `capacity_overflow`: the template loads two data addresses and `a1 = 0x23` and calls `panic_fmt`, whose template sets `ra` and calls `halt`. It never returns, and stops with `a0 = 2` from any state: true. Fuzzed (`aborts`, 3,300 runs over the three abort entries).
- `MemcpyH`: both ranges 8-aligned in the heap and apart is exactly what `finish_grow`'s realloc path has (old and new blocks, distinct blocks in use); bytes copied, writes within the stack and the destination's doublewords. Fuzzed in P0 (2,000) and here (`memcpy_gen`).

**Site lemmas.** `alloc_site` takes `AffPost` and `AffW` as stated plus the caller's `used + size` store (`hv : v = m1.getMem a + m1.getMem s`, the slot's size word), and `dealloc_site` takes `DeallocPost` and `DeallocW` as stated plus `used - a1'` (`hv : v = m1.getMem a - r' .x11`), which is the inlined `GlobalAlloc::{alloc,dealloc}` as the image does it. Their extra hypotheses (`hslot`, `hslot'`, `hself`, `hok`, `Offs`) are the call site's facts. `FinishGrow.lean` uses both (17 references).

## 2. Findings

### R1-1 (nit). `HaltH` and `AbortsH` at `capacity_overflow` are a 12-instruction chain left as hypotheses

- **Where:** `Alloc/Image.lean` (`alloc_image`'s `hH`, `hC`), `CoreH/Contract.lean:143` (`HaltH`), `Deallocate/Merge.lean:47` (`AbortsH`).
- **Issue:** the brief's point for P1 is that nothing the waves build on stays a hypothesis. `halt` is 3 instructions, `panic_fmt` 2 (calls `halt`), `capacity_overflow` 7 (calls `panic_fmt`). The legacy tree proves the same `halt` in 12 lines (`Rv64mc/Proof/Runtime/HaltT.lean`, `halt_aborts`), and `HandleError.total` already shows a `rv_autoTH … using [hC]` one-liner for this shape. Proving them would leave `MemcpyH` the closure's only machine hypothesis, and `needC` would be 0 (none of the three opens a frame), so `alloc_image`'s `48 + needC ≤ need` disappears.
- **Evidence:** `sed -n '/def c0/,/^$/p'` of `GenF/Tmpl/VerifierRv64/Halt.lean`, `GenF/Tmpl/Core/Panicking/PanicFmt.lean`, `GenF/Tmpl/Alloc/RawVec/CapacityOverflow.lean`.
- **Fix:** prove `HaltH` at the image (`rv_autoTH`, or port `halt_aborts`), `AbortsH` at `panic_fmt` and `capacity_overflow` from it, and drop `hH`, `hC` from `alloc_image` and the `total_image`s. Also define `HaltH` as `AbortsH env p i 0` (nit R1-7).

### R1-2 (nit). No machine proof consumes the new call lemmas yet

- **Where:** `CoreH/Contract.lean` (`ContractTH.call`, `ContractH.call`, `ScopedTH.call`, `ScopedH.call`), `Heap/Calls.lean` (`rustAlloc_call`, `grow_call`).
- **Issue:** R1-2 asked that a machine proof exercise `HeapStop` and the contract shapes. Track A provides the shapes and proves the call lemmas, but at `HEAD` (C's commits included) `git grep` finds `ScopedTH`, `ScopedH`, `ContractH.call`, `rustAlloc_call`, `grow_call` only where they are defined. B's machine proofs are exact `*SpecT` contracts and call their callees through `HoldsTH.call` and `alloc_site`/`dealloc_site`, which is appropriate for the allocator itself. So whether the call lemmas' hypotheses fit what `rv_symTH` leaves at a call (`hpre` at `updReg regs .x1 ret`, the `hk` binder order) is untested. The defence does not claim a use, so this is not drift, but A.2's "used by machine proofs from now on" is so far untested.
- **Evidence:** `for s in ScopedTH ScopedH ContractTH.call ContractH.call rustAlloc_call grow_call; do git grep -l "$s" HEAD -- 'Rv64mcFaithful/*.lean' 'Rv64mc/CoreH/*.lean'; done`.
- **Fix:** make track C's first allocator-calling region go through `rustAlloc_call`/`grow_call` (or `ContractTH.call`), and record in the C defence that it did.

### R1-3 (nit). `ContractH.call` has no axiom pin

- **Where:** `CoreH/Contract.lean`, "Axioms" section: pins `ContractTH.call`, `ScopedTH.call`, `ScopedH.call`, not `ContractH.call`.
- **Fix:** add the pin.

### R1-4 (nit). R1-7 is not fully closed; `pilot-costs.md` says it is

- **Where:** `Alloc/Deallocate/Empty.lean:25` (`set_option maxHeartbeats 260000 in` with no figure or reason beside it), `DeallocateCex.lean:128` (`maxRecDepth 100000`, no reason); `pilot-costs.md` item 5: "Every raise now carries its measured figure and reason beside it".
- **Evidence:** `git grep -n -B1 "maxHeartbeats\|maxRecDepth" e692b0c9d -- Rv64mcFaithful`. Track B touched `Alloc/Deallocate/` and left `Empty.lean` as it was.
- **Also:** `FinishGrow.total`'s 4.5M is 1.5 times the bisection's upper end (2M to 3M), so up to 2.25 times the true figure; one more bisection step would bring it to the brief's 1.5x.
- **Fix:** measure `emptyT`, put the figure and reason beside both raises, or reword the `pilot-costs.md` sentence.

### R1-5 (nit). `Fx` gains a `hae` field the claims do not mention

- **Where:** `StackedOpening/Region.lean` (`Fx`: `hD` replaced by `hTC` and a new field `hae : env.alloc = AllocEnv.image`).
- **Issue:** the defence's B2 claim says `Fx`'s change is "a hypothesis replaced by the proved contract's statement". It also narrows the region to the image's allocator, a new hypothesis. That is harmless, since every intended use is at the image and `deallocSpecT_of_specTC` needs it, but it is a statement change the claim leaves out.
- **Fix:** say so in the defence.

### R1-6 (nit). New generic helpers in pilot or allocator modules, and a triplicated lemma

- **Where:** `StackedOpening/Defs.lean` (`holdsTH_of_forall_frame`, a frame-weakening twin of `Alloc/Hyps.lean`'s `HoldsTH.of_forall`; `size_le_sum`); `toNat_neg` in `Alloc/RustAlloc.lean:51` and `Alloc/GrowCommon.lean:263`, and the same statement as `toNat_add_neg'` in `Alloc/Deallocate/Walk.lean:153`.
- **Issue:** P1's point includes "no hand-copied helper". The defence's "Not done" says `toNat_neg` exists twice. It exists three times, under two names. It does not mention `holdsTH_of_forall_frame`, which belongs beside `HoldsTH.of_forall` in a shared module (with `HeapW.mono_own`, already listed as not done).
- **Fix:** move `HoldsTH.of_forall`, `holdsTH_of_forall_frame`, `HeapW.mono_own` and one `toNat_add_neg` to `CoreH` or `Heap/Step.lean`; correct the count in the defence.

### R1-7 (nit). `HaltH` is `AbortsH` at need 0, under a second name

- **Where:** `CoreH/Contract.lean:143` and `Deallocate/Merge.lean:47`: the same `HoldsTH` (precondition `True`, postcondition `False`, write set `False`, stop `a0 = 2`), `HaltH` with need 0.
- **Fix:** `def HaltH env p i := AbortsH env p i 0` with `AbortsH` moved to `CoreH/Contract.lean`, or one name for both.

### R1-8 (nit). Fuzzer lines over 120 characters

- **Where:** `contract-fuzz/emu_fast.py:120, 147, 156, 175` (123 to 129 characters), `bytecode_new.py:73, 369` (121).
- **Fix:** wrap them.

### R1-9 (nit). "Sealed" posts are not sealed

- **Where:** `Heap/Sealed.lean`.
- **Issue:** the brief's A.4 asks for sealed callee posts. The defence explains why the posts stay reducible (the pilot's continuations unfold them) and gives the `↔` reading lemmas instead. That is acceptable, but the module name promises more than it does, and nothing stops a new proof from unfolding a post.
- **Fix:** none required; optionally state in `Sealed.lean`'s header that new proofs read posts only through these lemmas.

## Reproduce

```
S=scratchpad/runP1/rAB
python3 -I $S/fz/fuzz.py $S/fz $S/genF.elf dealloc 20000 11     # dealloc 20000 [('ok', 18758), ('ok p=bot', 1242)]
python3 -I $S/fz/fuzz.py $S/fz $S/genF.elf grow_one 5000 9101   # none 1091, some 1429, some cap=0 2480
python3 -I $S/fz/fuzz.py $S/fz $S/genF.elf do_reserve 5000 9102 # none 1529, ovf stop 1433, some 786, some cap=0 1252
```
