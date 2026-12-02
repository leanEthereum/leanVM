# Review A of batch I (interface freeze), `51668e0ce..cd4563331`

Scope: the new contract shapes and call lemmas in `Rv64mc/CoreH/Contract.lean`, `Rv64mc/CoreH/HoldsT.lean` and `Rv64mcFaithful/ProofF/Heap/Calls.lean`. The tooling, `capture.py` and the layouts were not reviewed. The worktree was not edited (`git status` clean afterwards).

## Verdict

**Sound and non-vacuous, but not clean: one major finding (R1-1) to settle before any wave freezes a contract in the exact-stop shape.** It is a statement and wording fix, not a proof problem. Everything else is a nit.

## What was checked

- **Build state.** `lake build --no-build` of `Heap.Calls`, `BytecodeNew.Cut` and `RingSwitch.Defs`: `All targets up-to-date (4940 jobs)`, rc 0. The defence's full build of `Rv64mcFaithful` was not rerun.
- **Trust.** The forbidden-token grep over the Lean diff gives 0 hits. Every new theorem has an axiom pin in the diff.
- **Moves.** `HoldsTH.of_forall` and `HeapW.mono_own` keep their statements. `HoldsTH.mono_pre` is `mono_pre'` with `Pre'` implicit after `h`. No stale reference to the old names remains.
- **Probe.** `scratchpad/review/wiA/Probe.lean`, compiled with `lake env lean` against the worktree's oleans (rc 0, no `sorry`), checks four things:
  - `HoldsTH.call_keep_apart` unifies with the frozen `KeccakH` at a stack `out`, and `hout` closes by `omega` from `env.alloc_ok`, `env.layout`, `env.stat_le_stack` and `sp ≤ out`.
  - `HoldsTH.call_keep` unifies with `MemcpyGH` for a destination inside a live block `b` (`b.addr ≤ dst/8*8`, `dst + n ≤ b.stop`), and `hout` closes from `Canon.block` and `AllocEnv.Ok`.
  - `ContractTH.toXTH` instantiates at `Fail := True`.
  - A bare-`a0 = 2` stop is a `ContractXTH` at `Fail := True`.

## Answers to the brief's questions

- **Soundness and non-vacuity.** Sound: every lemma is a kernel-checked consequence of `HoldsTH.call`, `mono_stop` or `mono_pre`, with no new hypothesis on the environment. Non-vacuous: every proved `ContractTH` (the grow and alloc contracts) is a `ContractXTH` by `toXTH`, and `ScopedXTH` adds only `own = []`, as `ScopedTH` does.
- **The stop and `BoolVerdict`.** Stops are kept in one direction only: a stop implies `a0 = 2 ∧ (¬ Room ∨ Fail)`. The converse (a return implies `¬ Fail`) is not in the shape (R1-1). `Fail` can be anything, including `True` (R1-2). That is not a soundness leak, because a callee's stop reaches the caller only through `hstop`, which the caller must map into its own stop, and `main`'s stop sits in the end statement.
- **Composition through calls.**
  - `ScopedXTH.call` lifts the no-room part correctly: `¬ Room τ P` and `τ + P ≤ τ₀ + P₀` give `¬ Room τ₀ P₀`, and `Fail` is handed over unchanged at the callee's arguments and `τ`. Dropping `regs₀ m₀` is right, since no `HeapStop` wrapper is left to carry them.
  - `call_keep`'s side conditions are the minimal ones. `Out` must miss the allocator's static and, inside the heap, lie in a block of the current `live`. The stack part is discharged internally. The ghost `g` comes back unchanged, so the caller's `hτ` survives.
- **Use at real call sites.**
  - `memcpy` or `keccak_hash` into the caller's stack: `call_keep_apart` (probe).
  - `memcpy` into a live `Vec` buffer: `call_keep` (probe).
  - `Transcript::merkle` returning a live `Vec`: the existing `ContractTH` or `ContractXTH` with `bufs` and provenance, and `ContractTH.call`. Nothing new is needed, but `waves.md` still calls it scoped (R1-6).
  - Growth through `&mut Vec`: unchanged from `ContractTH` (`own` holds the old buffer). `ContractXTH.call` gives the same continuation.
- **Hidden hypotheses.** None found. `toTH`'s `hF` receives `Pre` and `HeapPre` only (R1-5).

## Findings

### R1-1 (major): the exact stop is one-sided, so a callee may "return" under `Fail` with a post that says nothing

- **Where.** `ContractXTH` and `ScopedXTH` (`Contract.lean`), the header's "stops with `a0 = 2` exactly without `Room` or where the Model fails", and `WFcommon.md` section 3, second bullet.
- **Issue.** The shape bounds the stop set from above and puts no constraint on returning when `Fail` holds. `WFcommon` 3 prescribes the post `∀ v, Model = some v → result = v` for a function whose mirror is `Option`. Under `Fail` (Model `none`) that post is vacuous. The continuations of `ContractXTH.call` and `ScopedXTH.call` receive only `Post`, so a caller that cannot exclude the callee's `Fail` before the call must continue from an unconstrained result. It can then prove neither memory safety of the next indexed access nor a two-sided post (`none => Err tag`: the caller's Model is also `none`, and the proof would have to show an `Err` return from garbage). The real binary never returns there, so the stronger statement is true and provable by the callee's owner. The shape and the rule just do not ask for it.
- **Evidence.** The definition's stop is `r' .x10 = 2 ∧ (¬ Room … ∨ Fail …)` and `Post` is free. `ContractTH.toXTH` holds for any `Fail` (probe T3), which shows `Fail` is only an upper bound. P1's `NewContractT` already does the right thing in its `some` branch (`NewPost` asserts `newFullT … = some`).
- **Suggested fix.** Either:
  - bake it in: the post of `ContractXTH` becomes `¬ Fail live own τ regs m ∧ Post …` (then `toXTH` needs `Post → ¬ Fail`, or holds only at `Fail := fun … => False`); or
  - keep the shape and change `WFcommon` 3 to require `∃ v, Model = some v ∧ result = v` (any post that implies `¬ Fail`), with a line in the review checklist.

  In both cases, reword the header: "exactly" reads as an iff.

### R1-2 (nit): `Fail` is unconstrained, and `Fail := True` degenerates the stop to a bare `a0 = 2`

- **Where.** `ContractXTH`, `ContractTH.toXTH`.
- **Issue.** Nothing ties `Fail` to the Model. It may read the ghost `live own τ`, so it can also restate a room condition at another peak. A contract with a too-large `Fail` is weak, not unsound: a `HeapStop` caller must prove `Fail → ¬ Room τ₀ P₀`, an exact-stop caller `Fail_callee → Fail_caller`, and `main` must end at `decodeInput words = none`. The discipline therefore rests on review of each frozen `Fail`.
- **Evidence.** Probe T3 and T4.
- **Suggested fix.** In `WFcommon` 2: `Fail` is a named Model predicate of the arguments (`Model.f … = none`) and reads `τ` or `live` only with a stated reason (as `NewContractT`'s trace does). Give `status.md` a column or note listing each exact-stop contract's `Fail`.

### R1-3 (nit): `ContractXTH.call` has no peak lift, and the exact stop has no name or `mono`

- **Where.** `ContractXTH.call` against `ScopedXTH.call`.
- **Issue.** `ScopedXTH.call` takes `τ₀ P₀` and `hP`. `ContractXTH.call` hands over `¬ Room τ (P …)` raw, and there is no analogue of `HeapStop.mono`. Every user will rewrite `hs.imp_left fun hr hr₀ => hr (by unfold Room at hr₀ ⊢; omega)` by hand.
- **Suggested fix.** A named `XStop ae τ P fail r'` with `XStop.mono` (peak and `Fail`), or give `ContractXTH.call` the `τ₀ P₀ hP` form.

### R1-4 (nit): no stated shape for a no-heap function that can panic

- **Where.** `WFcommon` 2, first table row ("`False`, or the exact panic stop below").
- **Issue.** The exact stop below mentions `Room`, and a plain `HoldsTH` has no `τ` or `P`. `call_keep` is generic in `Stop`, so `Stop := fun regs m r' _ => r' .x10 = 2 ∧ Fail regs m` works, but the form is not written down and tracks F and T will each invent one.
- **Suggested fix.** One sentence, or a definition, fixing that form.

### R1-5 (nit): `toTH`'s `hF` sees only `Pre` and `HeapPre`

- **Where.** `ContractXTH.toTH`, `ScopedXTH.toTH`.
- **Issue.** `HoldsTH.mono_stop` gives the weakening `Pre` but not `env.Static m` or `WindowsH`. A `Fail` excluded only through static-table contents cannot be discharged there. No such case is known today.
- **Suggested fix.** Note it. If it bites, use a `mono_stop` variant that passes `env.Static`.

### R1-6 (nit, drift): `MerkleC` is still `scoped` in `waves.md`

- **Where.** `waves.md` 2.3 and 3.1 against `status.md` line 149 and the defence 1.4.
- **Issue.** The frozen-contract table disagrees with the ledger, and T3 will read `waves.md`.
- **Suggested fix.** Correct the row to `alloc`, with `bufs` and provenance.

### R1-7 (nit): `call_keep` matches only `fun regs m a => StackW env (regs .x2) (Out regs m) a`

- **Where.** `HoldsTH.call_keep`, `call_keep_apart`.
- **Issue.** This is fine for `KeccakH`, `MemcpyGH` and `MemsetH` (the first two confirmed by the probe). A future no-heap contract stated with another, extensionally equal write set will need `mono_post` first.
- **Suggested fix.** Say in `WFcommon` 2 that no-heap contracts state `W` in exactly this form.

## Defence claims

- **Verified:** "No existing statement changed"; the token grep; the axiom pins being present; the per-module build state; the "Why" paragraph's discharge patterns for `ScopedXTH.call` (they type-check in shape).
- **Not verified:** the full-build timing and everything in the defence's section 1 (tooling, capture, layouts).
