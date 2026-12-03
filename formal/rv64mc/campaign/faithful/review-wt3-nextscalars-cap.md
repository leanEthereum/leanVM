# Review: NextScalarsC capacity conjunct (4cffacd71e, formal/rv64mc-faithful-wt3)

Verdict: **NextScalarsC capacity fits.** No statement change asked. Three optional non-statement items at the end.

## (1) True of the compiled code on every path

- Rust: `crates/verifier/src/transcript.rs:161-163`, `(0..count).map(|_| self.next_scalar()).collect()` into `Result<Vec<E>, _>`, so the iterator is `GenericShunt<Map<Range>>`: not `TrustedLen`, not an in-place source.
- nightly-2026-10-03 sources (`~/.rustup/toolchains/nightly-2026-10-03-*/lib/rustlib/src/rust/library`):
  - `core/src/iter/adapters/mod.rs:180` `GenericShunt::size_hint` lower bound is `0`.
  - `alloc/src/vec/spec_from_iter_nested.rs:24-34`: no first element gives `Vec::new()` (capacity 0, no allocation); otherwise `with_capacity(max(MIN_NON_ZERO_CAP, lower + 1))` = `max(4, 1)` = 4.
  - `alloc/src/raw_vec/mod.rs:168-176` `min_non_zero_cap(16) = 4` (size <= 1024).
  - `alloc/src/vec/mod.rs:4124` `extend_desugared` reserves `lower + 1 = 1` only when `len == cap`; `raw_vec/mod.rs:524-545` `grow_amortized` gives `max(2 cap, len + 1, 4) = 2 cap`.
  - So: 0 for count 0; 4 for 1..4; then the least `4 * 2^j >= count`. That is `collectCap`.
- Image (my probe, emulator on t7's `out/genF.elf`, harness copied from `wt2.py` at 4cffacd71e into the scratchpad, nothing written in t7): counts 0..69, 127, 128, 129, 255, 256, 257, 1000, 1024, 1025, 5000, each with the stream exactly `count` long and 3 longer: 160 runs, 0 mismatches. Count 0 returns cap 0, ptr 0x8, len 0 with no allocation; count 1 cap 4; 5 cap 8; 1000 cap 1024; 5000 cap 8192. Probe: `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/cap0/probe.py`.
- Err paths: the conjunct sits only in the `some` branch, where all `count` scalars were read, so length = count. Nothing is claimed of the dropped partial Vec.
- Large counts: `collectCap n = 2^64` for `n > 2^63` (wraps to 0 under `BitVec.ofNat 64`), which would contradict `EVecAtH`'s `len <= cap`. Not reachable: the `some` branch needs `count` scalars in a stream that `TranscriptAtH` places in memory, so `count < 2^60` and `collectCap count < 2^61`. No counterexample; if it were reachable the contract would be unprovable, not unsound.

## (2) Right word, right address shape

- `m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap ...)` (`Shared/Contracts/Transcript.lean:172-173`) is literally the shape of `VecAtH`'s first conjunct (`Shared/Repr/Vec.lean:53`), same base `a` (`ResultVecEAt ... (some _)` is `EVecAtH M a`, `Transcript.lean:155`). With `VecAtH`'s `cap < 2^64` the existential cap is forced equal to `collectCap count`.
- It is the capacity word, not the length: the emulator reads cap at slot+0, ptr at +8, len at +16 (`t2.py:370`), and the mutation run shows the two differ (cap 4 at len 1).

## (3) Python coverage

- `contracts/t2.py:373-374` checks exactly `cap == collect_cap(len)` after `len == len(vs)`; `collect_cap` (`t2.py:299-304`) mirrors `collectCap`. It compares against the returned length rather than `a2`; these agree on the ok path (the reference reads `min(a2, 2^20)` scalars), so it is the same conjunct.
- `wt2.py:232-233` checks slot+0 against `collect_cap(cnt)`, with `cnt` the argument.
- `scalars-cap-len` is a real mutation: it changes only the reference's expected capacity to the length, and is caught wherever count is not itself a capacity (137 of 300 in `run_wt2_peak_cap_mut_841.log`, 540 of 702 in `run_capture_mutation_t2_cap_824.log`); the uncaught ones are counts 4, 8, 16, 32, 64, where the mutant and the truth agree.

## (4) B's need and T's P

- B's copy (`leanVM-t12`, f45e17bd01, `Bus/Pending.lean:497-533`) is textually identical to T's `collectCaps`, `collectCap`, `collectP`, `NextScalarsC`. `TableSumcheckPost` (`Bus/TableSumcheck/Defs.lean:174-176`) pins each row's evaluations capacity as `collectCap rows[k].2.length`, which is `collectCap table.width` since the row's evaluations are `nextScalars width` (`Defs.lean:77`): exactly what this conjunct supplies, including width 0 (capacity 0).
- Consistent with P: `collectP` sums `alignSize (16 c)` over the same `collectCaps` whose last element is `collectCap`; the probe's buffer addresses on a fresh heap (ptr at `BOT + 16 * (4 + ... + cap/2)`) match that growth, and `tableSumcheckP` (`Defs.lean:112`) charges `collectP width` per row.

## Optional, not blocking (no statement change)

1. `contract-fuzz/wt2.py:229`: `cnt = rng.randrange(1, n + 1)` never tries count 0, and no capture has a count 0 call (the fixtures' counts are 1 to 92). The `0 for none` half of `collectCap` is covered by no committed run; my probe confirms it. `randrange(0, n + 1)` would cover it.
2. `contract-fuzz/wt2.py:232-233`: under MUT=1 the capacity failure returns before the peak check, so the `scalars-P-low` control on `next_scalars` now fires only at counts 8, 16, 32 (still fires: `FAIL peak peak scalars 192 128`).
3. `Shared/Contracts/Transcript.lean:163`: the edited docstring line is 183 characters, over the file's 120 width.
