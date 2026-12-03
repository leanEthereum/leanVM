# Review, round 1: `TablesC` frozen (wave L3) and the `build_layout` follow-ups

- **Worktree / branch / head:** `leanVM-t14`, `formal/rv64mc-faithful-wl1b`, `41da39ae48`. Read-only review.
- **Scope:** (1) `TablesPre`, `TablesPost`, `tablesP`, `TablesC` as frozen at `294070a9af` in `Rv64mcFaithful/ProofF/Shared/Contracts/Layout.lean:139-167`, with `wl3-defence.md`, `maps/tables.md` (section 10 included), `fuzz_tables.py`, `contracts/tables.py` and the logs; (2) lightly, `e0b17163a8` and `f650e1796b` (mode `errpast`, `model_none`, the seven mutations, the `EC0`/`EC1` plan).
- **Checks run:** `lake build --no-build Rv64mcFaithful.ProofF.Layout.Tables.Cut` is up to date (rc 0); `tables` and `build_layout`'s `Err` tail disassembled from `out/genF.elf`; a charge model of `tables()` written from `crates/verifier/src/layout.rs` (`/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/sim.py`), which reproduces the measured 97,168 bytes exactly.

## Verdict

**Accept `TablesC` as frozen. No critical, no major finding. Seven minor findings**, of which m1, m3 and m4 are conditions on L2 and L3's freeze rather than changes to this statement. The `build_layout` follow-ups are sound at the depth checked.

## Answers to the questions weighed

### Is `TablesPost` true and two-sided; is the abort the only stop, and is it stated?

Yes on all three.

- **True.** The Model route compared the `Vec<Table>` read from memory with Lean's `tablesRust` on 2,650 returning calls, 0 differ. `read_vec` checks `len ≤ cap` and the overflow bound at every nesting level; the block comparison checks `BufH`'s sizes. `bs` fresh and the live set are checked against the shadow heap.
- **Two-sided.** `tablesRust` is a total constant and the Rust returns a plain `Vec`, so there is no `none` side to state. The post is the exact value, not an implication.
- **Only stop.** The disassembly of `0x80027bcc..0x8002a7e4` has exactly one `halt` call (`0x8002a7e4`, label 2822) and no `panic_bounds_check`, `capacity_overflow` or `ecall`. Its 16 distinct callees are the map's list. `ContractTH` states the stop as `HeapStop env.alloc τ tablesP` (`a0 = 2 ∧ ¬ Room`), and the `full` mode's 78 stops all passed `stop_exact`. This rests on L2 and L3 freezing their contracts with `HeapStop` only (m4).

### Does it give `build_layout` what it reads afterwards?

Yes.

- **Capacity.** `VecAtH`'s `cap` is existential (`cap ≥ len`), which is enough. `build_layout` never grows the tables or anything inside them. Its `Err` tail reads every capacity from memory before a free: `0x800268d8 ld a3, -0x18(s5)` then `slli 4` for each padding, `0x80026908 ld a0, 0x100(sp)` then `80·cap` for the tables' buffer, both guarded by `beqz`. No free has a constant-folded size, so rule 17's "capacity equal to the constant" does not apply. `BufH` ties each block's size to `alignSize (sz · cap)`, which is what `dealloc_site` needs. Rule 10 (pin the capacity) does not apply: nobody pushes.
- **Alignment and windows.** The slot is 8-aligned by `HdrH`. Every buffer is a block of `live'`, and `Canon.block` (`Rv64mc/Heap/Canon.lean:47`) gives `8 ∣ addr`, `bottom ≤ addr`, `stop ≤ top`, hence the heap window through `WindowsH`. Capacity-0 vectors (the empty monomials of `constant`) have no block and no pointer constraint, as rule 6 asks.
- **Distinct blocks.** `bs.Nodup` is not stated but follows from `live'.Perm (bs ++ live)` and `Canon.disj`; the fuzz checks it directly.
- **Opcodes below 6.** The exact value gives it, which is what excludes two of `build_layout`'s bounds checks.

### Is `tablesP = 2^18` provably enough, with L2 and L3 unfrozen?

Yes, with a margin of about 1.8 under the most pessimistic charging convention the campaign allows. Freezing now is acceptable; it does not need to wait.

`tables()`' callees and their peaks:

| callee | static sites | contract | P / D |
| --- | --- | --- | --- |
| inlined `allocate_first_fit` | 36 | P1 site lemma | `alignSize size` each |
| inlined `deallocate` | 45 | P1 site lemma | 0 |
| `col` | 33 | `ColC` (frozen, L1) | `colP` = 56 |
| `prod` | 18 | `ProdC` (frozen, L1) | `prodP` = 56 |
| `Form::add_scaled` | 14 | `AddScaledC` (frozen, L1) | `addScaledP f g cap`, a function of the capacity in memory |
| `E::pow`, `memset`, `keccak_f` | 5, 7, 1 | `EPowC`, `MemsetGH`, `KeccakFC` (frozen) | no heap |
| `Flushes::state_derived` | 4 | L2, **not frozen** | unknown |
| `Flushes::bytecode` | 4 | L2, **not frozen** | unknown |
| `Flushes::counted` | 3 (26 dynamic) | L2, **not frozen** | unknown |
| `Flushes::memory` | 1 | L2, **not frozen** | unknown |
| `Flushes::memory_cols` | 6 | L2, **not frozen** | unknown |
| `flushes_keccak` closure 3 | 2 (52 dynamic) | L2, **not frozen** | unknown |
| `flushes_arith` | 2 | L3, **not frozen** | unknown |
| `halt` | 1 | `HaltH` | none |

The charge model gives:

| quantity | bytes |
| --- | --- |
| peak above `τ` (measured, with reuse) | 58,616 |
| every allocation `alignSize`d, frees not credited (model, equal to the measured figure) | 97,168 |
| the same, with **every** push or insert on any `Vec` charged a full regrowth as if `cap = len` | 146,656 |
| `tablesP` | 262,144 |

The third row is an upper bound on what the composition can owe if L2 and L3 state exact, argument-dependent peaks in the style L1 already uses (`concatP`, `specExtendP`, `growsP` on the capacity in memory) and the cuts leave capacities existential, as `Cut.lean` does. It is more pessimistic than needed, since a callee tracks its own capacities exactly. Two consequences:

- `2^17 = 131,072` would **not** have been safe (146,656 exceeds it), so the defence's choice of `2^18` over `2^17` is right, and for a stronger reason than the one it gives.
- `2^18` fails only if L2 and L3 over-charge by a further 115,000 bytes, for example a crude 4 KiB constant per `counted` call (51 dynamic calls). L2 is the same track and can be held to the budget (m1).

### Is `D = P` right?

Yes. `tables` frees its temporaries, and the net live is 57,760, but `PostRel`'s `D` bounds the **end addresses** of the new blocks above `τ`, not their total size. The measured drift equals the peak (58,616): the last blocks allocated sit at the top. The post's `live' ~ bs ++ live` does not imply drift = total allocated; it says nothing about addresses. Under first fit with frees not credited, the only bound the proof can give on a block's end is `τ` plus the charge so far, so `D` = `P` = the charge bound is the smallest provable drift. A smaller true drift exists but would need an exact trace, which `WFcommon` section 4 reserves for cases where summaries compound; here they do not.

### Does `buildLayoutP = 2^22` still cover it?

Yes, by a factor of about 10. `build_layout` allocates 197,432 bytes in all (measured), of which `tables` is 97,168. Replacing that by `tablesP` gives 362,408. `stackOffsetsP n = alignSize (8 n)` (F3, `leanVM-t9`'s `Shared/Contracts/Multilinear.lean:136`) is a few kilobytes for both calls. Even a fourfold over-charge of everything outside `tables` stays under 700,000 against 4,194,304. `StackOffsetsC` is not yet in wl1b; L3 needs F3 merged first.

### WFcommon rules 1 to 17

| rule | status for `TablesC` |
| --- | --- |
| 1 (`Fail` reviewed) | no `Fail`; correct, the Model cannot fail |
| 2, 3 | not applicable (allocates; no `ContractXTH`) |
| 4 (`stop` hook) | `stop_exact` with `fail = False`; all 36 fixtures run |
| 5 (`DstOk` for written regions) | the slot is under `HdrH`, the only pointer argument |
| 6 (empty buffers) | `VecAtH`/`BufH` constrain nothing at capacity 0 |
| 7, 8 (alignment; off the free heap and the allocator's static) | holds: `EnvH.layout` puts heap ≤ static ≤ `stackLimit` and `alloc_ok` puts the allocator's static below the stack, so `HdrH`'s stack disjunct (`sp ≤ a`) is off both; the heap disjunct is inside a block in use |
| 9 (bottom-tested loops) | no argument-controlled loop |
| 10 (capacity pinned) | not needed, see above; inside `tables` the cuts take the "charge a regrowth per call" alternative, which the table above shows fits |
| 11 (chaining) | not applicable (one call) |
| 12 (every conjunct, every path) | covered, with the gap of m2 |
| 13 (`own.Nodup`) | `own = []` |
| 14 (`KeptH` is not a window) | the stack disjunct carries `a + 24 ≤ 0xc0000000` |
| 15 (Rust-only panics) | none in `tables`; see m4 for the callees |
| 16 (written slots apart from restated regions) | holds vacuously: the post restates no input region. The slot is written once, at label 2802 and after, through the copy at `sp + 0x10`; the frame is below the entry `sp`, the slot at or above it or in an entry block, and `bs` is fresh, so the slot cannot overlap anything the post describes |
| 17 (liveness) | the frame-slot pass (`liveness/tables_slots.txt`) finds no live slot missing from a cut; the unstated ones are the four `None` payloads and consumed tuples, read but never used. See m3 for what that asks of L2 |

### Fuzz adequacy

Adequate. Per conjunct: `own = []`, both `HdrH` disjuncts (stack on 1,387 calls, heap on 669), the convention, every header and element word of `VecAtH`/`TableAtH`, the value, `bs` Nodup and fresh, the live set, the frame with `Out`, peak, drift and the stop. The perturbed modes total 2,680 calls, above the 2,000 the rules ask. The `stack` mode randomises the whole frame-to-be and every register but `a0`, `ra`, `sp`, `gp`, `tp`, which is the evidence that the uninitialised reads of section 10 are harmless. Mutations hit `Pre`, the stop, the value, the heap post, the frame and `P`.

**Is `TablesPre`'s heap disjunct needed?** No: the one call site (`0x80025800 addi a0, sp, 0x100`) always takes the stack disjunct. It is harmless and I would keep it. It makes the contract stronger, not weaker; it is true (669 calls); it is the shared `HdrH` that `ColC`, `ProdC`, `AddScaledC` and `BuildLayoutC` already use, so the write-inside-a-live-block lemma exists; and removing it would change `Fx.pre` in the frozen `Cut.lean` and cost a second review round for no gain. Its only cost is one extra case at T32's three stores.

## Findings

### m1 (minor, freeze condition). `tablesP` rests on unfrozen peaks with no recorded budget

- **Where:** `Shared/Contracts/Layout.lean:156`; `wl3-defence.md`, "`tablesP`".
- **Scenario:** L2 or L3 freezes a crude constant peak (for example 4 KiB per `counted`), the sum over the 78 dynamic L2 calls, 2 `flushes_arith` calls and the inline sites passes `2^18`, and L4 finds `TablesC` unprovable after its 33 parts are written.
- **Fix:** record the budget where L2 and L3 will read it (their briefs, or `waves.md` section 6): at `tables`' arguments, the callees' peaks plus the 36 inline allocations must sum to at most `2^18`; the per-push-regrowth convention gives 146,656. Make the sum a freeze check of L2 and L3. Alternatively raise `tablesP` to `2^19` or `2^20` now, which costs nothing downstream (`buildLayoutP` has 3.8 MB of slack); I do not think that is necessary.

### m2 (minor). The fuzz checks the peak against `P`, not the charge the proof must bound

- **Where:** `contract-fuzz/fuzz_tables.py:133,147` (`tbsum` is printed, never asserted); `contracts/tables.py:115` (`tb-P-low` is `2^15`).
- **Scenario:** a `P` between the peak (58,616) and the charge (97,168), such as `2^16`, passes every mode, yet no proof that does not credit frees can reach it, and under first fit on a fragmented heap it may be false.
- **Fix:** fail a call whose `tbsum` exceeds `P`, and add a mutation at `2^16` that only that check catches.

### m3 (minor, freeze condition on L2). Closure 3 is passed uninitialised stack words

- **Where:** `maps/tables.md` section 10; labels 374 to 391 and the environment at `sp + 0x60`, `0x68`.
- **Scenario:** the cuts deliberately do not name `0x2c8`, `0x238`, `0x4b8` and `0x68` on side 1 (payloads of `None`). T6 loads them and hands them to closure 3. If L2's closure-3 contract constrains an `Option`'s payload word under tag 0, or its post depends on it, T6 cannot discharge its `Pre`.
- **Fix:** state in L2's brief that closure 3's `Pre` must hold for an arbitrary payload under tag `None` (for both lane words and for `missing`), and its post must not mention it.

### m4 (minor, freeze condition on L2 and L3). `HeapStop` only

- **Where:** `Shared/Contracts/Layout.lean:158-167`.
- **Scenario:** an L2 or L3 contract is frozen as `ContractXTH` with a `Fail` that `tables`' constant arguments cannot be shown to avoid; `TablesC`'s stop then has a disjunct it does not state.
- **Fix:** L2 and L3 freeze `ContractTH` with `HeapStop`, or a `Fail` that is provably false on `tablesRust`'s arguments. `tables` itself has no panic site (checked in the binary).

### m5 (minor, doc). The map's section 0 misstates the charge

- **Where:** `maps/tables.md:15`: "a summary `P` charging every allocation (no reuse credit) is a constant near 60 KB".
- **Fix:** the no-credit charge is 97,168; 58,616 is the peak with reuse. Say so, or point to the defence.

### m6 (minor, ledger). `status.md` row 119 says `frozen`

- **Where:** `campaign/faithful/status.md:119`.
- **Fix:** `fuzzed`, by the column's own definition.

### m7 (minor). Slot placement extremes are not fuzzed

- **Where:** `fuzz_tables.py`, modes `capture`, `stack`, `full`: the stack slot is always `sp + 0x100`.
- **Scenario:** none found by reading the code: the slot is touched only through `0x10(sp)` at the end, and the frame is below `sp`. `HdrH` also admits `a = sp` and `a + 24 = 0xc0000000`.
- **Fix:** optional: in `stack` mode, move the slot to `sp` on some calls.

## The `build_layout` follow-ups (light check)

- **Mode `errpast`.** Sound as a test of code the Model never reaches. It clears a tag after every guard, visits all three live exits (237, 216, 217 visits; the niche test is dead), and checks the tag, the code, the shadow heap, the frame and the saves. `post` accepts the `Err` only where `c.inj` is set, and `bl-errpast-strict` shows the gate is live.
- **`model_none`.** The honest modes now refuse an `Err` past the guards. This is stricter than before and consistent with the Lean post, given that the Model is `some` past the guards. That fact is asserted, not proved; the map already lists the lemma as optional.
- **The seven mutations.** Each is caught on every call (96 of 96, or 95 of 95).
- **`EC0`/`EC1`.** The plan matches the disassembly of the tail I read (`0x80026894..0x80026968`): capacities and sizes are loaded from the slots and registers the table lists. `s7` dead on purpose is right: its store lands in `Out`, and the post pins only word 0. Either route (the two cuts, or the guards-imply-`some` lemma) yields the second disjunct.
