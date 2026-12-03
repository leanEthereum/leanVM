# Map: `verifier::layout::build_layout` on the faithful image (wave L1b, contract only)

The template is `Rv64mc/GenF/Tmpl/Verifier/Layout/BuildLayout.lean` (1,448 instructions, `GenF.Idx.Verifier.Layout.BuildLayout`, 54 back-edges, 62 call sites), the Rust `crates/verifier/src/layout.rs` (`fn build_layout`), the Model `Model.buildLayoutRust` (`Rv64mc/Model/Layout.lean`). This file records the interface the frozen `BuildLayoutC` (`Rv64mcFaithful/ProofF/Shared/Contracts/Layout.lean`) states; the cut into parts (`waves.md`: 12) is wave L3's.

## Entry

- `a0`: the result's slot, `Result<Layout, VerifierError>` (192 bytes). `walk` passes a slot on its own stack.
- `a1`: `&Bytecode` (64 bytes, `GenF.Layouts.Bytecode`); the code reads only `len` (offset 24), once, and stores the pointer in the layout (`Layout.bytecode`, offset 144). On the capture it lies on `walk`'s caller's stack.
- `a2`: `log_memory`.
- `a3`, `a4`: the rows' slice `&[u64]` (pointer, length). `walk` passes `announced[1..1 + N_TABLES]` collected into a heap `Vec`, so the length is always 6.
- Prologue: `sp -= 0x240`.

## The slot (sret)

`GenF.Layouts` prints no `Result<Layout, VerifierError>`. Read off the code: niche-encoded in the first word (`Layout.tables`' capacity). `Err` stores `2^64 - 1` at `a0 + 0` and the `VerifierError` discriminant at `a0 + 8` (15, `AnnouncedTableSizes`, at the guards' exit, label 162; the inlined `log2_strict` joins at label 163 with its own code); `Ok` is the `Layout` itself at `a0` (`GenF.Layouts.Layout`: `tables` 0, `push` 24, `pull` 48, `count` 72, `placements` 96, `table_log_heights` 120, `bytecode` 144, `log_memory` 152, `log_bytecode` 160, `stack_log` 168, `keccak` 176). The contract pins only the tag word on `Err` (the Model is an `Option`).

## Callees (call sites)

`allocate_first_fit` 18 (inlined allocations), `__rust_alloc` 1, `deallocate` 13, `do_reserve_and_handle` 6 (the three `extend`s and the column sizes' `extend`s), `memcpy` 5, `memset` 2, `tables` 1, `stack_offsets` 2, `drop<Vec<BusBlock>>` 3 and `drop<Vec<Vec<Form>>>` 2 (the common `Err` tail's, below), `capacity_overflow` 1 (`0x800264bc`, from three branches), `halt` 1 (`0x800265e0`, the target of every inlined allocation failing), `panic_bounds_check` 7 (the table below).

## The `Err` exits

Two writers of `Err`. The guards' (`log2_strict` at `0x800255a0` with code 1, the size checks with code 15 at `0x800257a0`, both storing at `0x800257a4` through the entry's `a0`) allocate nothing. Past the guards, the placements' `Err` (`VerifierError::CommittedSize`, code `0x1c`) is reached by three exits, all confirmed against the listing:

| exit | branch | condition | path |
| --- | --- | --- | --- |
| column 0 has no offset | `0x800267b8 beqz a0 -> 0x80026804` | `offsets[0]`'s tag (`ld a0, 0(s3)` at `0x800267b0`) is 0 | `li a0, 0x1c`, then the common tail |
| a later own-block column has none | `0x80026a04 beqz a2 -> 0x80026ac4` | `offsets[column]`'s tag 0, `column <= 65` or `column >= 131` | frees the partial placements (`0x80026af0`, when their capacity is not 0), then the common tail |
| `QKECCAK` has none | `0x80026a3c beqz a3 -> 0x80026ac4` | `offsets[4]`'s tag 0 at a q_keccak slot (columns 66 to 105) | as the previous row; reachable from a state only if column 4 was read with its tag set, since column 4 is an own-block column read first (`0x80026a04` exits there otherwise) |
| the collected `Result`'s niche | `0x80026abc bne s1, a1 -> 0x80026810` falls through | the placements' capacity is `2^64 - 1` | dead: a capacity is never `2^64 - 1` |

The common tail `0x80026810..0x80026968` stores `2^64 - 1` at `sret + 0` (`t1`, the `sret` saved at `0x18(sp)`), the code at `+8` and `s7` at `+16`, then frees the offsets (`0x80026834`), the kappas (`0x80026860`, when their capacity is not 0), `count`, `pull` and `push` (`drop<Vec<BusBlock>>` x 3, `0x80026878..0x80026890`), each table's padding (`0x800268f4`) and its two `drop<Vec<Vec<Form>>>` (`0x800268c0`, `0x800268cc`), the tables' buffer (`0x8002692c`) and the heights (`0x80026958`, when `a4` is not 0), and returns through the epilogue at `0x800257b0`. The index list, the sizes and `stack_offsets`' result are freed before the placements, at `0x80026600..0x80026668`. So every block the call allocated is freed on these exits (`live' ~ live`) and the tag is written; the code fails exactly where `placementRust` does (`0x800269ec..0x80026a54` is the Rust's three-way `match`). The Model never fails there (every column but a q_keccak slot and an output lane has an offset), so the exits are reached only from states off the Model: `fuzz_build_layout.py`'s mode `errpast` builds them.

## Panics

Eight non-allocator stops, all unreachable under `BuildLayoutPre`, but only two of them because of `rows.length = 6`:

| panic block | branch | index and bound | excluded by |
| --- | --- | --- | --- |
| `0x80026b20` | `0x80025ddc bgeu a0, 6` | `table.opcode` into the static count-columns array of 6 | `tables()`'s value (opcodes 0 to 5), not the rows |
| `0x80026b5c` | `0x8002618c` | `heights[table.opcode]`, bound `0x40(sp) = min(a4, 6)` | `rows.length = 6` and opcodes below 6 |
| `0x80026b70` | `0x800260d8 bgeu 5, len` | `heights[OP_KECCAK]` | `rows.length = 6` |
| `0x80026b34` | `0x80026478` | `kappas[idx]`, `idx` from the index list | the filter loop pushes only `idx < kappas.len` |
| `0x80026b48` | `0x800265a8` | `offsets[idx]`, same list | same |
| `0x80026b88` | `0x800269fc` | `offsets[column]` | the loop bound (`column < kappas.len`) |
| `0x80026ba0` | `0x80026a34 bgeu 4, s6` | `offsets[QKECCAK]` | `kappas.len >= 5` (`0x80026124 li s6, 5`) |
| `capacity_overflow` `0x800264bc` | `0x800261b0`, `0x800261f8`, `0x80026504` | a per-table column count times 8; `kappas.len < 2^59` | constants of `tables()`'s value |

Every panic and the allocator's abort end in `halt` with `a0 = 2` (`0x8002b77c`), so the stop is `HeapStop` exactly. Three sites need the opcodes of `tables()`'s value and four are loop invariants: the proof needs `TablesC`'s post to give `tablesRust` exactly, not only facts about `rows.length`.

## Frozen statement (`Shared/Contracts/Layout.lean`)

- `BuildLayoutPre rows`: `own = []`; `rows.length = 6` (with `TablesC`'s exact post and the loop invariants, excludes every panic of the table above; the length alone excludes two); `a4 = |rows|`; `WordsAt m a3 rows`; `HdrH` of the slot (192), the bytecode (64) and the rows (48); the slot apart from the bytecode and from the rows.
- `BuildLayoutPost rows`: either `buildLayoutRust (bytecodeLenAt m a1) a2 rows = some l`, the first word not `buildLayoutErrTag`, `LayoutAtH m' a0 l a1 bs`, `live' ~ bs ++ live`, `bs` fresh; or `buildLayoutRust … = none`, the first word `buildLayoutErrTag`, `live' ~ live`.
- `BuildLayoutC`: `∀ rows, ContractTH … (BuildLayoutPre rows) (BuildLayoutPost rows)` with `Out` the slot, peak and drift `buildLayoutP = 2^22` (`waves.md` section 6's allowance; a constant since six rows fix every allocation's size), stop `HeapStop`.
- `walk` discharges K3's `depth = 12` from the `some` disjunct by `LayoutAtH`'s `keccak.depth` word and `buildLayoutRust_depth` (`Shared/Lemmas/LayoutBuild.lean`).

## Plan for the proof (wave L3): the `Err` exits

The parts are wave L3's; this fixes what the two `Err`-exit cuts past the guards must state, so that the exits above compose into `BuildLayoutPost`'s second disjunct.

- **`EC0`, the common tail at `0x80026810`** (entered from `0x80026804`, `0x80026b1c` and the dead `0x80026ac0`). State: `a0` the code, `0x1c`; `t1 = sret` (the entry's `a0`, from `0x18(sp)`) `s2` the allocator's `used` word and `s8` the `HoleList`'s address (`ALLOC + 8`, every free's `a0`); the tag to be: nothing written in `Out` yet, the tail's three stores being the next instructions; the live set `live' ~ rest ++ live` with `rest` exactly the blocks still to free, each tied to the frame slot or register the tail reads its pointer and size from (the offsets `s3`/`s9`, the kappas `s5`/`0xd0(sp)`, `push`, `pull`, `count` at `0x118`, `0x130`, `0x148(sp)` under `VecAtH 48 BusBlockAtH`, the tables at `0x100(sp)` under `VecAtH 80 TableAtH` with `tablesRust`, the heights at `0x68(sp)`/`0x8(sp)` with `s4`'s flag), `rest` fresh (`b ∉ live`); the frame (`Saved`: the 13 saves at `0x1d8..0x238(sp)`; `sret` at `0x18(sp)`; `sp` the entry's minus `0x240`; the stack below written only in the frame and `Out` untouched); and the charge so far within `buildLayoutP`. Its part runs to the epilogue and gives the second disjunct directly: the tag is stored, every block of `rest` is freed (`drop<Vec<BusBlock>>` and `drop<Vec<Vec<Form>>>` by their frozen contracts), so `live' ~ live`.
- **`EC1`, the placements' exit at `0x80026ac4`** (entered from `0x80026a04` and `0x80026a3c`). As `EC0` (`t1 = sret` kept), but stating the slots `0xf8(sp)`, `0xc8(sp)`, `0xd8(sp)` and `0x18(sp)` (the `used` word's address, the `HoleList`'s address, the offsets' size, `sret`) in place of `s2`, `s8`, `s9`, which the exit reloads from them, and with one more block in `rest`: the partial placements' buffer at `0x168(sp)` with capacity `0x160(sp)` (none when the capacity is 0), freed at `0x80026af0`, after which it reaches `EC0` with `a0 = 0x1c`.
- **The Model side.** The cut at `0x800267b0` carries the offsets' buffer `s3` as the Model's offsets (`stack`'s output written by the fill loop `0x800265a4..0x800265d4` over `stack_offsets`' post), so at each exit branch the tag read is 0 exactly when `placementRust` fails at that column, which makes the Model's `mapM`, hence `buildLayoutRust`, `none`. Without more, `EC0` and `EC1` are needed and give the second disjunct. Optional and cheap: a Model lemma that the guards imply `some` (`guards → ∃ l, buildLayoutRust n lm rows = some l`, true because every column but a q_keccak slot and an output lane has an offset in `stack`'s output). With it each exit branch is closed by contradiction (the branch's tag 0 gives `none`, the guards passed give `some`), so the honest proof needs neither `EC0` nor `EC1`; the exits' `live' ~ live` and tag then rest on the fuzz mode `errpast` alone, which is acceptable since the post is not asked of them.

**Liveness at the two cuts (WFcommon rule 17).** From `contract-fuzz/liveness/build_layout_errcuts.txt` (`liveness.py --frame`, options in `build_layout.args`; raw output `build_layout_live.txt`). Labels: `EC0` is 1214, `EC1` is 1387. Each cut states every row live at its label; "reloaded" means the exit loads the register from the slot itself, so the cut states the slot instead.

| item | holds | `EC0` | `EC1` |
| --- | --- | --- | --- |
| `t1` | `sret` (the entry's `a0`) | live (the tail stores through it) | live: the capacity-0 path (1389, 1406 to 1409) does not reload it |
| `a0` | the code `0x1c` | live | set by the exit |
| `s2` | the allocator's `used` word's address (`ALLOC`) | live | reloaded from `0xf8` |
| `s3` | the offsets' buffer pointer | live | live |
| `s4` | the rows' length, nonzero exactly when the heights' buffer exists (`bnez s4` at 1289) | live | live |
| `s5` | the kappas' buffer pointer | live | live |
| `s7` | stored at `sret + 16`: padding of the unit variant `CommittedSize` | dead on purpose | dead on purpose |
| `s8` | the `HoleList`'s address (`ALLOC + 8`), every free's `a0` | live | reloaded from `0xc8` |
| `s9` | the offsets' buffer size in bytes | live | reloaded from `0xd8` |
| `0x8(sp)`, `0x68(sp)` | the heights' buffer size in bytes and pointer | live | live |
| `0x18(sp)` | `sret` | not read (`t1` already holds it) | live |
| `0xc8(sp)`, `0xd8(sp)`, `0xf8(sp)` | the `HoleList`'s address, the offsets' size, the `used` word's address | not read | live |
| `0xd0(sp)` | the kappas' capacity | live | live |
| `0x100..0x110(sp)` | the tables' `Vec<Table>` (`tablesRust`) | live | live |
| `0x118`, `0x130`, `0x148(sp)` | `push`, `pull`, `count` (`Vec<BusBlock>` headers, three words each) | live | live |
| `0x160`, `0x168(sp)` | the partial placements' capacity and pointer | not read | live |
| `0x1d8..0x238(sp)` | the 13 saves | live | live |

Dead on purpose: `s7`'s value only (the store lands in `Out`, whose post pins word 0). No other live register or slot may be left out; `sp` is `Base`'s.

Rerun with the consolidated tool (`liveness.py` after K's `--cuts` mode was merged in): `build_layout_live.txt` and `build_layout_errcuts.txt` are unchanged. `build_layout` has an early-return epilogue (`sp += 0x240` and the return at listing lines 576 to 578, before most of the function: the success path's return), which in the tool's straight-line default mode would have put every slot after it `0x240` off; `--frame` already took `sp` per path, and the consolidated tool takes it along control flow in every mode, so the offsets above stand. The calls with no successor (panics) change no live set at 1214 or 1387.

Limits of the tool. A cut states a slot only through its content (`getMem` of it or a structural predicate over it); an address equation (`r .xN = sp + c`) does not state the slot's content, and the tool does not check the cut's text, so when `EC0` and `EC1` are written each row above must be stated by content. Slots a callee reads through a pointer it is given are invisible to the pass except where `--arg` or `--obj` declare the bytes read (else the `ESC` window after a frame-pointer argument); here only `deallocate` and the two drop glues follow the cuts, with `--arity` and `--arg` as in `build_layout.args`.

## Fuzz

`campaign/faithful/contract-fuzz/fuzz_build_layout.py` with `contracts/build_layout.py`, logs `run_build_layout_*.log` beside it, driven by `run_build_layout.sh`. Mode `errpast` clears an offset's tag at `0x800267b0` (or `offsets[4]` at the first visit of `0x80026a38`) and visits the three reachable exits above; it checks the tag, word 1 `= 0x1c`, the shadow heap, the frame, the saves and the stop, and skips the Model route (the state is off the Model).
