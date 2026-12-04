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
- `BuildLayoutPost rows`: either `buildLayoutRust (bytecodeLenAt m a1) a2 rows = some l`, the first word not `buildLayoutErrTag`, `LayoutAtH m' a0 l a1 bs`, `live' ~ bs ++ live`, `bs` fresh; or `buildLayoutRust … = none`, the first word `buildLayoutErrTag`, the word after it a `VerifierError` variant (`ErrWordOk m' (a0 + 8)`, added after the cut review's B2), `live' ~ live`.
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

## The cut plan (track L, wave L5)

Statements: `Rv64mcFaithful/ProofF/Layout/BuildLayout/Cut.lean` (the cuts) and `Parts.lean` (the parts' goals, the charges, `budget`, `total_of_parts`, both proved, axiom pins). Label `N` is instruction `2 N` of the part's `At` and machine address `0x80025518 + 4 N`. The twin is `contract-fuzz/cut_build_layout.py`, the liveness `contract-fuzz/liveness/build_layout_cuts.txt`.

### What replaces `EC0` and `EC1`

No cut sits on an `Err` exit past the guards. From `KD` on, every cut pins the kappas to `columnKappasRust` (each at most 36: heights at most 30, `keccak.logSteps + 6`) and from `FR` on the offsets to `stackRust`'s output, so `stackRust_spec` gives an offset to every own-block column and to `QKECCAK`: the three exits of the table above (1192 to 1211, 1339 and 1353 to 1387) and the niche (1385 falling through to 1386) are closed by contradiction inside the parts `GFR` and `GPL`, with no cut. The `Err` tail 1211 to 1300 (its drops of `Vec<BusBlock>` and `Vec<Vec<Form>>`) is therefore reached from no cut, and its behaviour rests on `fuzz_build_layout.py`'s mode `errpast` alone. The guards' `Err` keeps one cut, `CEg` (163).

### Parts

Each goal is in continuation form (`GOT : … Stops V (D + cOT t) → From V (OT' …) → From V (OT D t) 470`); the composition is backwards from the return. Instruction counts are of the longest path through the part.

| goal | from (label) | to | labels | instr. | calls |
| --- | --- | --- | --- | --- | --- |
| `GE0` | entry (0) | `CEg` or `HH 0` | 0 to 121, 162 (the rows' check 46 to 50 inside) | 122 | `allocate_first_fit` |
| `GErr` | `CEg` (163) | `CR` | 163 to 165 | 3 | |
| `GH` | `HH k` (127) | `HH (k+1)` or `CH` | 127 to 161, 122 to 126 | 40 | |
| `GCH` | `CH` (181) | `OT 0` | 181 to 234 | 54 | `tables` |
| `GOT` | `OT t` (235) | `UF t 0` | 235 to 262, 719 to 731 | 41 | `do_reserve` |
| `GUF` | `UF t j` (288) | `UC t j 0` | 288 to 320 | 33 | `allocate_first_fit` |
| `GUC` | `UC t j k` (334) | `UT t j k 0` | 334 to 359 | 26 | `allocate_first_fit` |
| `GUT` | `UT t j k q` (373) | `UT (q+1)`, `UC (k+1)`, `UF (j+1)` or `LF t 0` | 373 to 397, 360 to 372, 321 to 333, 263 to 287, 402 to 417, 732 to 741 | 102 | `allocate_first_fit`, `memcpy`, `do_reserve` |
| `GLF`, `GLC`, `GLT` | as push's at 442, 489, 528 | `GLT`'s exits `LF (j+1)` or `CC t 0` | 442 to 475; 489 to 514; 528 to 552, 515 to 527, 476 to 488, 418 to 441, 557 to 582, 742 to 749 | 34, 26, 109 | as push's |
| `GCC` | `CC t c` (606) | `CC (c+1)`, `OT (t+1)` or `CX` | 606 to 718, 583 to 605, 230 to 234 | 141 | `allocate_first_fit` x 5, `memcpy`, `deallocate` x 2 |
| `GKS` | `CX` (750) | `KT 0` | 750 to 793 | 44 | `allocate_first_fit` |
| `GKT` | `KT t` (794) | `KT (t+1)` or `KD` | 794 to 900 (the fill loop 864 to 866 inside) | 107 | `allocate_first_fit`, `memset`, `do_reserve`, `memcpy`, `deallocate` |
| `GKD` | `KD` (1003) | `FP 1` | 1003, 1004, 904 to 928 | 27 | `allocate_first_fit` |
| `GFP` | `FP c` (929) | `FP (c+1)` (c < 66), `FS c`, `BI` | 929 to 942, 953 to 960, 943 | 24 | `do_reserve` |
| `GFS` | `FS c` (944) | `FP (c+1)` (own), `FS (c+1)`, `BI` | 944 to 952, 931 to 942, 953 to 960 | 31 | `do_reserve` |
| `GBI` | `BI` (961) | `BK 0` | 961 to 982 | 22 | `allocate_first_fit` |
| `GBK` | `BK i` (983) | `BK (i+1)` or `SO` | 983 to 992 | 10 | |
| `GSO` | `SO` (993) | `OF 0` | 993 to 1000, 1020 to 1058 | 47 | `stack_offsets`, `allocate_first_fit`, `memset` |
| `GOF` | `OF i` (1059) | `OF (i+1)` or `FR` | 1059 to 1075 | 17 | |
| `GFR` | `FR` (1076) | `PL 1` | 1076 to 1114, 1190 to 1207, 1301 to 1316 | 73 | `deallocate` x 3, `__rust_alloc` |
| `GPL` | `PL c` (1333) | `PL (c+1)` or `CW` | 1333 to 1375, 1317 to 1332 | 59 | `do_reserve` |
| `GCW` | `CW` (1376) | `CR` | 1376 to 1385, 1122 to 1189, 1295 to 1300 | 84 | `memcpy`, `deallocate` x 2 |
| `GRet` | `CR D` (166), `D ≤ buildLayoutP` | the return | 166 to 180 | 15 | |

The form and term loops leave from their bodies (333 and 372 for push, 488 and 527 for pull: `s0 = 0`, `s1 = 0` after the decrement), so no state at `k = nf` or `q = nt` reaches a head: `UC` and `UT` are stated for `k < nf`, `q < nt`, and the last term's part carries the form's header, the flush's block and, after the last flush, the next vector's `reserve`. The heads' own exits (335, 490: the source cursor at the end) are not taken from `k < nf`. Every form has a term and every flush a form (`counts_pos`, by `decide`), so the empty form's arm (398, 553) and the empty flush's (294, 448, 555) are not taken either.

### Loop invariants (the cut at each head)

- Heights `HH k` (127), `k < 6`: the heights' buffer (capacity 6 at `sp + 0x68`'s pointer) holds `(hts rows).take k`; the rows' and floors' cursors `a7 = rows + 8k`, `a0 = sp + 0x180 + 8k`; the buffer's cursor and end; the popcount masks; the floors at `0x180..0x1a8`.
- Tables `OT t` (235), `t < 6`: the three `Vec<BusBlock>` hold `(blk rows t)` (`busBlocksRust` over `tablesRust.take t`) at capacities `vcap … t` (`capAfter` of the per-table counts from 0: what the `extend`s' `reserve`s reach); their lengths in the slots; `tablesRust` at `0x100` (`Tl`).
- Push's flushes `UF t j` (288): push holds `blk t` and table `t`'s first `j` blocks at capacity `vcap … (t+1)`; pull, count as at `OT`. Forms `UC t j k` (334): the clone's forms' buffer (capacity `nf`) holds the first `k` forms. Terms `UT t j k q` (373): the clone's terms' buffer (capacity `nt`) the first `q` terms, its cursor `+16 + 40 q`. Pull's `LF`, `LC`, `LT` likewise, push complete.
- Count blocks `CC t c` (606): count holds `blk t`'s and table `t`'s first `c` blocks; `s1` points `c` words into opcode `(tab t).opcode`'s count columns, as static data: the entry at `COUNT_COLUMNS + 16 opcode` (`0xa00010c0`) holds the columns' pointer `p`, `s1 = p + 8c`, and each column left is the data word at `s1 + 8i`.
- Kappas `KT t` (794): the kappas' buffer (capacity `capAfter 5 5` of the widths so far) holds `kap … t` (`columnKappasRust` over `tablesRust.take t`); `s1 = TABLE_WIDTHS` (`0xa0001258`), whose six words are static data.
- Filter `FP c` (929, `1 ≤ c ≤ 158`) and `FS c` (944, `66 ≤ c < 158`): the index list holds `stackedBlocksRust c` at capacity `pcap` of its length (`pcapF`, the doubling from 4).
- Blocks' kappas `BK i` (983): the second buffer holds `(bks K).take i`. Offsets `OF i` (1059): the offsets' buffer holds `ofs K i` (the first `i` blocks' offsets from `stack_offsets`' result placed).
- Placements `PL c` (1333, `1 ≤ c < 158`): the placements' buffer (capacity `pcap c`) holds `pls K c = some ps` (`mapM placementRust` over the first `c` columns).

Internal loops (no cut): the rows' check 46 to 50 (in `GE0`: `all rows ≤ 2^30` over the six words, its invariant the prefix checked) and `vec![height; width]`'s fill 864 to 866 (in `GKT`: the first `i` words of the new buffer are `height`).

### Charges (`D` discipline)

`D` grows by each part's charge, `alignSize` of its allocations (frees not credited), a callee's by its peak: `cE0 = alignSize 48`; `tablesP`; `cOT t`, `cB`: a `reserve`'s new capacity's buffer (`rsvC`: none where the capacity suffices, else `DoReserveSpecT`'s `max (max (2c) (l+n)) 4`); `cF`, `cC`: the clone's forms' and terms' buffers (`bufCost`); `cT`: a term's monomial; `cCC`: the five buffers of a count block (the clone's forms', terms', monomial, `col`'s terms' and monomial); `cKS = alignSize 40`; `cKT t`: `vec![h; w]` and the kappas' `reserve`; `cKD = alignSize 32`; `cIx c`, `cPL c`: a push onto a full index list or placements vector (`grow_one`); `cBI`; `cSO = stackOffsetsP nbk + alignSize (16·158)`; `cFR = alignSize 96`. The sum (`total`, with `sumF` over the loops) is within `buildLayoutP` (`budget`, `decide +kernel`).

### Which cut consumes what

- `Fix` (guards, rows' length, the slots `0x20`, `0x30`, `0x38`, `0x48`, `0x70`): every part after `GE0`; `Guards` is what closes the placements' exits (with `stackRust_spec`) and fixes the Model's `some`.
- `Tl` (`tablesRust` exactly): `GOT`, `GUF`, `GLF` read the flushes' pointers; `GCC` the opcode bound (561); `GKT` the opcode bound (797) and widths; `GCH` produces it from `TablesC`'s post.
- `Vecs`' capacities: each `reserve` (`GOT`, `GUT`/`GLT` at the last flush) compares `cap - len` with the count; the block writes need `len < cap`. The Model facts these comparisons need (`blk_length`, `kap_length`, `kap_length_six`, `capAfter_ge`, `capAfter_append`, `take_succ_tab`, `vcap_succ`, `vcap_ge`, `pcap_succ`, `ownCol_lt`, `tab_facts`) are proved in `Parts.lean`; `wl5-defence.md` section 6 takes every stop and allocation or grow site row by row.
- The heights' buffer: `GOT` reads table `t`'s height, `GKS` `heights[5]` (752 bound decided by `0x40 = 6`), `GKT` `heights[opcode]` (797).
- The kappas (`KT`, `KD`, `Post1`): `GBK` reads `kappas[idx]` (984 bound: the index list's entries are `< 158`), `GPL` `kappa` per column; their length 158 bounds the placements' loop and the overflow checks 999 (`s6 >> 59`).
- The index list (`FP`, `FS`, `BI`, `BK`, `SO`, `OF`): `GBK`, `GOF` (`offsets[idx]`, 1060 bound).
- The offsets (`OF`, `FR`, `Pl0`): `GPL` reads `offsets[column]` and `offsets[4]`; `Pl0`'s `stackRust` output and `stackRust_spec` close the `Err` exits.
- The placements (`PL`, `CW`): `GCW` copies the header (memcpy of `0x160..0x1c0`) into the slot; `CR`'s `LayoutAtH`.
- `Pl0`'s `t1 = R0 .x10` and `Km`'s `sret` slot: `GCW` writes the slot through `t1`.

### Liveness (`liveness/build_layout_cuts.txt`, `--cuts`)

Gaps 0 with `build_layout_cuts.args` (every callee's arity, `--exact-args`, the return without `a0`, `a1`), `--saved 0x1d8:0x240`, `--span TableAtH:3` (the tables' `VecAtH` at `0x100`, matched through its element predicate), the dead map `build_layout_cuts.dead` (empty since the cut review's B2: `CEg` states the guards' `Err` code in `a1`, below `errVariants`, and `CR` and the post's `Err` disjunct its store at `sret + 8`) and these decided branches, each a fact of the cut or the Model: 259, 412 fall (push and pull counts nonzero), 294, 448 fall (forms per flush nonzero), 337, 492 fall (terms per form nonzero), 335, 490 fall (the heads' exits, `k < nf`), 752 fall (`5 < 0x40 = 6`), 783 fall (`0x28 = 6`), 1385 taken (the placements' capacity `pcap 158` is not the niche). The mutation (a copy without `OT`'s `r .x10 = t` and `CW`'s `r .x23 = 159`) shows exactly those two gaps.

### Shift caps

Inside `build_layout` every shift is by a constant (index scaling, `vec!` and buffer sizes, `s6 >> 59`), except `(slot as u64) << kappa` at 1355, masked `& 0x3f` by the instruction, as the Model's `kc.1 % 64`; `log2_ceil` is a bit smear and a popcount, `log2_strict` a de Bruijn table (`d_c69_18e75470`), neither a variable shift. The capacity checks 806 and 824 guard the widths' products. So no unguarded shift is inside `build_layout`; what its callers need is in the defence (`wl5-defence.md`).
