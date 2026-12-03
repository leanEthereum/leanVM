# Map: `verifier::layout::tables` on the faithful image (wave L1, for wave L4)

The template is `Rv64mc/GenF/Tmpl/Verifier/Layout/Tables.lean` (`GenF.Idx` 120, 2,823 instructions, entry `0x80027bcc` in `out/genF.elf`, `imageF.sha256` `8174ecc2...`). Label `N` is the instruction at `0x80027bcc + 4N` and the executor's state `⟨i, 2N, ret, top⟩`. A one-line-per-instruction listing is written by `scratchpad/run-wl1/pp2.sh <template>`; the call list below (`calls.txt` there) and the back-edges were read off it by script, and the Rust is `crates/verifier/src/layout.rs` `tables()` (lines 519 to 540), `flushes_set`, `flushes_deref`, `flushes_jump`, `flushes_keccak` and the `Flushes` methods (lines 145 to 195, 231 to 400).

Throughout: `sp` is the function's own stack pointer (entry `sp` minus `0x600`); `sret = a0` at entry, saved at `sp + 0x10`; `ALLOC = 0xa0002008` is in `s1` (`x9`) and `ALLOC + 8` (the `HoleList`) in `s0` (`x8`) from label 40 to the end.

## 0. What the function is

`tables()` takes no argument but the result's slot. It builds the six `Table`s (`XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`, in that order in the result) and returns the `Vec<Table>` (capacity 6, length 6, one buffer of `0x1e0 = 6 * 80` bytes). Inlined into it: `flushes_keccak` (but for its closure 3, the `limb` closure, which stays a call), `flushes_set`, `flushes_deref`, `flushes_jump`, the `table` closure (`padding: vec![ZERO; width]`: one allocation and a `memset`), the `KECCAK` padding's output lanes (`keccak_f` on a zero state, then 25 stores), `Flushes::default`, `Flushes::memory` and `Flushes::memory_if` inside `flushes_keccak` (each down to one `Flushes::counted` call), `Form::term`, `constant`, and most `col` and `prod` (as two allocations, an optional `E::pow`, and the header stores), `Form::sum` and `Form + Form` (as `add_scaled` and the inlined drop of the right operand). `flushes_arith` stays a call (twice), as do `Flushes::state_derived`, `Flushes::bytecode`, `Flushes::counted`, `Flushes::memory`, `Flushes::memory_cols`.

**Value.** The result is a constant: `Model.tablesRust` (`Rv64mc/Model/Layout.lean`, line 737), whose tables are the Model's `flushesArithRust 0 false`, `flushesArithRust 1 true`, `flushesSetRust`, `flushesDerefRust`, `flushesJumpRust`, `flushesKeccakRust` with their paddings (`keccakPaddingRust` for `KECCAK`). The post is `VecAtH 80 TableAtH m' sret tablesRust bufs` (`Shared/Repr/Layout.lean`), fresh, `live' ~ bufs ++ live`.

**No panic, no Model failure.** The only callee besides the allocator and the frozen contracts that can stop is `halt` at label 2822, reached from label 2821 only, which every inlined `allocate_first_fit` failure jumps to (36 sites). Every bounds check on the constant arrays (`O_M[cell]` at label 417, the `TOWER_LANES` and the `keccak_cell_lanes` tables) is on constants the code itself loops over and is folded or dead. So the contract is a plain `ContractTH` with `HeapStop`: `Pre` is `own = []` and `HdrH live [] sp sret 24`; no `Fail`.

**Heap.** 36 `allocate_first_fit` sites and 45 `deallocate` sites inlined here (81, `waves.md` 3.6), plus every callee's. Observed on `chain4-rate1-flip` (capture census, one call): peak above `τ` 58,616 bytes, drift 58,616, net live 57,760. The temporaries freed inside (the right operands of `+`, the `values` arrays and `address` forms of `memory`, the `operands` vectors' contents moved into `bytecode`) are allocated and freed in strict nesting, so a summary `P` charging every allocation (no reuse credit) is a constant: the fuzz measures that charge at 97,168 bytes a call (58,616 is the peak, with frees reused), and `tablesP = 2^18` bounds the charge (`wl3-defence.md`, "`tablesP`"); `D = P`. State `tablesP` as a closed constant computed by a `Nat` function of its atoms (`WFcommon.md` 6: never unfold a closed sum under `omega`).

## 1. Layouts (`GenF.Layouts`)

- `Table` (80 bytes): `padding: Vec<E>` at 0 (cap, ptr, len), `flushes` at 24 (`push` at 24, `pull` at 48, each a `Vec<Vec<Form>>`), `opcode` at 72.
- `Form` (24 bytes) is its `terms` vector; a term is 40 bytes (monomial `Vec<usize>` at 0, `E` at 24). `Flushes` is 48 bytes.
- The inlined `Form::term(vec![..], c)` writes a monomial of capacity = length (8 or 16 bytes, aligned to 16), a one-term buffer (40 bytes), and the `Form` header `(1, buf, 1)`. `constant(c)` has the empty monomial (`(0, 8, 0)`, no allocation): one allocation of 40 bytes. An empty `Form` or `Vec` is `(0, 8, 0)`.

## 2. The frame (`0x600` bytes)

| slot (from `sp`) | holds | live |
| --- | --- | --- |
| `0x598` to `0x5f8` | `s11` .. `s0`, `ra` (saved 1 to 13, restored 2806 to 2818) | whole function |
| `0x10` | `sret` | whole function (read at 2802) |
| `0x4c0` to `0x4e8` | `KECCAK`'s `Flushes` (`push`, `pull`) while it is built | 16 to 1171 |
| `0x120` to `0x2b8` | the `even`/`odd` cell-lane tables of `keccak_cell_lanes` (two arrays of 13 `(Option, Option)` pairs, 32 bytes each), written 203 to 335 | 203 to 1165 |
| `0x2c0` to `0x458` | the second lane table (`0x2c0 + 32 cell`); also the scratch slot of the result of each inlined allocation (`0x2c0`: ptr, `0x2c8`: nonzero, `0x2d0`: size) before 203; `keccak_f`'s 200-byte state 1209 to 1241 | |
| `0x470` to `0x4b8` | the two `(side, lanes, flag, missing)` tuples of the side loop, 40 bytes each | 323 to 1165 |
| `0x18` | the side loop's next index (`side + 1`) | 337 to 1165 |
| `0x20` | `KECCAK_CNT + 13 side` (`0x41 + 13 side`), the count base | 363 to 1165 |
| `0x28` | `side` | 351 to 1165 |
| `0x30`, `0x568`, `0x580`, `0x60`, `0x68` | the `limb` closure's environment (`lanes`, `flag`, `missing` tag and value), pointed at from `0x90..0xa0` | 354 to 1165 |
| `0x508` to `0x538` | `values: [Form; 2]` of the current cell | 402 to the cell's drops |
| `0xf0`, `0x538` | closure 3's two results, then reused for `address` and `counter` forms | inside the cell |
| `0x460` to `0x488` | an accumulating `Form` (`Form::sum`'s `acc` at `0x460`, the right operand at `0x478`) | each `+` group |
| final values, written as each table completes and read by the epilogue 2686 to 2805: | | |
| `0x30` to `0x58` | `KECCAK`'s `Flushes` (moved from `0x4c0` at 1197 to 1208) | 1203 to 2805 |
| `0x60` to `0x88` | `XOR`'s `Flushes` (`flushes_arith` result) | after 1310 |
| `0x90` to `0xb8` | `MUL`'s `Flushes` | after 1346 |
| `0xc0` to `0xe8` | `SET`'s `Flushes` | after the `SET` part |
| `0x538` to `0x560` | `DEREF`'s `Flushes` | 2188 to 2805 |
| `0x120` to `0x148` | `JUMP`'s `Flushes` | after 2655 |
| `0x28`, `0x20`, `0x18` | the `XOR`, `MUL`, `SET` paddings' pointers (capacities and lengths are the constants 13, 13, 7) | after their `memset`s |

Callee-saved registers holding finished values at the epilogue: `s5` (`x21`) the tables' buffer (from 1303), `s3` (`x19`) the `KECCAK` padding's pointer (from 1189), `s2` (`x18`) the `DEREF` padding's, `s0` (`x8`) the `JUMP` padding's (2685), and the opcodes `1`..`5` in `s9`, `s10`, `s8`, `s6`, `s4` (`x25`, `x26`, `x24`, `x22`, `x20`). **Each cut after 1300 must name these registers and slots** (frame-slot invariants are the main human work, `waves.md` risk 3).

## 3. Regions

| # | labels | instr. | Rust | calls | allocator sites |
| --- | --- | --- | --- | --- | --- |
| R0 | 0 to 202 | 203 | prologue; `KECCAK`: `Flushes::default` (16 to 21), `state_step(PC, FP)` (`col` ×2, `state_derived`), the 12 operands `col(i, 0)` into a `Vec<Form>` (one allocation of `0x120`, then `col` into the buffer), `bytecode(PC, KECCAK_CNT_BC, OP_KECCAK, operands)` | 17 | 1 aff |
| R1 | 203 to 336 | 134 | `keccak_cell_lanes(false)`, `(true)` as two constant tables, the side tuples | 0 | 0 |
| R2 | 337 to 1165 | 829 | the side loop (2 sides) and the cell loop (13 cells): closure 3 twice (`values`), then four arms (below), then the drops; back-edges 1153, 1165 to 366, exit 368 to 337, 339 to 1166 | 51 | 20 aff, 21 dealloc |
| R3 | 1166 to 1296 | 131 | `table(OP_KECCAK, ..)`: padding (aff `0x5c0`, `memset`), `keccak_f` on a zero state (`memset` of 200 stack bytes), the 25 output lanes stored at padding `40..65` | 4 | 1 aff |
| R4 | 1297 to 1389 | 93 | the result's buffer (aff `0x1e0`); `flushes_arith(XOR, false)`, its padding; `flushes_arith(MUL, true)`, its padding | 7 | 3 aff |
| R5 | 1390 to 1567 | 178 | `flushes_set` inlined: `state_step`, operands (aff `0x78`, `col` ×3, `constant(ZERO)` ×2 inlined), `bytecode`, `memory_cols(prod(FP, O, 0), CNT, &K)`; `SET`'s padding | 14 | 5 aff |
| R6 | 1568 to 2064 | 497 | `flushes_deref` inlined, the `store` pair: `Form::sum` of `gated(V3[0])` and two products (5 `add_scaled`, each with the inlined drop of its operand), then of `gated(V3[1])` (3) | 32 | 16 dealloc |
| R7 | 2065 to 2299 | 235 | `flushes_deref`'s flushes: `state_step`, operands (aff `0x78`, `col` ×5), `bytecode`, `memory_cols` ×2, `memory(prod(PTR, O2, 0), CNT_TARGET, &store)`; `store` dropped; `DEREF`'s padding | 22 | 2 aff, 4 dealloc |
| R8 | 2300 to 2685 | 386 | `flushes_jump` inlined: `next_pc`, `next_fp` (4 `+`, each `add_scaled` and a drop), `state_derived`, operands (aff `0x78`, `col` ×3, `constant(ZERO)` ×2), `bytecode`, `memory_cols` ×3; `JUMP`'s padding | 34 | 4 aff, 8 dealloc |
| R9 | 2686 to 2820 | 135 | `vec![..]`: the six tables written into the buffer, the result header at `sret`, epilogue | 0 | 0 |
| R10 | 2821 to 2822 | 2 | the allocation failure: `halt` | 1 | |

**R2's arms** (label 408 dispatches on `side` at `0x28` and `cell` in `s3`):
- side 0, `cell < 4` (416 to 460): `address = prod(FP, O_M[cell], 0)` inlined (aff 16, aff 40; `gpow(0)` folded), to 939.
- side 0, `4 ≤ cell < 8` (895 to 942): `prod(FP, O_TAIL, cell - 4)` inlined (aff 16, `E::pow`, aff 40); `cell = 8` and `cell ≥ 9` (943 to 954): the `prod` call (exponent `cell - 9`, or `O_B8` at 0); all to 955.
- side 0 tail (955 to 1035): `memory(address, count, &values)` inlined: `constant(SEP_MEM)` (aff 40), `col(count, 1)` inlined (aff 8, `E::pow`, aff 40), then `Flushes::counted`; drops of the prefix and of `values` (1036 to 1165, three inlined form drops with their loops).
- side 1, `cell = 0` (461 to 598): `memory(prod(FP, O_OUT, 0), ..)` inlined as above; drops at 575 to 598, then 881 to 894 and the shared drop tail from 1088.
- side 1, `cell ≥ 1` (599 to 894): `memory_if(flag, prod(FP, O_OUT, cell), count, &values)`: `prod` inlined (with `E::pow`), `counter = col(count, 0) + prod(flag, count, 1) + prod(flag, count, 0)` (two `add_scaled`, each followed by the inlined drop of its right operand), `constant(SEP_MEM)`, `counted`; drops.

## 4. Loops

37 back-edges, 19 heads:
- **The side loop**, head 337 (back-edge 368 when `cell = 13`), 2 iterations, exit 339 to 1166. Invariant: `KECCAK`'s `Flushes` at `0x4c0` equal to the Model's `flushesKeccakRust` folded over the sides done (`(List.range keccakCellsRust).foldl (keccakCellRust side ...)` per side, `Model/Layout.lean` around line 700), the lane tables and the tuples unchanged, `s0`, `s1`, `s2 = 1`, `s9 = 8` constant, the operands' and `state_step`'s pushes done; heap: the `Flushes`' blocks live and owned by the frame's value, nothing else new.
- **The cell loop**, head 366, back-edges 1153 and 1165 (the two exits of the last drop), 13 iterations per side. Invariant as the side loop's, with the cells `< s3` of the current side folded (`keccakCellRust side lanes flag missing f cell`).
- **17 inlined drops of a `Form`**, each two back-edges (the monomial scan skips a zero capacity, or frees and continues): heads 1066, 1102, 1138 (R2's drop tail), 1620, 1675, 1729, 1783, 1837 (the first `Form::sum`), 1910, 1964, 2018 (the second), 2207, 2240 (the `store` pair's drop), 2330, 2377, 2431, 2478 (`flushes_jump`'s `+`). Each is the same 10-instruction loop as `drop_glue::<Vec<Vec<Form>>>`'s innermost (`Drop/DropGlueVecVecForm/Inner.lean`: free each monomial with a non-zero capacity, then the terms' buffer): **prove it once** as a site lemma over the loop's registers (the cursor, the end, the `Form`'s blocks `formB`) and apply it 17 times.

## 5. Call sites and contracts

182 calls: `allocate_first_fit` 36 (inlined `__rust_alloc`: the result in a stack slot, `used += size` stored at `ALLOC` after, failure to 2821; `alloc_site`, `alloc_site_err`), `deallocate` 45 (inlined `dealloc`, `used -= size`; `dealloc_site`), `col` 33 (`ColC`), `prod` 18 (`ProdC`), `Form::add_scaled` 14 (`AddScaledC`, weight `ONE` = `(1, 0)` at every site), `memset` 7 (`MemsetGH`: 5 heap paddings, `0x5c0`, `0xd0` ×2, `0x70`, `0xe0` ×2, and one stack, 200 bytes for `keccak_f`), `memory_cols` 6, `E::pow` 5 (`EPowC`, base `GEN = (2, 0)`), `bytecode` 4, `state_derived` 4, `counted` 3, `flushes_arith` 2, `closure3` 2, `memory` 1, `keccak_f` 1 (`KeccakFC`, on `sp + 0x2c0`), `halt` 1 (`HaltH`).

| contract | owner | sites (labels) |
| --- | --- | --- |
| `ColC` | L1 | 27, 32, 59, 70, 81, 92, 104, 116, 127, 139, 151, 163, 175, 187, 1390, 1395, 1419, 1424, 1429, 1568, 1871, 2065, 2070, 2093, 2098, 2103, 2109, 2114, 2361, 2462, 2527, 2532, 2537 |
| `ProdC` | L1 | 954, 1512, 1575, 1582, 1588, 1594, 1877, 1884, 2153, 2167, 2179, 2308, 2314, 2409, 2415, 2618, 2633, 2647 |
| `AddScaledC` | L1 | 737, 805, 1610, 1664, 1719, 1773, 1827, 1900, 1954, 2008, 2320, 2367, 2421, 2468 |
| `Flushes::state_derived` (L2) | L2 | 37, 1400, 2075, 2509 |
| `Flushes::bytecode` (L2) | L2 | 202, 1506, 2147, 2611 |
| `Flushes::counted` (L2) | L2 | 573, 858, 1035 |
| `Flushes::memory` (L2) | L2 | 2173 |
| `Flushes::memory_cols` (L2) | L2 | 1520, 2161, 2187, 2626, 2641, 2655 |
| `flushes_keccak` closure 3 (L2) | L2 | 387, 395 |
| `flushes_arith` (L3) | L3 | 1310 (`XOR`, `false`), 1346 (`MUL`, `true`) |
| `EPowC` | F1 | 541, 621, 706, 917, 1003 |
| `MemsetGH` | T1 | 1196, 1213 (stack), 1329, 1367, 1551, 2284, 2685 |
| `KeccakFC` | T1 | 1216 |
| `HaltH` | P1 | 2822 |
| aff (inlined `__rust_alloc`) | P1 | 46, 428, 446, 466, 483, 502, 527, 549, 605, 629, 649, 664, 686, 714, 763, 781, 831, 901, 925, 960, 989, 1011, 1183, 1297, 1316, 1353, 1406, 1436, 1455, 1538, 2081, 2272, 2515, 2544, 2562, 2673 |
| `deallocate` (inlined `dealloc`) | P1 | 581, 590, 745, 754, 813, 822, 866, 875, 886, 1043, 1052, 1075, 1089, 1111, 1125, 1147, 1161, 1629, 1643, 1684, 1698, 1738, 1752, 1792, 1806, 1846, 1860, 1919, 1933, 1973, 1987, 2027, 2041, 2216, 2229, 2249, 2262, 2339, 2353, 2386, 2400, 2440, 2454, 2487, 2501 |

The L2 and L3 contracts do not exist yet: `tables` (L4) is proved after L2 and L3 freeze them. Their call sites here pin their shapes: each `Flushes` method takes `&mut Flushes` in `a0` (`sp + 0x4c0`, `0x120` or `0x538`) and **owns** it (it regrows `push` and `pull`), `counted`'s and `memory`'s `Form` arguments by reference (`a1` `sp + 0x538`, `a2` `sp + 0xf0`, suffix `a4`/`a5` the `values` array at `sp + 0x508`, length 2), `bytecode`'s `operands: Vec<Form>` by value (moved: its blocks pass to the callee, which consumes them), `state_derived`'s `npc`, `nfp` by value (moved), `memory_cols`' `address` by value and `columns` as a constant slice in `.rodata` (`d_c16_fd223b85` and the like, `a3`, `a4`).

## 6. Parts and cuts

32 parts (more than `waves.md`'s 23: the 182 calls at 8 a part need at least 23, and the calls cluster), each a theorem from the cut predicate at its first label to the next part's, at most 8 calls and about 150 instructions. Every cut names the frame slots of section 2 that are live there, the callee-saved registers, the ghost heap (`live` as the entry's plus the blocks of the values built so far, which the cut lists by name), and the Model value built so far.

| part | labels | instr. | calls | ends at |
| --- | --- | --- | --- | --- |
| T1 | 0 to 59 | 60 | 5 (`col` ×2, `state_derived`, aff, `col`) | after 59 |
| T2 | 60 to 151 | 92 | 8 (`col` ×8) | 152 |
| T3 | 152 to 202 | 51 | 4 (`col` ×3, `bytecode`) | 203 |
| T4 | 203 to 336 | 134 | 0 (the lane tables, the tuples) | 337 (side head) |
| T5 | 337 to 365 | 29 | 0 (side step; exit to 1166) | 366 (cell head) |
| T6 | 366 to 415 | 50 | 2 (closure 3 ×2) | the arm dispatch: 416, 461, 599 or 600 |
| T7 | 416 to 460, 895 to 954 | 105 | 6 (arm side 0: address) | 955 |
| T8 | 955 to 1035 | 81 | 5 (aff ×3, `E::pow`, `counted`) | 1036 |
| T9 | 1036 to 1165 | 130 | 8 (drops: 3 inlined form drops, the prefix) | 366 (cell head) |
| T10 | 461 to 573 | 113 | 7 (side 1, cell 0: address, constant, `col`, `counted`) | 574 |
| T11 | 574 to 598, 881 to 894 | 39 | 3 (drops) | 1088 (inside T9: give T9 a second entry, or cut T9 at 1088) |
| T12 | 599 to 706 | 108 | 7 (`memory_if`: address, `col(count, 0)`, `prod(flag, count, 1)` up to its `E::pow`) | 707 |
| T13 | 707 to 805 | 99 | 7 (aff, `add_scaled`, drop, `prod(flag, count, 0)`, `add_scaled`) | 806 |
| T14 | 806 to 880 | 75 | 6 (drops, constant, `counted`, drops) | 881 |
| T15 | 1166 to 1296 | 131 | 4 (`KECCAK` padding, `memset` ×2, `keccak_f`) | 1297 |
| T16 | 1297 to 1389 | 93 | 7 (result buffer, `flushes_arith` ×2, paddings) | 1390 |
| T17 | 1390 to 1436 | 47 | 8 (`SET`: `state_step`, operands' buffer, `col` ×3, constant) | 1437 |
| T18 | 1437 to 1567 | 131 | 6 (constant, `bytecode`, `prod`, `memory_cols`, padding, `memset`) | 1568 |
| T19 | 1568 to 1610 | 43 | 6 (`DEREF` `store[0]`: `col`, `prod` ×4, `add_scaled`) | 1611 |
| T20 | 1611 to 1719 | 109 | 6 (drop, `add_scaled`, drop, `add_scaled`) | 1720 |
| T21 | 1720 to 1827 | 108 | 6 (drop, `add_scaled`, drop, `add_scaled`) | 1828 |
| T22 | 1828 to 1900 | 73 | 6 (drop, `col`, `prod` ×2, `add_scaled`) | 1901 |
| T23 | 1901 to 1987 | 87 | 5 (drop, `add_scaled`, drop) | 1988 |
| T24 | 1988 to 2075 | 88 | 6 (`add_scaled`, drop, `state_step`) | 2076 |
| T25 | 2076 to 2153 | 78 | 8 (operands' buffer, `col` ×5, `bytecode`, `prod`) | 2154 |
| T26 | 2154 to 2199 | 46 | 5 (`memory_cols`, `prod`, `memory`, `prod`, `memory_cols`) | 2200 |
| T27 | 2200 to 2299 | 100 | 6 (`store` dropped: two form drops; padding, `memset`) | 2300 |
| T28 | 2300 to 2367 | 68 | 7 (`JUMP` `next_pc`: `prod` ×2, `add_scaled`, drop, `col`, `add_scaled`) | 2368 |
| T29 | 2368 to 2462 | 95 | 8 (drop, `prod` ×2, `add_scaled`, drop, `col`) | 2463 |
| T30 | 2463 to 2537 | 75 | 8 (`add_scaled`, drop, `state_derived`, operands' buffer, `col` ×3) | 2538 |
| T31 | 2538 to 2685 | 148 | 11, to be cut at 2627 into 2538 to 2626 (5) and 2627 to 2685 (6) | 2686 |
| T32 | 2686 to 2822 | 137 | 0 (+ `halt`) | return |

With T31 split, **33 parts**; cut points 33 (32 internal cuts plus the entry), of which 2 are the loop heads 337 and 366 and 31 follow a call or a region boundary. The 17 drop loops sit inside parts through the shared site lemma (section 4), not as cuts.

## 7. Shared sequences for L2's site macro (`waves.md` 3.6)

1. **Inlined `__rust_alloc`** (36 here): `a0 = sp + slot`, `a1 = ALLOC + 8`, `a2 = 8`, `a3 = size`; call aff; load the slot's second word; `bnez` past a `j 2821`; `used += size` at `ALLOC`. One macro over the slot and the size; P1's `alloc_site` is the lemma.
2. **Inlined `Form::term` / `prod` / `col` / `constant`** (about 20 here, and in `flushes_arith`): an aff of the monomial (8 or 16), the monomial's words, an optional `E::pow(GEN, e)`, an aff of 40, the term's five words, the `Form` header `(1, buf, 1)`. One lemma per shape (`col`-shaped, `prod`-shaped, `constant`-shaped), each giving `FormAtH` of `colRust`/`prodRust`/`constantRust` with its two blocks fresh.
3. **`acc + form` (`Form::sum`, `Add`)** (14 here): move the right operand to a scratch slot, `add_scaled(acc, &tmp, ONE)`, then the **inlined drop of a `Form`** (the 10-instruction monomial loop, then the terms' buffer: two `dealloc` sites). One macro for the pair; the drop is section 4's lemma.
4. **Inlined `dealloc`** (45): `a0 = ALLOC + 8`, `a1 = ptr`, `a2 = 8`, `a3 = size` (a shift of a capacity); call; `used -= a1`. `dealloc_site`.
5. **`table(op, flushes)`'s padding** (6): aff `16 width`, `memset(ptr, 0, 16 width)`, the pointer kept in a slot or a callee-saved register.

## 8. Not checked

No cut predicate was run through `capture.py --cut` (this map is from the listing and the Rust). The capture census confirms the heap shape (`alloc`, one call per run, peak = drift 58,616 bytes on `chain4-rate1-flip`). Before L4 uses a cut, check it at its label with `capture.py --cut` (`WFcommon.md` 5).

## 9. Cuts frozen (wave L1b)

`Rv64mcFaithful/ProofF/Layout/Tables/Cut.lean` freezes the entry and every cut in order to the return (label 2820): R0, the loops, every cut inside a cell, `KECCAK`'s table, the other five tables and the result. `contract-fuzz/cut_tables.py` checks each conjunct at its label on all 36 inputs (`run_cut_tables_9620.log`; the 12 truncated inputs halt before `tables`' entry and are counted apart) and catches the mutations of a register, a heap and a Model-value conjunct (`run_cut_tables_mutation_{reg,heap,model}_9621.log`; `model` mutates one Model value in every cut from `CF` on). The Python ports of the Model's tables (`flushesArithRust` to `flushesJumpRust`, `memoryCols`, the prefixes below) were compared with the Lean definitions' `#eval`: all 22 values equal. Section 8 no longer holds.

| cut | label | part boundary | what it names beyond `Base` (sp, saves, `sret` at `0x10`, `HeapAt`, `StepW` frame, static, code) |
| --- | --- | --- | --- |
| `Fx`, `TablesPre` | 0 | T1's entry | the template and link, `AllocEnv.image`, the seven constant arrays (`DataWords`), the stack, `own = []`, `sret` where `HdrH` says, `HeapPre` |
| `C60` | 60 | T1 to T2 | `kf0` at `0x4c0`, the operands' buffer block at `s6` (empty), `col(2, 0)` at `0x2c0`, `s0`, `s1`, `s2 = 1`, `s10 = 8` |
| `C152` | 152 | T2 to T3 | the buffer's first eight operands, `col(10, 0)` at `0x2c0`, `s3 = 6`, `s4 = 9`, `s5 = 7`, `s7 = 10` |
| `C203` | 203 | T3 to T4 | `kf1` at `0x4c0` (the operands moved into it), `s2` to `s11`'s constants for R1 |
| `HS` | 340 | T4 to T5, and the side step | side `s < 2` in `a0`, `kfSide s`, both lane tables, the tuples of sides `≥ s`, `LoopRegs` |
| `HC` | 369 | T5 to T6, and the cell step | cell `c < 13` in `s3`, `kfCell s c`, `SideSlots s`, the lane tables, the later tuple |
| `HD` | 366 | T9's and T11's end | as `HC` with `kfCell s (c + 1)` |
| `CX` | 1166 | T15's entry | `flushesKeccakRust` at `0x4c0` |
| `CV` | 410 | T6's end; T7, T10, T12 start here (the dispatch 411 to 415 is in each arm) | `Cell` (`HC`'s facts with `n` cells folded and the temporaries' blocks), `LoopRegs`, the count `kCount s c` in `s10`, `Vals` (`kLimbs s c` at `0x508`, `0x520`) |
| `CA0` | 955 | T7 to T8 | side 0: `keccakAddressRust c` at `0xc0` |
| `CC0` | 1036 | T8 to T9 | side 0, after `counted`: `kfCell 0 (c + 1)`, `constant(GEN)` at `0x538` (buffer in `s6`, capacity 1), the address at `0x550`, `s9 = 8`, `s11` |
| `CC1` | 574, 859 | T10's and T14's ends, T11's entry | side 1, after `counted`: `kfCell 1 (c + 1)`, `constant(GEN)` at `0x538` (buffer in `s7`), `kAddr 1 c` at `0x550` (buffer in `s6`), both of capacity 1, `s11`; past cell 0 `s8 = 2`, `s9 = 8` |
| `CM0` | 681 | T12 to T13a | side 1, `c > 0`: the address's terms' buffer in `s6` (`TermBufH`, no header yet), `col(count, 0)` at `0xf0`, the flag `kFlag c` in `s4`, the count in `s10` |
| `CM1` | 738 | T13a to T13b | after the first `+`: the sum at `0xf0`, `prod(flag, count, 1)` at `0x538` (buffer in `s7`, capacity 1), `max` and `min` of flag and count in `s4`, `s5` |
| `CM2` | 806 | T13b to T14 | after the second `+`: `kCounter 1 c` at `0xf0`, `prod(flag, count, 0)` at `0x538` (capacity 1), `LoopRegs` |
| `HV` | 1093 | T9a to T9b, T11's end | the prefix dropped: only `Vals` left, `kfCell s (c + 1)`, `LoopRegs` |
| `CP` | 1292 | T15's end | `flushesKeccakRust` at `0x30`, the padding `keccakPaddingRust` in the buffer at `s3` (`EBufH`, no header yet) |
| `CF` | 1386 | T16's end | `Kept` (the result's buffer at `s5`, `KECCAK`'s table: flushes at `0x30`, padding at `s3`), `XOR`'s and `MUL`'s tables (`TabAt`: flushes at `0x60`, `0x90`, paddings at `s8`, `s9`), `Flushes::default()` at `0x120`, `s7 = sp + 0x520` |
| `CS1` | 1430 | T17's end | `sF0` at `0x120`, the operands' buffer at `s4` (`OpBuf`), `sOps[0..3]` at `0x4c0`, `0x508`, `0x538` |
| `CS2` | 1564 | T18's end | `Fin3` (`XOR`, `MUL`, `SET` at `0x60`, `0x90`, `0xc0`, paddings' pointers at `0x28`, `0x20`, `0x18`), `s2 = 8`, `s7` |
| `CD0 k` | 1647, 1756, 1864 | T19's to T21's ends (`k = 1, 3, 5`) | `store[0]`'s accumulator `formSum (dS0.take k)` at `0x460`, the summands left at `dPos0`, `s8 = sp + 0x478`; the registers that address the summands left |
| `CD1` | 1937 | T22's end | `store[0]` in `s11`, `s4`, `s6` (`FormRegH`: a header in registers), `store[1]`'s accumulator at `0x538`, its summands left at `0x478`, `0x490` |
| `CD2 a f` | 2076, 2148, 2200 | T23's to T25's ends | `store` at `0x4c0` with its headers' register copies (`StoreAt`), `DEREF`'s flushes `dF0`, `dF1` at `0x538`, then `flushesDerefRust` at `0xf0` |
| `CD5` | 2303 | T26's end | `DEREF`'s table (flushes `0x538`, padding `s2`), `Flushes::default()` at `0x120` |
| `CJ1` | 2357 | T27's end | `prod(B, V_PC, 0) + prod(B, PC, 1)` at `0x568` |
| `CJ2` | 2458 | T28's end | `jNpc` at `0x568`, `prod(B, V_FP, 0) + prod(B, FP, 0)` at `0x580` |
| `CJ3` | 2538 | T29's end | `jF0` at `0x120`, the operands' buffer at `s6`, `jOps[0..3]` at `0xf0`, `0x4c0`, `0x508` |
| `CJ4` | 2627 | T30's end (the map's T31 split) | `jF2` at `0x120`, the opcodes `1`, `2`, `4`, `5` in `s9`, `s10`, `s6`, `s4` (`Ops`) |
| `CJ5` | 2686 | T31's end | every table: `JUMP`'s flushes at `0x460`, padding at `s0` (`Alc` dead), `s8 = 3` |
| `CR` | 2820 | T32's end, the return | `tablesRust` in the `Vec<Table>` at `sret` owning the blocks built (`HeapAt` with them), `sp`, `ra` and `s0` to `s11` restored, the frame `StepW` or `sret`'s header (the contract's `Out`) |

Changed from section 6:

- **The loop heads.** Label 336 jumps to 340 with the side `0` in `a0`, and label 365 to 369 with the cell `0` in `s3`: the loops are entered below the labels 337 and 366 the map named, which are reached only after a side or a cell (337 reads the next side from `0x18`, which side 0's first entry has not written). The heads are therefore 340 (`HS`, side `s` next) and 369 (`HC`, cell `c` next), and 366 is a cell's end (`HD`, cell `c` done, `c` still in `s3`). T4 ends at 340, T5 is 340 to 365 and ends at 369, T9 (and T11, through 1088) ends at 366, and a part of six instructions, 366 to 368 and 337 to 339, goes from `HD` to `HC` (`c + 1 < 13`), to `HS` (side 1 next) or to `CX`.
- **Dead slots.** The array iterator's `alive` range (`0x460`, `0x468`) is written and never read, and the `None` values of the lane tables and of side 1's `missing` are never written: no cut names them.
- **`D`.** Every cut takes the bound `D` on the new blocks' ends and on the allocator's top as an argument: what the run has charged by then depends on the peaks of track L2's `Flushes` methods, not frozen yet. The fuzz instantiates it with the allocations since the entry, `alignSize`d, frees not credited.
- **One cut at the dispatch.** T6 ends at label 410 (`CV`), after the `values` are stored and the count loaded, instead of at the four dispatch targets 416, 461, 599, 600: the dispatch (411 to 415) is six branches on the side and the cell, which each arm's part runs under its case hypotheses.
- **No cut inside a value.** The map's 707 (T12's end) is right after `E::pow` in the middle of building `prod(flag, count, 1)` (a monomial block in `s11`, the power in `a0`, `a1`). The cuts are at 681 (`col(count, 0)` done, `CM0`), 738 (the first `+` done, `CM1`) and 806 (the second, `CM2`): T12 is 599 to 680 (5 calls), T13 splits into 681 to 737 (4) and 738 to 805 (5), and T14 is 806 to 858 (5).
- **T14 ends after `counted`** (859), with T10 (574) at the same cut `CC1`: from both, T11 drops the prefix (`constant(GEN)`, then the address through 881 to 894) and jumps to 1088, the address buffer's `dealloc`.
- **T9 is cut at 1093** (`HV`) rather than given a second entry at 1088: 1088 is the argument set-up of a `dealloc` in the middle of the address's drop, while at 1093 both paths have dropped the prefix and only the `values` are left. T11 runs through 1088 to 1092 to `HV`; T9a is 1036 to 1092, T9b 1093 to 1165.
- **T15 ends at 1292**, after the padding's 25 output lanes are stored, not at the call at 1297: the next instructions are the result buffer's allocation arguments.
- **`kfCell_succ`** (`Cut.lean`, proved): `kfCell s (c + 1)` is `counted` of `kfCell s c` with `[constant(GEN), kAddr s c]`, `kCounter s c`, `kCount s c` and `kLimbs s c`, the names the cell cuts use.
- **After T15, cuts after a drop, not after an `add_scaled`.** The map cut the sums of `store` and of `JUMP`'s `next_pc`, `next_fp` right after an `add_scaled` (1611, 1720, 1828, 1901, 1988, 2368, 2463), with the moved operand still to drop. The cuts are at the drops' joins instead (1647, 1756, 1864, 1937, 2357, 2458), where only the accumulator and the summands not yet added are live; a drop (two `dealloc` sites, section 4's lemma) counts as one call. Parts: T19 1564 to 1646 (`col`, `prod` ×4, `add_scaled`, drop), T20 and T21 two `add_scaled` and drops each, T22 1864 to 1936 (`col`, `prod` ×2, `add_scaled`, drop), T23 1937 to 2075 (two `add_scaled` and drops, `col` ×2, `state_derived`: 7 calls, 139 instructions), T24 2076 to 2147 (aff, `col` ×5, `bytecode`), T25 2148 to 2199, T26 2200 to 2302 (`store`'s drops, the padding), T27 2303 to 2356, T28 2357 to 2457, T29 2458 to 2537 (`col`, `add_scaled`, drop, `state_derived`, aff, `col` ×3), T30 2538 to 2626, T31 2627 to 2685, T32 2686 to 2820.
- **Other moves.** T16 ends at 1386 (before `col`'s arguments), T17 at 1430 (before the two constants' allocations, the operands' buffer still empty), T18 at 1564 (after `SET`'s flushes are moved to `0xc0`), `DEREF`'s flushes are cut at 2200 after their move to `0xf0`, and the map's T31 split at 2627 is `CJ4`.
- **`store`'s headers live in registers.** From 1864 `store[0]`'s header is only in `s11`, `s4`, `s6` (its slot `0x460` is reused), and from 2045 `store[1]`'s in `s9`, `s2`, `s10`; the copy at `0x4c0` is what `memory` borrows, the registers are what the drop at 2200 reads. `CD1` names `store[0]` by `FormRegH` (`VecAtH`'s facts with the header given), `CD2` both by `FormAtH` at `0x4c0` and the six register equalities.
- **The halt at 2821** (every allocation's failure) is not a cut: no input reaches it, and its part is the allocator site's error branch (`AffErr`).
- **`sF1_full`, `dF1_full`, `jF2_full`** (`Cut.lean`, `rfl`): the prefixes the cuts name chain to `flushesSetRust`, `flushesDerefRust`, `flushesJumpRust`; `tab k` is `tablesRust`'s table `k`, which `TabAt` and `CR` read.

## 10. Liveness, frame-slot half (WFcommon rule 17)

`contract-fuzz/liveness/tables_slots.txt` compares, at each of the 35 cut labels, the frame slots loaded before their next store on some path (`liveness.py --frame`, options in `tables.args`, raw output `tables_live.txt`) with the slots the cut names. No live slot is missing from a cut. The live slots no cut names are dead on purpose:

| slot | why | live at |
| --- | --- | --- |
| `0x2c8` | the payload of the `None` in cell 0's odd pair (`(None, 0)`): never written; the cell loop loads both words of each `Option` (labels 374 to 391) and the `limb` closure uses the payload only under tag 1 | 203 to 1093 (at 60 and 152 it is `col`'s word, stated) |
| `0x238` | the payload of the `None` in cell 8's even pair (`(16, None)`): as `0x2c8` | 0 to 1093 |
| `0x4b8` | the payload of side 1's `missing = None` in its tuple: never written; side 1's step copies it to `0x68` (label 360) | 0 to 1093 |
| `0x68` on side 1 | that copy: the closure loads both words of `missing` through its environment, the payload used only under tag 1 | the side-1 cuts (`HC`, `HD`, `CV`, `HV` with `s = 1`, `CC1`, `CM0` to `CM2`) |
| `0x470..0x490`, `0x498..0x4b0` | side 0's and side 1's tuples once their side's step (labels 341 to 353) has read them: live only because the tool reads the whole window `sp + 0x470 + 40 s` for that indexed read | the cuts on a side past its step (`HS` with `s = 1`, every cell cut) |

The cuts after the loops (1166 on) name every live slot.

Rerun with the consolidated tool (`liveness.py` after K's `--cuts` mode was merged in): `tables_live.txt` and `tables_slots.txt` are unchanged. `tables` has an early-return epilogue (`sp += 0x600` and the return, listing lines 6006 to 6008, followed by the panic calls from label 2821 on), but `--frame` already took `sp` per path, and the consolidated tool takes it along control flow in every mode, so no slot was misplaced. The calls with no successor (panics) change no live set at these labels. The stated slots count a slot as stated only through its content (`getMem` of it, or a structural predicate such as `FormAtH`, `TabAt`, `FlushesAtH`, `OptUsizeAtH` over it), never through an address equation such as `r .x24 = sl sp 0x478`; under that rule every slot the comparison credits is stated by content, so nothing changes.

Limits of the tool. An address mention in a cut is not checked by the tool against the content: the comparison above is what applies the content rule. Slots a callee reads through a pointer it is given are invisible to the pass except where `--arg` or `--obj` declare the bytes read (else the `ESC` window after a frame-pointer argument), and a pointer the forward pass loses (two paths storing different values, or a callee overwriting the slot holding it) makes the reads through it invisible.


**Constant-size frees (rule 17, after the pause).** `liveness.py --frees deallocate` walks every path from each cut to the next and, at each call to `deallocate` whose size `a3` is a constant, follows the pointer `a1` back to the frame slot it was loaded from (in the walk, or by the cut's equation `r .xN = M.getMem (sl sp C)`): that buffer's `Vec` capacity word at `C - 8` must be pinned by the cut, because a representation (`FormAtH`'s `VecAtH`) leaves the capacity existential. Six frees of `0x28` bytes are found, all of a one-term `Form`'s terms' buffer: 1052 (`CC0`: `constant(GEN)` at `0x538`), 590 and 875 (`CC1`: `constant(GEN)` at `0x538`), 1089 from 894 (`CC1`: the address at `0x550`), 754 (`CM1`: `prod(flag, count, 1)` at `0x538`), 822 (`CM2`: `prod(flag, count, 0)` at `0x538`); no constant-size free is unattributed. The four cuts pin those words to 1 (`M.getMem (sl sp 0x538) = 1#64`, and for `CC1` also `0x550`). The monomials' frees and side 0's address (1059 to 1092) take their sizes from the capacity words, so they need no pin. Output and its mutation (the pins dropped: 7 gaps, rc 1): `contract-fuzz/liveness/tables_frees.txt`.

## 11. Parts over existing contracts only (wave L3, checked against the frozen cuts)

The review's list (T2, T4, T5, T7, T9, T11 to T13, T15, T19 to T23, T27 to T29, T32) used section 6's numbering. Against section 9's frozen cuts and section 5's call sites, a part calls no L2 or L3 function (`state_derived` 37, 1400, 2075, 2509; `bytecode` 202, 1506, 2147, 2611; `counted` 573, 858, 1035; `memory` 2173; `memory_cols` 1520, 2161, 2187, 2626, 2641, 2655; closure 3 387, 395; `flushes_arith` 1310, 1346) exactly when no such site lies in its labels. Those parts, which can be proved now over `ColC`, `ProdC`, `AddScaledC`, `EPowC`, `MemsetGH`, `KeccakFC`, the allocator's sites and the drop sites:

| part | labels | from, to | callees |
| --- | --- | --- | --- |
| T2 | 60 to 151 | `C60`, `C152` | `ColC` ×8 |
| T4 | 203 to 339 | `C203`, `HS 0` | none |
| T5 | 340 to 368 | `HS s`, `HC s 0` | none |
| step | 366 to 368, 337 to 339 | `HD s c`; `HC s (c + 1)`, `HS (s + 1)` or `CX` | none |
| T7 | 410 to 460, 895 to 954 | `CV 0 c`, `CA0 c` | aff, `EPowC`, `ProdC` |
| T9a | 1036 to 1092 | `CC0 c`, `HV 0 c` | dealloc |
| T9b | 1093 to 1165 | `HV s c`, `HD s c` | dealloc |
| T11 | 574 to 598 (from 574, `c = 0`) or 859 to 880 (from 859), then 881 to 894, 1088 to 1092 | `CC1 c`, `HV 1 c` | dealloc |
| T12 | 410, 599 to 680 | `CV 1 c` (`c > 0`), `CM0 c` | aff, `EPowC` |
| T13a | 681 to 737 | `CM0 c`, `CM1 c` | aff, `AddScaledC`, dealloc |
| T13b | 738 to 805 | `CM1 c`, `CM2 c` | aff, `AddScaledC`, dealloc |
| T15 | 1166 to 1291 | `CX`, `CP` | aff, `MemsetGH` ×2, `KeccakFC` |
| T19 to T22 | 1564 to 1936 | `CS2`; `CD0 1`, `CD0 3`, `CD0 5`; `CD1` | `ColC`, `ProdC`, `AddScaledC`, drops |
| T26 | 2200 to 2302 | `CD2` (2200), `CD5` | drops, aff, `MemsetGH` |
| T27 | 2303 to 2356 | `CD5`, `CJ1` | `ProdC` ×2, `AddScaledC`, drop |
| T28 | 2357 to 2457 | `CJ1`, `CJ2` | `ColC`, `ProdC` ×2, `AddScaledC`, drops |
| T32 | 2686 to 2820 | `CJ5`, `CR` | none (`halt` is the allocation sites' stop, in no part here) |

Differences from the review's list: its T23 and T29 are, in the frozen numbering, 1937 to 2075 and 2458 to 2537, which call `state_derived` (2075, 2509), so they wait; T26 (2200 to 2302) and the loop step (366 to 368, 337 to 339) call nothing of L2 and are added. Waiting for L2 and L3: T1, T3, T6, T8, T10, T14, T16, T17, T18, T23, T24, T25, T29, T30, T31.

## 12. The L2 and L3 callees: what each contract must give `tables`

None is frozen (`status.md` rows 111 to 117). `Flushes` is `{ push, pull : Vec<Vec<Form>> }` (two 24-byte headers, 24-byte elements); a `Form` is `Vec<(Vec<usize>, E)>` (40-byte terms, each with a monomial buffer of `8 d` bytes for degree `d`, none for a constant). Every method below ends in `pair`, which pushes one side vector onto `push` and one onto `pull`: two `Vec::push`es, each regrowing (`do_reserve`, to `max (2 len, 4)` elements) exactly when `cap = len`.

| function (`layout.rs`) | sites in `tables` (calls per run) | arguments and ownership | allocations per call |
| --- | --- | --- | --- |
| `Flushes::state_derived(pc, fp, npc, nfp)` (`state_step` inlines into it) | 37, 1400, 2075, 2509 (4) | `&mut Flushes` (owned blocks grow), `npc`, `nfp` moved (consumed into the push side) | `constant` ×2, `col` ×2, two side vectors of 3 forms, the two regrowths |
| `Flushes::counted(prefix, counter, count, suffix)` (and `memory`, `memory_if` inlined into it) | 573, 858, 1035 (26: one a cell) | `&mut Flushes`, `prefix: &[Form; 2]` and `suffix: &[Form]` borrowed (`suffix` the `values` at `0x508`, length 2), `counter` moved and dropped after its clone | two side vectors of `3 + |suffix|` forms, clones of `prefix` and `suffix` (twice each) and of `counter`, `col(count, 0)`, the regrowths; frees `counter`'s blocks |
| `Flushes::bytecode(pc, count, opcode, operands)` | 202, 1506, 2147, 2611 (4) | `&mut Flushes`, `operands: Vec<Form>` moved (consumed: its blocks freed after the concat's clones) | `constant(g^opcode)`, the suffix vector `1 + n` forms with the operands' clones, `constant(SEP_BYTECODE)`, `col(pc, 0)`, `col(count, 1)`, then `counted`'s; frees the operands, the suffix and the prefix |
| `Flushes::memory(address, count, values)` | 2173 (1) | `&mut Flushes`, `address` moved, `values: &[Form; 2]` borrowed | `constant(SEP_MEM)`, `col(count, 1)`, then `counted`'s; frees `address` and the prefix |
| `Flushes::memory_cols(address, count, columns)` | 1520, 2161, 2187, 2626, 2641, 2655 (6) | `&mut Flushes`, `address` moved, `columns` a `.rodata` slice | the two `values` forms (`col` or `constant(ZERO)`), then `memory`'s; frees them |
| `flushes_keccak`'s closure 3 (`layout_limb`) | 387, 395 (52: two a cell) | the lane indices and flag by value, the result `Form` out (`a0`) | a `Form` of at most three terms (`col`, two `prod`s) and their buffers, or one term; temporaries of `Form::sum` |
| `flushes_arith(opcode, multiply)` (L3) | 1310, 1346 (2) | the result `Flushes` out (`a0`) | a whole table's flushes from `Flushes::default()` (its own `state_step`, `bytecode`, `memory_cols` and product lanes) |

**`P` and `D` each needs.** For every method, the peak and the drift are a function of the arguments' shapes, which the cuts pin (`FlushesAtH`'s `len` of `push` and `pull`, each argument `Form`'s terms and degrees by `FormAtH`), and never of a capacity the cuts leave existential: the regrowth is charged by the two cases, `cap = len` (one buffer of `alignSize (24 · max (2 len, 4))` bytes, the old one freed) and `cap > len` (none), bounded by the first. The drift is the side vectors and their forms (retained in `push` and `pull`), plus at most the regrowth, minus the consumed arguments' blocks (`counter`, `operands`, `address`); as an upper bound, peak and drift may be stated equal, as `addScaledP` does. The posts must be exact about the live set (`live' ~ bufs ++ live.diff own`, `own` the consumed arguments' blocks and, on a regrowth, the old `push`/`pull` buffer), keep `&mut Flushes` under `HdrH` at a stack slot (`sp + 0x4c0`, `0x120` or `0x538` of `tables`' frame), and give the new `FlushesAtH` with lengths `len + 1`. The longest `Flushes` built is `KECCAK`'s, 28 pairs, so every regrowth is to at most 32 elements (768 bytes).

**`tablesP = 2^18` against them.** The fuzz's charge for a whole `tables` call (every allocation `alignSize`d, frees not credited, L1's and L2's callees and the inlined allocations together) is the same on every input, 97,168 bytes; `2^18` is 262,144. The L2 contracts' constants, stated as the sums of their allocations' `alignSize`s with the regrowth bound above, charge each call at most what it allocates plus one regrowth of at most 768 bytes on each side, so the composition's sum stays within a small multiple of the measured charge as long as each L2 `P` is stated per call (a function of the pinned lengths and term counts), not as a loose per-function constant. That is the condition for freezing `tablesP` before L2: L2's freeze states `P` from the allocations, and its review checks the per-site sum against `tablesP`.
