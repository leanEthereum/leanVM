# Map: `verifier::layout::flushes_arith` on the faithful image (track L, for the lead to freeze)

The template is `Rv64mc/GenF/Tmpl/Verifier/Layout/FlushesArith.lean` (883 instructions, 18 back-edges, entry `0x80026bb8`). Label `N` is the instruction at `0x80026bb8 + 4N` and the executor's pc `2N`. The contract is `FlushesArithC` (`Rv64mcFaithful/ProofF/Layout/Flushes/Defs.lean`), with peak `flushesArithP opcode multiply` and post `FlushesAtH` of `flushesArithRust opcode multiply` at `sret`. The cut predicates are in `Rv64mcFaithful/ProofF/Layout/FlushesArith/Cut.lean`, the parts' goals, charges, budget and `total_of_parts` in `.../FlushesArith/Parts.lean`.

Throughout: `sp` is the function's own stack pointer (entry `sp` minus `0x1a0`, `Ent.sp = top + 0xfffffffffffffe60#64`); `sret = a0` at entry, kept in `s1` (`x9`) from label 16 to label 795 (a register, not a slot: `Base.sret : r .x9 = R0 .x10`); `multiply = a2` in `s2` (`x18`) from label 14 to the dispatch at 172; `opcode = a1` in `s3` (`x19`) from label 15 to the `bytecode` call at 142; `ALLOC = 0xa0002008` in `s6` (`x22`) and `ALLOC + 8` in `s0` (`x8`) from label 41 on (`Alc`).

## 1. What the function is

`flushes_arith(opcode, multiply) -> Flushes` builds the `ARITH` table's flushes: the state step on `pc`, `fp`; the bytecode lookup with operands `[col(2), col(3), col(4), constant(ZERO), constant(ZERO)]`; the two operand reads (`memory_cols` at `prod(fp, oA)` on columns `[5, 6]`, at `prod(fp, oB)` on `[7, 8]`); then the result `[c0, c1]`, which is either the lanes of the tower product (`multiply`: `c0 = v5 v7 + v6 v8`, `c1 = v5 v8 + v6 v7 + v6 v8 * GEN`, five `prod` terms folded by `add_scaled`) or the lane sums (`c_i = col(5 + i) + col(7 + i)`); and the write `memory(prod(fp, oC), cntC, [c0, c1])`. Inlined: `state_step`, `arith_operands`, every `allocate_first_fit` of an operand or term buffer is a call (`allocateFirstFit`), and every drop of a temporary `Form` is an inlined loop over its terms calling `deallocate`. Model prefixes (`Cut.lean`): `aF0 = stateStep {} pc fp`, `aF1 op` (+ bytecode), `aF2 op` (+ the first `memory_cols`), `aF3 op` (+ the second); `aF3_full` gives `memory (aF3 op) ... (arithResult mul) = flushesArithRust op mul` by `rfl`. `mLane k` is lane `k`'s product list, `aSum i` the sum of lane `i`.

## 2. The frame (`0x1a0` bytes)

| offset | role | live from, to |
| --- | --- | --- |
| `0x8` | lane 0's buffer pointer, spilled at 668 | 668 to 764 (dead at every cut: `C668` holds it in `x24`) |
| `0x10` | lane 0's capacity, spilled at 499 | 499 to 764 (`C580`, `C668`: `FormRegH M (M.getMem (sl sp 0x10)) ...`) |
| `0x18 .. 0x48` | the `Flushes` under construction (push `Vec<Form>`, pull `Vec<Form>`) | 18 to 795 (every cut: `FlushesAtH M (sl sp 0x18)`) |
| `0x48 .. 0x60` | the operands' `Vec<Form>` (5, `x20`, 5) for `bytecode` | 134 to 142 (inside F2) |
| `0x60 .. 0x78` | the add arm's copy of lane 0's sum | 306 to 377 (inside A2) |
| `0x78 .. 0x98` | the add arm's shuffle of the result's headers | 372 to 383 (inside A2) |
| `0xc0`, `0xd8`, `0x120` | `col(2)`, `col(3)`, `col(4)` (the operands' first three `Form`s); `0xd8` again holds lane 0's sum in A2 (303 to 369) | 55, 60, 65 to their loads into the buffer at 101 to 119 (`C70`) |
| `0xf0 .. 0x120` | the outs of `col`, `stateDerived`'s scratch and `allocateFirstFit` (F1, F2, the arms); the product's accumulator at `0xf0` and other operand at `0x108` (multiply arm), `col(7 + i)` at `0xf0` (add arm); then the result `[c0, c1]` | the result from 765 to 771 or 386 to 387 to the tail's reads (`J772`) |
| `0x120 .. 0x138` | `col(0, 1)`, `col(4)`, `col(5 + i)` and the lane sum (add arm), the allocator's out (multiply arm), `prod(fp, oC)` | per call; `C300` (the sum of lane 0) |
| `0x138 .. 0x1a0` | saves: `s11` `0x138`, `s10` `0x140`, `s9` `0x148`, `s8` `0x150`, `s7` `0x158`, `s6` `0x160`, `s5` `0x168`, `s4` `0x170`, `s3` `0x178`, `s2` `0x180`, `s1` `0x188`, `s0` `0x190`, `ra` `0x198` | 0 to 880 (`Saved`) |

## 3. Loops

The 18 back-edges are the drops of temporary `Form`s: nine loops over a `Form`'s terms (heads 235, 273, 334, 463, 553, 641, 737, 803, 839), each with two back-edges to its head (a term whose monomial buffer has capacity 0 skips the free; otherwise `deallocate` and the `ALLOC` counter's update, then back), followed by the free of the term buffer when its capacity is not 0. One drop per product in the multiply arm (5), one per lane's other operand in the add arm (2), the result's two `Form`s in the tail (2). Every loop sits inside one part; no cut is at a loop head, since a drop's invariant (the terms freed so far) is local to its part, and the next cut is the join after the drop.

## 4. Parts and cuts

| part | labels | instructions | calls | from (cut, pc) | to (cut, pc) | charge |
| --- | --- | --- | --- | --- | --- | --- |
| F1 | 0-69 | 70 | col, col, stateDerived, aff, col, col, col | entry, 0 | `C70`, 140 | `cF1` |
| F2 | 70-170 | 101 | aff, aff, bytecode, prod, memoryCols, prod, memoryCols | `C70`, 140 | `C171`, 342 | `cF2 op` |
| M1 | 171-248, 389-401 | 91 | aff, aff, addScaled, drop (2 deallocs) | `C171`, 342 | `C402`, 804 | `cM0` |
| M2 | 402-489 | 88 | aff, aff, addScaled, drop | `C402`, 804 | `C490`, 980 | `cM` |
| M3 | 490-579 | 90 | aff, aff, addScaled, drop | `C490`, 980 | `C580`, 1160 | `cM0` |
| M4 | 580-667 | 88 | aff, aff, addScaled, drop | `C580`, 1160 | `C668`, 1336 | `cM` |
| M5 | 668-771 | 104 | aff, pow, aff, addScaled, drop | `C668`, 1336 | `J772`, 1544 | `cM` |
| A1 | 171-172, 249-299 | 53 | col, col, addScaled, drop | `C171`, 342 | `C300`, 600 | `cA` |
| A2 | 300-388 | 89 | col, col, addScaled, drop | `C300`, 600 | `J772`, 1544 | `cA` |
| T | 772-879 | 108 (about 150 executed) | prod, memory, 2 drops (4 `deallocate` sites; multiplying, the two drop loops run 2 and 3 times: 7 calls, 9 with `prod` and `memory`; its worker splits it privately at label 796 or 830) | `J772`, 1544 | `CR`, 1760 | `cT mul` |
| Ret | 880 | 1 | | `CR`, 1760 | `Rets` | |

Each allocator call's failure arm branches to label 881 and halts at 882 (`HaltH`, not a cut). The two arms of the dispatch (172: `beq s2, zero, 249`) are separate parts from `C171`: `GM1` assumes `R0 .x12 ≠ 0`, `GA1` assumes `R0 .x12 = 0`, and every multiply-arm cut carries `R0 .x12 ≠ 0#64`, every add-arm cut `R0 .x12 = 0#64`. Some parts are under 100 instructions because the next cut is the first state with only the result so far live (the join after a drop); merging two would give about 180.

**Cuts** (`Cut.lean`; every cut but the return is `Base` plus `Alc` plus the `Flushes` at `0x18`):

- `Base env sp R0 m0 live τ D B r M g lv`: `r .x2 = sp`, `Saved` (the 13 saves at their slots equal `R0`'s registers), `r .x9 = R0 .x10`, `HeapAt env live τ D B M g lv` (`Tables.HeapAt`, reused: the function's blocks `B` are fresh, stop below `τ + D`), `FrameW (StepW env live (sp + 0x1a0))`, `env.Static M`, `M.code = m0.code`.
- `C70` (label 70): `x18 = R0 .x12`, `x19 = R0 .x11`, `FlushesAtH` of `aF0`, `OpBuf (r .x20)` (the operands' buffer, `alignSize 0x78`), `FormAtH` at `0xc0`, `0xd8`, `0x120` of the operands 0, 1, 2.
- `C171` (label 171): `x18 = R0 .x12`, `FlushesAtH` of `aF3 opcode`.
- `C402` (label 402): accumulator `FormRegH M (r .x20) (r .x21) (r .x23) (formSumRust ((mLane 0).take 1))`, capacity `r .x20 = 4`, `r .x27 = sl sp 0x108`.
- `C490` (label 490): lane 0 complete, `FormRegH M (r .x21) (r .x24) (r .x23) (formSumRust (mLane 0))`, `r .x27 = sl sp 0x108`.
- `C580` (label 580): lane 0 with its capacity spilled, `FormRegH M (M.getMem (sl sp 0x10)) (r .x24) (r .x23) ...`; lane 1's first term `FormRegH M (r .x21) (r .x25) (r .x26) ((mLane 1).take 1)`, `r .x21 = 4`, `r .x27 = sl sp 0x108`.
- `C668` (label 668): lane 0 as at `C580`; lane 1's first two terms `FormRegH M (r .x25) (r .x26) (r .x27) ((mLane 1).take 2)`, `r .x25 = 4`.
- `C300` (label 300): `FormAtH M (sl sp 0x120) (aSum 0)`.
- `J772` (label 772, both arms): `FormAtH` at `0xf0` and `0x108` of `arithResult (decide (R0 .x12 ≠ 0))`'s two lanes, `r .x19 = M.getMem (sl sp 0xf8)`, `r .x23 = M.getMem (sl sp 0x100)` (the tail drops lane 0 through them).
- `CR` (label 880): `sp`, `ra`, `s0` to `s11` restored, `HeapAt` over the result's blocks, `FlushesAtH M (R0 .x10) (flushesArithRust opcode multiply)`, `FrameW` with `sret`'s 48 bytes added, static, code.

**Capacity pins.** `add_scaled` into an empty sum grows the buffer to 4 (`AddScaledC`'s post pins the capacity, `capTo`), and the next `add_scaled` on it charges `growsP 40 cap ...`, which is 0 only if the capacity is known to be at least the new length. Without the pins at `C402`, `C580`, `C668` the parts M2, M4, M5 would have to charge a regrowth, and the sum would exceed `arithResultP true`. The add arm needs none: its sum is a fresh `add_scaled` into an empty `Form` per lane, and `ColC`'s post leaves the capacity existential, so `cA` charges the `alignSize (40 * 4)` bound directly.

**Charges and budget** (`Parts.lean`): `cF1 = 2 colP + stateDerivedP 0 0 + alignSize (24 * 5) + 3 colP`; `cF2 op = 2 alignSize 40 + bytecodeP ... + prodP + memoryColsP ... + prodP + memoryColsP ...`; `cM0 = prodP + alignSize 160 + bufCost 8 2` (a product into an empty lane), `cM = prodP + bufCost 8 2`; `cA = 2 colP + alignSize 160 + bufCost 8 1`; `cT mul = prodP + memoryP 4 4 (prod fp oC 0) cntC (arithResult mul)`. `budget : cF1 + cF2 op + armC mul + cT mul ≤ flushesArithP op mul` (`armC true = cM0 + cM + cM0 + cM + cM`, `armC false = cA + cA`), by `cases mul; simp; omega`. Each part goal is stated with the cut at `D` and stops at `D + c` (`Stops V (D + c)`), so the frozen composition `total_of_parts` (proved, axioms `propext`, `Classical.choice`, `Quot.sound`) threads `D` from 0 and discharges every `Stops` from the contract's `HeapStop` by `budget`.

## 5. Liveness (WFcommon rule 17)

`liveness.py` with `contract-fuzz/liveness/flushes_arith.args` (`--frame --calls`, the outs of `col`, `prod`, `allocateFirstFit`, the frame arguments of `stateDerived`, `bytecode`, `memoryCols`, `memory`, `addScaled`, `--exact-args`, each callee's arity, and `--ret` without `a0`, `a1`, since the function returns through `sret`). Raw live sets at the ten labels: `liveness/flushes_arith_live.txt`. The `--cuts` pass over the nine cuts (`--saved 0x138:0x1a0 --base 'sl sp' --span FormAtH:3 --span FlushesAtH:6`) reports `gaps: 0`, and on a copy of `Cut.lean` without `J772`'s two register equations and `C300`'s `FormAtH` it reports exactly those gaps (rc 1): `liveness/flushes_arith_cuts.txt`. `--frees deallocate` finds no constant-size free (every drop takes its size from a capacity word the representation covers): `liveness/flushes_arith_frees.txt`.

Dead on purpose (reported live by the tool only through its conservatism, not by the cut): without `--arity` the tool reports `a3` at 300 and `a4` to `a6` at 772 live (the next calls, `col` and `prod`, read three and four arguments); without `--ret` it reports `a0`, `a1` at 880 (the function returns nothing in registers). The `*` slots (within 96 bytes after an escaped address) the cuts state are all stated by content; none is unstated. Slot `0x8` is not live at any cut.

## 6. Evidence

The twin fuzzer `contract-fuzz/cut_flushes_arith.py` checks every conjunct of every cut at its label on captured runs (both calls of `tables`: `XOR` opcode 0 not multiplying, `MUL` opcode 1 multiplying), and in mode `shape` with a random opcode, `multiply` 0, 1 or a random word, random caller-saved registers, garbage stack and result slot, and the result's slot in a carved heap block on half the calls. Logs: `run_cut_flushes_arith_1701.log` (capture), `run_cut_flushes_arith_shape_1702.log`, `_1703`, `_1705` (shape): 0 failures each. Mutations (`run_cut_flushes_arith_mutation_<m>_1704.log`, `m` in `reg`, `heap`, `model`, `frame`, `saved`, `sret`, `cap`, `charge`) each fail at the conjunct they break.
