# Map: `<verifier::layout::Form>::evaluate` (faithful image)

Template `Rv64mc/GenF/Tmpl/Verifier/Layout/Form/Evaluate.lean`, function `GenF.Idx.Verifier.Layout.Form.Evaluate` at `0x8000bd28`: 834 instructions, 3 back-edges, one call (`panic_bounds_check`), no allocator. Contract `FormEvalC` (`Rv64mcFaithful/ProofF/Layout/FormEval/Defs.lean`). Arguments: `a0` the `Form` (its terms' `Vec<(Vec<usize>, E)>` header: pointer at `+8`, length at `+16`), `a1` the column's pointer, `a2` its length. Result: `(a0, a1)` the value's limbs. Model: `formEvaluateRust f column = (f.terms.map (termValue (column.getD · 0))).foldl (· + ·) 0`, `termValue col (m, c) = m.foldl (fun acc i ↦ acc * col i) c`.

## Frame (`sp = top - 0x150`)

| slot | holds |
| --- | --- |
| `0x0e8` to `0x148` | the thirteen saves (`ra`, `s0` to `s11`) |
| `0x000` | the terms' pointer |
| `0x008` | the terms' length `n` |
| `0x010` | the term index `k` |
| `0x018`, `0x020` | the accumulator's limbs (the sum of the first `k` terms' values) |
| `0x038`, `0x040` | the column's pointer and length |
| `0x0b8`, `0x0c0`, `0x0c8`, `0x0d0` | the class masks `0x1111…`, `0x2222…`, `0x4444…`, `0x8888…` (the last loaded from `L.d_c8_d07a1b83`, the others built) |
| `0x0e0`, `0x0b0`, `0x0a8`, `0x030`, `0x028` | the byte-reversal masks `0xff000000`, `0xff00`, `0x0f0f0f0f0f0f0f0f`, `0x33333333`, `0x55555555` |
| `0x088`, `0x090` | the monomial cursor and the indices left (spilled across the product) |
| `0x098`, `0x0a0` | the value's high limb and the column element's high limb (spilled at the product's start) |
| `0x048` to `0x080`, `0x0d8` | the product's spills (partial carry-less products, reversed operands) |

## Regions (labels)

| labels | instr. | what |
| --- | --- | --- |
| 0 to 60 | 61 | prologue: saves, `n` and the column stored, accumulator `(0, 0)`, `n = 0` to 812; the masks built; `k = 0`; to 69 |
| 61 to 68 | 8 | term tail: `k + 1`, accumulator `^=` the term's value `(x15, x16)`; `k + 1 = n` to 812 |
| 69 to 81 | 13 | term head (**cut T**): accumulator and `k` stored; the term at `ptr + 40 k`: its monomial's length `x12`, coefficient `(x15, x16)`; length `0` to 61, else the monomial's pointer in `x11` |
| 82 to 84 | 3 | monomial head (**cut M**): index `x14 = [x11]`; `x14 ≥ len` to 828 |
| 85 to 809 | 725 | the product `(x15, x16) := (x15, x16) * column[x14]`: three inlined `clmul`s (each `clmul_low` twice, the second on bit-reversed operands; 96 integer `mul`s in all), Karatsuba's sums, the reduction; `x12 - 1`, `x11 + 8` |
| 810, 811 | 2 | `x12 ≠ 0` to 82, else to 61 |
| 812 to 827 | 16 | epilogue: `(x13, x11)` returned, saves restored |
| 828 to 833 | 6 | `panic_bounds_check(x14, len)` |

## Loops and invariants (Model terms)

- **Cut T (label 69)**: `x14 = k < n`, `(x13, x11) = limbs (sum of the first k terms' values)`; the frame's constants in place; memory outside the stack below `top` as at entry. Exits: 812 when `k = n` (from 61 or the prologue's `n = 0`).
- **Cut M (label 82)**: in term `k` with monomial `m` and coefficient `c`: `x11` at index `j` of `m`, `x12 = |m| - j > 0`, `(x15, x16) = limbs (termValue col (m.take j, c))`, frame slots `0x010` to `0x020` as at cut T. One iteration: 82 to 84, then either the panic (`m[j] ≥ len`, the Model's `FormFail`) or the product (85 to 809) and back to 82 (`j + 1 < |m|`) or to 61 (`j + 1 = |m|`) with `(x15, x16) = limbs (termValue col (m.take (j + 1), c))`.

## Cut points

T (69), M (82), the product's start (85), the term tail (61), the epilogue (812), the panic (828). The product (725 instructions, no calls) is cut further at the ends of its six `clmul_low`s and its reversals, each stretch with the registers and spill slots named by their Model values (track F's `clmul` method: `rv_symTH … stop [pc]`, `total_upd`).

## The product's proof (`FormEval/Mul.lean`, `mulBlock`)

The executor stops at body indices 444, 548, 624, 688, 882, 986, 1120, 1314, 1416, 1520, 1524, 1544 (labels 222 to 772) and names, by fresh variables, the operands' reversals (`x16`, `x17` at 222 and 441; `x7`, `x12` at 657), the six `clmul_low`s (`x10` at 274, `x11` at 312, `x11` at 493, `x14` at 560, `x10` at 708, `x11` at 762) and the three reversed low products (`x10` at 344, `x14` at 760, `x10` at 772). The element's high limb is read at 99 after the spills at 95 and 97, through `MulBlock`'s `Rd` (review R1-1).
- Prologue (wave B1b, `FormEval/Entry.lean`'s `pro`): labels 0 to 60, to `HX` at 812 for the empty form, else to `HT 0` at 69; `total` (`FormEval.lean`) composes `pro`, `term_loop`, `mulBlock`, `epi`.
