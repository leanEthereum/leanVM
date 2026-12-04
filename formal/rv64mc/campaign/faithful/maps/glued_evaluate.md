# Map: `<verifier::whir::GluedWeight>::evaluate` on the faithful image (wave W2, track W)

The template is `Rv64mc/GenF/Tmpl/Verifier/Whir/GluedWeight/Evaluate.lean` (1,496 instructions, entry `0x800113e4` in `out/genF.elf`, `GenF.Idx` 91, `GenF.Needs` 1136, frame `0x1c0`). `induced_weight`, `Subspace::new` (but `subspace_roots`), the `E` and `K` products (`clmul_low` as integer `mul` on masked nibble planes, `reverse_bits`, `reduce`, Karatsuba) and the drops of the subspace and of every `what` are inlined. Label `N` is the instruction at `0x800113e4 + 4N` and the executor's state `⟨i, 2N, ret, top⟩`. Read off the listing (`scratchpad/asm.py <template>`; the annotated copy and the tools of this map are in `scratchpad/w2parts/ge/`: `gesim.py` parses and runs the listing, `live.py` is the liveness pass, `name.py` names every live value of the inner body by a Model quantity on random inputs, `table.py` fixes the inner cuts' names by majority over 79 seeds and checks them on 199), the Rust (`crates/verifier/src/whir.rs` 191 to 233, `field.rs` 10 to 53, 180 to 196), the layouts and the Model (`Model.GluedWeightRust.evaluate`, `inducedWeightRust`, `eqEvalRust`, `SubspaceRust`).

Contract: `GluedEvalC` (`ProofF/Whir/Callees.lean`, frozen): `ScopedXTH`, `sret` in `a0`, the weight at `a1`, `x` at `(a2, a3)`; `Ok` with the Model's value or `Err` where the Model is `none` but at `eq_eval`'s assertion (`gluedFail`), where it stops; peak `gluedP g x`.

Throughout: `sp` is the function's stack pointer (entry `sp - 0x1c0`), `ALLOC` the allocator static `L.d_ALLOCATOR` (`0xa0002008`), `g` the weight, `x` the point (`|x| = a3`), `ml` `message_log`, `qs`, `qw` the queries and their weights, `q = min |qw| |qs|` the zip's length, `s = Subspace::new(ml)` with `n = |s.roots|` (`rootsLen ml`), `what_k = s.at(qs[k])` (`n` words), `zl = min |x| n` the inner zip's length.

## 1. Arguments, result, layouts

- Entry: `a0` = the `sret` slot (`Result<E, VerifierError>`, 24 bytes: tag word at 0, `Ok`'s `E` at 8 and 16, `Err`'s code at 8), `a1` = `&self`, `a2`, `a3` = `x`'s pointer and length.
- `GluedWeight` (56 bytes, niche-encoded): word 0 `= 2^64 - 1` is `Ood(point)`, its `Vec<E>` at 8 (cap 8, ptr 16, len 24); otherwise `Queries`: `queries: Vec<u64>` at 0 (cap, ptr 8, len 16), `query_weights: Vec<E>` at 24 (cap 24, ptr 32, len 40), `message_log` at 48.
- `Ok(v)`: word 0 = 0, `v`'s limbs at 8, 16 (labels 73 to 75, 1452 to 1454). `Err`: word 0 = 1, word 1 = 18 (`InducedBasisDimensions`, labels 77 to 80).
- `Subspace` (48 bytes) built in the frame at `0x110`: `roots` (cap `0x110`, ptr `0x118`, len `0x120`), `inverses` (cap `0x128`, ptr `0x130`, len `0x138`).

## 2. The frame (`0x1c0` bytes)

| slot | written at | holds |
| --- | --- | --- |
| `0x158` to `0x1b8` | 1 to 13 | `s11` .. `s0`, `ra` (restored 1479 to 1491) |
| `0x18` | 20 | `sret` (`a0`) |
| `0x58`, `0x50` | 23, 26 | `qs`' pointer, `qw`'s pointer |
| `0x140`, `0x148`, `0x150` | `subspace_roots` (32); `Subspace::at` (175) | `roots`' header until 83; then `what_k`'s header per query |
| `0x38`, `0x20`, `0x10` | 37 to 39 | `ALLOC`, `n`, `8 n` |
| `0x110`, `0x118`, `0x120` | `allocate_first_fit`'s result (47); 86 to 88 | the allocation's `Result` (pointer at `0x110`, its second word nonzero on success, size at `0x120`); from 86 `roots`' header |
| `0x128`, `0x130`, `0x138`; `0x8` | 90 to 92; 96 | `inverses`' header (`n`, ptr, `n`); its pointer again (8 when `n = 0`) |
| `0x30`, `0x28` | 117, 119 | `a2 + 8` (the point's cursor start), `ALLOC + 8` (the hole list) |
| `0x48`, `0x40` | 136, 137 | `|x|`, `q` |
| `0xe0`, `0xf8`, `0xf0`, `0xe8` | 138 to 141 | the class masks `0x8888…`, `0x4444…`, `0x2222…`, `0x1111…` |
| `0xd0`, `0xd8`, `0x108`, `0x100`, `0x80` | 142 to 146 | `0xff000000`, `0x0f0f…`, `0x3333…`, `0xff00`, `0x55555555` (the bit reversal's masks) |
| `0x68`; `0x70`, `0x78` | 161; 158, 159 | the query index `k`; `total`'s limbs |
| `0xc0`, `0xb0` | 168, 170; 190, 191 | `qw[k]`'s limbs; in the inner loop the product's |
| `0x60`, `0x88` | 181, 186 | `what_k`'s pointer, its end `ptr + 8 zl` |
| `0xc8`, `0xa8` | 192, 193 | the inner cursors: `what_k`'s `ptr + 8 j`, the point's `a2 + 8 + 16 j` |
| `0x90`, `0x98`, `0xa0`, `0xb8` | 214 to 230, 884, 922 | the inner body's spills (partial products, a reversed low half, `P0`'s low half) |

Callee-saved registers in the query loop: `x8 = 0xff0000`, `x18 = 0x8888…`, `x19 = 0x1111…`, `x20 = 0x2222…`, `x21 = 0xff000000`, `x22 = 0x4444…`, `x25 = 0x0f0f…` at every outer cut and at the inner head; the inner body clobbers them and reloads them from the frame (1304 to 1319) and by `lui` (`x8`).

## 3. Regions

| # | labels | instr. | Rust construct | loops | call sites |
| --- | --- | --- | --- | --- | --- |
| R0 | 0 to 17 | 18 | prologue, the variant test (`[a1] = -1`: `Ood` to 68) | | |
| R1 | 68 to 76 | 9 | `Ood`: `eq_eval(point, x)`, `Ok` stored, to 1479 | | s3 `eq_eval` 72 |
| R2 | 18, 19, 77 to 81 | 7 | `require(point.len() == message_log)`: `Err(18)` stored, to 1479 | | |
| R3 | 20 to 40 | 21 | the weight's fields to slots, `subspace_roots(ml)`, `n`, `8 n`; `n = 0` to 82 | | s0 `subspace_roots` 32 |
| R4 | 41 to 58, 1494, 1495 | 20 | `inverses`' buffer (`allocate_first_fit(ALLOC + 8, 8, 8 n)`, `used += size`); a null pointer to `halt` (1494) | | s1 aff 47, s8 `halt` 1495 |
| R5 | 59 to 67 | 9 | `inverses = roots.map(K::inv)` | head 59, back-edge 65 | s2 `inv` 61 |
| R6 | 82 to 147 | 66 | `roots` and `inverses` into `Subspace` at `0x110`; `q = min`; `q = 0` to 1448; the masks; `total = 0`, `k = 0`, to 158 | | |
| R7 | 148 to 157 | 10 | the query loop's head for `k + 1`: `total += product`, `k + 1 = q` to 1450 | outer back-edges 1431, 1436, 1447 | |
| R8 | 158 to 189 | 32 | `qw[k]`, `qs[k]`, `what = s.at(qs[k])`, `zl`; `zl = 0` to 1432 | | s4 `at` 175 |
| R9 | 190 to 1428 | 1239 | the inner loop: `product *= ONE + challenge * (K(1) + value)`; `mulKE` as two `base_mul` (four `clmul_low`), the `E` product by Karatsuba (six `clmul_low`), every `clmul_low` 16 `mul`s, every high half by `reverse_bits` (`bswap`, then 4, 2, 1-bit swaps), every `reduce` inlined | head 190, back-edge 1428 | none |
| R10 | 1429 to 1447 | 19 | drop of `what` (`deallocate` where its capacity is nonzero, `used -= size`), to 148 | | s5 `deallocate` 1442 |
| R11 | 1448 to 1478 | 31 | `Ok(total)` stored; drop of `roots` and `inverses` (each where nonzero) | | s6, s7 `deallocate` 1462, 1475 |
| R12 | 1479 to 1493 | 15 | epilogue | | |

## 4. Liveness at the cuts

`live.py` (registers and `sp`-relative slots, calls using their argument registers and the slots their callees read: `at` reads the subspace at `0x110 .. 0x138`; `subspace_roots`, `at` and the allocator write their result slots). The campaign's own `contract-fuzz/liveness.py --cuts` over the template and `Cuts.lean` (arguments `contract-fuzz/liveness/glued_evaluate.args`) agrees with it at every cut label and reports no gap and no unpinned free: `campaign/faithful/contract-fuzz/liveness_gluedeval.log`. Every live register and slot appears in the cut (section 5) or is listed here as dead on purpose:

- Dead on purpose: none. At G0 every register is stated by `r = X.regs` (`liveness/glued_evaluate.dead` records that form for the tool). The slots `0x148`, `0x150` (`what`'s pointer and length) are not live at 190 on (copied to `0x60`, `0x88`); the cuts still state `what`'s header (`KVecAtH` at `0x140`) because the heap's block and the free's size come from it.

## 5. Parts and cut points

Outer cuts (the executor's pc is twice the label):

| cut | label | state |
| --- | --- | --- |
| `G0` | 0 | the entry (`Pre`) |
| `G2` | 59 | `inverses`' loop head at `i < n`: `roots` at `0x140`, the buffer at `x21` (`8 n` bytes, its first `i` words `roots[..i].map kInv`), `x18`, `x19`, `x20` the cursors |
| `G3` | 83 | `inverses` complete (or `n = 0`, pointer 8) in `x13`; `roots` at `0x140` |
| `G4` | 158 | the query loop's body at `k < q`: `total` in `x15`, `x14`, `k` in `x13`, `|x|` in `x27`, the subspace at `0x110`, the masks |
| `G5` | 190 | the inner head at `j < zl`: the product in `x23`, `x26`, the cursors in `x11`, `x12`, `what_k` at `0x140`, `0x60`, `0x88` |
| `I1` to `I9` | 318, 438, 575, 721, 840, 977, 1088, 1221, 1340 | the inner body's straight-line cuts: every live register and spill named (`table.py`'s `cuts.json`) as a term of the iteration's words `c0, c1` (`x[j]`), `w` (`what_k[j]`), `p0, p1` (the product) |
| `G7` | 1437 | `what_k`'s free (its capacity nonzero in `x13`), the query's product in `x23`, `x26` |
| `G8` | 148 | the next query: the product in `x23`, `x26`, `what_k` freed, `total` and `k` at `0x70`, `0x78`, `0x68` |
| `GE` | 1450 | every query done: `total` in `x15`, `x14` |
| `GX` | 1479 | the result stored, every own block freed |

Parts (goals in `Parts.lean`, all under 150 instructions and 8 calls):

| goal | from | to | labels | calls |
| --- | --- | --- | --- | --- |
| `B1Goal` | G0 | GX, G2, G3 | 0 to 58, 68 to 82, 1494 | `eq_eval`, `subspace_roots`, `allocate_first_fit`, `halt` |
| `B2Goal` | G2 | G2 at `i + 1`, G3 | 59 to 67 | `inv` |
| `B3Goal` | G3 | G4 at `k = 0`, GE | 83 to 147, 158 entry, 1448, 1449 | none |
| `B4Goal` | G4 | G5 at `j = 0`, G7, G8 | 158 to 189, 1432 to 1436 | `at` |
| `I1Goal` .. `I9Goal` | G5, I1 .. I8 | I1 .. I9 | 190 to 1339 | none |
| `I10Goal` | I9 | G5 at `j + 1`, G7, G8 | 1340 to 1431 | none |
| `B5Goal` | G7 | G8 | 1437 to 1447 | `deallocate` |
| `B6Goal` | G8 | G4 at `k + 1`, GE | 148 to 157 | none |
| `B7Goal` | GE | GX | 1450 to 1478 | `deallocate` twice |
| `B8Goal` | GX | return | 1479 to 1493 | none |

## 6. Allocator sites and the budget

- `subspace_roots` (s0): `ContractTH`, drift and peak `rootsP = 48 ml + 128`; `roots` is live from it to 1462.
- `allocate_first_fit` (s1): `8 n` bytes, charged `allocP (8 n)` (`CHARGES`' stand-in `alignSize`); skipped where `n = 0`. Its null pointer goes to `halt`, a stop that `AffSpecT`'s post gives only without room.
- `Subspace::at` (s4): `ContractTH`, drift and peak `atP s = abuf (8 n)`, one per query; freed at 1442 where its capacity is nonzero.
- `deallocate` (s5, s6, s7): no drift.

The cuts' `Hp` bound: `τ + rootsP` after s0; `+ allocP (8 n)` after s1; at query `k`, `+ k * allocP (8 n)` before `at` and `+ (k + 1) * allocP (8 n)` after. Its maximum, at query `q - 1`, is `subspaceP ml q`, `gluedP`'s `Queries` term: each stop site's room fact follows from `Room τ (gluedP g x)` and the cut's `δ` plus the callee's peak being at most `gluedP`.

## 7. Call sites and contracts

| site | label | callee | contract | arguments |
| --- | --- | --- | --- | --- |
| s0 | 32 | `subspace_roots` | `SubspaceRootsC` | `sret = sp + 0x140`, `a1 = ml` |
| s1 | 47 | `allocate_first_fit` | `AffSpecT` | `sret = sp + 0x110`, `ALLOC + 8`, align 8, `8 n` |
| s2 | 61 | `K::inv` | `KInvC` | `a0 = roots[i]` |
| s3 | 72 | `eq_eval` | `EqEvalC` | `point` at `([a1 + 16], [a1 + 24])`, `x` at `(a2, a3)` |
| s4 | 175 | `Subspace::at` | `SubspaceAtC` | `sret = sp + 0x140`, `&subspace = sp + 0x110`, `a2 = qs[k]` |
| s5, s6, s7 | 1442, 1462, 1475 | `deallocate` | `DeallocSpecTC` | `ALLOC + 8`, the pointer, 8, `8 cap` (`what`, `roots`) or `8 n` (`inverses`) |
| s8 | 1495 | `halt` | `HaltH` | the allocation failure |

## 8. Findings

- The compiler fuses `(K(1) + value) & mask` into `value & mask` for the three masks without bit 0 (labels 199 to 205); the cuts state the masked operand as `(w ^^^ 1) &&& classMask i`, the part proving `I1` closes it by a bit lemma.
- `reduce`'s spill: the code computes `v = hi ^ (hi >> 61) ^ (hi >> 60)` with `hi >> 63` dropped (it is zero: `hi128_clmul_shr63`); the cut `I2` states `K0.v` in `reduce`'s own form, and the first seeds where `v = hi` showed a majority vote is needed (`table.py`).
- `q = 0` (1448) and `zl = 0` (1432) are reached only where a weight list, the queries or the point is empty; the fixtures give none, the fuzzer's `empty` kinds do.
- `n = 0` would skip the allocation (82) and the inverses' free (1468), but `subspace_roots` always returns its first root `1`, so `n = ml + 1 >= 1` and the branch is dead; `G3` still states the dangling 8 for it.
- `q = 0` jumps from 98 to 1448 before the masks' slots are stored (136 to 146), so `GE` states `QF0` (the query loop's frame without `Mks`); the twin found this on its first run.
- The `Err` path (77) and the `Ood` stop (inside `eq_eval`) touch no heap.
