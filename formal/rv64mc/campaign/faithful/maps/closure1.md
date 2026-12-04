# Map: `verifier::verify_stacked_opening::{closure#1}` (`evaluate_basis`) on the faithful image (wave W2, track W)

The template is `Rv64mc/GenF/Tmpl/Verifier/VerifyStackedOpening/Closure1.lean` (196 instructions, entry `0x80004b00` in `out/genF.elf`, `GenF.Idx` 50, `GenF.Needs` 656, frame `0xc0`). `StackWeight::evaluate` and the `PlacedRing` arm's `E` product (three `clmul` calls and the reduction, Karatsuba) are inlined; `eq_eval`, `RingWeight::evaluate`, `eq_above`, `dot` and the allocator are calls. Label `N` is the instruction at `0x80004b00 + 4N` and the executor's state `⟨i, 2N, ret, top⟩`. Read off the listing (`python3 scratchpad/asm.py <template>`, kept as `scratchpad/w2parts/c1.lst`), the Rust (`crates/verifier/src/lib.rs` 158 to 166 and 186 to 189), the layouts (`GenF.Layouts.StackClaim`, `StackWeight`, `Placement`, `RingWeight`) and the Model (`basisRust` in `ProofF/Whir/Callees.lean`, `Model.StackWeightRust.evaluate`, `Model.dotRust`).

Contract: `Closure1C` (`ProofF/Whir/Callees.lean`, frozen): `ScopedXTH`, the environment at `a0`, the point at `(a1, a2)`; `basisRust`'s limbs in `a0`, `a1`; peak `closure1P |x| cs`; stops only without `Room` at that peak or where `basisRust` is `none`.

Throughout: `sp` is the function's stack pointer (entry `sp - 0xc0`), `ALLOC` the allocator static `L.d_ALLOCATOR` (`0xa0002008`), `env` the environment (`a0`), `cp = [env]` the claims' pointer, `n = [env + 8]` their count, `sh = [env + 16]` the address of `scales`' `Vec` header, `x` the point (`a1`, `a2 = |x|`), `wp` the weights' buffer, `k` the claim index.

## 1. Arguments, result, layouts

- Entry: `a0 = env` (24 bytes: `cp`, `n`, `sh`), `a1`, `a2` = the point's pointer and length. Result: the `E` in `a0`, `a1` (`dot`'s, labels 166, 169).
- `StackClaim` (80 bytes): the weight at 0, the value at 64 (never read here). `StackWeight` (64 bytes) is niche-encoded on word 0: `2^63` is `Eq(point)`, its `Vec<E>` at 8 (ptr at 16, len at 24); `2^63 + 1` is `Ring(w)`, the `RingWeight` at 8; anything else is `PlacedRing(pl, w)`, the `RingWeight` at 0 (word 0 is its point's capacity, below `2^61`) and the `Placement` at 48 (`variables` at 48, `index` at 56).
- The tag test (59 to 67): `[x22] < 0` signed goes to 64, `xor 2^63` (slot `0x38`), zero to `Eq` (47); else (and every non-negative word, through 61 to 62) `1` to `Ring` (68), other to `PlacedRing` (74).

## 2. The frame (`0xc0` bytes)

| slot | written at | holds |
| --- | --- | --- |
| `0x58` to `0xb8` | 1 to 13 | `s11` .. `s0`, `ra` (restored 172 to 184) |
| `0x20` | 19 | `16 n` (the buffer's size; read at 163 for the free) |
| `0x28`, `0x18` | 22, 23 | `n`, `env` |
| `0x40`, `0x48`, `0x50` | `allocate_first_fit` (29) | its `Result`: the pointer, the second word nonzero on success, the size; dead after 34 |
| `0x38` | 37 | `2^63`, the niche's start |
| `0x8`, `0x10` | 39, 41 | `wp`, `ALLOC` |
| `0x30` | 45 | the point's pointer (`a1`; reloaded into `x20` at 130 after the `PlacedRing` arm's products clobber it) |

Registers in the loop: `x22` the claim cursor `cp + 80 k`, `x9` the store cursor `wp + 16 k + 8`, `x18` the claims left `n - k`, `x20`, `x21` the point, `x8 = 1`. The `PlacedRing` arm uses `x19`, `x23` to `x27` as temporaries (all callee-saved, restored from the frame); none is live at the loop head.

## 3. Regions

| # | labels | instr. | Rust construct | loops | call sites |
| --- | --- | --- | --- | --- | --- |
| R0 | 0 to 20 | 21 | prologue; `n`, `16 n`; `n = 0` to 148 | | |
| R1 | 21 to 46, 194, 195 | 28 | `Vec::with_capacity(n)` for the weights (`allocate_first_fit(ALLOC + 8, 8, 16 n)`, `used += size`; a null pointer to `halt`), the loop's slots, to 59 | | s0 aff 29, s11 `halt` 195 |
| R2 | 59 to 67 | 9 | the loop's head: the weight's variant | head 59, back-edge 58 | |
| R3 | 47 to 52 | 6 | `Eq(point)`: `eq_eval(point, x)` | | s1 `eq_eval` 52 |
| R4 | 68 to 73 | 6 | `Ring(w)`: `w.evaluate(x)` | | s2 `RingWeight::evaluate` 72 |
| R5 | 74 to 142, 187 to 193 | 76 | `PlacedRing(pl, w)`: `pl.eq_above(x)`, the bound of `&x[..variables]` (`len < variables` to labels 187 to 193, the call to `slice_index_fail` at 193), `w.evaluate(&x[..variables])`, the product (three `clmul`, the reduction) | | s3 `eq_above` 78, s4 `RingWeight::evaluate` 86, s5 to s7 `clmul` 92, 98, 104, s10 `slice_index_fail` 193 |
| R6 | 53 to 58 | 6 | the weight stored at `x9 - 8`, `x9`; `x18 -= 1`, the cursors advanced; `x18 = 0` to 143 | | |
| R7 | 143 to 148 | 6 | the loop's exit: `ALLOC`, `n`, `env`, `wp` reloaded, to 149; `n = 0`'s `wp = 8` (148) | | |
| R8 | 149 to 171 | 23 | `dot(&scales, &weights)`; the buffer's free where `n > 0` (`deallocate(ALLOC + 8, wp, 8, 16 n)`, `used -= size`) | | s8 `dot` 155, s9 `deallocate` 165 |
| R9 | 172 to 186 | 15 | epilogue | | |

## 4. Liveness at the cuts

`liveness.py` (options in `contract-fuzz/liveness/closure1.args`; `allocate_first_fit` writes its result slot first, `slice_index_fail` does not return). Its output for the cut labels is `campaign/faithful/contract-fuzz/liveness_closure1.log`: no gap, and no constant-size free (the free's size is the slot `0x20`, which CT states). Every live register and slot appears in the cut (section 5) or is listed here as dead on purpose:

- Dead on purpose: none, but label 0's registers, which C0 states whole (`r = X.regs`, `liveness/closure1.dead`). The allocator's result slots `0x40` to `0x50` are dead from 35 on; the slots `0x8`, `0x10`, `0x18`, `0x28`, `0x30`, `0x38` are dead from 149 on (CT drops them).

## 5. Parts and cut points

Closure 1 loops over the claims, so it is cut at the loop head; each loop iteration is one part with one executor run per variant.

| cut | label | state |
| --- | --- | --- |
| `C0` | 0 | the entry (`Pre`), the claims owning `cb`, the allocator at `hi ≤ τ` |
| `CL` | 59 | the loop's head at claim `k < n`: the frame, the inputs kept (`Kp`), the slots (`Sl`), the first `k` weights (`wsOf`) in the buffer at `wp` (`Wb`), the cursors in `x9`, `x18`, `x22`, the point in `x20`, `x21`, `x8 = 1`, the allocator with the buffer at `τ + allocP (16 n)` (`Hp`) |
| `CT` | 149 | every weight in the buffer at `wp` (`x19`), `n` in `x8`, `env` in `x10`, `ALLOC` in `x18`, `16 n` at `0x20`, `Hp` as at CL |

Parts (goals in `Parts.lean`, all under 150 instructions and 8 calls):

| goal | from | to | labels | calls |
| --- | --- | --- | --- | --- |
| `B1Goal` | C0 | CL at `k = 0`, CT | 0 to 46, 148, 194, 195 | `allocate_first_fit`, `halt` |
| `B2Goal` | CL | CL at `k + 1`, CT | 47 to 147 | `eq_eval`, `RingWeight::evaluate` (twice), `eq_above`, `clmul` (three times); `slice_index_fail` decided away |
| `B3Goal` | CT | return | 149 to 186 | `dot`, `deallocate` |

`B2` has about 100 instructions and seven live calls, but no run takes more than one variant: `Eq` is 17 instructions with one call, `Ring` 18 with one, `PlacedRing` 80 with five (each plus 143 to 147 on the last claim). If the `PlacedRing` run proves heavy, a cut at label 89 (after the second `evaluate`: `x23`, `x24` the `eq_above` value, `x25`, `x26` the ring value) splits it without changing CL or CT.

## 6. Allocator sites and the budget

- `allocate_first_fit` (s0): `16 n` bytes, charged `allocP (16 n)` (`CHARGES`' stand-in `alignSize`); skipped where `n = 0` (20 to 148). Its null pointer goes to `halt` (195), a stop that `AffSpecT`'s post gives only where `firstFit` fails, so without `Room` at `τ` for `alignSize (16 n) ≤ closure1P`.
- `eq_eval`, `dot`, `clmul`: no heap (`HoldsTH`, `StackW`).
- `RingWeight::evaluate` (s2, s4): `RingEvalC`, `ScopedXTH` at peak `ringEvalP w`, drift 0.
- `eq_above` (s3): `EqAboveC`, `ScopedTH` at peak `eqAboveP (|x| - variables)`, drift 0.
- `deallocate` (s9): no drift.

The cuts' `Hp` bound is `τ + allocP (16 n)` from the allocation on: every callee of the loop is scoped, entered with `hi ≤ τ + allocP (16 n)` and returns with the live set it was given, so (`PostRel.hi_le`) at the bound it was entered at. At claim `k`, a callee's room fact is `Room (τ + allocP (16 n)) P_c` with `P_c` one of `ringEvalP w`, `eqAboveP (|x| - variables)` (and `ringEvalP w` again for a placed weight), each at most `stackWeightP |x| cs[k].1`; so `allocP (16 n) + P_c ≤ closure1P |x| cs` and each callee's `¬ Room` gives the closure's.

## 7. Call sites and contracts

| site | label | callee | contract | arguments |
| --- | --- | --- | --- | --- |
| s0 | 29 | `allocate_first_fit` | `AffSpecT` | `sret = sp + 0x40`, `ALLOC + 8`, align 8, `16 n` |
| s1 | 52 | `eq_eval` | `EqEvalC` | the `Eq` point at `([x22 + 16], [x22 + 24])`, `x` at `(x20, x21)` |
| s2 | 72 | `RingWeight::evaluate` | `RingEvalC` (draft, `Whir/RingWeight/Contract.lean`) | `a0 = x22 + 8`, `x` at `(x20, x21)` |
| s3 | 78 | `Placement::eq_above` | `EqAboveC` | `a0 = x22 + 48`, `x` at `(x20, x21)` |
| s4 | 86 | `RingWeight::evaluate` | `RingEvalC` | `a0 = x22`, `&x[..variables]` at `(x20, variables)` |
| s5, s6, s7 | 92, 98, 104 | `clmul` | `ClmulC` | the product's Karatsuba operands |
| s8 | 155 | `dot` | `DotC` | `scales` at `([sh + 8], [sh + 16])`, the weights at `(wp, n)` |
| s9 | 165 | `deallocate` | `DeallocSpecTC` | `ALLOC + 8`, `wp`, 8, `16 n` |
| s10 | 193 | `slice_index_fail` | none: unreachable under `PlacedFits` | |
| s11 | 195 | `halt` | `HaltH` | the allocation's failure |

## 8. Findings

- The `PlacedRing` arm evaluates `eq_above` before the slice's bound check (the Rust's order: `placement.eq_above(x) * weight.evaluate(&x[..placement.variables])`); `PlacedFits` (in `Closure1Pre`) excludes both `eq_above`'s wrap and the slice panic, so the branch at 80 is never taken.
- A failing weight stops the run inside its callee (an `assert_eq!` in `eq_eval` or `RingWeight::evaluate`) while the buffer is live: the stop needs no free.
- `n = 0` skips the allocation and the free; `wp` is the dangling 8 and `dot` reads no weight.
- The closure does not read the claims' values (offset 64): `Kp` restates them only because `StackClaimsSliceH` does.
