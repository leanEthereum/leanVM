# Map: `<verifier::ring_switch::RingWeight>::evaluate` on the faithful image (wave W2, track W)

The template is `Rv64mc/GenF/Tmpl/Verifier/RingSwitch/RingWeight/Evaluate.lean` (1,057 instructions, entry `0x800094fc` in `out/genF.elf`, `GenF.Idx` 59, `GenF.Needs` 464, frame `0x180`). `ring_weight(r, r_prime, coefficients)` is inlined into it, and so is every `E` product and square: no field callee remains. Label `N` is the instruction at `0x800094fc + 4N` and the executor's pc `2N`. The call site `sN` is the `N`-th `Lcall` in template order. Read off a listing of the template (`scratchpad/asm.py`, saved as `scratchpad/rw/rw.lst`), the Rust (`crates/verifier/src/ring_switch.rs` 56 to 81), `GenF/Layouts.lean` (`RingWeight`: `point` at 0, `coefficients` at 24, 48 bytes) and the Model (`Rv64mc/Model/RingSwitch.lean`: `ringWeightRust`, `ringWeightPass`, `ringWeightInner`, `RingWeightRust.evaluate`). The register contents named below were found by a standalone interpreter of the listing (`scratchpad/rw/interp.py`, checked equal to `whir2.ring_eval_r` on 200 random weights, empty point and empty coefficients included) and a naming pass (`scratchpad/rw/ana.py`, `ana2.py`) that matches every live register and slot at every label against candidate expressions over the iteration's inputs; the cut twins (`contracts/ringweight_cuts.py`) recheck every name on the image.

Throughout: `sp` is the function's stack pointer (entry `sp - 0x180`); `w = (pt, co)` the weight, `n = |pt|`, `x` the opening point (`a1`, `a2`); `buf` the copy `r.to_vec()` (`16 n` bytes); `ALLOC` the allocator's static; in iteration `(k, i)` (coefficient `k`, coordinate `i`) the product `p = (p0, p1)`, the value `v = frob[i] = (v0, v1)`, the challenge `c = x[i] = (c0, c1)`, `s = 1 + v + c = (1 ^ v0 ^ c0, v1 ^ c1)`, `ps = p0 ^ p1`, `ss = s0 ^ s1`.

## 1. Arguments, result

- Entry: `a0` the weight's address (closure 1 passes `claim + 8` for `Ring(w)`, `claim + 0` for `PlacedRing(_, w)`), `a1`, `a2` the point's slice (`&x[..variables]` for a placed weight).
- Result: the `E` in `a0`, `a1` (labels 1030, 1031 from `x8`, `x19`).
- Header reads (labels 16 to 19, before any allocation): `point.ptr` (`x8`), `point.len` (`x11`), `coefficients.ptr` (`x18`), `coefficients.len` (`x9`). The header is never read again.

## 2. The frame (`0x180` bytes)

| slot | written at | holds |
| --- | --- | --- |
| `0x118` to `0x178` | 1 to 13 | `s11` .. `s0`, `ra` (restored 1032 to 1044) |
| `0xf8` | 15 | `a2` (`|x|`; the `assert_failed` argument at 1050) |
| `0x100` to `0x110` | 20; 33 | `point.len` (the `assert_failed` argument at 1048), then the allocator's result slot (`ptr` at `0x100`, nonzero word at `0x108`, size at `0x110`) |
| `0x10`, `0x20` | 36, 41 | `ALLOC + 8`, `ALLOC` (the inlined `used +=` and the free) |
| `0x18`, `0x8` | 48, 49 | `16 n`, `buf` (the free's size and pointer) |
| `0x38` | 55 | `co.ptr + 16 |co|` (the coefficients' end) |
| `0x58`, `0x78`, `0x70`, `0x68` | 101 to 104 | `0x55555555`, `0x00ff00ff00ff00ff`, `0x0000ffff0000ffff`, `0xffffffff` |
| `0xe0`, `0xd8`, `0xf0`, `0xd0` | 105 to 108 | the class masks `0x8888…` (from static data `d_c8_d07a1b83`), `0x4444…`, `0x2222…`, `0x1111…` |
| `0x60` | 109 | `x + 8 + 16 n` (the inner loop's end) |
| `0xc0`, `0xe8`, `0xc8` | 110 to 112 | `0xff000000`, `0xff00`, `0x0f0f…` |
| `0x28`, `0x30` | 92, 94 | `buf + 8`, `x + 8` (each coefficient's inner cursors' start) |
| `0x48`, `0x40` | 114, 113 | `total` (`c0`, `c1`) at a coefficient's head |
| `0x50` | 116 | `co.ptr + 16 k` (the coefficient cursor) |
| `0xa8`, `0xb8` | 120, 121 | the inner cursors `x + 8 + 16 i`, `buf + 8 + 16 i` |
| `0xa0`, `0xb0`, `0x98` | 123, 128, 126 | `v0`, `v1`, `c1` |
| `0x88`, `0x90`, `0x80` | 219; 162, 316, 398; 588 | the iteration's temporaries (section 5) |

Escaped slots: `0x100` (the allocator's `sret`), `0x100`, `0xf8` (`assert_failed`'s arguments, never returning).

## 3. Regions

| # | labels | instr. | Rust | loops | call sites |
| --- | --- | --- | --- | --- | --- |
| R0 | 0 to 23 | 24 | prologue, header reads, `assert_eq!(r.len(), r_prime.len())` (to 1047), `n == 0` (to 1018) | | |
| R1 | 24 to 52 | 29 | `r.to_vec()`: the inlined `alloc` (`allocate_first_fit`, `used +=`), `memcpy`; `co` empty (to 1007) | | s0 aff 33 (failure to 1055), s1 memcpy 47 |
| R2 | 53 to 119 | 67 | the masks, the slots of section 2, a coefficient's head (113 to 119) | outer head 113 | |
| R3 | 120 to 998 | 879 | one inner iteration: `product *= ONE + value + challenge` (three inlined carry-less products by masked integer `mul`, the high halves by bit reversal, Karatsuba and the reduction, 120 to 894), `*value = value.square()` (spread and reduce, 892 to 990), the store of `value` (992, 996), the cursors, the inner test | inner: head 120, back-edge 998 | |
| R4 | 999 to 1006 | 8 | `total += product`, the next coefficient | outer back-edge 1006 (to 113) | |
| R5 | 1007 to 1017 | 11 | the free of `buf` (inlined `dealloc`: `deallocate`, `used -=`) | | s2 dealloc 1012 |
| R6 | 1018 to 1029 | 12 | `n == 0`: `total = Σ co` (the empty zip leaves `product = c`) | head 1023, back-edge 1029 | |
| R7 | 1030 to 1046 | 17 | epilogue | | |
| R8 | 1047 to 1054 | 8 | `assert_failed(Eq, &r.len(), &r_prime.len(), None, loc)` | | s3 assertFailedUsizeUsize 1054 |
| R9 | 1055, 1056 | 2 | `handle_alloc_error` stub: `halt` | | s4 halt 1056 |

Sum: 1,057.

## 4. Loops

| loop | head, back-edge | Rust | invariant |
| --- | --- | --- | --- |
| coefficients | 113 (first entry 113 from 112); 1006 | `for &c in coefficients` | after `k` coefficients: `(total, frob) = (co.take k).foldl (ringWeightPass x) (0, pt)`; `total` in `x8`, `x19` (stored to `0x48`, `0x40` at the head), `frob` in `buf`; `x18 = co.ptr + 16 k` |
| inner | 120 (from 119); 998 | `for (value, &challenge) in frobenius.iter_mut().zip(r_prime)` (do-while: `n ≥ 1` here) | in coefficient `k` after `i < n` coordinates: `(p, frob_i) = ringWeightInner c (frob.take i) (x.take i)`, `p` in `x8`, `x9`; `buf` holds `frob_i ++ frob.drop i`; `x10 = buf + 8 + 16 i`, `x11 = x + 8 + 16 i` |
| empty point | 1023 (from 1022); 1029 | the same loop with an empty zip | `x8`, `x19 = Σ (co.take k)`, `x18 = co.ptr + 16 k`, `x10 = co.ptr + 16 |co|` |

## 5. Parts and cut points

Eleven parts, each one executor run of at most 149 instructions and 4 calls. The inner iteration is straight-line (879 instructions, no call): it is cut at six interior labels chosen where every live register and slot has a name (the naming pass's fully named labels nearest each 125-instruction step).

| part | labels | instr. | calls | entry cut | exit cuts (and stops) |
| --- | --- | --- | --- | --- | --- |
| P0 | 0 to 119, 1018 to 1022, 1047 to 1056 | 135 | 4 (s0, s1, s3, s4) | C0 | I0 at `(0, 0)` (120); X (1007, `co` empty); EL at 0 (1023); R (1030, `n = 0`, `co` empty); stop at 1054 (lengths differ: the Model's `none`), at 1056 (allocation failed: no `Room`) |
| P1 | 120 to 250 | 131 | 0 | I0 | I1 (251) |
| P2 | 251 to 381 | 131 | 0 | I1 | I2 (382) |
| P3 | 382 to 497 | 116 | 0 | I2 | I3 (498) |
| P4 | 498 to 644 | 147 | 0 | I3 | I4 (645) |
| P5 | 645 to 793 | 149 | 0 | I4 | I5 (794) |
| P6 | 794 to 894 | 101 | 0 | I5 | I6 (895) |
| P7 | 895 to 1006, 113 to 119 | 119 | 0 | I6 | I0 at `(k, i + 1)` (120); I0 at `(k + 1, 0)` (120 through 1006, 113); X (1007) |
| PX | 1007 to 1017 | 11 | 1 (s2) | X | R (1030) |
| PL | 1023 to 1029 | 7 | 0 | EL | EL at `k + 1` (1023), R (1030) |
| PR | 1030 to 1046 | 17 | 0 | R | the return |

The whole-function theorem composes them: the coefficient loop by induction on `|co| - k`, the inner loop by induction on `n - i` (each iteration P1 to P7), the empty-point loop by induction on `|co| - k`.

### Cut predicates

Common to every cut (`Fr`): `x2 = sp`; the thirteen saves; `FrameW` of the contract's write set from the entry's memory; `env.Static`; the code. Common to I0 to I6 and X (`Bf`): slots `0x8`, `0x10`, `0x18`, `0x20` (`buf`, `ALLOC + 8`, `16 n`, `ALLOC`); the ghost allocator with `buf`'s block (fresh) and the entry's live set, the top at most `τ + ringEvalP w`; `buf` holding `16 n` bytes. Common to I0 to I6 (`Ks`): slots `0x28`, `0x30`, `0x38`, `0x58`, `0x60`, `0x68`, `0x70`, `0x78`, `0xc0` to `0xf0` as section 2; `total` (the first `k` passes) in `0x48`, `0x40`; `0x50 = co.ptr + 16 k`; the weight's coefficients and `x` unchanged where they were (outside the write set); `buf = frob_i ++ frob.drop i`.

| cut | label (pc) | registers | slots beyond `Ks` | Model |
| --- | --- | --- | --- | --- |
| C0 | 0 (0) | `a0`, `a1`, `a2` | | `RingEvalPre` |
| I0 `(k, i)` | 120 (240) | `x8`, `x9 = p`; `x10 = buf + 8 + 16 i`, `x11 = x + 8 + 16 i`; masks `x6 = 0x0f0f…`, `x7 = 0xff0000`, `x25 = 0x8888…`, `x26 = 0x4444…`, `x27 = 0x1111…`, `x31 = 0x3333…` | | the loops' invariants |
| I1 | 251 (502) | `x8`, `x9 = p`; `x10 = rev p0`, `x13 = rev s0`; `x18 = z0(p0, s0)`, `x20 = z1(p0, s0)`, `x22 = z3(p0, s0)` less its product `3`, `x19` that product; `x24 = 0x5555…`, `x31 = 0x3333…` | `0x88 = s0`, `0x90 = z2(p0, s0)`, `0x98 = c1`, `0xa0 = v0`, `0xb0 = v1`, `0xa8`, `0xb8` the cursors | |
| I2 | 382 (764) | `x8`, `x9 = p`; `x10 = swapBits 2 (swapBits 4 (bswap (clmulLow (rev p0) (rev s0))))`; `x16`, `x17`, `x5`, `x6 = p1`'s classes 0 to 3, `x7`, `x28`, `x29`, `x30 = s1`'s; `x21 = s1`; `x31`, `x18`, `x19`, `x20` the four products of `z0(p1, s1)`; `x23 = 0x3333…`, `x24 = 0x5555…` | `0x88 = s0`, `0x98 = clmulLow p0 s0`, `0xa0`, `0xb0`, `0xa8`, `0xb8` | |
| I3 | 498 (996) | `x8`, `x9 = p`; `x13 = rev p1`, `x14 = rev s1`; `x31 = z0(p1, s1)`, `x18 = z1`, `x24 = z2`, `x29` and `x19` the halves `{0, 1}`, `{2, 3}` of `z3(p1, s1)`; `x21 = s1`; `x20 = 0x5555…`, `x23 = 0x3333…` | `0x88 = s0`, `0x90 = (clmulLow (rev p0) (rev s0)).reverse`, `0x98 = clmulLow p0 s0`, `0xa0`, `0xb0`, `0xa8`, `0xb8` | |
| I4 | 645 (1290) | `x19 = ps`, `x29 = ss`; `x16 = ps & m2`, `x22 = ps & m3`, `x14 = ss & m0`, `x17 = ss & m1`; `x21 = z0(ps, ss)`, `x9 = z1`, `x10`, `x1`, `x6` the products `{0, 1}`, `{2}`, `{3}` of `z2`, `x27`, `x5` the products `{0}`, `{1}` of `z3`; `x18 = swapBits 2 (swapBits 4 (bswap (clmulLow (rev p1) (rev s1))))`; `x20 = 0x5555…`, `x23 = 0x3333…` | `0x80 = z3(p1, s1) & m3`, `0x88 = clmulLow p1 s1`, `0x90`, `0x98`, `0xa0`, `0xb0`, `0xa8`, `0xb8` | |
| I5 | 794 (1588) | `x21`, `x9`, `x8`, `x22 = z0` to `z3(ps, ss)`; `x15`, `x16`, `x13`, `x11 = z0` to `z3(rev ps, rev ss)`; `x18` as I4; `x29 = hi (clmul p0 s0)`; the masks of I0 and `x23 = 0xffffffff`, `x24 = 0x2222…`, `x28 = 0x00ff…`, `x30 = 0xff000000`, `x20 = 0x5555…` | `0x80`, `0x88`, `0x98`, `0xa0`, `0xb0`, `0xa8`, `0xb8` | |
| I6 | 895 (1790) | `x8`, `x9 = p * s` (the new product); `x13 = v0`, `x12 = v0 >>> 32`; `x22 = x + 8 + 16 n`; the masks of I0 and `x20`, `x23`, `x28`, `x29 = 0x0000ffff0000ffff` | `0xb0 = v1`, `0xa8`, `0xb8` | |
| X | 1007 (2014) | `x8`, `x19 = total` after every coefficient | `Bf` | the result |
| EL `k` | 1023 (2046) | `x8`, `x19 = Σ (co.take k)`; `x18 = co.ptr + 16 k`, `x10 = co.ptr + 16 |co|` | | `n = 0` |
| R | 1030 (2060) | `x8`, `x19` the result; no block of the function's in use | | `w.evaluate x = some _` |

Here `zk(a, b)` is `clmulLow`'s class sum before its mask (`zc a b k`), `rev` is `BitVec.reverse`, and a product `{j}` of `zk(a, b)` is `(a &&& classMask j) * (b &&& classMask (k - j))`.

## 6. Allocator sites (2)

| site | label | what |
| --- | --- | --- |
| s0 | 33 | `allocate_first_fit(ALLOC + 8, sret = sp + 0x100, align 8, size 16 n)`; failure (`0x108 = 0`) to 1055 (`halt`); then `used += size` inlined (37 to 42) |
| s2 | 1012 | `deallocate(ALLOC + 8, buf, 8, 16 n)`, then `used -= a1` inlined (1013 to 1016) |

## 7. Call sites and contracts (5)

| site | label | callee | contract |
| --- | --- | --- | --- |
| s0 | 33 | `allocate_first_fit` | `AffSpecT` (`.site`, A0's) |
| s1 | 47 | `memcpy(buf, pt.ptr, 16 n)` | `MemcpyGH` (`Shared/Contracts/Mem`) |
| s2 | 1012 | `deallocate` | `DeallocSpecTC` |
| s3 | 1054 | `assert_failed::<usize, usize>` | `AbortsH` |
| s4 | 1056 | `halt` | `HaltH` |

## 8. What the proof needs beyond the executor

- The inlined products: FoldRow's (`Whir/FoldRow/Values.lean`, `Shared/Lemmas/FieldModel.lean`: `bswap`, `swapBits`, `reverse_net`, `classMask_*`) carry over: `clmulLow` from the four class sums, the high half from the reversed operands (`Model.clmul`'s definition), Karatsuba and the reduction to `Model.eMul` by `eMul_eq_halves`.
- The square: `squareE` as the spread of each limb's halves (`(x | x << 16) & 0x0000ffff0000ffff`, then 8, 4, 2, 1), the limbs' sum's square the low limb, and the reduction; a pure lemma over `BitVec 64`.
- `ringWeightInner` and `ringWeightPass` split at `i` and `k` (`List.take` lemmas), by induction.

## 9. Findings

- `RingWeight::evaluate` has no frozen contract; `RingEvalC` (`ProofF/Whir/RingWeight/Contract.lean`) is drafted from closure 1's use (the defence, section 0).
- The fixtures reach the function once per run that reaches the final level's basis evaluation (12 calls over 72 capture runs), always with `n = 15` and 64 coefficients: R5's path from 52, R6 and the stops are reached only by the random-state fuzzer (`fuzz_rw.py`).
- The liveness tool's conservative call arity reports `a4` to `a7` live at 999 and 1007 (`deallocate` takes `a0` to `a3`); `--site-args 1012:x10,x11,x12,x13` states the site's arity, and with it every cut has no gap (`contract-fuzz/run_rw_live.log`). The only dead-on-purpose entry (`contract-fuzz/ringweight_live.dead`) is C0's, which states the whole register file (`r = X.regs`).
