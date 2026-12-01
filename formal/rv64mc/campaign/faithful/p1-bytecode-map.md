# C-map: `<verifier::bytecode::Bytecode>::new` on the faithful image (brief C0)

The template is `Rv64mc/GenF/Tmpl/Verifier/Bytecode/Bytecode/New.lean` (951 instructions, `0x8000ca30` to `0x8000d908` in `out/genF.elf`, sha256 `8174ecc2...`). Label `N` is the instruction at `0x8000ca30 + 4N` and the executor's state `⟨i, 2N, ret, top⟩` (the body interleaves one `Llabel` and one instruction). An annotated listing with labels, pcs and the call sites `sN` is `scratchpad/runP1/new.ann` (written by `scratchpad/runP1/ann.py` from `scratchpad/review/p0/genF.dis` and the template). Everything below was read off that listing and the Rust (`crates/verifier/src/bytecode.rs`), and the layout and the trace claims were checked by the fuzzer (section 8).

Throughout: `sp` is the function's own stack pointer (entry `sp` minus `0x130`), as in the pilot's `Fx`; `res = a0`, `base = a1`, `len = a2` at entry; `ws` the words; `n = len / 16`; `bs = chunksW 16384 ws`, `nb = bs.length`; block `i` has `L = (bs[i]).length` words, `m` nonzero, `d = (groupByWordRust bs[i]).length` groups; `ALLOC = 0xa0002008` (`s1`), `ALLOC + 8` its `HoleList` (`s0`).

## 1. Layouts (read from the code, confirmed by the fuzzer)

- `Result<Bytecode, VerifierError>` (64 bytes): `Err` is the niche: word 0 `= 2^64 - 1`, word 1 `= 30` (`BytecodeShape`'s index), labels 236 to 239. `Ok`: `Bytecode` at offset 0: `blocks` (`Vec`: cap at 0, ptr at 8, len at 16), `len` at 24, `fiat_shamir_iv` at 32 to 63. This is `Rv64mc/Gen/Layouts.lean`'s `ResultBytecode` and `Bytecode` (the legacy layouts agree with the faithful image here).
- `Vec<T>`: cap, ptr, len. `(K, Vec<u16>)` (32 bytes): the word at 0, then the `Vec<u16>` (cap 8, ptr 16, len 24). `(u64, u16)` pairs: 16 bytes, word at 0, position (halfword) at 8.
- Empty vectors: ptr 8 (`Vec<(K, Vec<u16>)>`, `Vec<usize>`), ptr 2 (`Vec<u16>` left by `mem::take`, label 720), cap 0, len 0.

## 2. The frame (`0x130` bytes)

| slot | written at (label) | holds |
| --- | --- | --- |
| `0xc8` to `0x128` | 1 to 13 | `s11` .. `s0`, `ra` (restored 240 to 252) |
| `0xb0`, `0xb8`, `0xc0` | inlined `allocate_first_fit` results; the pairs' header for `do_reserve` (cap, ptr, len) | pilot's "result slots" |
| `0x80`, `0x88`, `0x90` | 498 to 501, 515, `grow_one` at 555 | `members`' header (cap, ptr, len) |
| `0x60` to `0x7f` | `keccak_hash` (s3, 278) | the IV (32 bytes) |
| `0x58` | 64 (validation: slot 7's base), 389 (`L`), 652 (`d = 0` flag) | |
| `0x50` | 66 (slot 8's base), 326 (`8 L`), 706 (the result's pointer) | |
| `0x48` | 81 (slot 15's base), 315 | `0x7ffffffffffffff8` from 315 on (the `32 d` overflow check, 697 to 699) |
| `0x40` | 68 (slot 9's base), 324 | the block index `i` |
| `0x38` | 70 (slot 10's base), 391 | words left after this chunk |
| `0x30` | 73 (slot 11's base), 325 | the end of this chunk, `base + 8 (16384 i + L)` (next chunk's start) |
| `0x28` | 86 | `len` |
| `0x20` | 49 (`max len 2n`), 573, 595 | `members`' capacity (from 573) |
| `0x18` | 51 (`max len 3n`), 299, 308 | the outer `blocks` pointer (8 if `nb = 0`, never on a valid input) |
| `0x10` | 255 | `res` |
| `0x08` | 309 | `nb` (the outer vector's capacity) |

Callee-saved registers across the outer loop (label 317 on): `s0 = ALLOC + 8`, `s1 = ALLOC`, `s3 = 2056`, `s5` = the chunk's first word, `s7 = i`, `s8` = words left (including this chunk).

## 3. Regions

Status: **P** proved by the pilot (with its Lean names), **new** to prove. "Instr." counts template instructions.

| # | labels (pcs `2N`) | instr. | Rust construct | loops (head, back-edge) | call sites | status |
| --- | --- | --- | --- | --- | --- | --- |
| R0 | 0 to 13 (0 to 26) | 14 | prologue | | | new |
| R1 | 14 to 86 (28 to 172) | 73 | `is_valid_encoding`: `n.is_power_of_two()` (14 to 17), `len == n << 4 && n <= 2^30` (18 to 25), the 16 slot bases and bounds into registers and slots `0x18` to `0x58` | | | new |
| R2 | 87 to 235 (174 to 470) | 149 | `(0..n).all(instruction)`: slots 0 to 2 zero (87 to 98), slot 3 one-hot by the mask `0x10016` (99 to 106), `XOR/MUL/SET/JUMP` zero from 7 (107 to 145), `KECCAK` (146 to 172), `DEREF` (173 to 219), next (220 to 233) | head 87, back-edge 233; inner skip 235 to 220 | bounds-check branches to 825 to 950 (dead: every index `s n + pc < 16 n = len`) | new |
| R3 | 236 to 239 (472 to 478) | 4 | `Err(BytecodeShape)` into `res` | | | new |
| R4 | 240 to 254 (480 to 508) | 15 | epilogue (shared by `Err` and `Ok`, the latter from 817) | | | new |
| R5 | 255 to 299 (510 to 598) | 45 | the IV: `TAG ‖ words` collected (`__rust_alloc(9 + 8 len, 1)`, `memcpy` twice), `keccak_hash`, the preimage dropped (`deallocate`, `used -=`), `nb = (len >> 14) + (len & 0x3ff0 != 0)` | | s0 `__rust_alloc` 261, s1 `memcpy` 267, s2 `memcpy` 273, s3 `keccak_hash` 278, s4 `deallocate` 287 | new |
| R6 | 300 to 316 (600 to 632) | 17 | `blocks = chunks(..).map(..).collect()`: `with_capacity(nb)` (`TrustedLen`, exact: `__rust_alloc(24 nb, 8)`), loop init | | s5 `__rust_alloc` 306 | new |
| R7 | 317 to 326 (634 to 652) | 10 | outer loop head: `L = min(left, 16384)`, chunk end, slots `0x40`, `0x30`, `0x50` | head 317, back-edge 771 | | new |
| R8 | 327 to 393 (654 to 786) | 67 | `group_by_word`'s `Filter` collect | scan 332/337, push 360/365, 376, 384 | s6 `__rust_alloc` 348, s7 `do_reserve` 382 | **P** `collect_ok` (`CEntry` at 327, exits `Hd` at 398 and `AllZero` at 387; parts `scan_ok`, `first_ok`, `loop_ok`, `push_ok`); **to extend** (R1-1) |
| R9 | 394 to 497 (788 to 994) | 104 | the eight `counting_sort` passes and the caller's drop of the old copy | passes: head 394, back-edges 487, 497; count 420/429; prefix 435/439; place 460/475 | s8 aff 403, s9 `memset` 415, s10 aff 446, s11 `memcpy` 458, s12 `deallocate` 483, s13 `deallocate` 493 | **P** for `m > 0`: `sort_ok`, `sort_room` (`Hd` at 398 to `Ex` at 498; `pass_ok`, `back_ok`, `head_ok`, `cnt_ok`, `pre_ok`, `copy_ok`, `plc_ok`, `free_ok`, `free2_ok`); **new** for `m = 0` (the idle passes: 398 to 418, 430 to 440, 477 to 487, 394 to 397) |
| R10 | 498 to 561 (996 to 1122) | 64 | the grouping loop: `for (word, position) in pairs { match members.last_mut() .. }` | head 518; back-edges 535 (repeat), 552/557 (after a new member, to 508), 561 (after a `u16` growth, to 528) | s14 aff 542 (`vec![position]`, 2 bytes, align 2; `halt` 823 on `Err`), s15 `RawVec<(K, Vec<u16>)>::grow_one` 555 (header at `sp + 0x80`), s16 `RawVec<u16>::grow_one` 560 (header inside `members`' buffer) | new |
| R11 | 562 to 576 (1124 to 1152) | 15 | the drop of `pairs` (the loop's `IntoIter`) | | s17 `deallocate` 569 | **P** `pfree_ok` (`PfIn` to `PfOut`) |
| R12 | 577 to 602 (1154 to 1204) | 26 | `order = (0..d).collect()` (`__rust_alloc(8 d, 8)`, fill loop); the `d = 0` and `m = 0` entries (594 to 602) | fill 587/591 | s18 `__rust_alloc` 582 | new |
| R13 | 603 to 686 (1206 to 1372) | 84 | the second `counting_sort(&order, L + 1, len)`: `starts` (aff, `8 (L + 2)`; `halt` on `Err`), `memset`, count, prefix sums, `sorted = order.to_vec()`, placement | count 626/640, prefix 647/651, place 668/685 | s19 aff 610, s20 `memset` 622, s21 `__rust_alloc` 660, s22 `memcpy` 665 | new |
| R14 | 687 to 699 (1374 to 1398) | 13 | drop of that `starts`; `32 d <= isize::MAX` check | | s23 `deallocate` 692; 699 to 802 (`capacity_overflow`, dead) | new |
| R15 | 700 to 742 (1400 to 1484) | 43 | the result: `order.into_iter().map(..take..).collect()` (`__rust_alloc(32 d, 8)`), then the drop of `sorted` (its `IntoIter`) | map 710/729 | s24 `__rust_alloc` 704, s25 `deallocate` 735 | new |
| R16 | 743 to 758, 773 to 801 (1486 to 1516, 1546 to 1602) | 45 | end of `block_members`' scope: drop of the first `order` (778), of `members`' elements (782 to 801: every `Vec<u16>` already taken, cap 0, so 796 never runs), of `members`' buffer (754) | element drop 787 to 790, back-edge 801 | s27 `deallocate` 778, s28 `deallocate` 796 (dead in fact), s26 `deallocate` 754 | new |
| R17 | 759 to 772 (1518 to 1544) | 14 | `blocks.push` (into the exact capacity: no growth), next chunk, loop back | back-edge 771 to 317 | | new |
| R18 | 802 to 803 (1604 to 1606) | 2 | `capacity_overflow` | | s29 | dead |
| R19 | 804 to 817 (1608 to 1634) | 14 | `Ok(Self { len, fiat_shamir_iv, blocks })` into `res` | | s30 `memcpy` 810 (IV, stack to the caller's stack) | new |
| R20 | 818 to 950 (1636 to 1900) | 133 | panic and abort stubs: `panic_bounds_check` (s31, s33 to s48), `halt` 823/824 (s32) | | | dead except 823 to 824 (reached from 405, 448, 544, 612 only where an inlined allocation fails) |

Sum: 951; the pilot's share is R8, R9 (`m > 0`) and R11: 186 instructions.

## 4. Cut points and their invariants

Notation (Lean-like; to be written as the interface module, section 6):

```lean
-- The function body's write set: the stack below the frame's callee-saved area, the allocator's static, the heap
-- outside `E`. It contains the pilot's `Wr env sp E` (its result slots `[sp + 0xb0, sp + 0xc8)` are inside).
def WrN (env : EnvH) (sp : Word) (E : List Hole) (a : Word) : Prop :=
  (env.stackLimit.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 0xc8) ∨
  (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize) ∨
  (env.alloc.bottom ≤ a.toNat ∧ a.toNat < env.alloc.top ∧ ∀ b ∈ E, ¬ b.Mem a.toNat)

-- The fixed slots from label 317 on.
structure Fr (sp res : Word) (ws : List Word) (bp : Word) (M : MachineState) : Prop where
  nb   : M.getMem (sp + 0x08) = BitVec.ofNat 64 (chunksW 16384 ws).length
  res  : M.getMem (sp + 0x10) = res
  bp   : M.getMem (sp + 0x18) = bp
  len  : M.getMem (sp + 0x28) = BitVec.ofNat 64 ws.length
  cmax : M.getMem (sp + 0x48) = 0x7ffffffffffffff8#64
  iv   : DigestAt M (sp + 0x60) (fiatShamirIvRust ws)
```

Model terms (new, section 5): `newHeadT ws l` (the preimage allocated and freed, then the outer vector), `blocksTE bs l` (`blocksT` exporting each block's kept buffers), `newFullT ws l`, `keptOf env d` (a block's buffers left in use: `env kResult` and `env (kPos j)`, `j < d`), and the per-block op segments of `membersOps cs L`:

```
opsC = pushOps kPairs 16 8 0 0 m          -- R8
opsS = [.sort kPairs (16 m)]              -- R9
opsG = groupOps 0 0 cs                    -- R10
opsF = [.free kPairs]                     -- R11
opsO = allocV kOrder (8 d) 8              -- R12
opsK = [.alloc kStarts (8 (L + 2)) 8] ++ allocV kSorted (8 d) 8 ++ [.free kStarts]   -- R13, R14
opsR = allocV kResult (32 d) 8            -- R15
opsD = [.free kSorted, .free kOrder, .free kMembers]                                 -- R15, R16
membersOps cs L = opsC ++ opsS ++ opsG ++ opsF ++ opsO ++ opsK ++ opsR ++ opsD       -- by `rfl`
```

Every region lemma has the pilot's shape (`∀ R M, In R M → Total .. ⟨i, pcIn, ..⟩` given continuations), with **exact stops**: a stop continuation `∀ .., r' .x10 = 2 → (the region's trace segment) = none → accept → Q`, never an unconditional `a0 = 2` (R1-1, R1-2). The composition discharges them from `newFullT_spec` under `Room`.

### C0. Entry (label 0, pc 0)

`HoldsTH`'s precondition at the entry `sp₀ = sp + 0x130` (section 7's `Pre`) and `WindowsH env sp₀ m`.

### C1. Validation verdict (R1, R2 exits)

- **`VErr`** at label 236 (pc 472): `validEncodingRust ws = false`; `x10 = res`; the callee-saved registers saved in `[sp + 0xc8, sp + 0x130)`; memory: only frame slots `0x18` to `0x58` written since entry (`FrameW (stack below sp + 0xc8) m M`); heap untouched (`AllocAt M h E` with the entry's `h`).
- **`VOk`** at label 255 (pc 510): `validEncodingRust ws = true`, so `ws.length = 16 * 2 ^ k` with `k ≤ 30`; `x10 = res`, `x9 = 8 * len`, `x11 = base`, `x12 = len`, slot `0x28 = len`; memory as in `VErr`.
- **The loop invariant `VInv j`** at label 87 (pc 174), `j ≤ n` instructions checked and all passed: `t5 = 8 j`; `a4 = 7 n + j`, `t3 = 8 n + j`, `a5 = 9 n + j`, `t6 = 10 n + j`, `s0 = 11 n + j`, `a7 = 12 n + j`, `t0 = 13 n + j`, `t1 = 14 n + j`, `t2 = 15 n + j`; `s2 = len - n - j`, `s3 = max len (2 n) - 2 n - j`, `s4 = max len (3 n) - 3 n - j`; slot bases `s5 = base + 8 n`, `s6 = base + 16 n`, `s7 = base + 24 n`, slot `0x58 = base + 56 n`, `0x50 = base + 64 n`, `0x40 = base + 72 n`, `0x38 = base + 80 n`, `0x30 = base + 88 n`, `a3 = base + 96 n`, `a6 = base + 104 n`, `ra = base + 112 n`, slot `0x48 = base + 120 n`; `s1 = 8 len`, `t4 = 8 n`, `s10 = 0x10016`, `a2 = len = 16 n`; `∀ pc < j, instructionOkRust ws n pc`. Exit when `j = n` (233 to 234 to 255); a failing instruction jumps to 236. The legacy `Proof/Bytecode/IsValidEncoding.lean` (`pow2_iff`, `shape_iff`, `valid_eq`, `find_op`, `instr_eq`, `ret_true`, `ret_false`, `load_slot`) and `IsValidEncodingT.InvS` are reusable in form (different registers).

### C2. After the IV and the outer vector (label 317, first entry, pc 634): `OutHd 0`

```lean
def OutHd (env sp M0 res base ws E h₀ bp) (i : Nat) (R : Reg → Word) (M : MachineState) : Prop :=
  let bs := chunksW 16384 ws
  i < bs.length ∧ R .x2 = sp ∧ R .x9 = ALLOC ∧ R .x8 = ALLOC + 8 ∧ R .x19 = 2056#64 ∧
  R .x23 = BitVec.ofNat 64 i ∧ R .x21 = base + BitVec.ofNat 64 (8 * 16384 * i) ∧
  R .x24 = BitVec.ofNat 64 (ws.length - 16384 * i) ∧ Fr sp res ws bp M ∧
  ∃ l₁ o pk₀ l bufs pk,
    newHeadT ws h₀.list = some (l₁, o, pk₀) ∧ o.addr = bp.toNat ∧ o.size = alignSize (24 * bs.length) ∧
    blocksTE (bs.take i) l₁ = some (l, bufs, pk) ∧
    AllocAt env.alloc M ⟨l, h₀.used + o.size + (bufs.map Hole.size).sum⟩ (o :: bufs ++ E) ∧
    BlocksAt M bp ((bs.take i).map blockMembersRust) bufs ∧        -- headers 0 .. i - 1 and their contents
    WordsAt M base ws ∧                                            -- kept (outside `WrN`)
    FrameW (WrN env sp E) M0 M ∧ env.Static M ∧ M.code = M0.code
```

The step from C0 to C2 is R0, R1, R2, R5, R6 (exact stops: `__rust_alloc` at 261 and 306 stop only where `newHeadT` is `none`; `deallocate` at 287 never stops, `Canon`).

### C3. A block's entry (label 327, pc 654): `BlkIn`

`OutHd i` after R7: the pilot's `CEntry env sp base_i bs[i] R` (`x21 = base_i`, `x11 = L`, `x27 = 8 L`, `x25 = base_i + 8 L`, `x24 ≠ 0`), plus slots `0x40 = i`, `0x30 = base_i + 8 L`, `0x50 = 8 L`, and the heap of `OutHd i` with `Ecur := o :: bufs ++ E` as the pilot's `E`. The per-block lemmas take `Ecur` abstractly (the pilot's `E`), and `BlkAt env sp Ecur M base_i bs[i]` (pilot's `Collect.BlkAt`).

### C4. The sort loop's entry (label 398, pc 796): `Hd` (pilot) or `HdZ` (new, `m = 0`)

- `m > 0`: the pilot's `Hd env sp M0 Ecur ps 0 c h R M` with, **added by the R1-1 extension of `collect_ok`**: `c = cap m` and `run opsC h₀.list (fun _ => none) = some (h.list, env₁, pk₁)` with `env₁ kPairs = some ⟨R .x22, alignSize (16 c)⟩` and `env₁ k = none` otherwise (equivalently `h.list.hi ≤ τ + 32 cap m - 64` and the trace's own blocks). The stop: `a0 = 2` only where `run opsC .. = none`.
- `m = 0` (`HdZ`, from `AllZero` at 387, through 388 to 393): `x21 = 0`, `x27 = 0`, `x22 = 8`, `x26 = j`, `x18 = 0`, `x19 = 2056`, `AllocAt M h Ecur` with `h` the block's entry allocator (nothing allocated), `j < 8`.

### C5. After the sort loop (label 498, pc 996)

- `m > 0`: the pilot's `Ex env sp M0 Ecur ps N l' u R M` with `ps = passes (pairsOf ws_i L) 0 8` (the Model's sorted pairs, `groupByWordRust`'s second line) and `l'` from `sortLoop`, so `run (opsC ++ opsS) h₀ ∅ = some (l', env₂, pk₂)` with `env₂ kPairs = some ⟨N, 16 m⟩` (Run's `.sort` step is `sortLoop (16 m) 2056 8 8`).
- `m = 0` (`ExZ`, new): `x21 = 0`, `x23 = 8`, `x27 = 0`, `idleLoop 2056 8 8 h₀.list = some (l', pk)` and `AllocAt M ⟨l', h₀.used⟩ Ecur`; then 502 jumps to 594.

### C6. The grouping loop's head (label 518, pc 1036): `GInv t`

After `t` of the `m` sorted pairs (`t < m`; entry from 507 with `t = 0`, `members` empty):

```lean
def GInv (..) (t : Nat) (R M) : Prop :=
  let ps := sortedPairs b; let ms := (ps.take t).foldl groupStep []    -- Model's `groupStep`
  R .x2 = sp ∧ R .x9 = ALLOC ∧ R .x23 = N ∧ R .x18 = 16 m ∧ R .x22 = N + 16 m ∧
  R .x24 = N + 16 t ∧ R .x21 = ms.length ∧ R .x25 = membersPtr ∧
  M.getMem (sp + 0x80) = cm ∧ M.getMem (sp + 0x88) = membersPtr ∧ M.getMem (sp + 0x90) = ms.length ∧
  ArrayAt 16 PairAt M N ps ∧                                          -- the sorted pairs, read only
  MembersAt M membersPtr ms caps ptrs ∧                                -- word, (cap, ptr, len) and the halfwords
  ∃ l env pk, run (opsC ++ opsS ++ groupOpsP (ps.take t)) h₀.list ∅ = some (l, env, pk) ∧
    env kMembers = (if ms = [] then none else some ⟨membersPtr, alignSize (32 cm)⟩) ∧
    (∀ g < ms.length, env (kPos g) = some ⟨ptrs[g], alignSize (2 caps[g])⟩) ∧
    AllocAt env.alloc M ⟨l, _⟩ (keysOf env ++ Ecur) ∧ FrameW (WrN env sp Ecur) M0 M ∧ ..
```

`groupOpsP` is the per-pair form of `groupOps` (section 5): a new word gives `.alloc (kPos g) 2 2` then, where `members` is full, `.grow kMembers (32 newCap cm) 8`; a repeated word gives the position vector's `pushOps` step (`.grow (kPos g) (2 newCap c) 2` where full). Registers: `s8` is the pair cursor, `s6` the end, `s5` the members' length, `s9` the members' pointer, `s11 = 32 len`, `s0` the last member's address (522), `s4`, `s10` the current word and position.

### C7. After the grouping (label 562, pc 1124): the pilot's `PfIn`, with `E := keysOf env ++ Ecur` minus the pairs; then `PfOut` at 577.

### C8. `block_members`' second half (label 577, pc 1154): `GrpOut`; `m = 0`: `ZeroOut` at 594 (pc 1188)

```lean
def GrpOut (..) (R M) : Prop :=
  let ms := groupByWordRust b; d := ms.length
  0 < d ∧ R .x2 = sp ∧ R .x9 = ALLOC ∧ R .x8 = ALLOC + 8 ∧ R .x21 = d ∧ R .x20 = membersPtr ∧
  M.getMem (sp + 0x20) = cm ∧ slots 0x30, 0x38, 0x40, 0x50 = 8 L, 0x58 = L ∧ Fr .. ∧
  MembersAt M membersPtr ms caps ptrs ∧
  ∃ l env pk, run (opsC ++ opsS ++ opsG ++ opsF) h₀.list ∅ = some (l, env, pk) ∧
    env kPairs = none ∧ env kMembers = some ⟨membersPtr, alignSize (32 cm)⟩ ∧
    (∀ g < d, env (kPos g) = some ⟨ptrs[g], alignSize (2 caps[g])⟩) ∧
    AllocAt env.alloc M ⟨l, _⟩ (keysOf env ++ Ecur) ∧ FrameW (WrN env sp Ecur) M0 M ∧ ..
```

`ZeroOut`: `d = 0`, `s6 = 0`, slot `0x20 = 0`, `s4 = 8`, `s10 = 1`, `s7 = 8`, the heap of `ExZ` (the trace `opsC ++ opsS ++ opsG ++ opsF` with `m = 0` is `[.sort kPairs 0, .free kPairs]`: `idleLoop`, then nothing).

### C9. Inside R12 to R16 (P-C's internal cuts; their exact form is P-C's choice)

- label 603 (pc 1206): `order` at `s7` holds `List.range d` (`ArrayAt 8`), `s6 = 8 d`, `s10 = (d = 0)`, trace `.. ++ opsO`.
- label 626 / 641 / 668: the second sort's count, prefix and placement loops over `order` with the key `len (members[index].1)` (`Spec/Bytecode/CountingSortUsize` and `Proof/Bytecode/CountingSortUsize*`, `StartsB` give the invariants in form: `StartsAt (L + 1)`, `cntG`, `posK`).
- label 687 (pc 1374): `sorted` (at `s10`) holds `countingSortRust (List.range d) (L + 1) key`, `starts` at `s11`, `8 (L + 2)` bytes; trace `.. ++ opsO ++ [.alloc kStarts .., allocV kSorted ..]`.
- label 710 (pc 1420), the map loop after `r` items: the result (at slot `0x50`) holds the first `r` items of `blockMembersRust b` (the fold's `acc.1`), `members` the fold's `acc.2` (taken members: cap 0, ptr 2, len 0).
- label 743 (pc 1486): the result complete; `s8 = d`, `s9 = d`, `s11` the result's pointer; `sorted` freed; every member's `Vec<u16>` taken; trace `.. ++ opsR ++ [.free kSorted]`.

### C10. A block's exit (label 759, pc 1518): `BlkOut`

```lean
def BlkOut (..) (R M) : Prop :=
  let d := (groupByWordRust b).length
  R .x2 = sp ∧ R .x9 = ALLOC ∧ R .x8 = ALLOC + 8 ∧ R .x25 = BitVec.ofNat 64 d ∧ R .x24 = BitVec.ofNat 64 d ∧
  R .x27 = resPtr ∧ (d = 0 → resPtr = 8#64) ∧ slots 0x30, 0x38, 0x40 kept ∧ Fr .. ∧
  ∃ l env pk, blockMembersT b h₀.list = some (l, env, pk) ∧
    AllocAt env.alloc M ⟨l, h₀.used + ((keptOf env d).map Hole.size).sum⟩ (keptOf env d ++ Ecur) ∧
    ResultAt M resPtr (blockMembersRust b) (keptOf env d) ∧      -- the block's `Vec<(K, Vec<u16>)>` contents
    FrameW (WrN env sp Ecur) M0 M ∧ env.Static M ∧ M.code = M0.code
```

R17 stores `(d, resPtr, d)` at `bp + 24 i` and reaches `OutHd (i + 1)` at 317 (if `i + 1 < nb`) or `OutEnd` at 804.

### C11. The end (label 804, pc 1608): `OutEnd`

`OutHd nb` without the loop registers: `blocksTE bs l₁ = some (l, bufs, pk)`, so `newFullT ws h₀.list = some (l, o, bufs, max pk₀ pk)`; `BlocksAt M bp (bs.map blockMembersRust) bufs`; `x23 = nb` (`s7`). R19 writes `res` (`memcpy` of the IV, then four words) and jumps to the epilogue (R4).

## 5. What the model side needs (new definitions and lemmas, no machine code)

1. `run_append`: `run (a ++ b) l env = (run a l env).bind fun (l', env', m) => (run b l' env').map fun r => (r.1, r.2.1, max m r.2.2)`, so the cut invariants can name `run` of a prefix and the composition reassembles `membersOps`.
2. `groupOpsP` (per pair) and `groupOpsP_eq : groupOpsP (sorted pairs) = groupOps 0 0 (counts b)`, by induction over the runs of equal words (the sorted pairs group exactly as `groupStep` folds them).
3. `Inv.exact` (a new field or a separate invariant of `run`): every block in use is an entry block or a key's (`∀ b ∈ live, b ∈ live₀ ∨ ∃ k, env k = some b`). With `keyed` and `inj` it gives the exact live set `keysOf env ++ live₀` up to permutation, which the contract's `HeapPost` needs (the review's R1-9: `newT_spec` exports only the peak).
4. `blocksTE` (`blocksT` exporting `keptOf env d` per block), `newHeadT`, `newFullT := newHeadT` then `blocksTE`, and **`newFullT_spec`**: for a valid bytecode of `16 * 2^k` words, `Canon l live`, `l.hi ≤ τ` and `τ + outerBound k + newBound k + 16 * blockLen k + 2144 + minSize ≤ l.top`: `newFullT ws l = some (l', o, bufs, pk)` with `pk ≤ τ + D`, `l'.hi ≤ τ + D`, `Canon l' (o :: bufs ++ live)`, every block of `o :: bufs` ending at most `τ + D` (`D = outerBound k + newBound k`), `l'.bottom = l.bottom`, `l'.top = l.top`. From `newT_spec`'s proof (`blocksT_spec`, `transient` for the preimage, `preimage_le`) plus item 3. Also `bottom ≤ hi` for a canonical list (HeapPre gives only `hi ≤ τ`; `newT_spec` asks `l.bottom ≤ τ`).
5. Representation predicates and their keep lemmas under `FrameW`: `MembersAt` (members `(K, Vec<u16>)` with caps and pointers, halfword positions), `ResultAt` (a block's result vector), `BlocksAt` (the outer vector's first `i` headers), `BytecodeAtH` (section 7). The legacy `Spec/Walk/Repr.lean` (`MemberAt`, `BlockAt`, `BytecodeAt`) and `Proof/Bytecode/{MembersReprT,BlocksReprT}.lean` (`ElemT`, `MembersT`, `BlocksT`, their `keep`, `snoc`, `move`) are the shapes to copy, with `LiveVecAt` replaced by membership of the buffer's `Hole` in the ghost live set.
6. `idleLoop` on the machine: `idle_sort_ok` (R9 at `m = 0`) needs only `head_ok`'s allocation step and `free_ok`'s, with `ps = []`; the pilot's `Hd` asks `0 < ps.length`, so this is a sibling of `sort_ok` over `idleLoop 2056 8 8` (`Run.lean`), not an instance.

## 6. Work packages

Step 0 (the lead, before the wave, about 2 hours): the interface module `Rv64mcFaithful/ProofF/BytecodeNew/Cut.lean` with section 4's predicates (`WrN`, `Fr`, `OutHd`, `HdZ`, `ExZ`, `GInv`, `GrpOut`, `ZeroOut`, `BlkOut`, `OutEnd`) and section 5's definitions (statements only, `run_append` proved), elaborated with `lake env lean`. Each package then works in its own modules against those names.

| package | regions (labels) | instr. | entry, exit | loops | callees | reuses | difficulty |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **P-A** front and whole function | R0 to R7, R17 to R20 (0 to 326, 759 to 772, 802 to 950) | 490 (133 of them dead stubs) | C0 to `VErr`/C2; C10 to C2 (`i + 1`) or C11; C11 to return; the outer induction and the theorem | validation (87/233), outer (317/771) | `__rust_alloc` (261, 306), `memcpy` (267, 273, 810), `keccak_hash` (278), `deallocate` (287) | legacy `IsValidEncoding*` lemmas; `deallocPreC_of_allocAt`; pilot `Heap.lean` steps | medium: the validation loop is long straight code per iteration (about 150 instructions, 24 bounds checks to refute); the rest is short; the theorem is composition |
| **P-B** `group_by_word` | R8 (extend), R9 (`m = 0`), R10, R11 (reuse) (327 to 576) | 64 new + extension + idle path | C3 to C8 (`GrpOut` at 577 or `ZeroOut` at 594) | grouping (518), and the idle passes | aff (542), `grow_one` (555, 560), `halt` (823) | `collect_ok` and parts (extend), `sort_ok`, `sort_room`, `pfree_ok`, `head_ok`/`free_ok` (for the idle pass), `alloc_step`, `allocAt_keep` | **hard**: vectors inside a heap buffer (`grow_one` on a header inside `members`, `GrowSpecT`'s `HdrOk` second disjunct), a live set that grows by one key per group, `groupOpsP`; the collect's export (R1-1) touches the pilot's statements |
| **P-C** `block_members`' second half | R12 to R16 (577 to 758, 773 to 801) | 211 | C8 to C10 | order fill (587), count (626), prefix (647), place (668), map (710), element drop (787) | `__rust_alloc` (582, 660, 704), aff (610), `memset` (622), `memcpy` (665), `deallocate` (692, 735, 754, 778, 796) | legacy `CountingSortUsize*`, `StartsB` (the second sort's invariants), `Radix`/`countingSortRust_perm` (the map loop takes each member once: the element drop at 787 sees cap 0 everywhere, so 796 never runs) | medium-hard: six loops, two of them with real functional invariants (place, map); straight allocator steps |
| **P-M** model and composition support | none (Heap and Model side) | 0 | section 5, items 1 to 5 | | | `newT_spec`, `blocksT_spec`, `run_spec`, `Inv`, `transient`, `preimage_le`, `blockMembersRust_perm` | medium: item 2 (`groupOpsP_eq`) and item 3 (`Inv.exact` through `run_spec`'s cases, including `sortLoop`'s) are the real work |

The order: Step 0, then P-A, P-B, P-C, P-M in parallel (P-A's theorem waits on everyone's lemma names, not their proofs). P-A should do the whole-function theorem last, against the other packages' statements, so that a sorry-free build happens once at the end.

Pilot statements to extend (R1-1): `collect_ok` must export `c = cap m`, the trace `run opsC h₀.list ∅ = some (h.list, env₁, _)` (or at least `h.list.hi ≤ τ + 32 cap m - 64` and `env₁`), and an exact stop (`run opsC .. = none`), like `pass_ok`/`sort_ok`. The internal `LpInv` already carries `cap` and `AllocAt`; `first_ok` and `loop_ok` use `RustAllocSpecT` and `DoReserveSpecT` exactly (`galloc`, `growStep`), so the extension is bookkeeping: `growStep` is `Run`'s `.grow` step (`grealloc`'s allocate then free) and `cap` follows `newCap` (the pilot proves `cap ≤ 2 len + 2`, `4 ≤ cap`; exactness needs `cap = newCap^j 0`). `sort_ok` needs no change (`countingSortT_sortLoop` and `Run`'s `.sort` agree). `pfree_ok` needs no change.

## 7. The whole-function contract (proposed)

`ContractH` (`CoreH/Contract.lean`), no abort under `Room`, with `own = []` (the call frees nothing it was given):

```lean
def NewPre (env : EnvH) (ws : List Word) (regs : Reg → Word) (m : MachineState) : Prop :=
  let res := regs .x10; let base := regs .x11
  regs .x12 = BitVec.ofNat 64 ws.length ∧
  res.toNat % 8 = 0 ∧ (regs .x2).toNat ≤ res.toNat ∧ res.toNat + 64 ≤ 0xc0000000 ∧     -- the slot, the caller's
  base.toNat % 8 = 0 ∧ base.toNat + 8 * ws.length < 2 ^ 64 ∧
  (∀ j < ws.length, m.getMem (base + BitVec.ofNat 64 (8 * j)) = ws[j]! ∧
     inWindow (base + BitVec.ofNat 64 (8 * j)) 8 = true) ∧
  -- the words lie outside what the call may write: the input region, or a block in use it does not own
  (∀ a : Word, base.toNat ≤ a.toNat → a.toNat < base.toNat + 8 * ws.length →
     ¬ (a.toNat < (regs .x2).toNat) ∧ ¬ (res.toNat ≤ a.toNat ∧ a.toNat < res.toNat + 64) ∧
     ¬ (env.alloc.heap ≤ a.toNat ∧ a.toNat < env.alloc.heap + env.alloc.statSize))
  -- (with `HeapW env live []`: a word in the heap must then lie in a block of `live`; the input region at
  -- `0x10000000` is outside the heap)

def newP (ws : List Word) : Nat :=       -- the room
  if validEncodingRust ws then outerBound (logLen ws) + newBound (logLen ws) + 16 * blockLen (logLen ws) + 2144 else 0
def newD (ws : List Word) : Nat :=       -- the drift
  if validEncodingRust ws then outerBound (logLen ws) + newBound (logLen ws) else 0
  -- `logLen ws = Nat.log2 (ws.length / 16)`

def NewPost (env : EnvH) (ws : List Word) (live _own : List Hole) (_τ : Nat) (regs : Reg → Word)
    (_m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  match newRust ws with
  | none => m'.getMem (regs .x10) = 0xffffffffffffffff#64 ∧ m'.getMem (regs .x10 + 8) = 30#64 ∧ live' = live
  | some bc => ∃ bufs, BytecodeAtH m' (regs .x10) bc bufs ∧ live'.Perm (bufs ++ live)

theorem new_contract : ∀ ws, ContractH env p L.new.idx needNew (NewPre env ws) (NewPost env ws)
    (Out := fun regs _ a => (regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + 64)
    (P := fun _ _ => newP ws) (D := fun _ _ => newD ws)
```

`BytecodeAtH m res bc bufs` (the faithful `Spec/Walk/Repr.BytecodeAt`, with ownership by `bufs` in place of `LiveVecAt`):

- `res + 24` holds `bc.len`; the 32 bytes at `res + 32` are `bc.fiatShamirIv`;
- the outer vector: `res` holds `nb`, `res + 16` holds `nb` (cap equals len), `res + 8` holds `bp`, `⟨bp, alignSize (24 nb)⟩ ∈ bufs`;
- block `i` (`d_i = bc.blocks[i].length`): at `bp + 24 i` the words `d_i`, `q_i`, `d_i`; `q_i = 8` if `d_i = 0`, else `⟨q_i, alignSize (32 d_i)⟩ ∈ bufs`;
- member `r` of block `i` (`(w, pos) = bc.blocks[i][r]`): at `q_i + 32 r` the word `w`, then `c`, `p`, `pos.length` with `pos.length ≤ c`, `⟨p, alignSize (2 c)⟩ ∈ bufs`, and the halfwords at `p` are `pos` (the image has `c = 1` for one position, else `cap pos.length`; the contract need not say so);
- `bufs` is exactly these blocks, distinct (`Nodup`); with `HeapPost`'s `PostRel`, each ends at most `τ + D`.

Optional, for callers that need the heap exactly (R1-9): add to the `some` case `∀ h, AllocAt env.alloc m h live → ∃ l' o pk, newFullT ws h.list = some (l', o, bufs.tail, pk) ∧ AllocAt env.alloc m' ⟨l', _⟩ live'`.

The **exact-stop** form, from which `new_contract` follows by `newFullT_spec`: the same `HoldsTH` without `Room`, with `Stop := fun regs m r' _ => r' .x10 = 2 ∧ ∀ h, AllocAt env.alloc m h live → newFullT ws h.list = none`. This is what the fuzzer checked (section 8): `ABORT` exactly where the model's trace fails.

**Room**: `taskP1.md` C.2 says `Room` at `outerBound k + newBound k`. That is not enough for the proof route: `newT_spec` (and `blocksT_spec`, `sortLoop_some`) asks `16 * blockLen k + 2144` more (`roomBound`'s surplus, the sort loop's progress), so `newP` must include it. The fuzzer never saw an allocation fail under `outerBound k + newBound k` alone (it never came near: section 8's slack), so the surplus is a proof artifact, but the contract has to carry it; `room_le_heap` already budgets it at `k ≤ 19`.

**Need**: the frame is `0x130`; the deepest callee chain is `keccak_hash` (its frame `0x1f0`, plus `memset`'s), or `__rust_alloc` / `grow_one` / `do_reserve_and_handle` into `finish_grow` and `allocate_first_fit` / `deallocate`. `needNew = 0x130 + max (needs of the callees)`, read off `Gen/Needs.lean`'s faithful counterpart (`GenF/Needs.lean`).

**Callee hypotheses** (besides the allocator's `AffSpecT` (proved), `DeallocSpecTC`, `RustAllocSpecT`, `DoReserveSpecT`, `GrowSpecT` at (8, 32) and (2, 2), all F2's):

| callee | sites | reachable on | hypothesis |
| --- | --- | --- | --- |
| `memcpy` | 267 (TAG from the data: src not in the heap), 273 (the words: dst `preimage + 9`, unaligned; src the input region or a heap block), 458 (pilot), 665 (heap to heap), 810 (the IV: stack to the caller's stack) | valid inputs | **the pilot's `MemcpyH` does not cover 267, 273, 810**: it asks both ranges `InHeap` (8-aligned, inside the heap). A general `MemcpyGH` is needed: `[dst, dst + n)` writable (stack or heap), `[src, src + n)` readable in a window, apart; post: the bytes copied; frame: the stack below `sp` and the doublewords from `dst` rounded down to `dst + n` (byte stores in `MachineState.mem : Word → Word` change the containing doubleword). Fuzzed (section 8) |
| `memset` | 415 (pilot), 622 | valid inputs | `MemsetH` (both in the heap, 8-aligned) suffices |
| `keccak_hash` | 278 | valid inputs | new `KeccakH`: `keccak_hash(out, data, n)` writes `keccakHashRust (bytes at data)` at `[out, out + 32)`, writes only its stack and those 32 bytes, does not touch the allocator, never stops; `data` readable (any window), `out` on the stack. Fuzzed (section 8). Its own proof will need a `memset` on the stack (it zeroes its 200-byte state with `memset`, which `MemsetH` does not cover) |
| `halt` | 824, from the inlined allocations at 405, 448, 544, 612 | only where the trace's allocation fails (never under `Room`) | `HaltH` |
| `capacity_overflow` | 803 | never (`32 d ≤ 2^19 < 0x7ffffffffffffff8`) | none needed (branch refuted); reaches `halt` (`panic_fmt`), fuzzed |
| `panic_bounds_check` | 822, 831 to 950 | never (validation: every index `s n + pc < 16 n = len`; R9's place `starts[k] < m`; R13's `index < d`, `len ≤ L`, `starts[key] < d`; R15's `index < d`) | none needed (branches refuted); reaches `halt`, fuzzed |

## 8. The fuzz runs

Scripts in `formal/rv64mc/campaign/faithful/contract-fuzz/` (new files only; the existing ones are untouched): `emu_fast.py` (`emu.Emu` with paged memory and pc hooks, its instruction semantics copied), `bcmodel.py` (Keccak-256 with Ethereum's padding, checked against three known digests; `newRust` and its parts; `Budget.lean`'s bounds; `membersOps`/`run`/`newT` plus the preimage as `new_full_t`), `bytecode_new.py` (modes `new`, `keccak`, `memcpy_gen`, `aborts`), `run_bytecode_new.sh` (the runs below; logs `run_*.log` beside them). Also added: `grow.txt` (the eight `grow_one` instances, copied from `scratchpad/review/p0/fuzz/`), without which the committed `fuzz.py` fails at import in every mode.

Command form: `python3 -I bytecode_new.py $PWD ../../../out/genF.elf MODE N SEED [KMAX [KMIN [STYLE]]]` from the directory.

| run (log) | cases | result |
| --- | --- | --- |
| `new`, `k` 0 to 6, seeds 101 to 106 (`run_bytecode_new_small_*.log`) | 18,000 | 0 failures: 12,448 returned under `Room`, 928 returned without it, 976 aborted (no `Room`, the model's trace fails), 3,648 `Err` |
| `new`, `k` 7 to 10, seeds 201 to 204 (`_mid_`) | 160 | 0 failures (122 returned, 10 aborts, 27 `Err`, 1 tight) |
| `new`, `k = 11`, seeds 301 to 304 (`_k11_`) | 48 | 0 failures |
| `new`, `k = 11`, styles `distinct`, `keccak`, `nokeccak` (311 to 313) | 18 | 0 failures; largest block `m = 11119`, `d = 6499`; 4 blocks with no nonzero word returned |
| `new`, `k = 12` (401; `zeros` 314), `k = 13` (402), `k = 14` (403) | 12 | 0 failures |
| `new`, `k = 14`, `distinct` (315) | 3 | 0 failures; a block of 16,384 distinct words (`blockBound_free`'s case) returned, 9 blocks with no nonzero word; peak 3,466,632 above `τ` (90.5% slack) |
| `keccak` (501) | 3,000 | 0 failures (lengths 0 to 4999, data in the input region, heap or stack, unaligned) |
| `memcpy_gen` (601) | 20,000 | 0 failures (sources: `TAG` in the data, input, stack, heap; destinations unaligned and on the stack) |
| `aborts` (502) | 300 | `capacity_overflow`, `panic_bounds_check`, `halt`: each stops with `a0 = 2`, writing only its stack |
| `fuzz.py grow_one` (777) | 4,000 | 0 failures |

Every check of the brief was made on every returned case; the checks were themselves tested by six deliberate mutations of the model (a dropped free in the trace, the members' order, the IV's preimage, the position vectors' capacity, the validity check, the bound), each caught (`scratchpad/runP1/mut.py`).

Slack of the bound (`outerBound k + newBound k`) against the measured peak above `τ`, minimum over the runs: `k = 0` 92.7%, `k = 3` 85.0%, `k = 6` 73.5%, `k = 10` 83.0%, `k = 11` 85.4% (peak 880,376 of 6,033,648), `k = 12` 89.2%, `k = 13` 94.3%, `k = 14` 94.2%. From `k = 12` on, the measured peak is the IV preimage (`9 + 128 * 2^k` bytes, e.g. 2,097,168 at `k = 14`), not the blocks. The peak never came near the bound; the bound's looseness is the sort loop's `3S` charge and the classes' worst case, as `heap-framework.md` says.
