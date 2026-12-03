# Review of wave L1 (track L), round 1

- **Reviewed:** `formal/rv64mc-faithful-wl1` at `501ef460b` (read through `git show` and a `git archive` copy; nothing edited in `leanVM-t14`). Base of the diff `aadb65608`, the wave's own commits after `3f96fe913e`.
- **Read:** `wl1-defence.md`, `WFcommon.md` at `8ca6e5701f`, `waves.md` 2.2, 3.6 and 6, `Shared/Repr/{Vec,Layout}.lean`, `Shared/Contracts/{Layout,Mem,Field}.lean`, `Layout/Defs.lean`, the three drop `Defs`, `CoreH/Contract.lean`, `Heap/Frame.lean`, `Heap/Canon.lean`, and the disassembly of `out/genF.elf` (`llvm-objdump -d`) for `add_scaled` (`0x8000b814`), `col` (`0x80027984`), `prod` (`0x80027a94`), `concat` (`0x8002ab8c`) and `spec_extend` (`0x8002ace8`).
- **Kernel checks:** `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wl1/cex/WL1Cex.lean` (rc 0, axioms within `[propext, Classical.choice, Quot.sound]`).
- **Rebuilt:** the twelve finished modules from the reviewed sources against the worktree's oleans, each rc 0 (list in Part 2).

## Verdicts

| statement | verdict |
| --- | --- |
| `AddScaledC` | **not clean**: R1-1 (critical, false as frozen on a `Form` with shared blocks; one conjunct fixes it). R1-2 (nit, loose drift). No `Fail` is right; the post suffices for B's alignment conjunct. |
| `ColC`, `ProdC` | clean |
| `SpecExtendFormC` as of `f226a6f9e` (in `501ef460b`) | **not clean**: R1-3 (major, the coordinator's F2), R1-4 (major, the coordinator's F1, which I had not found) |
| `SpecExtendFormC` as of `98fdbe2e7a` | **clean**: both resolved; `concat`'s three calls compose |
| `ConcatFormC` | clean; follows from the corrected `SpecExtendFormC` |
| `DropBBSpecT`, `DropLayoutSpecT` | clean |
| representations | offsets right, empty cases unconstrained, identical to B's copies; R1-5 (major, `OptPlacementAtH`), R1-6 (major, missing bridges) |
| finished proofs (`bb_total_image`, `layout_total_image`, `totalG`, `Col.total_image`, `Prod.total_image`) | **can merge**; nits R1-8 to R1-11 |

## Part 1. Frozen statements

### R1-1 (critical). `AddScaledC` is false where `self`'s blocks are not distinct: `AddScaledPre` lacks `own.Nodup`

- **Where.** `Shared/Contracts/Layout.lean`, `AddScaledPre`.
- **Issue.** `FormAtH` does not make its block list duplicate-free (two monomials may share one buffer; `Repr/Vec.lean`'s header says so and asks every consuming contract for `bs.Nodup` in its `Pre`). `HeapPre` gives only `∀ b ∈ own, b ∈ live`, a membership. So `AddScaledPre` holds of a `Form` whose two monomials point at one live block, `own = [q, p, p]`. With `other` empty the code returns at once (`0x8000b858`: `beqz a2`), `self` untouched. The post then needs `FormAtH m' a0 f bufs` with `live'.Perm (bufs ++ live.diff own)`: memory determines `bufs = own`, and `live'` is duplicate-free (`Canon`), so `own` would be too. The run returns, so `HeapStop` does not rescue it: the statement is unprovable.
- **Evidence (kernel-checked cores).** `WL1Review.formAtH_dup`: `FormAtH M a ⟨[([], c), ([], c)]⟩ [⟨q, 80⟩, ⟨p, 16⟩, ⟨p, 16⟩]` from the header and term words, and that list is not `Nodup`. `WL1Review.addScaledPost_false_of_dup`: `¬ own.Nodup → FormAtH m' a0 f own → AllocAt ae m' h' live' → ¬ AddScaledPost f ⟨[]⟩ live own τ regs m r' m' live'` (through `formAtH_unique`: memory determines a `Form`'s blocks). Not a full machine run: the step "the code returns with `self` kept" is read from the disassembly.
- **Why the fuzz missed it.** Every fixture's `Form` is well formed; `contracts/layout.py`'s `AddScaledC.pre` does not check distinctness either (`FreshForm` and the drops do).
- **Fix.** Add `own.Nodup` to `AddScaledPre` (the drops' `DropPre` already has it). Callers have it for free: every post of the wave gives `live'.Perm (bufs ++ …)` with `live'` duplicate-free, so `bufs.Nodup`. Add the check to `layout.py`. This changes a frozen shared statement, so it needs the second statement round (`WFcommon` 13); B has no use of `AddScaledC` yet on `wb2`, `ww1`, `wk2` or `formal/rv64mc-faithful` (grep), so nothing needs re-pointing.

### R1-2 (nit, was a suspected major). `AddScaledC`'s drift charges a regrowth that update-only calls never make; its sum over B's loop is not yet proved under the 2 MB allowance

- **Where.** `addScaledP f g cap = growsP 40 cap (|f| + |g|) + monoCost g`, used as both `P` and `D`.
- **Issue.** The statement is true (an upper bound), but `D` is what the caller's top bound advances by per call (`HeapPost.trans` enters the next call at `τ + D`). Whenever `cap < |f| + |g|` the call is charged `alignSize (40 · max (2 cap) 4)` even if every term of `g` updates an existing monomial and nothing is allocated, and `monoCost g` charges a clone per term, inserted or not. `verify_bus_balance` (`bus.rs:225-231`) calls `form.add_scaled(&block_form, selector)` once per bus block on the same accumulating `form`, whose blocks mostly repeat monomials. `waves.md` 6 prices the row at "at most twice 81 and 258 monomials"; that is the real allocation, not `Σ D`. `AddScaledBudget.lean` (`P_le`) is not written (the defence says so), so nothing shows `Σ D` over the loop fits `cS`.
- **Evidence.** See "Measured" below: on the `fib` fixture the summed `D` is far under the allowance, so this is a looseness, not a blocker.
- **If the budget lemma turns out tight, one of.** (a) Make `D` (and `P`) exact in the Model: `growsP 40 cap |addScaledRust f g w|.terms.length` plus the clones of the inserted terms only (insertion depends on the monomials alone, so it is a function of `f` and `g`); the proof's `hi_step` already steps per term. (b) Keep the statement and prove the loop's budget lemma before B4 consumes it, with `layout.py` extended to check `Σ D` per caller against the allowance. Given the measured margin, (b) is enough; fold the `Σ D` check into `layout.py` when `AddScaledBudget.lean` is written.

### `AddScaledC`: the other checks (clean)

- **No `Fail`.** Right. `addScaledRust` is total. The only stops in the code are `halt` after a failed `allocate_first_fit` (`0x8000bd20`) and `grow_one`'s (`GrowStop`: overflow or a failed allocation); `insert`'s bounds panic is compiled away (`partition_point ≤ len`). Each failing allocation comes after at most `P` bytes charged, and `GrowOvf` makes the charged step exceed the heap, so `¬ Room τ P` holds at every stop.
- **B's 8-alignment conjunct.** The post suffices. `FormEvalPre` asks, of every block of the `Form`, `bottom ≤ addr`, `addr + size ≤ top`, `addr % 8 = 0`. The post puts `bufs` in `live'` (`live'.Perm (bufs ++ …)`), `HeapPost` gives `AllocAt env.alloc m' h' live'`, and `Canon.block` with `GhostOk`'s `bottom`/`top` equations gives all three. `RdH` of the header follows from `HdrH` (stack case identical; heap case inside a block in use). What B still needs is that the blocks stay in the live set and `FormAtH` stays true across its later calls: lemmas listed in R1-6.
- **Rules.** Stores go through the `HdrH` header (`Out`), owned blocks, or new blocks. `HdrH`'s stack case is above the allocator's static and inside the upper window; its heap case is a block in use not owned. Every doubleword read of a buffer is of a block in `own` or `gbs`, both in use, hence aligned; a capacity-0 monomial is never dereferenced (`min` of the lengths is tested first; `memcmp` is called with `n = 0`, which `ReadOk` allows). No bottom-tested loop on an empty input (`other.len = 0` at entry, `self.len = 0` at label 81, size-1 search). The post restates `FormAtH` at `a0`. `other`'s header may overlap `self`'s (not excluded), harmless: its three words are read before any store.
- **`growsP`.** Matches `grow_one` (`max (2 cap) 4`); the real chain is a prefix of the charged one.

### `ColC`, `ProdC` (clean)

Checked against the code: two `allocate_first_fit` calls (8 or 16 bytes, then 40), `E::pow((2, 0), exponent)`, the term written `(cap, ptr, len, c0, c1)` with `cap = len = 1` or `2`, the slot written last `(1, ptr, 1)`; `prod` stores `min` then `max`. `colP = prodP = 56`. The slot is written after both allocations, so it must be off the free heap: `HdrH` gives it. Stops: `halt` after a failed allocation only.

### R1-3 (major). `SpecExtendPre` constrains an empty source's pointer (resolved by the coordinator's F2)

- **Where.** `Layout/Defs.lean`, `SpecExtendPre`, the conjunct `a0 + 24 ≤ a1 ∨ a2 ≤ a0`, outside any empty case.
- **Issue.** `WFcommon`'s rule. `ConcatPre` rightly leaves an empty slice's pointer free (`SrcH`'s `n = 0`), so `concat` cannot establish this conjunct for its own vector at `sp + 8`: `ConcatFormC` does not follow from `SpecExtendFormC`.
- **Evidence.** `WL1Review.specExtendPre_empty_ptr` (kernel): `SpecExtendPre fs [] … → a0 < a1 → a1 < a0 + 24 → False`.
- **Disposition.** The fix `src = [] ∨ …` resolves it. The code never reads through `a1` when `a1 = a2` (`0x8002ad60`).

### R1-4 (major). `SpecExtendPost` does not pin the capacity (the coordinator's F1; I had missed it)

`P` and `D` read `memNat m a0`, the capacity at entry, and `reserveP` is `0` only if `k ≤ cap - len`. The post gives `FormsAtH`, which hides the capacity, so the second and third calls of `concat` (and the second call at `Flushes::bytecode`'s inlined `[Vec<Form>]::concat`, `0x8000f3ac`, `0x8000f3cc`) cannot show their reserve is free: the caller's sum would charge a regrowth per call and miss `concatP`. Pinning `memNat m' a0` resolves it.

### The corrected `SpecExtendFormC` (`98fdbe2e7a`): clean

Read through `git show 98fdbe2e7a`. Two changes to `Layout/Defs.lean`, nothing else in the statement.

- **F2, `Pre`.** The apartness conjunct is now `src = [] ∨ a0 + 24 ≤ a1 ∨ a2 ≤ a0`. For an empty source the remaining conjuncts say nothing of `a1`: `a2 = a1`, `SrcH`'s `n = 0`, `FormSliceAtH … []` at any pointer, `sbs = []`. Resolves R1-3.
- **F1, post.** `memNat m' a0 = specExtendCap (memNat m a0) |fs| |src|`, with `specExtendCap cap len k = if k ≤ cap - len then cap else max (max (2 cap) (len + k)) 4`. It has the same test as `reserveP` and matches the code: `bltu (cap - len), n` at `0x8002ad54`, then `do_reserve_and_handle`'s capacity; the truncated subtraction is right because `len ≤ cap`. The capacity word is inside `Out`. Resolves R1-4.
- **`concat`'s three calls now compose.** Checked by hand against the definitions:
  - Call 1: the local at `sp + 8` is `(total, ptr, 0)` or `(0, 8, 0)`, so `fs = []`, `own = oldBlocks total ptr 24` (the new buffer or none), `ebs = []`; the header is on `concat`'s own stack; a nonempty slice lies above `concat`'s frame or in a block in use at entry, which is not the new buffer (fresh) and is apart from a stack header. The post gives capacity `specExtendCap total 0 |s0| = total`.
  - Calls 2 and 3: `own` is again `oldBlocks` of the header words; `FormsAtH`'s list splits as that buffer and `ebs`; `ebs ⊆ bufs ⊆ live'`, and `ebs` misses the buffer because `bufs` is duplicate-free (a `Perm` sublist of the duplicate-free `live'`). The source slices and the slice array are kept by the callee's frame (stack above the header, or blocks in use not owned) and stay unowned: the buffer is in `bufs`, hence new since entry or the buffer `concat` allocated. `reserveP total |s0| |s1| = 0` and `reserveP total (|s0| + |s1|) |s2| = 0` from the pinned capacity, so the three peaks sum to the clones' and `concatP` is met.
  - Live set: with every list duplicate-free, `live' = bs' ∪ L` after each call (`L` the entry's blocks), by `bs'.Perm (bufs ++ ebs)` and `live'.Perm (bufs ++ live.diff own)`; after the third, `ConcatPost`'s `live'.Perm (bufs ++ live)` with `bufs` the result's list, each new since entry. The pointer need not be pinned: `own` is re-read from memory at each call.
  - `HeapPost.trans`'s side condition holds: each later `own` is new since `concat`'s entry.
- **Still true of the corrected form.** The two calls in `Flushes::bytecode` (`0x8000f3ac`, `0x8000f3cc`: `with_capacity`, then two extends) need the same pin and now have it. The commit message's "its only caller is concat" is wrong about the binary (nit).
- **Fuzz.** `layout.py` now checks the capacity equation; its `Pre` already skipped the apartness when `n = 0`, which is why the capture never saw F2: the Python had drifted from the Lean (nit: the conjunct-coverage rule now guards this). I did not rerun `fuzz_l1b.py` or the capture; the logs named in the commit are committed (`run_capture_l1_1201.log`, eight `run_fuzz_l1b_*`).
- **Not affected by R1-1's pattern.** Shared blocks among the old elements (`ebs` with duplicates) do not falsify this post: `ebs` does not enter `live'`'s `Perm` except through `live.diff own`.

### `SpecExtendFormC`: the other checks (clean)

- **Code.** `n = (a2 - a1) / 24` by the exact-division multiply; `do_reserve_and_handle(self, len, n, 24)` iff `cap - len < n` (`reserveP`); the pointer reloaded after the reserve; per source `Form`: no terms gives `(0, 8, 0)` with no allocation, else a `40 · len` buffer and per term a `8 · len` buffer and `memcpy`, or `(0, 8, 0)` for an empty monomial; only `len` is stored at the end. `cloneCost` matches.
- **Loops.** Outer: `begin = end` tested before entry on both paths. Inner: entered at its test with `s5 ≠ 0`. No read before a test.
- **`ebs` fix (`f226a6f9e`).** Right and needed. `own` pinned to the buffer by `oldBlocks`; `FormsAtH … (own ++ ebs)` then fixes `ebs`. The source lies on the stack or in a block in use that is not `own`, so the reserve cannot free it.
- **Callers.** Five call sites, not three: `concat`'s and two in `Flushes::bytecode` (L2). The defence's "no other user" is about Lean users only.

### `ConcatFormC` (clean)

- **Code.** Lengths at `+8, +0x18, +0x28`, pointers at `+0, +0x10, +0x20` (`SliceE`); the sum compared with the word at `0xa0000388` (`0x0555555555555555`, `isize::MAX / 24`); `with_capacity` (no allocation at 0, pointer `8`); three `spec_extend` on the local at `sp + 8`; the slot written last.
- **Bottom-tested loops.** None in `concat`. Three empty slices: no allocation, three immediate returns, `(0, 8, 0)`.
- **`|ss| = 3`.** Yes. The function reads exactly three entries and ignores the slice's length (constant-propagated); both call sites (`0x8000efcc`, `0x8000f0b0`, `Flushes::counted`'s `side` twice) pass three. `Flushes::bytecode`'s `[Vec<Form>]::concat` is inlined, not this function.
- **`capacity_overflow` unreachable.** Right: a nonempty slice lies under `0xc0000000` or in a block in use, so each length is below `2^27`.
- **Note for the proof.** The bound is loaded from static data, so `concat`'s image theorem needs `(0xa0000388, 0x0555555555555555) ∈ env.data`, an environment fact the defence's "needs only `SpecExtendFormC` and one `aff` site" omits. The slice array is re-read after each call: `HdrH` keeps it.

### `DropBBSpecT`, `DropLayoutSpecT` (clean)

`bbB = vecB 48 formsB` and `layoutB` follow `GenF.Layouts` (`BusBlock` 48 bytes, coordinates at 0; `Table` 80 bytes, padding at 0, push at 24, pull at 48; `Layout`'s vectors at 0, 24, 48, 72, 96, 120; 192 bytes). `Pre` has `Nodup` and ownership; plain vectors need no `Ok` (only capacity and pointer are read); an empty vector's pointer is unconstrained. Both are proved, so only use is open: the bridge from `LayoutAtH` (R1-6).

### The representations

- **Offsets.** All match `GenF/Layouts.lean` and the code read above: term 40 bytes (monomial at 0, coefficient at 24), `Form` 24, `Flushes` push 0 and pull 24, `Table` padding 0, flushes 24, opcode 72, `BusBlock` coordinates 0, `log_rows` 24, `rows` 32, `owner` 40, `Layout` as the defence lists.
- **Empty cases.** Unconstrained everywhere: `VecAtH` at capacity 0 says nothing of the pointer (`BufH`'s `n = 0`, the bound `ptr + sz · 0 < 2^64` is trivial); `FormSliceAtH []` holds at any pointer.
- **Copies.** B's `Bus/Pending.lean` on `wb2` (all ten) and `FormEval/Defs.lean`'s `TermAtH`, `FormAtH` are identical to L's up to docstrings (diffed). K has no copy on `wk1`, `wk2`, `wk2-int`: it reads the shape as `shapeAt` (`Keccak/Segments.lean`), consistent with `LayoutAtH`'s two `keccak` words under their bounds.

### R1-5 (major). `OptPlacementAtH` reads the legacy layouts and does not bound `variableCount`

- **Where.** `Shared/Repr/Layout.lean`: `OptPlacementAtH := Spec.Layout.OptPlacementAt`.
- **Issue 1, the bound.** Every other number in the module is below `2^64`; this one is not, so the predicate does not determine the Model's value, and F's `PlacementAtH` (`pl.variableCount < 2 ^ 64 ∧ …`, wave F3) cannot be derived from `LayoutAtH`'s `placements`. A caller reading `layout.placements[i]` to pass a `Placement` on (E's `walk`, B's `eq_above` users) is stuck.
- **Evidence.** `WL1Review.optPlacementAtH_not_inj` (kernel): `OptPlacementAtH M a (some ⟨v, i⟩) → OptPlacementAtH M a (some ⟨v + 2^64, i⟩)`.
- **Issue 2, the claim.** The defence says every offset is a `GenF.Layouts` constant. `Spec/Layout/Repr.lean` opens the legacy `Rv64mc.Layouts` (`Gen/Layouts.lean`). The values agree today (tag at 0, `Some` payload at 8, `variables` 0, `index` 8), so nothing is wrong in memory, but the claim is false and the drift guard (`waves.md` 9, risk 4) does not cover this predicate.
- **Fix.** State it in the module over `GenF.Layouts.OptionPlacement` as `none => tag` and `some p => tag ∧ PlacementAtH M (a + Some.f0) p` once F3's `Shared/Repr/Multilinear.lean` is in the base (or with the bound inline until then). B's `Pending` copy follows.

### R1-6 (major). Bridge lemmas consumers need and `Shared/` does not have

`Shared/Repr/Layout.lean` has definitions only. `Layout/CloneLemmas.lean` and `FormLemmas.lean` hold some lemmas, but track-internal. Missing, in order of need:

1. `FormAtH.keep` (and `VecAtH.keep` for elements owning blocks; only `PVecAtH.keep` exists): `FormAtH` across a `FrameW` that misses the header and the blocks. B needs it between `add_scaled` and `Form::evaluate`. `ArrH.keepF` and `formAtH_congr` are the track-internal pieces.
2. `FormAtH.block_ok`: from `AllocAt env.alloc m h live` and `∀ b ∈ bs, b ∈ live`, `FormEvalPre`'s block conjunct (the defence's open item).
3. `FormAtH.unique` and `nodup_of_live`: memory determines the blocks (proved in my scratch file as `formAtH_unique`); blocks inside a duplicate-free live set by a `Perm` are distinct. Needed once R1-1 adds `own.Nodup`.
4. `FormsAtH.slice`: `FormsAtH M a fs bs → FormSliceAtH M ptr fs (bs without the buffer)`, and the stack-array case, for `concat`'s and `spec_extend`'s callers (`CloneLemmas.formSliceAtH_arr` is the converse direction's piece).
5. `FormAtH.nil` / `FormsAtH.nil` from the header words (`VecAtH.nil` instantiated), for `Form::default()` and `Vec::new()`.
6. `FormsAtH`, `FormVecsAtH`, `LayoutAtH` to `formsB`, `vvB`, `bbB`, `layoutB` up to order, with `formsOk`/`vvOk`/`bbOk`/`layoutOk` (the defence's open item; without it neither drop can be called by a caller holding the representations).
7. `LayoutAtH` projections: one per field, among them `shapeAt m (a + 176) = l.keccak` for K and the `OptPlacementAtH`/`PlacementAtH` one of R1-5.

Suggested home: `Shared/Lemmas/Layout.lean`, moved from `CloneLemmas`/`FormLemmas` where they exist.

### Measured (R1-2)

A probe over the worktree's capture harness (`scratchpad/review/wl1/fz/sumd.py`, read-only, `python3 -I -B`), on the `fib` fixture (`scratchpad/runS0/fib.words`), 888 `add_scaled` calls, 0 contract failures:

| caller | calls | `Σ D` | real rise of the top | calls charged a regrowth that did not happen | bytes so charged |
| --- | --- | --- | --- | --- | --- |
| `verify_bus_balance`, `block_form.add_scaled` (ra `0x8001c110`) | 593 | 102,096 | 640 | 135 | 34,880 |
| `verify_bus_balance`, `form.add_scaled` (ra `0x8001c140`) | 147 | 117,328 | 44,480 | 21 | 42,560 |
| all 26 call sites | 888 | 231,072 | 49,056 | 156 | 77,440 |

So `Σ D` over the whole side loop is about 0.22 MB against 2 MB per `cS`, on this fixture. A third of it is the phantom regrowth; most of the rest is frees not credited, which is the summary shape's known cost. The tables are fixed by the VM, so other fixtures should be close; I ran only `fib` (`xmss1` did not finish in 15 minutes on one job).

## Part 2. Finished proofs (one round)

**Verdict: can merge.**

- **Hypotheses.** `bb_total_image (env) (hae) (hn)`, `layout_total_image (env) (hae) (hn)`: `hae` only. `Col.total_image`, `Prod.total_image`: `hae`, `hn`, and `hP : EPowC … GenF.Needs.Verifier.Field.E.Pow`. `allocate_first_fit`, `deallocate`, `halt` and the two sub-drops are plugged by their image theorems.
- **`totalG`.** `total`'s signature is word for word P1's and is now `totalG (k := 3) hae hp (.inl rfl) hL hA hD`; `DropSpecT` (`DropGlueVecVecFormDefs.lean`) and `total_image` (`DropGlueVecVecFormImage.lean`) are not in the diff at all. `bb_total` is `totalG (k := 4)` at `G.bbLink L`. `totalG` takes `hkk : k = 3 ∨ k = 4`, harmless. P1's internal lemmas changed signature (`Fx … L k …`), as the defence says.
- **Axiom pins.** Present on `total`, `total_image`, `bb_total`, `bb_total_image`, `layout_total`, `layout_total_image`, `Col.total_image`, `Prod.total_image`, all `[propext, Classical.choice, Quot.sound]`.
- **Heartbeats.** Six raises in the finished modules, each with its reason on the line or the line above: `totalG` 350,000; `Col.spec` 750,000; `Col.Tail.tail` 1,500,000; `Prod.spec` 800,000; `Prod.Tail.tail` 1,150,000. `layout_total` has none. The part modules of `add_scaled` and `spec_extend` have none.
- **Hygiene.** No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by` in the added lines (grep over the diff; the one hit is the word "admits" in a docstring).
- **Rebuild.** `lean-slot.sh … lake env lean` with the lakefile's options on the reviewed sources of `Drop/DropGlueVecVecForm`, `…Image`, `DropGlueVecBusBlock`, `…Image`, `DropGlueLayout`, `…Image`, `Layout/Col/Tail`, `Col`, `ColImage`, `Prod/Tail`, `Prod`, `ProdImage`: all rc 0 (logs `scratchpad/review/wl1/check_*.log`, summary `check.out`). Imports were the worktree's oleans; the worktree's `Drop/`, `Layout/Defs`, `Shared/`, `CoreH/`, `Heap/` did not differ from `501ef460b` when I ran it.

### R1-7 (nit, the brief's question). What `Layout/AddScaled/FieldCopy.lean` should import instead

Delete it. `Update.lean` imports `Rv64mcFaithful.ProofF.Shared.Lemmas.FieldBlocks` (`reduce64`, `reduce_eq_reduce64`, `hi128_clmul_shr63`, `shr_shr_zero`, `eMul_eq_halves`, `eMul_eq_halves'`, the tactic `field_norm`) and `Rv64mcFaithful.ProofF.Shared.Lemmas.Exec` (`keepAbove`), both in namespace `Rv64mc.ProofF.Shared`. Uses to rename: `FC.eMul_eq_halves` and `field_normL` in `Update.lean` (four each) and `Write.lean` (four each), `FC.keepAbove` in `Update.lean:63`. The copies are identical to the shared ones but for the tactic's name (diffed); `keepAbove` has the same statement, the shared one proved through `keepAboveOut`.

### R1-8 (nit). `Col.Tail.tail` sits at the 1M rule's edge

Measured 987,400 (defence), raised to 1.5M. `WFcommon` 6 says cut above 1M; a toolchain bump will push it over. `Prod.Tail.tail` shows the cure (side facts packed as `True → …`: 1,238,444 to 760,281).

### R1-9 (nit). `Col.total` and `Prod.total` carry no axiom pin

`WFcommon` 7 asks one on every theorem of a contract's type. Covered transitively by the image theorems' pins.

### R1-10 (nit). A measurement in a comment, under the theorem this wave rewrote

`Drop/DropGlueVecVecForm.lean:164`: "measured 228k (`#count_heartbeats`, …)". P1's line (`a5d62d4265`), now above `totalG`. `AGENTS.md` forbids it; keep the reason, drop the number.

### R1-11 (nit). Defence drift

- "every offset `GenF.Layouts`'" is false for `OptPlacementAtH` (R1-5).
- "Track-internal contract, no other user" of `SpecExtendFormC`: `Flushes::bytecode` calls it twice (L2).
- `concat` "needs only `SpecExtendFormC` and one `aff` site": also the static word at `0xa0000388`.
- `status.md`: `spec_extend` "parts 3/6", `add_scaled` "parts 11/14" count modules, as the note says; fine.
- Lines over 120 characters remain in the unfinished parts, as the defence lists (25 lines in 11 files); none in the finished modules or the statements.

## Unverified

- R1-1's machine run is argued from the disassembly, not executed in Lean; the two kernel-checked lemmas are its logical core.
- I did not re-run the capture fuzz of the defence (72 runs); I read the committed logs' last lines (`0 failures`).
- `drop<Layout>`'s block order against the disassembly: not read; the theorem is proved and rebuilt.

## Round 2 (`1dca852de3`, statement changes only; `f7923aa116` for R1-6)

Read through `git show`; nothing edited. Kernel checks in `/tmp/claude-1001/-home-devops-leanEthereum-leanVM/8545834e-7a84-4af6-8e09-68bc67f58599/scratchpad/review/wl1/cex/R2.lean` (rc 0, against the worktree's oleans; `Shared/` there equals the commit).

**Verdict.** `OptPlacementAtH` is fit to build on. `AddScaledC` is now true as far as I can refute it and fit to build on for single calls and for `Form::evaluate`'s inputs; for B's loop budget it has one open finding, R2-1 (major), which is cheapest to settle before B4 consumes the contract.

### R1-1: resolved

- `AddScaledPre` has `own.Nodup` between `FormAtH` and `other`'s `HdrH`. The round-1 counterexample (`own = [q, p, p]`) is outside `Pre`, so `addScaledPost_false_of_dup` no longer applies to any state the contract covers.
- Callers can discharge it: from any post of the wave, `AllocAt … live'` and `live'.Perm (bufs ++ rest)` give `bufs.Nodup` (`WL1R2.nodup_of_post`, kernel-checked). That covers `ColC`/`ProdC`'s `FreshForm`, `AddScaledPost` itself (so the loop chains) and `ConcatPost`. A `Form::default()` owns `[]`.
- `layout.py`'s `AddScaledC.pre` checks `len(set(own)) != len(own)`; the capture log in the commit ends with 0 failures (not rerun by me).
- Still missing in the tree: the lemma itself (my `nodup_of_post`, or `FormAtH.unique`), R1-6 item 3. B will need it at its first call.

### R1-5: resolved

- `OptPlacementAtH` is stated in the module over `GenF.Layouts.OptionPlacement` and `Placement`, with `p.variableCount < 2 ^ 64` in the `some` case; the import of the legacy `Spec.Layout.Repr` is gone. `optPlacementAtH_not_inj` no longer holds.
- `PlacementAtH` is derivable: `WL1R2.placementAtH_of : OptPlacementAtH M a (some p) → PlacementAtH M (a + ofNat OptionPlacement.Some.f0) p`, kernel-checked against F3's definition copied from `0cd273a88b`.
- The inline copy is F3's content but not verbatim: F3 reads `a + ofNat Placement.variables` at the placement's address, L reads `a + ofNat (Some.f0 + Placement.variables)` at the option's. Same three conjuncts, same order. The bridge is one `BitVec.add_assoc` per word; ship it when F3 lands, or restate the `some` case as `tag ∧ PlacementAtH M (a + ofNat Some.f0) p` then. B's `Bus/Pending.lean` copy of the old form needs re-pointing.

### The two new `WFcommon` rules (`dddf962725`): met, no change needed

- **"`KeptH` is not a window."** No L contract uses `KeptH`. Every region the code loads through is placed by `HdrH`/`SrcH` (stack case `a + n ≤ 0xc0000000` with `sp ≥ stackLimit`, above `0xa0000000`; heap case inside a block in use, hence in the heap window), by `HdrAt`/`LHdrAt` (same shape), or is a block of `own`, `gbs`, `ebs`, `sbs`, all in use. `concat`'s static word is an `env.data` fact of its proof, not of `Pre`.
- **"Rust-only panics as `Fail`."** None of the seven has a `Fail`, and none needs one: `add_scaled`'s `insert` bound is compiled away, `concat`'s `capacity_overflow` is unreachable under `ConcatPre`, and `grow_one`'s and `do_reserve`'s overflows stop without `Room`.

### R1-6 items 2 and 6 (`f7923aa116`): discharged

- **Item 2.** `Layout/FormAlign.lean`: `formEvalHeap` (from `AllocAt` and `bs ⊆ live`) and `formEvalHeap_of_perm` (straight from a post's `Perm`) give exactly `FormEvalPre`'s block conjunct; `formAtH_iff` identifies B's copy with L's by `Iff.rfl`.
- **Item 6.** `Layout/DropBridge.lean`: `formsB_perm`, `vvB_perm`, `bbB_perm`, `tableB_perm`, `layoutB_perm` (and `_of` forms at `a.toNat`), the `…Ok_of` family up to `layoutOk_of`, `dropPost_perm` to move a `DropPost` across the permutation, and `nodup_own_of_perm` for `Pre`'s `Nodup` and ownership. That is everything `DropPre`, `DropBBPre` and `DropLayoutPre` ask besides the header's place, which is the caller's.
- Both modules sit in `Layout/`, not `Shared/Lemmas/`; other tracks can import them, the lead may want them moved. Items 1, 3, 4, 5 and 7 remain open.
- I read the statements only; I did not rebuild these three modules.

### R2-1 (major, new; sharpens R1-2). `AddScaledPost` does not pin the capacity, so B's loop cannot use the real drift, and `addScaledP_le` is per call

- **Issue.** `D = addScaledP f g (memNat m a0)` reads the capacity at entry, and the post gives only `FormAtH`, which hides it. This is F1's defect again, on `AddScaledC`. Across `verify_bus_balance`'s loop the caller knows only `len ≤ cap`, so it must assume `cap = len` at every call and take a regrowth each time. `AddScaledBudget.addScaledP_le` bounds one call by `asAllow = 2,000,000`; the allowance row of `waves.md` 6 is for the side loop.
- **Numbers.** On `fib`, about 49 `form.add_scaled` and 198 `block_form.add_scaled` calls per side. With `addScaledP_le_of` at `F = 258`, `O = 81`, `D = 2` the per-call bound is about 57 KB, so the provable loop sum is far above 2 MB. Even a sharp worst case with `cap = len` is about 20 KB per `form` call at 258 terms, near 1 MB per side before the `block_form` calls and clones. The real `Σ D` (round 1's probe, real capacities) is 0.22 MB for all three sides.
- **Fix.** Add `memNat m' a0 = capTo (memNat m a0) |result|.terms.length` to `AddScaledPost` (`capTo` is already in `AddScaled/Model.lean`; move it to `Shared/`). The loop's regrowths then telescope to one geometric chain, as the allowance assumed. Check it in `layout.py` as `98fdbe2e7a` did for `spec_extend`. Alternative: raise the row's allowance and prove the worst-case sum; that needs E's `walkP_le` to absorb it.
- **Why major, not critical.** The statement is true; it is too weak for one caller's budget lemma, not for its functional post.
