# Defence: wave 7, track T6, `walk` (42) part S5 (run W7f-d)

Base: `bb1ae6cf0`. Branch `formal/rv64mc-total-t6-1-t14`, worktree `/home/devops/leanEthereum/leanVM-t14`.

Head: `78d08dc8a` (tree clean).

## Commits

- `a01141c20` feat(formal): walk's part S5, the separation it needs and its state (WalkT.S5Defs: I285s, S5s, St5)
- `da85031c8` feat(formal): walk's part S5, its error exits (WalkT.S5Exit: x192_st, x192_of, x192_err)
- `78d08dc8a` feat(formal): walk's part S5, its head to the column claims' loop (WalkT.S5A: RowsS, OInv, s5a)

## Status

`S5` is **not provable as `Cuts.lean` states it** (finding F1). Work goes into a variant `S5s` from a strengthened first cut `I285s` (= `I285` and the separation facts of F1) to the unchanged end cuts `I524` and `X192`, so that once the earlier parts give the separation the proof plugs in by `Part`'s monotonicity in its first cut.

## F1. Finding: the column claims' buffer is not separated from the other heap objects the cuts carry

Template steps (from `runW7f/walk.txt`): every claim push stores into the claims' buffer: 357 to 366 (the column claims' loop, at `q + 48 (l + t)`), 463 to 471 and 511 to 522 (the two public-input claims, at `q + 48 l` and `q + 48 (l + 1)`). In the loop, when the spare capacity suffices (`cap - len >= vals.len`, step 336) and in 451/501 when `len != cap`, the store goes into the buffer `verify_bus_balance` (48) returned, not a fresh one.

`I285` gives that buffer only as `ClaimsV` (`BufT`: `Live`, below `NEXT`). Nothing in `I285` (nor in `I252`, `I138`, nor in `BusBalT`'s `ResOk` as copied in `BusResW`) separates it from:

1. walk's entry `NEXT`: `Mem` (`SavedT.MemOk` against the entry memory `m`, `Env.Frame`) allows heap writes only in `[next m, NEXT)`; a store into a claims buffer below `next m` breaks `BaseM`;
2. the `Layout`'s heap objects (`LayW`: tables `TabT`, bus blocks `BlkW`, all `Live`), read by `LayS` in `I524`;
3. the bus forms' heap objects (`W3`'s `BusFormsT`), read by `I524` and `X192`;
4. the proof's openings (`OpeningsT`, in `K`).

Counterexample shape: a state of `I285` whose claims buffer has spare capacity and aliases the first table's `Form` block (both `Live`, aligned); the first push (357..366) overwrites that block's header, `LayW`'s `TabT` fails at 1048, so `Goes 1048 I524` cannot be applied, and no other end cut is reached on that path. So `S5` as stated is unprovable; the same holds for `S7` (pushes at 577..582 into the same buffer).

In the binary the separation holds (bump allocator; `verify_bus_balance` builds the claims, `crates/verifier/src/bus.rs` 160..164, before `forms`, 207; the `Layout` (45) and the proof are older), but no contract on the chain states it.

### The strengthened first cut (`S5Defs.lean`)

`I285s := I285 ∧ H5 env top regs m M (R .x23) [sp + 0x90]` where `H5 env top regs m M c q` is

- `c = 0 ∨ next m ≤ q` (the claims allocated in `walk`, for `Mem`), and
- the closure: every memory `X` with `NEXT` no lower, agreeing with `M` below `NEXT M` outside `[q, q + 48 c)`, at and above `top`, and on the frame words `LayS` and `W3` read, has `LayS`, `W3` and the openings `OpeningsT X (regs .x13)` (the footprints of the `Layout`, the bus forms and the openings avoid the claims' buffer).

Who can give it: `P48` from a `verify_bus_balance` post stating its claims' buffer fresh and its forms apart from it, carried by `S3` and `S4` (memory agreement below `NEXT` outside a region and on frame words is kept by every call and frame store of theirs).

## What is proved (each builds, no `sorry`, no warning; `lake build Rv64mc.Proof.WalkT.S5A` -> `Build completed successfully (5123 jobs).`)

- `S5Defs`: `W5` (the frame words `LayS`/`W3` read), `Rl` (agreement with the first state), `H5`, `I285s`, `S5s env p i need := Part env p i need 570 I285s [(1048, I524), (384, X192)]`; `St5 env ret top regs m Ms c0 q0 M c q l` (fields `base : BaseM`, `rel : Rl ... Ms M q0 (q0 + 48 c0)`, `cl : ClaimsV M c q l`, `buf : c = 0 ∨ (q = q0 ∧ c = c0) ∨ next Ms ≤ q`, `ent : c = 0 ∨ next m ≤ q`). Lemmas `Rl.refl`, `Rl.step`, `H5.get`, `base_heap` (BaseM across a heap store in `[next m, NEXT)`), `St5.win`, `St5.heap` (store into element `j ≥ l` of the claims' buffer), `St5.frame` (frame store below the slots, not transcript, not `W5`), `St5.call` (a callee from `sp top`, `out` in the frame below the slots apart from `W5`, transcript re-established; through `base_call_b`).
- `S5Exit`: `x192_st`, `x192_of`, `x192_err` (three result stores from `St5` and `H5` give `X192`).
- `S5A`: `RowsS env Ms c0 q0 rq rn` (the rows at the first state: `RowsV` and their buffer after the claims' first buffer, below `NEXT Ms`), `OInv Ms c0 q0 rq rn k` (the loop head, label 326, pc 652), `sh48`, `rowsS_of` (from `RowsT` and the claims' `BufT` before `table_sumcheck`), and

```lean
theorem s5a (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {need : Nat} (hn : 1264 ≤ need) {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame}
    {regs : Reg → Word} {m : MachineState} (hstk : env.stackLimit.toNat + need ≤ top.toNat)
    (hal : top.toNat % 16 = 0) (hW : Windows env top m) (hC : Ctx env top regs m)
    (g192 : Goes env p i Q ret top rest regs m 384 X192)
    (gL : ∀ (c0 q0 rq rn : Word) (Ms : MachineState), H5 env top regs m Ms c0 q0 → RowsS env Ms c0 q0 rq rn →
      Goes env p i Q ret top rest regs m 652 (OInv Ms c0 q0 rq rn 0)) :
    Goes env p i Q ret top rest regs m 570 I285s
```

  One executor run (a few seconds); the 18 frame stores through the local macro `s5f` (`St5.frame`), the chain's reads by `simp only [getMem_setMem_eq, getMem_setMem_ne, BitVec.add_right_inj, sh48]` with `decide`.

## Not done (the plan, in order)

1. **The outer loop** at pc 652 by `Total.loop`, measure `6 - k`: `∀ k R M, OInv Ms c0 q0 rq rn k R M → Total at 652`, given `H5 Ms`, `RowsS Ms`, `Goes 384 X192` and the exit `Goes 764 I382` (label 382, to define: `St5` with the claims' words at `sp + 0x3c8..0x3d8`, `x18 = l`, `x25 = q`, the rows' words, `RowsS`). Body: `x27 == end` (`k = rn`, needs `rq + 48 rn < 2^64` from `RowsS`) to 382; the row's header loads (rows' buffer: `RowsV` at the current memory from `RowsS` by `Rl`, the rows' region below `NEXT Ms` and outside `[q0, q0 + 48 c0)`); `cap - len < vals.len` to the reserve (`DoReserveT.DoReserveSpecT`: `GrowPreT 8 48` from `ClaimsV` and the frame header; post `Grown` and `RawVecT`: the new buffer fresh, so `St5.buf`'s third case; the old claims' headers moved by `ExtendTrustedT.word_of_grown`, their `VecT` by `RingSwitchT.vecT_copy`); `vals.len == 0` to 321; else the inner loop.
2. **The inner loop** at pc 694 (label 347) by `Total.loop`, measure `vals.len - t`: two value loads (the row's values `VecT`, `BufT.inWin`), the point's words, `clone` (`CloneT.CloneSpecT env 16`, `ClonePreT` from the point's `vecT_buf`; sealed wrapper with `St5.call`, `out = [sp + 0x458, +24)`), three frame stores (`St5.frame`), six claim stores at element `l + t` (`St5.heap`), then the push (a lemma still to write: `St5`, `l < c`, the new header a `VecOk` triple (the clone's, `GkrT.vecT_of`) gives `ClaimsV (l + 1)`).
3. **Part C** (pc 764 to 880, label 440): `sample` (`SampleT.specT`: `SpongeT` from `TranscriptAtT`; post `SpongeT` only, so the transcript's `TranscriptAtT` must be rebuilt from `SpongeT` and the unchanged words 328, proof), `halves` (**needs a new contract**: `DigestHalvesT.PreT` asks the public input `Owned` at the callee's stack pointer, but `Ctx` gives only `inWindow` and `OffStack`, and a static public input (below `stackLimit`, at `0xa0000000` and above) is not `Owned`; a safety contract over `halves`' template with `OffStack`, as `S7Committed.cmSafe` does for `committed`, from `DigestWordsT.specT`), `committed` (`S7Committed.cmSafe`, `CmPre` from `LayS`'s placements `VecT`), its `Err` (`x192_err`), `from_elem` (`FromElemT.FromElemSpecT`, post `ClonePostT 16`: keep only `BufT x27 x22 16`, memory-free but `NEXT`), `x27 = 0` to `panic_bounds_check` (`Aborts`), two stores into the fresh buffer (`base_heap`, `Rl.step`: above `NEXT Ms`), `clone`, `multilinear_eval::<K>` (`MultilinearEvalKT.specT`, slot only), its `Err`.
4. **Part D** (pc 880 to 1048): header copy, `grow_one` when `len = cap` (`GrowOnesT.columnClaim_total`'s `GrowOneSpecT 8 48`), the claim push (`St5.heap` six times, the push lemma), `clone`, `multilinear_eval::<K>`, its `Err`, `grow_one` again, the second push, `x13 = 5`, `[sp + 0x3d8] = [sp + 0x70] + 2`; `I524` from `St5` (`H5.get` for `LayS`, `W3`, the openings; `RowsV` from `RowsS` by `Rl`).
5. `s5s : S5s env p i need` chaining 1 to 4 with `s5a`; then the coordinator's choice of how `I285s` reaches `Total.lean` (F1).

## Finding F2 (for part C): `Digest::halves`' contract is not applicable at step 392

`DigestHalves.Pre` asks `env.Owned m sp (regs .x11) 32` of the digest; walk's `Ctx` gives the public input only `inWindow` and `OffStack env top`, which admit static data below `stackLimit` (the `0xa0000000` window), not `Owned`. The fix is a second contract (safety, `Post := True`, `Out` the 32-byte slot) over `halves`' template with `OffStack` in place of `Owned`, which is all `Digest::words` (`DigestWordsT.PreT`) asks.

## Where to look hardest

- F1: whether some fact already in the cuts separates the claims' buffer (I found none: `ClaimsV`, `LayW`, `BusFormsT`, `OpeningsT` speak only of `Live`). F1 also bears on `S7` (pushes at 577..582 into the same buffer).
- `H5`'s closure form: it quantifies over all memories `Rl` to the first state; whoever establishes it (P48, S3, S4) needs the claims' buffer apart from the `Layout`'s, the bus forms' and the openings' footprints.
- `St5.buf`'s middle case (`q = q0 ∧ c = c0`): stores into the first buffer are in the hole of `Rl`, so `Rl` survives them; stores into a later buffer are above `NEXT Ms`.

## Session 2 (base `78d08dc8a`)

Worktree `/home/devops/leanEthereum/leanVM-t14`, branch `formal/rv64mc-total-t6-1-t14`. Probes in `scratchpad/runW7f-d2/`. No existing module edited; every new module builds with no warning (`lake build Rv64mc.Proof.WalkT.S5O Rv64mc.Proof.WalkT.S5Halves` -> `Build completed successfully`), no `sorry`.

### Commits

- `e5107e42c` feat(formal): walk's part S5, the column claims' loop head and next row (WalkT.S5L: I382, N321, RowI, hd, nx)
- `0d695eb0e` feat(formal): walk's part S5, the column claims' reserve (WalkT.S5Call: St5.callK, St5.grow, push; WalkT.S5R: rs)
- `929e95331` feat(formal): walk's part S5, the inner loop's setup and clone sealed (WalkT.S5I: IInv, clSealed, rowB, pi)
- `3e2784fff` feat(formal): walk's part S5, the column claims' inner loop (WalkT.S5IL: il)
- `90b4aa0d5` feat(formal): walk's part S5, the column claims' outer loop and S5 to label 382 (WalkT.S5O: ol, s5ab)
- `51f664a91` feat(formal): Digest::halves from a digest off the stack, for walk's static public input (WalkT.S5Halves: hvOff, hvSafe)

### What is proved (exact statements, abbreviated binders)

Cuts (`S5L.lean`, `S5I.lean`; offsets `sp + o` as `top + (2^64 - 1264 + o)`):

- `I382 Ms c0 q0 rq rn : Inv` (label 382, pc 764): `R .x2 = sp top`, `R .x8 = regs .x10`, `R .x22 = regs .x12`, `[sp+0x28] = rn`, `[sp+0x30] = rq`, `∃ c q l, St5 ... Ms c0 q0 M c q l ∧ R .x18 = l ∧ R .x25 = q ∧ [sp+0x3c8] = c ∧ [sp+0x3d0] = q ∧ [sp+0x3d8] = l`.
- `N321 Ms c0 q0 rq rn k` (label 321, pc 642): `OInv`'s registers and rows' words with `k < rn`, the claims `St5 c q l` with `x18 = l`, `x25 = q`, `[0x3c8] = c`, `[0x3d0] = q`, `[0x90] = q` (the length's frame word is stored at 323).
- `RowI Ms c0 q0 rq rn k P` (labels 338, 372; pcs 676, 744): as `N321` plus `x24 = Ms[rq + 48k + 40]` (the row's values' count), `x26 = Ms[rq + 48k + 32]` (their pointer), `0 < x24`, `[0x3d8] = l`, `P c l x24`. The reserve's cut takes `P = True`, label 338's `P c l v = l + v ≤ c`.
- `IInv Ms c0 q0 rq rn k c q l0 vn vp t` (label 347, pc 694): the rows' words, `0x10000000 ≤ vp`, `vp + 16 vn ≤ NEXT Ms`, `vp % 8 = 0`, the row's point `BufT Ms [rq+48k+16] [rq+48k+8] 16`, `t < vn`, `l0 + vn ≤ c`, `x26 = vp + (8 + 16t)`, `x24 = vp + (8 + 16 vn)`, `x18 = l0 + vn`, `x25 = q + 48 (l0 + t)`, `St5 ... M c q (l0 + t)`, `[0x3c8] = c`, `[0x3d0] = q`, `[0x90] = q`.

Theorems:

- `RowsS.word (h : RowsS env Ms c0 q0 rq rn) (hr : Rl env top Ms X q0 (q0 + 48 c0)) (hk : k < rn) (ho : o + 8 ≤ 48)`: row `k`'s word at `o` as a number, in the heap below `NEXT Ms`, and `X` reads it as `Ms` does.
- `hd ... (hRS : RowsS ...) (gX : Goes 764 I382) (gN : Goes 642 (N321 k)) (gR : Goes 744 (RowI k True)) (gP : Goes 676 (RowI k (l + v ≤ c))) : ∀ R M, OInv Ms c0 q0 rq rn k R M → Total at 652` (labels 326 to 337).
- `nx ... (hH : H5 ...) (gL : ∀ R M, OInv (k + 1) R M → Total at 652) (gX : Goes 764 I382) : Goes 642 (N321 k)` (labels 321 to 325).
- `St5.callK (h : St5 ... M c q l) hC hH hlim (hf : Frame (sp top) out' M X) hc hs (hout : out' a → top - 752 ≤ a ∧ a + 104 < top) (hw : W5 b → ¬ out' b) : St5 ... X c q l ∧ (frame words not out' kept) ∧ (words below NEXT M kept)`: a call that does not touch the transcript (its `TranscriptAtT` rebuilt from the kept words).
- `St5.grow ... (htop : top ≤ 0xc0000000) (hf : Frame (sp top) out' M X) ... (hout : out' a → a = top - 296 ∨ a = top - 288) (hl : l ≤ c') (hfr : Fresh M X q' (c' * 48)) (hby : bytes [0, c * 48) of q' at X = of q at M) (hb : BufT X c' q' 48) (h63 : c' * 48 < 2^63) : St5 ... X c' q' l ∧ (frame kept)`: the claims copied into the new buffer (`ExtendTrustedT.word_of_grown`, `CloneFormsT.vecT_copy`), its third `buf` case (`NEXT Ms ≤ q'`).
- `push (h : ClaimsV M c q l) (hl : l < c) (hv : VecT M (q + 48 l) 16) : ClaimsV M c q (l + 1)`.
- `rs ... (hdr : DoReserveT.DoReserveSpecT env p L.doReserveAndHandleGlobal.idx needR) ... (gP : Goes 676 (RowI k (l + v ≤ c))) : Goes 744 (RowI k True)` (labels 372 to 381; `GrowPreT 8 48` from `ClaimsV`, post through `St5.grow`).
- `clSealed (hcl : CloneSpecT env 16 p j needC) hC hH hlim htop hal : HoldsT env p j needC (ClP ... c q l) (ClQ ... c q l) SretVecOut AbortStop`; `ClP` (irreducible): `r .x2 = sp top ∧ r .x10 = sp + 0x458 ∧ BufT M (r .x12) (r .x11) 16 ∧ St5 M c q l`; `ClQ` (irreducible): `St5 M' c q l ∧ VecT M' (sp + 0x458) 16 ∧` every frame word outside the clone's 24 bytes kept.
- `rowB (h : RowsS ...) (hk : k < rn)`: row `k`'s point and values buffers at `Ms` as `BufT len ptr 16` of their words.
- `pi ... (gI : ∀ c q l, Goes 694 (IInv ... k c q l Ms[rq+48k+40] Ms[rq+48k+32] 0)) : Goes 676 (RowI k (l + v ≤ c))` (labels 338 to 346).
- `il ... (hcl : CloneSpecT env 16 p L.clone.idx needC) ... (hRS) (gN : Goes 642 (N321 k)) : ∀ n R M, (∃ t, n = vn - t ∧ IInv ... t R M) → Total at 694` (labels 347 to 371, `Total.loop` on `vn - t`).
- `ol ... (hcl) (hdr) ... (hH) (hRS) (gX : Goes 764 I382) : ∀ n R M, (∃ k, n = 6 - k ∧ OInv ... k R M) → Total at 652` (`Total.loop` on `6 - k`).
- `s5ab env p i L hp hL (hn : 1264 ≤ need) (hnC : 1264 + needC ≤ need) (hnR : 1264 + needR ≤ need) hcl hdr hstop hstk hal hW hC (g192 : Goes 384 X192) (gC : ∀ c0 q0 rq rn Ms, H5 ... Ms c0 q0 → RowsS env Ms c0 q0 rq rn → Goes 764 (I382 Ms c0 q0 rq rn)) : Goes 570 I285s`; axioms pinned `[propext, Classical.choice, Quot.sound]`.
- F2 (`S5Halves.lean`): `HvPre env d` = `DigestHalvesT.PreT` without `Owned` of the digest (`DigestAt m x11 d`, slot `Owned`, `InWin`, aligned, `inWindow x11 32`, `OffStack env x2 x11 32`); `hvOff env p i L hp hL (hnW : 48 + needW ≤ need) (hw : DigestWordsT.specT env p L.words.idx needW) : ∀ d, HoldsT env p i need (HvPre env d) (Post d) Out` (the functional post kept); `hvSafe` (same hypotheses) `: HoldsT env p i need (HvSafePre env) (fun _ _ _ _ => True) Out` (`HvSafePre` = `HvPre` without the digest, witnessed by its bytes); axioms pinned. `slot_ne_off` replaces `DigestHalves.slot_ne_align`'s `Owned` by `OffStack`.

### Decisions

- **`RowI` does not carry `[sp+0x90] = q`**: the reserve path reaches 338 with the old pointer there; 343 stores the current one, so only `IInv` carries it.
- **`ClP`/`ClQ` irreducible**: without it the executor unfolded the pre at the call and timed out at `whnf`.
- **`il`'s `maxHeartbeats 600000`** (commented): fails at 400000 (a read's `simp` runs out), passes at 600000. The executor run itself (clone call, nine stores) stays under the default; the reads through the stores' chain (`rdm`, each apartness by `omega`) push it over. Splitting at label 354 would remove it.
- **Executor lesson**: `simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega` on a goal with a literal near `2^64` (e.g. `top + 18446744073709551464#64 ≠ x + 24#64`) passes elaboration but the kernel then reports "deep recursion" after about two minutes (probe `scratchpad/runW7f-d2/T.lean`); the same with `rw [BitVec.toNat_add, BitVec.toNat_ofNat, ...]` checks at once. Every apartness discharger here uses `rw`.
- **Reads resolved by the executor**: with the rows' and claims' addresses as numeric facts in context (`e25`, `e26`, `e27`, `q1..q3`, `r1..r3`), `rv_symT` (heap mode) closes the window side goals of the claim stores and resolves the loads at 360 to 364 through the frame and claim stores itself.

### Who uses what

- `hd`'s exit uses `OInv`'s `St5` unchanged; the reserve and label 338 read the row's values' header at the current memory through `RowsS.word` (`Rl` from `St5.rel`, the rows after the claims' first buffer by `RowsS`).
- `il`'s clone pre: the point's `BufT len ptr 16` (`IInv`, from `rowB`, i.e. `vecT_buf` of `RowsV`'s point) at the current memory by `RowsS.word` and `BufT.mono`.
- `St5.heap` at each claim store needs `l ≤ j < c`: `IInv`'s `l0 + vn ≤ c` and `t < vn`.

### Not done (in order)

1. **Part C** (pc 764 to 880, label 440). Needs from `I382`: `St5` (gives `BaseM`, so `TranscriptAtT` for `sample`; `H5.get` for `LayS`'s placements `VecT` for `committed`). Calls: `sample` (`SampleT.specT`; its post gives `SpongeT` only: rebuild `TranscriptAtT` from `SpongeT` and the unchanged words 328, and `St5` via `St5.call` with `out` the sponge), `halves` (`hvSafe`, slot `sp + 0x2c0`, public input `x22 = regs .x12`: `Ctx.wI`, `Ctx.oI` lowered to the callee's stack pointer by `OffStack` monotonicity), `committed` (`cmSafe`; `CmPre` from `LayS`'s placements `VecT` at `sp + 0x268`), its `Err` (`x192_err`), `from_elem` at `sp + 0x3e0` (`FromElemT.FromElemSpecT`; keep `BufT x27 x22 16`), `x27 = 0` to `panic_bounds_check` (label 736, `Aborts`), two stores into the fresh buffer (`base_heap`, `Rl.step`, above `NEXT Ms`), `clone` (a second sealed contract like `clSealed` with the source the fresh buffer), `multilinear_eval::<K>` (`MultilinearEvalKT.specT`, out `sp + 0x2c0`), its `Err` (`x192_err`). Each call through `St5.callK` (none writes the transcript but `sample`).
2. **Part D** (pc 880 to 1048): as planned in Session 1 of this defence; `grow_one` through `St5.grow` (its `out` is the same header), the pushes through `St5.heap` and `push` as in `il`.
3. `s5s : S5s env p i need` from `s5ab` with Parts C and D; then the coordinator's choice of how `I285s` reaches `Total.lean`.

### Where to look hardest

- `St5.grow`'s use of `Grown`'s byte copy for `c * 48` bytes when the new capacity is not known to be at least the old one: `word_of_grown` only needs `q' + c * 48 < 2^64`, from `q' < 2^31` (heap) and `c * 48 < 2^63`.
- `il`'s exit: `St5` at length `l0 + vn` is `ofNat (l0 + t) + 1` with `t + 1 = vn` read from `x26 + 16 = x24` (no wrap: `vp + 16 vn ≤ NEXT Ms`).

## Session 3 (base `51f664a91`)

Worktree `/home/devops/leanEthereum/leanVM-t14`, branch `formal/rv64mc-total-t6-1-t14`. Probes in `scratchpad/runW7f-d3/` (`PC1`, `PC2`, `PD1`, `PD2`.lean, checked with `campaign/scripts/lean-check.sh`). Only new modules (`WalkT/S5J`, `S5K`, `S5C`, `S5D`, `S5D2`, `S5S`); no existing module edited. Head `9b8457189`, tree clean.

### Commits

- `c4ba77a94` feat(formal): walk's part S5, the cuts after the column claims' loop (WalkT.S5J: T5, J416, J440, J471, I524a)
- `c67ebc949` feat(formal): walk's part S5, the sealed calls after the column claims' loop (WalkT.S5K: saK, hvK, cmK, feK, ckK, meK, gwK)
- `d2ede8e34` feat(formal): walk's part S5, Part C, the public input's point (WalkT.S5C: c1, c2, partC)
- `c90cf34bc` style(formal): WalkT.S5K, a line within 120 columns
- `63fa46f77` fix(formal): WalkT.S5J, the cut after the first public claim at label 473 (J473, with the claims' pointer in s2) (renames `J471`, which named the wrong label)
- `24781c8d4` feat(formal): walk's part S5, Part D's first claim (WalkT.S5D: T5.frame, push1, cwin, d1)
- `b62f51f0a` feat(formal): walk's part S5, Part D's second claim to I524a (WalkT.S5D2: J494, i524a_of, d2a, d2b, partD)
- `9b8457189` feat(formal): walk's part S5 from I285s, to I524a and to I524 (WalkT.S5S: s5sa, s5s)

### The coordinator's correction applied

`S5`'s end does **not** give `S7a`'s `FreshC` (found false of the binary, review R1-1 of 48's `specTC`). The end cut is `I524a := I524 ∧ [sp+0x3d8] ≠ 0 ∧ H5 env top regs m M [sp+0x3c8] [sp+0x3d0]`: `H5` (this defence's Session 1 closure form) for the claims' buffer at the end, which is 48's buffer or one grown since (`St5.h5`).

### Cuts and state (`S5J.lean`; offsets `sp + o` as `top + (2^64 - 1264 + o)`)

- `T5 env ret top regs m Ms c0 q0 rq rn M c q l l0` (structure): `st : St5 ... Ms c0 q0 M c q l`, `w28 : [sp+0x28] = rn`, `w30 : [sp+0x30] = rq`, `w70 : [sp+0x70] = l0`, `wc : [sp+0x3c8] = c`, `wq : [sp+0x3d0] = q`, `wl : [sp+0x3d8] = l`.
- `J416 Ms c0 q0 rq rn` (label 416, pc 832): `R .x2 = sp top ∧ R .x8 = regs .x10 ∧ ∃ c q l, T5 ... M c q l l ∧ R .x18 = q`.
- `J440` (label 440, pc 880, the cut the brief asked): `R .x2 = sp top ∧ R .x8 = regs .x10 ∧ BufT env M (R .x27) (R .x22) 16 ∧ VecT env M (sp+0x458) 16 ∧ ∃ c q l, T5 ... M c q l l ∧ R .x18 = q` (the fresh point buffer, its clone).
- `J473` (label 473, pc 946): `R .x2, R .x8, BufT M (R .x27) (R .x22) 16 ∧ ∃ c q l, T5 ... M c q (l + 1#64) l ∧ R .x20 = l + 1#64 ∧ R .x18 = q`.
- `J494` (`S5D2.lean`, label 494, pc 988): `J473`'s with `VecT M (sp+0x458) 16`.
- `I524a : Inv := I524 ∧ M.getMem (sp+0x3d8) ≠ 0#64 ∧ H5 env top regs m M [sp+0x3c8] [sp+0x3d0]`; `S5sa env p i need := Part env p i need 570 I285s [(1048, I524a), (384, X192)]`.
- Lemmas: `St5.h5 (h : St5 ... M c q l) (hH : H5 ... Ms c0 q0) : H5 env top regs m M c q` (cases of `St5.buf`: empty, the first buffer, or above `NEXT Ms`); `rowsV_of (h : RowsS ...) (hr : Rl ... Ms X q0 (q0 + 48 c0)) : RowsV env X rq rn`; `St5.fresh` (a heap store above the claims' buffer, `NEXT Ms`, the entry's `NEXT`, below `NEXT`); `St5.sample` (`St5` across `Sponge::sample` of the transcript's sponge: `TranscriptAtT.frameS` then `St5.call`); `T5.callK` (`St5.callK` plus the six words, `out'` missing the claims' header); `T5.sample`.

### Sealed calls (`S5K.lean`; each `@[irreducible]` pre `XxP` = `r .x2 = sp top ∧ r .x10 = slot ∧ ... ∧ T5 ... M c q l l0`, post `XxQ` = `T5 ... M' c q l l0 ∧ ...`, stop `AbortStop`)

- `saK (hsa : SampleT.specT env p j needS) hC hH hlim`: `SaP` (slot `tr top`) to `SaQ`; `SpongeT` from `BaseM`'s transcript, `Owned` of the sponge from `OwnedT`'s 360 bytes.
- `hvK (hhv : HoldsT env p j needH (HvSafePre env) (fun _ _ _ _ => True) DigestHalves.Out) hC hH hlim htop hal`: `HvP` (slot `sp+0x2c0`, `r .x11 = regs .x12`); `HvSafePre` from `Ctx.wI`, `Ctx.oI` lowered to `sp top`.
- `cmK (hcm : HoldsT ... (CmPre env) ... Committed.Out)`: `CmP` carries the placements' slice condition; at the call it comes from `cmLay5 (h : LayS env top regs M) hnx` (the `Layout`'s placements `VecT` at `sp+0x260`, the words `sp+0x268`, `0x270`; a copy of t11's `cm_of_lay`, renamed to avoid a clash at merge), `LayS` from `H5.get`.
- `feK (hfe : FromElemSpecT ...)`: `FeQ`: `T5`, `BufT M' [sp+0x3f0] [sp+0x3e8] 16`, and unless the length is 0, the buffer above the claims' buffer, `NEXT Ms`, the entry's `NEXT`, and its `16 len` bytes below `NEXT M'` (from `ClonePostT`'s `Fresh` and `St5` before the call).
- `ckK (hcl : CloneSpecT env 16 ...)`: `CkQ`: `T5`, `VecT M' (sp+0x458) 16`, the source `BufT` at `M'`.
- `meK (hme : MultilinearEvalKT.specT ...)`: `MeP`/`MeQ` carry `T5`, `VecT (sp+0x458) 16` (by `vecT_keep`, the slot `sp+0x2c0` apart) and `BufT (r .x27) (r .x22) 16`.
- `gwK (hgo : GrowOneSpecT env 8 48 ...)`: `GwQ`: `∃ c' q', T5 ... M' c' q' l l0 ∧ l < c'`, the point's `BufT`, every frame word but the header's two kept (`St5.grow`; `GrowPreT` from `ClaimsV` and `T5.wc`, `wq`).

### Parts (exact statements, abbreviated binders; every callee hypothesis `1264 + need_ ≤ need`)

- `c1 env p i L hp hL hnS hnH hnC hsa hhv hcm hstop hstk hal hW hC (hH : H5 ... Ms c0 q0) (g192 : Goes 384 X192) (gJ : Goes 832 (J416 Ms c0 q0 rq rn)) : Goes 764 (I382 Ms c0 q0 rq rn)` (labels 382 to 415).
- `c2 ... hnF hnB hnC hnE (hfe) (hpb : Aborts env p L.panicBoundsCheck.idx needB) (hcl) (hme) ... hH (gJ : Goes 880 (J440 ...)) : Goes 832 (J416 ...)` (labels 416 to 439; `fe2`: the two stores into the fresh buffer keep `T5`, `NEXT`, the buffer's `BufT`, windows).
- `partC ... : Goes 764 (I382 ...)` from `g192` and `Goes 880 (J440 ...)`.
- `d1 ... hnG hgo ... hH g192 (gJ : Goes 946 (J473 ...)) : Goes 880 (J440 ...)` (labels 440 to 472).
- `d2a ... hnK hnE hcl hme ... hH g192 (gB : Goes 988 (J494 ...)) : Goes 946 (J473 ...)` (labels 473 to 493).
- `d2b ... hnG hgo ... hH (hRS : RowsS env Ms c0 q0 rq rn) (gE : Goes 1048 I524a) : Goes 988 (J494 ...)` (labels 494 to 523).
- `partD ... hH hRS g192 gE : Goes 880 (J440 ...)`.
- `s5sa env p i L hp hL (hn : 1264 ≤ need) hnC hnR hnS hnH hnM hnF hnB hnE hnG (hcl : CloneSpecT env 16 p L.clone.idx needC) (hdr : DoReserveSpecT ...) (hsa : SampleT.specT ...) (hhv : HoldsT env p L.halves.idx needH (HvSafePre env) (fun _ _ _ _ => True) DigestHalves.Out) (hcm : HoldsT env p L.committed.idx needM (CmPre env) (fun _ _ _ _ => True) Committed.Out) (hfe : FromElemSpecT ...) (hpb : Aborts ...) (hme : MultilinearEvalKT.specT ...) (hgo : GrowOneSpecT env 8 48 p L.rawVecColumnClaim_GrowOne.idx needG) : S5sa env p i need`; `s5s` (same hypotheses) `: S5s env p i need`. Both pinned `[propext, Classical.choice, Quot.sound]`. At the `Table` level `hhv` is `hvSafe` at `halves`' template (with `DigestWordsT.specT`), `hcm` is `cmSafe`, `hgo` is `GrowOnesT.columnClaim_total`.
- Shared Part D lemmas (`S5D.lean`): `T5.frame` (a frame store at or above `sp+0x2c0`, below the saved slots, off the claims' header), `F7 B top a v16 v24 v32 v40 w` (abbrev: the six claim stores at `a`, the header's second and first words read back from the frame copy, then `[sp+0x3d8] := w`), `push1 (h : T5 ... B c q l l0) hC hH hlim (hlc : l < c) (ha : a = q + 48 l) (hv : VecT S (sp+0x458) 16) (hn : NEXT S ≤ NEXT B) (e0 e8 : B's frame copy words = S's clone words) (e16 : v16 = S.getMem (sp+0x468)) (hw : w = l + 1) : T5 ... (F7 B ...) c q (l + 1) l0 ∧ NEXT (F7 ...) = NEXT B`, `cwin` (an element's words in a window, aligned); `S5D2.lean`: `g2_get` (a frame word read through a claim's first two stores), `i524a_of (hT : T5 ... F c q (l + 1 + 1) l) hH hRS (hl1 : (l + 1) < c) h2 h8 (h22 : R .x22 = l + 1 + 1) (h13 : R .x13 = 5) : I524a env ret top regs m R F`.

### Decisions

- **`T5` carries the frame words**: every callee's sealed post gives `T5` again (through `T5.callK`, `T5.sample`, `St5.grow`), so the loads after the calls are rewritten by `T5`'s fields, not by frame-keep clauses; the executor itself resolves loads of words no callee writes (e.g. `[sp+0x3c8]` after `clone` and `multilinear_eval`) to the earlier memory.
- **`[sp+0x3d8] ≠ 0`**: from the second push's `(l + 1) < c` and `c * 48 < 2^63` (`ClaimsV`), so `(l + 1 + 1).toNat = (l + 1).toNat + 1`.
- **`J471` renamed `J473`** in the same session (the cut is after the store at label 472; `x18` added because the no-grow path of the second claim uses it).
- **`d2b`'s `maxHeartbeats 300000`** (commented): fails at 200000, passes at 300000 (probe `PD2.lean`, file check 15 s). Splitting `d2` at label 494 (`d2a`/`d2b`) was needed anyway: the whole `d2` timed out at 200000.
- **Executor lessons**: (1) a side goal closer tried on every goal (`all_goals try wside`) can run `exact` against a `Total` goal and time out unfolding it: `d2b` uses `iterate 12 wside2` on the window goals only (`d1`'s `all_goals try wside` happened to pass). (2) A store into the result needs `hwS`/`haS`/`hhS` (the result's window) in context, else the executor times out at `whnf` (as t11's `pb2`). (3) `assumption` on frame-word goals hit `maxRecDepth`; name the hypotheses. (4) `omega` on `top - 1264 ≤ a` from `top - 1112 ≤ a` hits the recursion bug: `Nat.sub_le_sub_left (by decide) _` as the brief says. (5) Implicit memory arguments of a lemma used under `obtain` are not unified with the goal: give them or state the `have`'s type.

### Who uses what

- `I524a`'s `I524` part: `S6` as before; `[sp+0x3d8] ≠ 0` and `H5` at the end: `S7a` (to be restated against `I524a` at the integration, coordinator's note).
- `I524`'s `RowsV`: `rowsV_of` from `RowsS` (in `ol`'s context) by `St5.rel`; `LayS`, `W3`, the openings: `H5.get`.

### Evidence

- `campaign/scripts/lean-slot.sh --timeout 1800 lake build Rv64mc.Proof.WalkT.S5S` -> `Build completed successfully (5235 jobs).` (imports every new module; no warning from them).
- File checks: `S5J` 3 s, `S5K` 4 s, `S5C` 4 s, `S5D` 12 s, `S5D2` 15 s.
- `grep -n "sorry\|maxHeartbeats\|native_decide\|bv_decide" Rv64mc/Proof/WalkT/S5[JKCDS]*.lean` -> only `S5D2.lean:161: set_option maxHeartbeats 300000 in` (commented). Lines at most 120 characters (counted by characters with Python), no em-dashes or en-dashes.

### Not done

- `il`'s raised `maxHeartbeats` (split at label 354): not attempted. It would need a new `il` in a new module and new `ol`/`s5ab`/`s5sa` copies using it (the existing ones may not be edited); better done by whoever may edit `S5IL.lean`.
- `S5`'s plug-in to `Total.lean` (`I285s` from the earlier parts, F1) and `S7a`'s restatement against `I524a`: the coordinator's integration.
- `README.md`'s `Proof/` bullet and `notes/total-status.md` not updated for the new modules (as in Sessions 1 and 2; row 42 stays `no`).

### Where to look hardest

- `feK`'s freshness conjunct and `fe2`: the two stores into `from_elem`'s buffer are above the claims' buffer and `NEXT Ms`, so `Rl` and `ClaimsV` survive (`St5.fresh`).
- `push1`'s `F7`: it must match the executor's memory term in both branches of both claims (it does: `d1`, `d2b` close with it); the header words come from the clone at `sp+0x458` through the frame copy at `sp+0x3f8`, after `grow_one` through `GwQ`'s frame clause.
- `St5.h5`'s third case (a grown buffer above `NEXT Ms`): a memory agreeing with the end state below its `NEXT` outside the new buffer agrees with `Ms` below `NEXT Ms` outside the first buffer.
