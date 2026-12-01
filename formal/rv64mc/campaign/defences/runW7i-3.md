# Defence: wave 7, run W7i-3: `main`'s parts `SPa`, `SLf`, `SLe`

Base `99ac09182`, branch `formal/rv64mc-total-main-t11`, worktree `/home/devops/leanEthereum/leanVM-t11`. Head `14b367688`.

## Commits

- `4aa175ec3` feat(formal): main's part SPa (MainT.SPa; MainT.SPaKeep: Fr and PA kept)
- `2c7bec63c` feat(formal): main's part SLf (MainT.SLf)
- `14b367688` feat(formal): main's part SLe (MainT.SLe); `mbuf_ta` generalized to any dangling pointer

New modules only (`Rv64mc/Proof/MainT/SPaKeep.lean`, `SPa.lean`, `SLf.lean`, `SLe.lean`); no existing module, cut or statement changed. README and `notes/total-status.md` not touched (shared files edited by the other workers; left to the merge).

## Status: all three parts proved, exactly of their `MPart` types in `Cuts.lean`

```lean
theorem sPa (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 416 + needT ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needT)
    (herr : Aborts env p L.handleError.idx 0) (hhalt : Aborts env p L.halt.idx 0) :
    SPa env p i need

theorem sLf (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) {need : Nat}
    (hn : 416 ≤ need) : SLf env p i need

theorem sLe (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needT : Nat} (hnT : 416 + needT ≤ need)
    (hta : TryAllocRv64SpecT env p L.tryAllocateInInVerifierRv64.idx needT)
    (herr : Aborts env p L.handleError.idx 0) (hhalt : Aborts env p L.halt.idx 0) :
    SLe env p i need
```

All in namespace `Rv64mc.Proof.MainT`. At the binary: `needT := Needs.Alloc.RawVec.RawVecInner.TryAllocateInInVerifierRv64 = 48`, `hta := Table.AllocT.tryAllocateInRv64 env hnext hend`, `herr := Table.RuntimeT.handleError env`, `hhalt := Table.RuntimeT.halt env` (both `Needs` 0); `416 + 48 ≤ Needs.Main = 35920`. Each has its `#guard_msgs in #print axioms` pin `[propext, Classical.choice, Quot.sound]`.

## D1. Shared keep lemma (`SPaKeep.lean`)

What: `keep`: `Fr … M0 R M ∧ PA … R M` gives `Fr … M0 R' X ∧ PA … R' X` from `Mem … X`, `ReaderB` of the reader slot in `X`, `hg : ∀ B, Grow B M → next B ≤ next Mp → Grow B X`, `next M ≤ next X`, the frame words `[sp + 0x10, sp + 0x48)` and the bytecode's `[sp + 0x58, sp + 0x98)` read as in `M`, and `R'` agreeing on `x2, x8, x9, x20`. `keepR` adds the reader's two words `[sp + 0x48, sp + 0x58)` to the kept range and derives `ReaderB` (`ReaderB.of_eq`). `PA.next_le`: inside the path loop (`i < n`, so `Ph`'s `n = 0` disjunct is impossible) `next M0 ≤ next Mp`, `next Mh ≤ next Mp`, `next Mp ≤ next M`. `grow_call`: a callee frame writing only stack words is `Grow M X`.

Why: one lemma serves the call (`hg` from `Grow M X` by `Grow.trans`) and the heap store in the leaf loop, where `Grow M X` is false (the store is below `M`'s `NEXT`) but `Grow B X` holds for every `B` with `NEXT` at most `Mp`'s, since the store is at or above `Mp`'s `NEXT` (`Grow.setMem`).

## D2. `SPa` (labels 168 to 192)

The executor runs from 336 to 386/396 in one `rv_symT` (`using [hhalt, herr, hta]`). The reader's facts (`ReaderB`, `inputPtrAt`/`inputLenAt` rewritten to the slot addresses) are in context, so the two input loads at `q + 8`, `q` close automatically (`q + 16 ≤ 0x20000000 + …`, inside `[0x10000000, 0x78000000)`). Side goals closed by hand: `try_allocate_in`'s pre (`Owned` by `sp ≤ sp + 0xe8`, `0 < 8 ≤ 8`, `0 < 8 < 2^63` by `decide`, `SretWin` in the stack window and 8-aligned) and `NEXT ≤ heapEnd` after the call (the frame). The exits go through `ile_of` (abstract over the post-call state): `keepR` with `MemOk.call_at`'s reads (the callee writes `[sp + 0xe8, sp + 0x100)`, `res_out`), the leaf's `MBuf env Mp X` from `TryAllocRv64Post` (`mbuf_ta`: empty, or `Fresh` after `M` whose `NEXT` is at least `Mp`'s, 8-aligned), and `RdR`: `x24 = q + 16`, `x25 = l - 2` (`l ∉ {0, 1}` by the two branches), `x22 = n ≤ l - 2` (branch 175), `x10 = n <<< 3 = 8 n` (no wrap, `n < 2^61`). `ilf_of` adds the loop entry: `n ≠ 0`, `x11 = x21 + 8 n` without wrap (`MBuf`), `w = 0`.

## D3. `SLf` (labels 193 to 197)

`Total.loop` on `c` with `LfI c := ILf ∧ x11 = x13 + 8 c` (from `ILf`'s `w`, `c = x22 - w`). The load at `x12 = x24 + 8 w` and the store at `x13 = x21 + 8 w` close automatically (facts destructured into context: `x24 + 8 x25 ≤ 0x20000000`, `x22 ≤ x25`, the leaf's `MBuf` with `x22 ≠ 0`). `lf_core`: after the store, `MemOk.fresh` (`next m = 0x20000000 ≤ next M0 ≤ next Mp ≤ x21 ≤ a`, `a + 8 ≤ next M`), `keepR` (`hg` by `Grow.setMem`, `a ≠ nextAddr` and frame words apart by the layout), the leaf's `MBuf` grown (`NEXT` unchanged), `RdR` unchanged registers. Back edge: `x13 + 8 ≠ x11` gives `w + 1 < x22`, invariant at `c - 1`; exit: `ILe` is exactly `lf_core`'s result.

## D4. `SLe` (labels 198 to 218)

One `rv_symT` from 396 to 438/308. The siblings' count load at `x24 + x10 = x24 + 8 x22` needs `x22 < x25`, from branch 198 (`lt_of_ne'`), closed by hand. `le_post` (abstract over the post-call memory): the two reader stores (`LeMem`) by `MemOk.slot` twice, the call by `MemOk.call_at`, `Grow M X` by `Grow.setMem_stack` twice and `grow_call`; the new reader `ReaderB` by `readerB_of` (`S14.lean`) with `q' = x24 + 8 x22 + 8`, `l' = x25 - x22 - 1` (`left_toNat`), `q' + 8 l' = x24 + 8 x25 ≤ 0x20000000`, `heapEnd ≥ 0x20000000` from `next M0 ≥ 0x20000000` (`Fr`); `keep` with the frame words read through the call and the two stores (both outside the kept ranges); the leaf's `MBuf` grown; the siblings' `MBuf env Mp X x27 (32 x19)` by `mbuf_ta` (alignment 1 for 32-byte elements: the empty case's dangling pointer is `1`, hence the generalization of `mbuf_ta`'s empty case to any pointer; the nonempty case is 8-aligned by `TryAllocRv64Post`). `isb_of`: `ISb k i x19` with `x24 = x19 ≠ 0`, `x26 = x27`.

## Callee preconditions at each call (all proved, none argued)

- `try_allocate_in` at steps 182 and 211: `TryAllocRv64Pre`: `Owned` (slot `sp + 0xe8`, at the callee's `sp`), alignment `8` resp. `1` in `(0, 8]`, size `8` resp. `32` in `(0, 2^63)`; `SretWin`: the 24 bytes in the stack window, 8-aligned (`top` 16-aligned). Discharged in `sPa`, `sLe` by the closer plus the hand goals listed.
- `halt`, `handle_error`: `Aborts` (pre `True`).

## Which successor uses which conjunct

- `ILe`'s `RdR` (`x10 = 8 x22`, `x22 ≤ x25`, `x24 + 8 x25 ≤ 0x20000000`) is what `SLe` uses for the count load and the new reader; `ILf`'s word equations are what `SLf` uses for its accesses. `IPs`, `ISbA` are delivered with the leaf's and the siblings' `MBuf env Mp`, as `SSb`/`SPs` expect (D6 of the `main` defence).

## Evidence

- `campaign/scripts/lean-check.sh <file> 900 24` on the scratch copies: `SPa` `time 3.77 s`, `SLf` `2.86 s`, `SLe` `4.14 s`, no errors (the last with only the `try` linter warning, since removed).
- `lake build Rv64mc.Proof.MainT.SLe Rv64mc.Proof.MainT.SPa Rv64mc.Proof.MainT.SLf`: `Build completed successfully (5207 jobs)`, no warning from these modules (output filtered of the Mathlib module-system notices only).
- `SPaKeep.lean`: `lean-check.sh` `2.71 s`, clean.

## Not done

- README `Proof/` bullet and `notes/total-status.md` not updated (shared files; the coordinator's merge should add `MainT/SPaKeep`, `SPa`, `SLf`, `SLe` to the `Proof/MainT` bullet).
- No `Table` instance: `main`'s `Table` theorem needs every part.

## Where to look hardest

- `keep`'s kept frame ranges: `[top - 400, top - 344)` and `[top - 328, top - 264)` (`sp + 0x10 .. 0x48`, `sp + 0x58 .. 0x98`); the stores of `SLe` at `sp + 0x48`, `sp + 0x50` lie outside and the reader is re-established separately.
- `le_post` reads `X`'s reader words through `MemOk.call_at`'s `rd` and then through `LeMem`'s two `setMem`s; this kernel-checked quickly here (unlike S14's first attempt).
- `mbuf_ta`'s change (empty case `p = a` for any `a`) only weakens a hypothesis of my own lemma; `ile_of` still uses it with `a = 8`.
