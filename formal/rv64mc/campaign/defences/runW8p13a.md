# Defence: wave 8 track P13a (second contracts of `clone::<E>` and `extend_desugared` for `walk`)

- Base: `be814aea5` (`formal/rv64mc-safety`)
- Head: b77bbae86 (branch `formal/rv64mc-partial-p13a`)
- Commits: `be814aea5..b77bbae86`, one commit.

New files: `Rv64mc/Proof/Runtime/CloneEFP.lean`, `Rv64mc/Proof/Runtime/ExtendDesugaredFA.lean`, `Rv64mc/Table/RuntimeP8P13a.lean`, `Rv64mc/Table/AllocP8P13a.lean`. Edited: `README.md` (`Proof/` bullet, `Table/` list), `notes/status.md` (rows 55 and 64, cell extended), `notes/walk-obligations.md` (two bullets after the 664 bullet). No existing Lean file is touched.

## D1. `clone::<E>` (55): `CloneEFP.CloneSpecP` (P11's F6)

**What.** `CloneEFP.Ptr0 env regs m' := (regs .x12).toNat = 0 → vecPtr m' (regs .x10) = 8#64 ∧ env.Live m' (vecPtr m' (regs .x10)) 0` (irreducible, sealed for the executor). `ClonePostP env es := ClonePostF env es ∧ Ptr0 env regs m'`. `CloneSpecP env p i need := ∀ es, HoldsT env p i need (ClonePreF env es) (ClonePostP env es) SretVecOut AbortStop`, and `specWP` for the windowed form. `ptr0_total` is one `rv_autoT` run to `Ptr0` alone. `e_totalP` is `(e_totalF …).and_post (ptr0_total …)`. Table: `RuntimeP8P13a.cloneEP`, `cloneEPW`.

**Why.** `ColumnClaimAt` asks that the point's buffer be `Live`, which for an empty point means `vecPtr ≤ NEXT`. Neither `ClonePostT` nor `CloneEF.Dst` says where the pointer is when the source is empty. Two alternatives were rejected. Re-proving `e_totalF` with a widened post would mean copying its 70-line closing macro. Editing `CloneEF` would change an existing statement. The `and_post` route reuses `e_totalF` as it stands, and its own run needs only the callees' preconditions and the post.

**Claims.**
- In the empty branch the template stores `0 + 8` as the pointer (`Gen/Tmpl/Alloc/Vec/VecE/AsClone/Clone.lean:89`, `Op.set x10 (0 + 8)`, then the store to `x18 + 8`), and `alloc` is not called. The goal is closed by reading the word back through the `x10 + 16` store (`FinishGrow.ne816`). `NEXT` is kept through the three header stores (`next_setMem_win`, `next_setMem_win0`) and the five prologue stores (`Env.next_setMem_stack`), and `Windows.next_ge` (`0x10000000 ≤ NEXT`) gives `8 ≤ NEXT`.
- Every other branch has `x12 ≠ 0` (`hn0`, from `shl_ok`, as in `clone_closeF`), so `Ptr0` holds vacuously. The callee-precondition goals (`alloc`'s size, `memcpy`'s ranges) are closed exactly as in `CloneEF.clone_closeF`.
- No precondition is added. `ClonePreF` is unchanged, so every call site that discharges `CloneSpecF` discharges `CloneSpecP`.

**Pre conjuncts at the call site.** These are the same as for `cloneEF`. `sites2.py clone` gives `Walk 353` (S5's inner loop: `x10 = sp + 0x458`, `x11 = *(x27 + 8)`, `x12 = *(x27 + 16)`, the row's point pointer and length), `Walk 429` and `Walk 477`. `Walk.link`'s `clone` is `Idx.Alloc.Vec.VecE.AsClone.Clone` (`Gen/Link/Verifier.lean`).

**Post conjuncts used.** `ClonePostF` is as before. `Ptr0` is for P11's S5 inner loop (labels 347 to 371): when a table has height 0, `ColumnClaimAt`'s `env.Live m (vecPtr …) (16 * 0)` comes from `Ptr0`'s second component, carried forward by `Env.Live.frame`. This is recorded in `notes/walk-obligations.md`.

**Evidence.**
```
campaign/scripts/lean-check.sh Rv64mc/Proof/Runtime/CloneEFP.lean   -> (no output) time 5.6 s, peak 3.4 GB
lake build ... Rv64mc.Table.RuntimeP8P13a                          -> see Build below
#print axioms e_totalP, cloneEP, cloneEPW                          -> [propext, Classical.choice, Quot.sound] (guard_msgs)
```

## D2. `extend_desugared` (64): `ExtendDesugaredF.FnTA` (P11's F8)

**What.** The new post conjunct `ExtendDesugaredF.PostA l cs regs m m'` is:
```
∀ k (h : k < (cs.filterMap (Model.onStackRust l)).length) pt,
  (cs.filterMap (Model.onStackRust l))[k].1 = .eq pt →
    (vecPtr m' (vecPtr m' (regs .x10) + ofNat (80 * (vecLen m (regs .x10)).toNat) +
      ofNat (StackClaim.byteSize * k + StackClaim.f0) + ofNat StackWeight.Eq.f0)).toNat + 16 * pt.length
        ≤ (vecPtr m' (regs .x10)).toNat ∨
    (vecPtr m' (regs .x10)).toNat + 80 * (vecCap m' (regs .x10)).toNat ≤ (vecPtr m' (…same…)).toNat
```
Then `PostFA := PostW ∧ PostV ∧ PostA`, `FnTA := ∀ l cs, HoldsT … (PreF env l cs) (PostFA env l cs) Out AbortStop`, and `specWA`, `ofTA`, `postF_of : PostFA → PostF`. The proof is `postA_of` (from `VInv` of all the pushed elements and `VecT`), plus `loopA` and `totalA`, which are `ExtendDesugaredF.loop` and `total` copied verbatim with three changes: `hk` is over `PostFA`; the return closes with `⟨postV_of …, postA_of …⟩`; and `totalA` calls `loopA`. Table: `AllocP8P13a.extendStackWeightsFA`, `extendStackWeightsFAW`.

**Why.**
- `VInv`'s `ElF` already carries `ApartB ptr (16 * pt.length) q c` for each pushed point against the current buffer, but `postV_of` drops it. `PostA` restates that fact at the return.
- It drops `ApartB`'s `c = 0` disjunct, because the capacity is at least the length (`VecT`), which is at least `k + 1`. It is written in the address form of `ClaimsAt`/`ClaimsR` (`a + (byteSize * k + f0)`, then `Eq.f0`), so S8 can use it with only the `+ 80` shift for the ring claim.
- Rejected: editing `ExtendDesugaredF.loop` and `total` to a generic post. That changes no statement, but it rebuilds every importer (`WalkW`, `Final/*`). The copy keeps the new module a leaf.

**Claims.**
- `PostA`'s stated pointer is `ElF`'s `ptr`: `hv.ptr_eq` (`VecAt` at `d + 8#64`), with the address rewritten by `ExtendDesugaredWT.add_add` and `ring`. `Layouts.StackClaim.f0 = 0` and `Layouts.StackWeight.Eq.f0 = 8`.
- `PreF` is unchanged, so every call site of `FnT` discharges `FnTA`.
- `loopA` differs from `loop` only in the three places named above (compare with `diff <(sed -n '/^theorem loop /,/^set_option rv_sym.heap true in$/p' Rv64mc/Proof/Runtime/ExtendDesugaredF.lean) <(sed -n '/^theorem loopA /,/^set_option rv_sym.heap true in$/p' Rv64mc/Proof/Runtime/ExtendDesugaredFA.lean)`).

**Heartbeats.** `loopA` keeps a raise, `set_option maxHeartbeats 730000`, with a reason comment. Measured in a scratch copy, with the raise replaced by `set_option Elab.async false in #count_heartbeats in`: `Used 488083 heartbeats`. 1.5 times that is 732125, so the limit is 730000. `totalA` reported nothing, so it is under the default 200000, and it has no raise.

**Pre conjuncts at the call site.** These are the same as for `extendStackWeightsFW`: `sites2.py extendDesugaredFilterMapH564fde45` gives `Walk 664` (`x10 = sp + 0x458`, `x11 = sp + 0x2c0`). The `walk-obligations.md` bullet for 664 already lists what is owed (`PreW`, `Fun`).

**Post conjuncts used.** `PostW` and `PostV` are as before (`postF_of`). `PostA` is for P11's S8 and goes into `I665E`'s `X665.ClaimsR`. The entry's length is 1 (the ring claim), so pushed element `k` is claim `k + 1` of `ClaimsR`'s list. `PostA` gives its second or third disjunct (`s + n ≤ ptr'`, or `ptr' + 80 cap' ≤ s`). The ring claim (claim 0) takes the first disjunct (`≤ NEXT M0`), as before.

**Evidence.**
```
campaign/scripts/lean-check.sh Rv64mc/Proof/Runtime/ExtendDesugaredFA.lean   -> (no output) time 19 s, peak 5.1 GB
#print axioms totalA, extendStackWeightsFA, extendStackWeightsFAW            -> [propext, Classical.choice, Quot.sound]
```

## Build

```
cd formal/rv64mc && timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Runtime.CloneEFP \
  Rv64mc.Proof.Runtime.ExtendDesugaredFA Rv64mc.Table.RuntimeP8P13a Rv64mc.Table.AllocP8P13a > build.log 2>&1; echo rc=$?
rc=0
Build completed successfully (5860 jobs).
grep warning build.log | grep -c 'P13a\|CloneEFP\|ExtendDesugaredFA'  -> 0
```
Every `Table` theorem and both end theorems carry `#guard_msgs in #print axioms` pinning `[propext, Classical.choice, Quot.sound]`. `grep` for `sorry|admit|native_decide|bv_decide|implemented_by|axiom` and for em/en-dashes in the new files: none. Lean lines are at most 120 characters, counted in characters with Python.

## Not done

- No proof of `walk`'s S5 inner loop or S8 itself. Those belong to P11's continuation, which now has the contracts it asked for.
- No no-abort (`…B`) contract was needed, so there is no budget.
- No completeness form is involved. Both posts are the existing functional posts plus a memory fact, one-directional only in the sense that the memory facts have no Model counterpart.
- Untracked files that were already in the worktree when I started (`Rv64mc/Proof/Bus/BusBalB/PDRaise.lean`, `Rv64mc/Proof/Layout/BuildLayoutF/Raise.lean`) are not mine. I left them untracked and did not commit them, so `git status` shows only these.

## Where to look hardest

- Whether `PostA`'s address form is the one S8 wants. It names `vecPtr m' (… + ofNat (80 * len m) + ofNat (80 k + 0) + ofNat 8)`, while `ClaimsR`'s `WR` reads `vecPtr M (a + ofNat (80 k' + 0) + ofNat 8)` from the buffer's start, so the caller shifts by `80 * 1` with `add_add`.
- `Ptr0`'s `Live` is at the call's final memory. A later reader needs `Env.Live.frame` or `NEXT` monotonicity to carry it forward.

## Coordinator note (review R1)

Clean. P13a closes only F8's dropped `ApartB`; the rest of F8 (the iterator count, the points `Away`) and the `Eq`-only lemma are in `notes/walk-obligations.md`.
