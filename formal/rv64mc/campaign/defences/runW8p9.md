# Defence: wave 8 track P9 (the last functional leaves)

- Worktree `/home/devops/leanEthereum/leanVM-t11`, branch `formal/rv64mc-partial-p9`.
- Base `e7fd8af4c`. Head `eed66218c` (one commit), "feat(formal): rv64mc extend_desugared's functional contract (wave 8 track P9)".
- Diff range `e7fd8af4c..HEAD`.

## Summary

| function | outcome |
| --- | --- |
| 64 `Vec<(StackWeight, E)>::extend_desugared` | proved: functional total `Table/AllocP8P9.extendStackWeightsF` (`ExtendDesugaredF.FnT`) and windowed `extendStackWeightsFW` (`specW`, by `ofT`) |
| 130 `ColumnClaim::on_stack` (needed by 64) | new functional total `Table/AllocP8P9.onStackF` (`OnStackF.FnT`), from the existing total and windowed partial proofs |
| 159 `<Form as SpecFromElem>::from_elem` | finding: not needed, no contract written |
| 206 `partial_drop` over `MaybeUninit<Form>` | finding: not needed, no contract written |

## Decision 1: 159 and 206 need no functional contract

**What.** No contract for 159 or 206; their rows in `notes/status.md` say why.

**Why.** The brief asks first whether each function is on `MainSpec`'s path with a caller whose functional proof needs it.

**Claims and evidence.**

- 159 has one call site, in `verify_bus_balance` (48):
  ```
  $ python3 campaign/scripts/sites2.py form_AsSpecFromElem_FromElemGlobal
  Verifier/Bus/VerifyBusBalance 421
      x10 Lopn (set (x10) (bin (add) (reg (x2)) (imm 0x02b0#64))),
      x11 Lopn (set (x11) (bin (add) (reg (x2)) (imm 0x03d0#64))),
  ```
  48's functional total `Table/BusP8P6g.verifyBusBalanceF` is proved and takes 159 through its total contract: `(FormT6a.fromElemForm env hnext hend hfe)` (`BusP8P6g.lean:111`), typed `Layout.FromElemFormT.SpecT` in `Proof/Bus/BusBalW/Total.lean:63` and `Mid/Mid.lean:37`, read in `Mid/Fw2.lean` (`unfold FePost Layout.FromElemFormT.PostT at hret1_16`). Nothing more of 159 is needed.
- 206 is a single `ret` (`Gen/Tmpl/Core/Array/Iter/IterInner/SliceMaybeUninitForm/AsPartialDrop/PartialDrop.lean`, body `[Llabel 0, Lret]`). Its two call sites are in 203 (`Form::sum` over the chain):
  ```
  $ python3 campaign/scripts/sites2.py partialDrop
  Verifier/Layout/Form/SumChainIntoIterFormN3IntoIterFormN2 73
  Verifier/Layout/Form/SumChainIntoIterFormN3IntoIterFormN2 127
  ```
  203's functional total `Table/LayoutP8P5e.sumChainF` is proved and takes 206 through `Rv64mc.Proof.Runtime.DropT.partialDropForm_total` (`LayoutP8P5e.lean:57`).

## Decision 2: `on_stack`'s functional total contract by combination (`Proof/Bus/OnStackF.lean`)

**What.** `OnStackF.FnT env p i need := ∀ l c, HoldsT env p i need (PreF l c) (PostF l c) (SretOut 80) AbortStop`, `PreF = OnStackT.PreT ∧ PreS`, `PostF = OnStackT.PostT ∧ PostS`, `PreS`/`PostS` sealed (`@[irreducible]`, with `preS`/`postS` iff lemmas) as `OnStack.Pre ∧ OnStackW.Bound` and `OnStack.Post`. `ofW` builds it from `OnStackT.specT` and `OnStackW.okW` through a new combinator `HoldsT.of_holdsW` (in the same file, namespace `Rv64mc`): `HoldsT.of_holds` with the partial contract's `Windows env (regs .x2) m` taken from the total contract's own `Windows` (via `Entry`'s `x2 = top`).

**Why.** 64's functional proof re-runs the total executor (as every `…F` proof does), so it needs a total contract of `on_stack` stating its value; only a windowed partial one existed (`OnStackW.specW`). Combining avoids re-proving `on_stack`. Sealing keeps the caller's executor from splitting `PreS`/`PostS` and keeps hypothesis numbering of `PostT`'s parts.

**Evidence.** `lake build Rv64mc.Table.AllocP8P9` (below); `#guard_msgs in #print axioms Rv64mc.Table.AllocP8P9.onStackF` pins `[propext, Classical.choice, Quot.sound]`.

## Decision 3: `extend_desugared`'s functional contract (`Proof/Runtime/ExtendDesugaredF/Defs.lean`, `ExtendDesugaredF.lean`)

**What.** `FnT env p i need := ∀ l cs, HoldsT env p i need (PreF l cs) (PostF l cs) Out AbortStop`, `PreF = ExtendDesugaredWT.PreW ∧ Fun l cs`, `PostF = ExtendDesugaredWT.PostW ∧ PostV l cs`.

- `Fun` (sealed, `fun_iff`): `end - cursor = 48 * cs.length`; `ArrayAt 48 ColumnClaimAt m cursor cs`; each claim's point buffer `Away` from the vector; `PlacementsAt env m lay l.placements`; the `stack_log` word at `lay + 168` is `l.stackLog`, `< 2^64`; `OnStackW.Bound l`; `PlAway` (from `ExtendDesugaredB`); `PtNe l cs` (every `on_stack` answer's point nonempty); the vector's length nonzero.
- `PostV`: `len' = len + (cs.filterMap (Model.onStackRust l)).length`; every 8-aligned word of the entry's elements in place in the (possibly moved) buffer; `ClaimsAt env m' (ptr' + 80 len) (cs.filterMap (Model.onStackRust l))`.
- Proof: `ExtendDesugaredWT`'s `push`/`loop`/`total` copied with the invariants extended by hidden conjuncts (`LInvF = LInvW ∧ (True → VInv …)`, `PInvF = PInvW ∧ (True → ∃ o P, VInv … P ∧ SlotF … o ∧ P ++ o.toList = pushed …)`), `on_stack` taken through `OnStackF.FnT` at the ghost `cs.getD (cs.length - k) default`. New lemmas: `elF_move` (an element moved or kept), `vinv_init`, `vinv_keep` (across `on_stack`), `vinv_push`/`exv_push` (across the growth and the copy, beside `ex_push`), `vinv_none`/`slot_some` (the branch on the slot's tag), `slot_of` (`on_stack`'s `OptStackClaimAt` at its slot is an `ElF`: a nonempty point is `Fresh`, hence apart from the vector's buffer), `postV_of`, `keeps_of`/`away_out`/`cca_keep`/`pla_keep`/`preS_at` (what `on_stack` reads, kept along the loop), `pushed_succ`.

**Why these choices.**

- `ElF` carries, per pushed element, that its point's buffer is apart from the vector's buffer (`ApartB`): the copy into the buffer and its growth are the only writes below `NEXT` that could clobber a point, and this is what makes each later step keep it. Alternatives rejected: tracking "every point in `[NEXT_entry, NEXT)`" is not enough (a grown buffer lies in that range too).
- The prefix (entry's elements) is stated as words, not `ClaimsAt`: the entry's elements' weights may point to arbitrary caller memory (the ring claim's `RingWeight` vectors), whose preservation is a frame argument better made by `walk`, which knows where they lie. `claimsAt_append` is provided for `walk` to join the two.
- `PtNe` and "length nonzero" are needed for `ClaimsAt`'s `Live` conjuncts: `FreshVecE` gives no bound on an empty point's dangling pointer, and with capacity 0 the buffer pointer is unconstrained. Both hold at the one call site (below); `ptNe_of` derives `PtNe` from the per-claim facts `walk` already owes for no-abort.
- No `scope-completeness.md` row: the post is exact on return (the Model's `filterMap` has no failure). The contract still allows `AbortStop` (OOM, or `on_stack`'s bounds check if a column is out of range, where the Model's `getD` would give `none`); the no-abort side is `BoolB3b2.extendStackWeightsB`, whose `ClaimOk` excludes the latter.

**Claims.**

1. No existing statement changed: `git diff e7fd8af4c..HEAD --stat` adds only new Lean files and edits `README.md`, `notes/status.md`, `notes/walk-obligations.md`.
2. Every `Pre` conjunct holds at the one call site, `Walk` 664 (`sites2.py extendDesugaredFilterMapH564fde45`: `x10 = sp + 0x458`, `x11 = sp + 0x2c0`). From the template (instructions 649 to 663): the vector at `sp + 0x458` is `(1, x10, 1)` with `x10` the ring claim's buffer just allocated (length 1: "nonempty"); the iterator at `sp + 0x2c0` is `(cursor = [sp + 0x3d0], cursor + 48 len, sp + 0x200)` (`end - cursor = 48 * cs.length`; the layout in `walk`'s frame). `PreW` is owed as for the existing `extendStackWeightsW`; `ArrayAt ColumnClaimAt` of the claims is the claims `Vec`'s value; the points' and placements' `Away` hold because the ring claim's buffer is allocated after them and the header is in `walk`'s frame; `PlacementsAt`, `stack_log` come from `build_layout`'s post (`LayoutAt`); `Bound l` from `OnStackBound.of_layoutOk`; `PtNe` by `ptNe_of` from each claim's point length (the producers' facts, already listed in the no-abort bullet of `walk-obligations.md`) and `0 < stack_log`. All recorded as `walk`'s obligations in `notes/walk-obligations.md` (functional section). These are argued, not proved: `walk` has no functional proof yet.
3. Use of `Post`: `walk` (its future functional proof) uses `PostV` to build 66's `ClaimsAt` (`verify_stacked_opening`'s `PreAl`), with `claimsAt_append` and the ring claim re-established from `PostV`'s word conjunct and the frame; `PostW` as `extendStackWeightsW` is used now.
4. `on_stack`'s `PreS` at every iteration: `preS_at` from `Owned` facts (slot at `top - 136`, claim from the claims' ownership, layout from `hlo`), the slot/claim apartness, `ColumnClaimAt` at `M` (`cca_keep`: the claim's 48 bytes and its point's elements are outside `Out` by `Away`, so kept by `Mem`'s frame, `keeps_of`), `PlacementsAt` at `M` (`pla_keep`), `stack_log` (`keeps_of` on the layout), `Bound`.
5. Loop measure unchanged from `ExtendDesugaredWT.loop` (`Total.loop` on `k`, claims left).

**Evidence.**

```
$ campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Bus.OnStackF \
    Rv64mc.Proof.Runtime.ExtendDesugaredF.Defs Rv64mc.Proof.Runtime.ExtendDesugaredF Rv64mc.Table.AllocP8P9
rc=0
✔ [5837/5844] Built Rv64mc.Proof.Bus.OnStackF (3.6s)
✔ [5839/5844] Built Rv64mc.Proof.Runtime.ExtendDesugaredF.Defs (13s)
✔ [5841/5844] Built Rv64mc.Proof.Runtime.ExtendDesugaredF (56s)
✔ [5843/5844] Built Rv64mc.Table.AllocP8P9 (3.1s)
Build completed successfully (5844 jobs).
```
No warning from the new modules (the build log's four `⚠` are `Proof/Field/Reverse`'s module-system notes). `#guard_msgs` pins `[propext, Classical.choice, Quot.sound]` on `ExtendDesugaredF.total` and the three `Table/AllocP8P9` theorems (`onStackF`, `extendStackWeightsF`, `extendStackWeightsFW`). `grep -E "sorry|admit|native_decide|bv_decide|implemented_by|axiom"` over the new files: none. No line over 120 characters, no en or em dash.

## Decision 4: one heartbeat raise, measured

`ExtendDesugaredF.loop` keeps a raise (reason comment as in `ExtendDesugaredWT.loop`: one executor run over a pass and the closings of both branches). Measured in a scratch copy with `#count_heartbeats in`: `loop` 486743, so `set_option maxHeartbeats 730000` (1.5x). `push` (224744 by `#count_heartbeats`) and `total` (41143) compile at the default and keep no raise, as in `ExtendDesugaredWT`. Reviewers: `push`'s count is above 200000 yet it elaborates at the default, as WT's `push` does; if a build ever times out there, it needs a measured raise of about 340000.

## Not done

- Nothing of the list. `walk`'s use of the new contract (the ring claim's `ClaimsAt` across the call, `claimsAt_append`, the `Fun` facts) is `walk`'s proof, not done here; recorded in `notes/walk-obligations.md`.

## Where to look hardest

- `ElF`/`ApartB` and `vinv_push`: that the apartness argument is right in both branches (same buffer: the element's own `ApartB`; grown: `NEXT ≤ q`), and that `hck`'s per-address condition is used only for addresses below `q + 80 n` or at or above `q + 80 n + 80`.
- `Fun`'s `PtNe` and nonempty conjuncts: whether `walk` can discharge them (`ptNe_of`'s hypotheses).
- `HoldsT.of_holdsW`: the `Windows` handed to the partial contract is the total contract's at the entry's `top` (`he.2 ▸ hw`).

## Coordinator note (review R1)

Clean. `push` now carries `maxHeartbeats 340000`: with `Elab.async false` it times out at the default; its body needs between 150000 and 165000, the 224744 count includes the statement. Decision 1's wording is the coordinator's instruction to check first; 159 and 206 stay class D with "none needed" (their callers' functional proofs take them through total contracts). `of_holdsW` could be `(ht.of_holds hp).mono …`, as `and_both`.
