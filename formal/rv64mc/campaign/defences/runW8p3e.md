# Defence: wave 8, track P3e (WHIR subspaces), batch 1

Worktree `/home/devops/leanEthereum/leanVM-t9`, branch `formal/rv64mc-partial-p3e`. Base `3f7fd4fc4`. Head `27e7d292c`. Commits:

* `19176efb6` feat(formal): rv64mc novel_basis computes Model.novelBasisRust, windowed (item 1, novel_basis 116)
* `06610fd3b` feat(formal): rv64mc novel_eval computes Model.novelEvalRust, windowed (item 2, novel_eval 80)
* `27e7d292c` docs(formal): rv64mc NovelBasisW's module docstring wrapped at 120 columns

Paths below are relative to `formal/rv64mc/`.

## Claims common to the batch

* Files: only new Lean files, plus `README.md` (the `Proof/` bullet, the `P8` list of the `Table/` bullet) and `notes/status.md` (rows 80 and 116). `git diff 3f7fd4fc4 --name-status` prints exactly 11 lines: `M README.md`, `M notes/status.md`, `A` for `Proof/Whir/NovelBasisW.lean`, `Proof/Whir/NovelBasisW/{App,Fin,Inner,Inv,Model,Outer}.lean`, `Proof/Whir/NovelEvalW.lean`, `Table/WhirP8P3e.lean`. No trusted statement, existing spec, existing contract or existing proof changed.
* No `sorry`, `admit`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, `maxHeartbeats`, no `decide +kernel`: a Python scan (`scratchpad/runW8p3e/scan.py`) of every changed `.lean` file for those words outside `#print axioms` lines, for lines over 120 characters and for U+2013/U+2014 prints nothing.
* Pins `[propext, Classical.choice, Quot.sound]` by `#guard_msgs`: `Table/WhirP8P3e.lean` (`novelBasisF`, `novelBasisW`, `novelEvalF`, `novelEvalW`), `NovelBasisW.total`, `NovelEvalW.total`.
* Evidence, after the last edit, from `formal/rv64mc`: `timeout 3700 campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Table.WhirP8P3e` gives `Build completed successfully (5356 jobs).` (it imports every new module; the lakefile sets `warningAsError`; `grep -i warning final.log | grep -v 'Reverse\|ESumBlock'` is empty). `campaign/scripts/lean-check.sh <f>` on each new file prints only its timing (slowest `NovelBasisW/Fin.lean` 7.8 s, 3.6 GB).

## The decision shared by both items: functional total contracts, then `holds_abort_code`

* **What**: as tracks P3 to P3d did: `FnT := ∀ ghosts, HoldsT env p i need PreF PostW Out (Stop := AbortStop)` with `PreF := XT.PreT ∧` the first partial contract's `Pre`, proved by re-running the function's total proof (same cut points, same `Total.loop` measures, every original invariant kept as the first conjunct) with values added; `specW := ∀ ghosts, HoldsW … PreF PostW Out` by `ofT := (h …).holds_abort_code`. The partial `Pre` is sealed (`@[irreducible] ExtraS`) for the executor and unsealed only where needed.
* **Why**: the total proofs carry every window, alignment, footprint and frame fact; the values only need the contents carried.

## D1. Item 1: `novel_basis` (116)

* **What**: `Proof/Whir/NovelBasisW.lean` (`PreF := NovelBasisT.PreT ∧ Subspace.BasisPre`, `FnT`, `specW`, `ofT`, `total`, over `total_raw`), with parts in `Proof/Whir/NovelBasisW/`:
  * `Model.lean`: `loop_stop` (the basis long enough, `novelBasisLoop` returns it), `loop_step` (`what[i]? = some v`, basis short: one doubling), `rust_eq` (the loop's basis, long enough, gives `novelBasisRust = some (bs.take c)`), `rust_length`, `prod_succ` (the products one more), `words_append` (two consecutive `WordsAt` as one), `kWords_*`.
  * `Inv.lean`: `Cts regs top what k bs M` (`what`'s words at `a1`; the basis `bs` at the pointer in the header slot `top - 128`, as many as the length word `top - 120`; `novelBasisLoop c what [1] = novelBasisLoop c (what.drop (|what| - k)) bs`), and `FinInvW`, `OInvW`, `AInvW`, `IInvW`, each `NovelBasisT`'s invariant `∧ ∃ bs (v), …`. `IInvW` carries the value `v = what[|what| - k]` in `x20` and the products' buffer `x22` holding `(bs.take (n - j)).map (· * v)`; `AInvW` all of them. Generic keeps `words_call` (a callee's frame, words below `NEXT`, its `out` apart) and `words_store`.
  * `Inner.lean` `innerW`, over `prod_c` (across `base_mul` and the store at `q + 8t`: `what` and the basis kept, both below `q` by `BV`/`Tmp`; the products pushed by `WBufW.push`); the stored word `baseMul (bs[t]) v` is `(bs[t] * v).toBitVec` by `Model.baseMul_eq`, read through `WBufW.get` from `x25 = ptr + 8 (n - j)`.
  * `App.lean` `appW`, over `basis_res` (the basis across `reserve(n)`: kept by the frame when there is room, else copied byte by byte by `Grown` into the new aligned block, `WBufW.of_copy`, up to the old capacity which bounds the length) and `app_c` (`memcpy` of the products to `ptr' + 8n`: their bytes in `m1` give `WordsAt` at the destination by `WBufW.of_copy`; the first `n` words and `what` kept by `memcpy`'s frame, its `out` within `[ptr' + 8n, ptr' + 16n)`; then the length store; the model one pass further by `loop_step`).
  * `Outer.lean` `outerW`, over `tmp_c` (`what` and the basis across the products' `alloc`, the three header stores and `reserve` on the products' header).
  * `Fin.lean` `PostW`, `post_of`, `finW`.
* **Post**: `PostW := NovelBasisT.PostT ∧ Subspace.BasisPost ∧ (∃ b, novelBasisRust what count = some b) ∧ 1 ≤ vecCap m' slot`. `BasisPost` (`post_of`): the three header stores into the slot keep the buffer (fresh: at or above the entry's `NEXT`, while the slot is `Owned` at the entry), the length word `count`, the words `kWords (bs.take count)` (`WBufW.take`), `FreshVecW`'s `Fresh` from `BV`. The two extra conjuncts were added in commit 2 for `novel_eval` (D2): the answer exists on a return (the `assert!` passed: `rust_eq` with `count ≤ len` from the branch), and the capacity is at least `1` (the executor closes it from `BV`).
* **Unreachable paths**: unchanged from `NovelBasisT` (an empty basis, `alloc` null).
* **Pre at the call site** (`python3 campaign/scripts/sites2.py novelBasis`): one site, `novel_eval` (80) step 11 (`a0 = sp`, `a1 = a2`, `a2 = a3` of `novel_eval`). Discharged in Lean by `NovelEvalW.total_raw`: `NovelBasisT.PreT` as in `NovelEvalT`; `BasisPre`'s `Owned` slot by the executor, `KSlice` from `novel_eval`'s `EvalPre` (`what`'s `SliceArgs` and `Live`, kept across the three prologue stores).
* **Post users**: `novel_eval`: `BasisPost` gives the basis's words for the sum's `PreF` (`WordsAt` at the zip's `+24`), the existence conjunct fixes the sum's ghost words, the capacity conjunct gives the basis slice's `Owned` even when `count = 0` (the pointer is then a real block's), `PostT` as before for `ESumNovelT.SumPreT`.
* **Table**: `Table/WhirP8P3e.novelBasisF` (callees as `Table/WhirT6b.novelBasis`: `AllocT.reserveK`, `RuntimeT.alloc`, `RuntimeT.handleError`, `FieldT.baseMul`, `CopyUseT.memcpy`, `RuntimeT.panicNounwindFmt`, `RuntimeT.panicFmt`; hypotheses clmul table, `hnext`, `hend`), `novelBasisW := ofT`. Row 116 now A.

## D2. Item 2: `novel_eval` (80)

* **What**: `Proof/Whir/NovelEvalW.lean`: `PreF := NovelEvalT.PreT ∧ Subspace.EvalPre`, `FnT := ∀ cs what, HoldsT … (PreF env cs what) (Subspace.EvalPost cs what) (Stop := AbortStop)` (no `Out`, as `evalSpec`), `specW`, `ofT`, `total`. `total_raw` is `NovelEvalT.total`'s single `rv_autoT` with `using [hnb what, hsum (cs.map limbs) (kWords ((novelBasisRust what cs.length).getD []))]` (`NovelBasisW.FnT`, `ESumNovelW.SumFnT`), its post the two registers equal to the sum's limbs (so the executor closes the post itself); `post_of` turns it into `EvalPost` by `eval_eq` (`limbs (novelEvalRust …) = eSum (terms (cs.map limbs) (kWords b))`: `sumRust`, `mulKE` are `ofLimbsW` of `eSum`, `eMulK`; `List.zip_map`).
* **Why the ghost is `getD`**: the sum's ghost words must be named before `novel_basis` runs; the model's basis is determined by `what` and `cs.length`, and `novel_basis` returning gives `novelBasisRust … = some b` (D1's existence conjunct), so `getD = b`.
* **The sum's extra `PreF` conjuncts**: the coefficients' `EListAt` and the basis's `WordsAt` kept across the nine stores of the zip (stack) and, for the coefficients, `novel_basis`'s frame (`hm1`: words below the entry's `NEXT`, its `out` the slot on the stack) and the prologue (`getMem_pro`, `next_pro`); the two end words (`x10 + x11 <<< 4`, `ptr + len <<< 3`) as `+ ofNat (16 |cs|)`, `+ ofNat (8 |b|)` (`|b| = cs.length` by `rust_length`); `Owned` of both slices (coefficients `Live` at the entry; the basis inside its block by `BufT` with capacity at least `1`).
* **Pre at the call sites** (`python3 campaign/scripts/sites2.py novelEval`): `verify_whir`'s closure 1 (74, class C) steps 400 and 749. `NovelEvalT.PreT` is what `VerifyWhirT`'s total proof discharges today. `EvalPre` (the coefficients a live `E` slice, `what` a live `K` slice: `Subspace::at`'s fresh result) is the first contract's precondition; 74 has no partial proof, so this is argued, not checked in Lean.
* **Post users**: `verify_whir`'s closure 1 (74): the novel evaluation in the final checks (`Model.novelEvalRust`), class C.
* **Table**: `Table/WhirP8P3e.novelEvalF` (from `novelBasisF`, `FieldP8P3.eSumNovelF`; hypotheses clmul table, `hnext`, `hend`), `novelEvalW := ofT`. Row 80 now A.

## Not done

* **`subspace_roots` (126)**: not attempted, for budget. Plan, after reading `SubspaceRootsT` (987 lines, 7 parts): carry `roots` (`rs`, at the header `top - 152`) and the layer (`ly`, buffer `p`) with `subspaceRootsRust logN = subspaceRootsLoop k rs ly`, `|ly| = k`; `fill` builds `(range' 1 i).map kShl` (`WBufW.push`-style stores); `inner` keeps `(ly.take (k - j)).map step ++ ly.drop (k - j)` (`WBufW.store`, the step's word `reduce(spread v) ^ base_mul(root, v)` as `SubspaceAtW.step_bits`); `rem`: `MemmoveSpecT`'s `CopyPostT` gives the moved tail by `WBufW.of_copy` (bytes read from the memory before the call, so the overlap is harmless), `grow_one`'s `Grown` the roots by `WBufW.of_grown`; `push` appends the first word; `fin_ok` gives `FreshVecW` as `NovelBasisW.post_of`. The total `MemmoveSpecT` suffices; P1's partial `MemmoveSpec` is not needed.
* **`Subspace::new` (76)**, **`induced_weight` (97)**, **`GluedWeight::evaluate` (89) with no hypothesis left**: each waits on the previous (`Subspace::new` on `subspace_roots`, `induced_weight` on `Subspace::new` and `Subspace::at`, 89 on 97).

## Where to look hardest

* `NovelBasisW/App.lean` `basis_res`: the grown case reads the old basis's bytes in `M` at the old pointer up to the old capacity (`Grown`'s third conjunct); the old pointer's alignment is `BV`'s, the new one's `after_basis`'s `gp4`.
* `NovelBasisW/App.lean` `app_c`: the products are read in `m1` (after `reserve`), where they are kept because `reserve`'s `out` is the basis's header on the stack; `memcpy`'s destination is the executor's `ptr' + len <<< 3` with `len` reloaded after `reserve`.
* `NovelBasisW/Inv.lean` `Cts`'s fourth conjunct and its uses: `loop_stop` at the head's exit, `loop_step` in `app_c`, the exit after the last value through `List.drop_eq_nil_of_le`.
* `NovelBasisW/Fin.lean` `PostW`'s two extra conjuncts (not in the first contract): both are what `novel_eval` needs; the capacity one is closed by the executor itself in `finW`.
* `NovelEvalW.lean` `total_raw`: the sum's ghost `(novelBasisRust what cs.length).getD []`, and `hm1` (coefficients kept across `novel_basis`, whose `out` is its slot at `top - 112`).
