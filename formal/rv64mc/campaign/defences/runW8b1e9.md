# Defence: wave 8, track B1e (MainSpecB: layout), batch 9

- Worktree `/home/devops/leanEthereum/leanVM-t7`, branch `formal/rv64mc-boolb-b1e9`.
- Base `af203d269`. Head `8172be53d`.
- Commits:
  - `c2ac15f73` feat(formal): rv64mc's Flushes::memory_if with no abort, budget miBudget
  - `8172be53d` feat(formal): rv64mc's Flushes::bytecode with no abort, budget bcBudget

Paths are relative to `formal/rv64mc/`.

## Summary

| # | function | what | where |
| --- | --- | --- | --- |
| 210 | `Flushes::memory_if` | P5's `MemoryIfF.SpecF` with no stop, under `Fits` of `miBudget` | `Proof/Layout/MemoryIfB` (`as1`, `as2`, `preBudget`, `miBudget`, `PreB`, `SpecB`, `PreBS`, `mi_fits`, `total`, `preB_lower`, `within`); `Table/BoolB1e9.memoryIfB`, `memoryIfW`, `memoryIfBE`, `memoryIfWE` |
| 195 | `Flushes::bytecode` | P5's `BytecodeF.SpecF` with no stop, under `Fits` of `bcBudget` | `Proof/Layout/BytecodeB` (`ColAB`, `colAB_of`, `GpowN`, `KPreB`, `KPostB`, `SEPreSB`, `SEPostSB`, `se_specSB`, `pre0`, `tailB`, `bcBudget`, `PreB`, `SpecB`, `pair_keep`, `cnt_fits`, `hdr_next`, `se_fits`, `se_next`, `len_ok`, `at68B`, `at52B`, `FitsS`, `total`, `sliceFT_raise`, `countedPreT_raise`, `cntGB_lower`, `preB_lower`, `within`); `Table/BoolB1e9.bytecodeB`, `bytecodeW`, `bytecodeBE`, `bytecodeWE`, `gpowN`, `dropVecFormN` |
| 189, 191, 190, 188, 187 | `flushes_set`, `flushes_jump`, `flushes_deref`, `flushes_arith`, `flushes_keccak` | not done | see Not done |

All ten `Table/BoolB1e9` theorems, and both new `total`s and `within`s, pin `#guard_msgs in #print axioms` at `[propext, Classical.choice, Quot.sound]`. The `Table` pairs come in batch 8's two forms: at every `e₀.lowerHeap h` with `hend` of `e₀`, and at a plain `env` through `Env.raise` (`…E`, under `hlo`).

## Decisions

### D1. 210 (`MemoryIfB`): `MemoryB`'s recipe over P5's `MemoryIfF`

- **What.** `miBudget flag addr c vals = preBudget flag c + ccBudget pre0' [counter flag c] vals + 62 + ccBudget pre0' [colRust c 0] vals + pairBudget regs m`, where `pre0' = [constantRust gen, addr]` and `preBudget flag c = 62 + 70 + as1 flag c + 70 + as2 flag c + 47` (col, prod, add, prod, add, constant, in call order). `as1 = asBudget (colRust c 0) (prodRust flag c 1).terms`, `as2 = asBudget (addRust (colRust c 0) (prodRust flag c 1)) (prodRust flag c 0).terms`: the Model values of each `add`'s `self` and `other`, exactly the ones `MemoryIfF` feeds `FormAddG`'s ghost (`ex1`, `ex2`).
  - The run is `MemoryIfF.totalF`'s, with `constant` by `ConstBF`, `col` by `ColBF`, `prod` by `ProdSBF`, both `add`s by `FormAddGB.SpecGB` (the ghost-by-state no-abort `add`), `counted` by `CountedB` with its heap use, sealed as `MemoryB.KPreB`/`KPostB`.
  - The three constant-size `Fits` goals (col, prod, prod, constant) close by `omega` after unfolding `colBudget`/`prodBudget`/`termBudget`, from `hfit'` and the calls' `NEXT` bounds (`hret*_21`, `hret6_19`). Each `add`'s `Fits` is the fourth component of `PreGB`'s witness, given with `X1`/`X2`; its post's `NEXT` bound is projected and retyped to `as1`/`as2` (`N3`, `N5`, defeq through `(0#64).toNat = 0` and structure eta of `⟨f.terms⟩`).
  - `flag` and `c` are substituted by `(regs .x11).toNat`, `(regs .x13).toNat` at the start of each goal, so the budget's atoms match the executor's.
  - `counted`'s `Fits` is `mi_fits`: `NEXT` at the call at most `preBudget` above entry, `chain`'s three stores keep `NEXT` (`chain_get`), `self`'s two capacity words lie above `top` and are kept by the frame (`keepM`), and the call's `x13` is `memory_if`'s `count` (so `cntBudget`'s middle `colRust (x13) 0` is `colRust c 0`).
- **Why.** Same reason as batch 8's D1: a Model budget is constant across memory changes, so no keep lemma at call sites.
- **Claims.** `PreB = PreF ∧ Fits miBudget`; `PostF` unchanged.

### D2. 195 (`BytecodeB`): `BytecodeF`'s three segments, each with the heap left for the calls after it

- **What.** `bcBudget ops = 31 + 47 + (24 (|ops| + 1) + 7) + 2 rsvC (|ops| + 1) + formsB [constant(gpow(opcode))] + formsB ops + tailB ops`, with `tailB ops regs m = 47 + 62 + 62 + ccBudget pre0 [colRust count 1] (sfx opcode ops) + 62 + ccBudget pre0 [colRust count 0] (sfx opcode ops) + pairBudget regs m` (`count = x11`, `opcode = x12` at entry).
  - `at68B` (from instruction 136) takes `NEXT + tailB ≤ heapEnd`; `counted`'s `Fits` is `cnt_fits` (`NEXT` at most `171` higher: the drops keep it, `constant` `47`, two `col`s `62`; `pairBudget` kept, `pair_keep`).
  - `at52B` (from 104) takes `NEXT + 2 rsvC (l+1) + formsB [..] + formsB ops + tailB ≤ heapEnd`. Each `spec_extend`'s `Fits` is `se_fits`, its heap use `se_next`, both through batch 8's `ConcatFormB.rsvB_le` (capacity `l + 1`, count `1` then `l`, room from `Acc`). The header's stores keep `NEXT` (`hdr_next`).
  - `total` (0 to 104): two executor runs as in `BytecodeF.totalF`. New goals: both `alloc`s' and `constant`'s `Fits` (from `bcBudget`, `A19`: the first `alloc`'s `NEXT` at most `31` higher); the size check's failure `384307168202282325 < len + 1` refuted by `len_ok` (`24 (len + 1) ≤ heapEnd < 2^32`, `len = |ops|` from `SliceV`). Neither `alloc`'s null-result path left a goal: the executor closed both itself (I did not trace which fact it used; `AllocPost` gives `NEXT ≤ result`).
  - Callees: `alloc` by `AllocW`, `gpow` by `GpowN` (its total contract with `NEXT` kept, `HoldsT.within` budget `0`: `BoolB1e9.gpowN`), the drop glue by `DropN` (`BoolB1e9.dropVecFormN`, as batch 6's `partialDropFormN`), `constant` by `ConstBF`, `col` by `ColAB` (`ColBF` without its `SelfV`, `colAB_of`, so the executor's hypothesis numbering stays `BytecodeF`'s), `spec_extend` by `SpecExtendFormB` with heap use behind `SEPreSB`/`SEPostSB` (`BytecodeF`'s source-by-length trick), `counted` by `KPostB = (CountedF.PostF ∧ NEXT bound) ∧ PairFootT.Grows`.
- **Why `Grows`.** `BytecodeT.postF` needs `counted`'s footprint (`CountedFootT.PostF = PostT ∧ Grows`). `CountedB`'s post already has `PostT` (in `CountedF.PostF`); only `Grows` is missing. `cntGB_lower` gets it at a lower heap end from `CountedFootT.SpecF` at `e₀` (`HoldsT.of_holds_lower`; precondition raised by `countedPreT_raise`, `sliceFT_raise`). `Grows` reads only `NEXT`, which `lowerHeap` keeps, so the `e₀` form is the lowered one definitionally.
- **Executor notes.** `alloc`'s and `constant`'s `Fits` are sealed (`FitsS`) for the second run; `total` still needs `maxHeartbeats 300000` (see Evidence). The first segment's code-equalities moved one index (`A20`, `G19`) since `AllocW` and `GpowN` add a conjunct.
- **Claims.** `PreB = PreF ∧ Fits bcBudget`; `PostF` unchanged.

## New `Pre` conjuncts: which call-site fact discharges each

`python3 campaign/scripts/sites2.py <name>`; the new conjunct is `Fits` of the budget in each case.

- **210** (`memoryIf`): one site, `flushes_keccak` (`FlushesKeccak` 251). It owes `Fits miBudget`: its terms are the Model values of `flag`, `count`, `address` and `values` at that site (constants of `flushes_keccak`'s frame) and `self`'s capacities. Not discharged (187 not done).
- **195** (`bytecode`): `flushes_arith` 81, `flushes_deref` 160, `flushes_jump` 137, `flushes_keccak` 185, `flushes_set` 77. Each owes `Fits bcBudget`: `opcode` and `count` are immediates there, `ops` the `operands` slice's Model value, plus `self`'s capacities. Not discharged (the builders not done).

## New `Post` conjuncts: which caller uses each

No new functional post. `memoryIfW`, `bytecodeW` (and their `E` forms) add `NEXT' ≤ NEXT + budget`, for the `flushes_*` builders.

Inside the batch: `BoolB1e8.countedW` is used by `memoryIfB` and (through `cntGB_lower`) by `bytecodeB`; `BoolB1e8.specExtendFormW` by `bytecodeB`; `BoolB1e5.formAddW` (through `FormAddGB.specGB_of`) by `memoryIfB`.

## Evidence

```
campaign/scripts/lean-slot.sh --timeout 3600 lake build Rv64mc.Proof.Layout.MemoryIfB Rv64mc.Proof.Layout.BytecodeB Rv64mc.Table.BoolB1e9
-> rc=0, Build completed successfully (6368 jobs).
```

- Each commit was preceded by a build of its modules with exit 0 (`MemoryIfB` + `BoolB1e9` before `c2ac15f73`; all three before `8172be53d`).
- Warnings: 4 in the log, all the existing `Proof/Field/Reverse.lean` and `ESumBlockT.lean` module-system notes; none from the new modules.
- `lean-check.sh` times, no message: `MemoryIfB` 9.8 s, 4.2 GB; `BytecodeB` 15.3 s, 4.6 GB.
- **Heartbeats.** `BytecodeB.total` has `set_option maxHeartbeats 300000` with a one-line reason. Measured: at the default 200000 it fails with `(deterministic) timeout at whnf`; at 300000 it passes. Bisection: the first executor run passes alone; the second (54 to 104) pushes the declaration over. Sealing the `Fits` conjuncts (`FitsS`) and hiding `hcnt`/`hse` did not bring it under 200000. Splitting the second run into its own lemma (as `at52B`) would remove the option; not done for time.
- `grep -n "sorry\|admit\|native_decide\|bv_decide\|implemented_by\|^axiom\|trace_state\|—\|–"` over the three new files is empty. No line exceeds 120 characters (Python `len`).
- Docs: `README.md` (`Proof/` bullet: `MemoryIfB`, `BytecodeB`; `Table/` list: `BoolB1e9`); `notes/total-status.md` "No-abort contracts" rows 12 (210) and 13 (195).
- `git status` clean.

## Not done

- **189 `flushes_set`, 191 `flushes_jump`, 190 `flushes_deref`, 188 `flushes_arith`, 187 `flushes_keccak`.** Not started: budget spent on 210 and 195. All their callees now have no-abort contracts with heap use (`memoryColsW`, `memoryW`, `memoryIfW`, `bytecodeW`, and batch 8's). Each builder's budget is the sum of its callees' at their calls, over the Model values its frame holds (immediates for `opcode`/`count`/`flag`). P5's functional proofs of these builders: I did not check whether they have landed; each `…B` would follow `MemoryB`'s recipe over them, as here.
- **`total`'s heartbeat option** (see Evidence).

## Where to look hardest

1. `BytecodeB.cntGB_lower`: the `Grows` from `CountedFootT.SpecF e₀` used at `e₀.lowerHeap h` (the `hq'.2` projection relies on `Grows` being definitionally the same at both ends), and `countedPreT_raise`'s seven conjuncts.
2. `BytecodeB.at52B`'s budget threading: the first `spec_extend` charged `rsvC (l+1)` from the header state (`hn0`), the second from `m1`, and `at68B`'s `tailB` hypothesis from `N1`, `N2`.
3. `BytecodeB.total`'s `len_ok` refutation and `A19` (the first `alloc`'s bound simplified: `allocBudget` of `x10 = 24`).
4. `MemoryIfB.total`'s `N3`/`N5` retyping to `as1`/`as2` (`(0#64).toNat`, `(1#64).toNat`, structure eta), and `mi_fits`' `r13` (counted's `x13` is `memory_if`'s `count`).
5. `ColAB`: `ColBF` with its `SelfV` dropped, chosen to keep `BytecodeF`'s hypothesis indices; check the projection in `colAB_of`.
