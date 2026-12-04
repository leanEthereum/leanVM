# Review: `build_layout`'s cuts and part goals (wave L5, b31e81ee4b)

Scope: `Rv64mcFaithful/ProofF/Layout/BuildLayout/Cut.lean`, `Parts.lean`, the map's cut plan, `wl5-defence.md`, the twin `contract-fuzz/cut_build_layout.py` with its logs and the liveness files. `lake build Rv64mcFaithful.ProofF.Layout.BuildLayout.Parts` rebuilt through `lean-slot.sh`: rc 0.

**Verdict: accept after fixes.** Two blocking findings, both cheap to fix and neither touching the charges or `budget`: one conjunct that cannot be proved from a frozen callee contract (B1), and one missing fact the caller needs (B2). The budget discipline holds: every row I checked can be derived from what the cuts state.

## Blocking

### B1. `OF` and `FR` pin `stack_offsets`' capacity, and no contract gives it

`OF` and `FR` state `r .x9 = BitVec.ofNat 64 nbk` and `BufW 8 (…) M (M.getMem (sl sp 0xc8)) nbk (stackOffsetsRust …).1 bS`, so the offsets' `Vec<u64>` would have capacity exactly `nbk`. The code loads `s1` from the result slot's capacity word (`ld s1, 0x160(sp)`, just after the `stack_offsets` call at 998, on the path to 1020). The capacity it finds there is whatever `stack_offsets` wrote. The frozen post `StackOffsetsPost` gives only `U64VecAtH m' a0 (stackOffsetsRust ns).1 bufs`, that is `PVecAtH`, then `VecAtH`, which is `∃ cap, … xs.length ≤ cap …`. The capacity is existential, so `GSO`'s hand-over into `OF 0` cannot prove `r .x9 = nbk` or the `BufW` at capacity `nbk`.

- **Counterexample:** an implementation of `stack_offsets` that returns capacity `nbk + 1` meets `StackOffsetsC`. Under it, `OF 0`'s conjuncts are false, yet every premise of `GSO` holds.
- **Why the twin missed it:** the real `vec![0; n]` has capacity `n`, so the conjunct holds on every run. Fuzzing runs cannot catch a gap in what the contract lets the proof derive.
- **Fix (cut side, preferred):** in `OF` and `FR`, replace the two conjuncts with `∃ cs, nbk ≤ cs ∧ r .x9 = BitVec.ofNat 64 cs ∧ BufW 8 (…) M (M.getMem (sl sp 0xc8)) cs (…) bS`. The capacity is read in one place only, `GFR`'s free of this buffer, and that free needs `alignSize (8 cs) = b.size`, which `BufH` gives for any `cs`. Charges are unaffected: `cSO` charges `stackOffsetsP nbk`, the callee's peak and drift, whatever `cs` is.
- **Alternative:** amend `StackOffsetsPost` to pin `cap = ns.length`. That reopens a frozen contract and its owner's proof.

### B2. The `Err` code word at `sret + 8` is stated nowhere: `CEg`, `CR` and the frozen `BuildLayoutPost` all leave it out

On the guards' `Err` path, label 162 sets `a1 = 0xf`, or label 34 sets `a1 = 1` (the `log2_strict` failure), and label 165 stores `a1` at `sret + 8`. `walk` forwards that word unchanged:

- `Walk.lean` label 216 loads `sp + 0x420`, which is `build_layout`'s slot `+ 8`.
- Label 219 tests the tag and branches to 323.
- Labels 323 and 324 store the tag and that word into `walk`'s own result.

Every other `Err`-producing contract in the campaign states `ErrWordOk` at `Err.f0`: `SumcheckC`, `MerkleC`, `Whir` and `Transcript`'s. That word is what `ErrWordOk.ne_ok` needs to show that a forwarded discriminant is not `Result<(), VerifierError>`'s `Ok` niche, which SafeVerdict depends on. With `BuildLayoutPost` as it stands, `walk`'s `Err` arm cannot show its payload is a `VerifierError` variant on the `build_layout` path.

The liveness dead map shows the gap was known and left as is: `163 x11 the guards' Err code …; BuildLayoutPost's Err disjunct pins only the tag`.

- **Fix:**
  1. Add `(r .x11).toNat < errVariants` to `CEg`; the value is `1` or `15`, against `errVariants = 31`.
  2. Add `ErrWordOk M (R0 .x10 + 8#64)` to `CR`'s `Err` disjunct.
  3. Amend `BuildLayoutPost`'s `Err` arm to `… ∧ ErrWordOk m' (regs .x10 + 8)`. `walk` has no proof on this branch, so no caller breaks. This contract change needs the lead's sign-off.
  4. Drop the dead-map entry and add `CR.Err.word` to the twin.

  The freeze is the cheapest moment to do this; after it, `GErr`, `GRet` and the contract would all have to be reopened.

## Budget sufficiency (section 6), checked rows

The rule is: `galloc_none_not_room`, or the callee's `HeapStop`, applied at `τ' = τ + D + e`, then `not_room_mono` with `e + a ≤ c`. It is sound. Its only heap premise is `GhostOk` together with `g.list.hi ≤ τ'`. `galloc_hi` (`ProofF/Auto/Site.lean:160`) gives `g'.list.hi ≤ τ' + alignSize s` whether the block is carved from a freed hole or from the tail. After a callee, the top is bounded through the live blocks' stops (`hi_le_new`, `hi_post`), not through a post on `hi`, so frees not being credited only adds slack. I accept the defence's argument that the `τ + D + e` rule survives reuse of a freed hole.

| row | derivation from stated facts | ok |
| --- | --- | --- |
| 724 push reserve (`GOT`) | header `0x118 = vcap push t` (`OT.Vecs`); `a1 = sp+0xb8 = (blk rows t).1.length = lenU t` (`OT`, `blk_length`, `Fix` rows = 6); `n` = the table's push `Vec`'s len through `Tl`/`TableAtH`; old block = `BufH`'s, as `GrowArgs`'s `oldBlocks` needs; `e = 0`; `rsvC … = cOT t` by definition | yes |
| 737 pull reserve (`GUT`, last term) | `0x130 = vcap pull t` (`TLp.Vecs`); `0x140` stated; `e = cT q` (the monomial clone precedes it); `cB false t j` is exactly that `rsvC`; exit `LF` capacity via `vcap_succ` | yes |
| 747 count reserve (`GLT`) | `0x148 = vcap count t`; `0x158` stated; `n` = see the 747 section below; `e = cT q` | yes, with the link |
| 855 kappas reserve (`GKT`) | `0x1c0 = capAfter 5 5 (take t widths)`; `s6 = (kapE … t).length = 5 + Σ` (`kap_length`); `n = w` from `TABLE_WIDTHS` (`KT`'s `r .x9` table, `tab_facts`); `e = alignSize (8w)` (the `vec![h; w]` precedes it); sum `= cKT t` | yes |
| 958 index-list reserve (`GFP`/`GFS`) | `0x1c0 = pcap len`, `s9 = len`; called only when `len = pcap len`; `cIx` is exactly that; `pcap_succ` for the exit cap; the first block is `alignSize 32` = `BufH 8·4` | yes |
| 1364 placements reserve (`GPL`) | `0x160 = pcap c`, `0x170 = c`; the first block is the 96-byte `__rust_alloc` = `BufH 24·4` | yes |
| 188 `tables` (`GCH`) | `CH.Hd`'s `HeapAt` gives `HeapPre` at `τ + D`; `TablesC` stop `¬ Room (τ + D) tablesP = ¬ Room τ (D + tablesP)`; post block stops `≤ τ + D + tablesP`, so the top is too (`hi_le_new`); `TablesPre` is `own = []` plus the slot on the frame | yes |
| 761 (`GKS`), 909 (`GKD`), 970 (`GBI`) | `e = 0`, request `40`, `32` and `8 nbk` (`BI` `r .x25 = nbk`, `counts_pos`); charges equal; hole choice irrelevant | yes |
| 998 `stack_offsets` (`GSO`) | `SO` `r .x25 = nbk` is `a2`; `bks` has length `nbk`, so the peak is `stackOffsetsP nbk`; `e = 0` | yes |
| 1198 `__rust_alloc` (`GFR`) | `RustAllocStop` is `galloc … = none`, closed by `galloc_none_not_room`; `e = 0` (only frees before); `alignSize 96 = cFR` | yes |

I also spot-checked rows 91 (`a4 = 6` from `Fx.pre`), 1038 (`e = stackOffsetsP nbk`, the drift) and 813/831 against the template. The composition `total_of_parts` really does discharge every `Stops` it asks for from `budget`, including the deliberately loose `D + cT + cB` of `GUT`/`GLT` and `GFP`'s `Stops V (D + 0)` at `c = 158`.

## The label-747 open link

Enough as described, with one wording correction (N2). `d_c96_da3654e1_words L` holds six `(pointer, length)` pairs:

- The pointers are written syntactically as `L.d_….hi + L.d_….lo`, the same addresses `Fx.dC0` to `dC5` are stated at.
- The lengths are `4, 4, 2, 4, 4, 27`.

The data lists are `[9..12]`, `[5, 6]`, `[10..13]`, `[8..11]` and `[0x41..0x5b]`. `countColumnsRust` is `[ArithCol.counts, ArithCol.counts, SetCol.counts, DerefCol.counts, JumpCol.counts, keccakCountsRust]`, all closed lists (`keccakCountsRust = (range 27).map (0x41 + ·)`), so each entry is a small `decide`.

`TableAtH` carries `opcode`, which is all the part needs from `TablesC` to select the entry. Count columns are a Model function of `opcode` (`TableRust.countColumns`), so no `LayoutAtH` or `CR` conjunct needs them stored, and nothing is left uncovered. No new `env` hypothesis is needed.

## Non-blocking

- **N1. The `Err` path is under-fuzzed.** Over all `shape`/`stop` logs, `CEg` holds 2 times, from the `lm` guard and the `rows` guard. Not hit:
  - the `log2_strict` failure (label 34, code `1`);
  - the `len` guards at 33 and 53.

  `perturb`'s `which == 'len'` arm exists but drew no hit. Seed more `ok = False` runs, and add the `+8` word check from B2.
- **N2. The 747 link cannot be "one closed `decide`" over `d_c96_da3654e1_words L`**, because that list depends on `L`. The proof is a six-way case split on `opcode < 6`. Each case rewrites the pair through `Fx.dCC` to an `L`-address, reads the slice through the matching `Fx.dC*` hypothesis, and closes `(words.map toNat) = countColumnsRust.getD o []` by `decide`. Suggest stating it now as a named lemma in `Parts.lean` (for example `countCols_data`) so its form is frozen with the cuts.
- **N3. Part obligations that rest on a not-yet-proved Model bound.** Decision 1 closes the placements' `Err` exits (1192, 1339, 1353, niche 1385) with `stackRust_spec`. That lemma needs every kappa `≤ 40`, a `columnKappasRust` bound under `Guards`:
  - `lm` and `lb` are at most 30;
  - each height is at most 30;
  - `logSteps + slotBits` is at most about 34.

  The lemma is true but not in `Parts.lean`. Prove it early, since `GFR`, `GPL` and `GCW` all depend on it.
- **N4. Twin fidelity is good.** Every Lean conjunct I sampled has a matching check, with the same slots, registers, `BufW` capacities and `pls`. The eight mutations each fail at the conjuncts they break.
  - `Tl.tables` and `Base.frame` run only on "deep" visits (every `DEEP`-th, plus `CR`/`CW`/`CEg`). That is acceptable.
  - The twin cannot test derivability from contracts, as B1 shows. Future cut reviews should audit every conjunct about a callee's output against that callee's post, not against runs.
- **N5. `stackLog` has no upper bound from `some l`** (defence section 3). Agreed that `walk`'s own `require` covers it. Make sure `walk`'s cut plan puts every shift by `stackLog` after that check.
- **N6.** Defence section 4 lists `deallocate`'s contract as "80 ≤ need". `Callees.dealloc` asks for `0x240 + n ≤ need`, which is consistent; this is just a note for whoever writes the image theorem's `need`.
