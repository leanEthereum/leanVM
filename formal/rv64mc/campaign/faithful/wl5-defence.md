# Wave L5 defence: the cut of `verifier::layout::build_layout`

For the reviewer of `Rv64mcFaithful/ProofF/Layout/BuildLayout/Cut.lean` and `Parts.lean`, the map's section "The cut plan" (`maps/build_layout.md`), the twin `contract-fuzz/cut_build_layout.py` and the liveness `contract-fuzz/liveness/build_layout_cuts.txt`. The parts are not proved; this is the cut that goes to review and freeze. Both Lean files build with no `sorry`; `budget` and `total_of_parts` are proved and pinned to `[propext, Classical.choice, Quot.sound]`.

## 1. Decisions and reasons

1. **No cut on the `Err` exits past the guards** (the map's `EC0`, `EC1` are dropped). From `KD` the kappas are `columnKappasRust …` (each at most 36), from `FR` the offsets `stackRust`'s output; `stackRust_spec` (kappas at most 40) then gives every own-block column and `QKECCAK` an offset, so the exits at 1192, 1339, 1353 and the niche at 1385 are contradictions inside `GFR` and `GPL`. Cost: the `Err` tail 1211 to 1300 has no cut and no part; it is covered only by `fuzz_build_layout.py`'s mode `errpast` (off the Model, so outside any proof obligation). Claimed invariant: no state of any cut reaches 1211 to 1300.
2. **The form and term loops have no state at `k = nf`, `q = nt`.** The listing leaves both loops from their bodies (333, 372; 488, 527), so the heads 334, 373, 489, 528 are reached only below the bound. A first version had `UC` at `k ≤ nf` and `UT` at `q ≤ nt` with separate block-writing goals `GUB`, `GLB`; the twin's `path` check failed at once (the run never came back to 373 after the last term). Now `GUT`/`GLT`'s last-term case carries the form's header, the flush's block and the next vector's `reserve`, and `GUB`/`GLB` are gone.
3. **No empty forms or flushes.** `counts_pos` (`decide +kernel`) states every flush has a form and every form a term, for both sides of every table; `GUC`/`GLC` therefore have the one successor `UT`/`LT 0`, and the empty-form arms (398, 553) are decided away in the liveness. A part that meets those arms closes them with `counts_pos`.
4. **Charges are exact, not padded**, except `tablesP` and `stackOffsetsP` (the callees' frozen peaks). `rsvC` is `DoReserveSpecT`'s new capacity; `vcap`, `capAfter`, `pcap` are the capacities the code's `reserve`/`grow_one` chains reach, pinned in the cuts so each charge is a closed `Nat`. `pcap` is `pcapF 16` (fuel) rather than a well-founded recursion so that `budget` reduces in the kernel.
5. **`Stops` at an upper bound where a part has several exits.** `GUT`/`GLT` take `Stops V (D + cT + cB)` though only the last term of the last form spends `cB`: `¬ Room` at the larger bound is implied, the composition has the budget for it (the form loop's bound always carries `+ cB`), and it keeps the goal free of `if`.
6. **`D` is the composition's, and the twin checks it so.** The twin derives each cut's `D` from the charges along the path, not from what the run spent; `charge` checks the run against the part's own charge, `HeapAt.stop`/`HeapAt.hi` against the composed `D`.
7. **Small inner loops stay inside parts**: the rows' check (46 to 50, `GE0`) and `vec![h; w]`'s fill (864 to 866, `GKT`), each with its invariant in the map.
8. **Frame slots**: `lay = ⟨0x240, 0x20, 0x1d8, Km, True⟩`. `Km` is the 13 saves, `sret` at `0x18`, the bytecode's address at `0x10` and the heights' size `0x30` at `0x8` (stored by label 83; the first cut after is `HH` at 127). `CEg` states only the saves (it is before 83).

## 2. Evidence

- Build (from `formal/rv64mc`): `LEAN_SLOT_NOSCOPE=1 LEAN_SLOTS=12 LEAN_SLOT_MIN_FREE=40 campaign/scripts/lean-slot.sh --timeout 3000 lake build Rv64mcFaithful.ProofF.Layout.BuildLayout.Parts`, rc 0 (Cut and Parts built; `#guard_msgs` pins the axioms of `budget`, `total_of_parts` and of the Model facts of section 6, which use only `propext`, `Classical.choice` and `Quot.sound`, or fewer).
- Liveness: `liveness/build_layout_cuts.txt`: gaps 0 with `build_layout_cuts.args`, the dead map `build_layout_cuts.dead` (one entry) and the decided branches listed in the map, each a cut fact or a Model fact; the mutation (no `OT`'s `r .x10`, no `CW`'s `r .x23`) shows exactly those two gaps, rc 1.
- Twin (`contract-fuzz/run_cut_build_layout.sh`; it leaves out the truncated `-trunc` fixtures, which halt before `build_layout`): `modes` runs capture 1801 to 1806, shape 1811 to 1816 and stop 1821 to 1826, each mode over the 24 fixtures that reach `build_layout`, four per seed. All 18 logs reach `build_layout` on every fixture (`0 never reach build_layout`) and show 0 failures, with `conjuncts failed: none`; `Fx.dCC.countColumnsRust` held at all 72 entries. The random `stop` mode halted inside `build_layout` 9 times, in `CH->OT` (4), `LC->LT` (2), `UC->UT` and `CC->CC`, with `Stops` holding each time; the `aim` runs below cover every site. Mutations on seed 1831 (heap, model, frame, saved, sret, cap, charge, regs): each fails at the conjunct it breaks.
- Aimed stops (`aim`, seeds 1841 to 1868, one site per seed, three fixtures each, `run_cut_build_layout_aim_<seed>.log`): 0 failures. A probe of the same run records every allocation `build_layout` makes, by the label of the call that serves it. The heap's last hole is then cut to end just below the site's first allocation above the high-water mark (8 bytes below its end; where that leaves the allocation before it a remainder the allocator cannot keep, at its start). The run must then halt at that site with `Stops` holding for the part's next cut, and with every cut before it holding. Section 6's "aimed" table gives the result per site. The entry check `Fx.dCC.countColumnsRust` (section 6's open link) runs there too.

## 3. Shift caps (the lead's question)

- **Inside `build_layout`** every shift is by a constant except `(slot as u64) << kappa` at label 1355, which the instruction masks with `& 0x3f`, as `placementRust`'s `kc.1 % 64`: no unguarded variable shift. `log2_ceil` is a bit smear plus popcount, `log2_strict` a de Bruijn lookup (`d_c69_18e75470`); the products by widths are guarded by 806/824 and the kappas' count by `s6 >> 59` (999).
- **`BuildLayoutPost` pins values, not caps**: its `Ok` disjunct is `buildLayoutRust … = some l ∧ LayoutAtH m' a0 l a1 bs`. Every cap a caller needs must come from `buildLayoutRust … = some l` and Model lemmas, which is how `Walk.lean` does it (`buildLayoutRust_bounds` gives `LayoutBounds`: `logMemory ∈ [1, 30]`, `logBytecode ≤ 30`, every block's `logRows ≤ 30`, counts ≤ 1024, six heights).
- **Not in `LayoutBounds` but derivable**: `keccak.logSteps ≤ 30` and every `tableLogHeights` entry ≤ 30 (`tableLogHeights_le` with the guard on rows, as inside `buildLayoutRust_bounds`; `keccak = keccakShapeOf heights`); every placement's `variableCount ≤ stackLog` (`placements_le_stackLog`, `Rv64mc/Model/Complete/Invariant.lean`); `keccak.depth = 12` (`buildLayoutRust_depth`).
- **Not derivable from `some l`**: an upper bound on `stackLog` (it is `max 16 (log2_ceil total)`, at most 43 under the guards: 94 blocks of at most `2^36` words). The walk does not need one from `build_layout`: it checks `16 ≤ stackLog ≤ 30` itself (`TM.require`, `Walk.lean` line 43), so any unguarded shift by `stackLog` downstream must sit after that require.

## 4. Callees and their image contracts

Every callee reached from a cut has a proved image theorem: `allocate_first_fit`, `__rust_alloc`, `deallocate` (80 ≤ need), `do_reserve_and_handle`, `memcpy`, `memset`, `tables` (`Layout.Tables.total_image`, with its data hypotheses), `stack_offsets` (80 ≤ need), `halt`. `panic_bounds_check` has none; its seven sites are excluded by cut facts (`Tl`'s opcodes, the rows' length, the index list's entries `< 158`, `kappas.len ≥ 5`). `capacity_overflow` has an image theorem but is excluded too. The drops of `Vec<BusBlock>` and `Vec<Vec<Form>>` are only on the dead `Err` tail.

## 5. Open points for the reviewer

- `Callees` asks each frozen contract at a need `n` with `0x240 + n ≤ need`; the parts must still show each call site's `sp` window (`Frame.Ctx`'s `stk`).
- `GE0` closes the guards on the Model with `log2StrictRust` and `Guards`; `Fix` carries `Guards` to every later cut, which is where the placements' exits are closed.
- The tables' `VecAtH` at `0x100` is credited to the liveness through `--span TableAtH:3` (the tool reads the predicate before the state, here the element predicate); the three words are `VecAtH`'s header.

## 6. Stops and allocation sites, row by row

Labels are `At` labels (call at label `N` is the instruction after `Llabel N`, at `0x80025518 + 4 (N + 1)`); the list is every `Lcall` of the template `Rv64mc/GenF/Tmpl/Verifier/Layout/BuildLayout.lean` and every branch into `halt`'s block (1073), `capacity_overflow`'s (1001) and the seven `panic_bounds_check` blocks. "Cut.X" names a conjunct of cut `X` by what it states; "Parts.n" a proved lemma of `Parts.lean`.

**How a row is discharged.** Let `e` be the `alignSize` sum of the part's allocations (and callees' drifts) before the site, `a` the site's own request, `c` the part's charge (`Stops V (D + c)` in its goal; the exit cut sits at `D + c`).

- *Allocation fails* (`allocate_first_fit` returns null: the 18 branches 93, 307, 349, 385, 462, 504, 540, 614, 628, 647, 661, 678, 763, 815, 834, 911, 972, 1040 into 1073, `halt` at 1074 with `a0 = 2`; or `__rust_alloc`'s `RustAllocStop`): `galloc_none_not_room` (`ProofF/Heap/Step.lean`) at `τ' = τ + D + e` gives `¬ Room τ (D + e + a)` from `GhostOk` (the cut's `Hd.BaseG.heap`, `HeapAt.AllocAt`) and `hi ≤ τ + D + e` (the cut's `HeapAt` `g.list.hi ≤ τ + D`, raised by at most each earlier allocation's `alignSize`, `galloc_some`); then `not_room_mono` with **`e + a ≤ c`**.
- *A `reserve` fails* (`GrowStop`: `HeapStop` at `alignSize (sz * nc)`, `nc = max (max (2 cap) (len + n)) 4`, or `GrowOvf`, closed by `not_room_of_ovf`): the same at `τ' = τ + D + e`, with **`e + rsvC sz cap len n ≤ c`**, which needs the header's `cap`, `len` (`a1`) and `n` (`a2`) as the cut states them. The call is skipped when `n ≤ cap - len`, where `rsvC` is 0.
- *A callee stops* (`tables`, `stack_offsets`): its `HeapStop` at its peak above `τ + D + e`: **`e + peak ≤ c`**.
- *The exit cut's `HeapAt` at `D + c`*: every block allocated ends at most `hi + a`, so **`e_total ≤ c`** (frees only lower `hi`; `deallocate`'s stop is ruled out by `deallocStop_false` at a block of the cut's `B`).
- Every register a row reads that its cut does not state is computed inside the part from stated facts: the liveness `--cuts` run has 0 gaps (no register or slot is read before the part writes it unless the cut states it).

| site | part | request | inequality | facts that give it |
| --- | --- | --- | --- | --- |
| 91 `allocate_first_fit` | `GE0` | `a3 = s1 = 8 min(a4, 6)` | `alignSize 48 ≤ cE0` (equal) | `Fx.pre` (`BuildLayoutPre`: `a4 = rows.length = 6`); `Ok.pre`'s `HeapPre` (`hi ≤ τ`, `D = 0`) |
| 188 `tables` | `GCH` | peak `tablesP` | `tablesP ≤ tablesP`; exit `OT 0` at `D + tablesP` by `TablesC`'s drift | `CH.Hd` (`HeapAt`); `Callees.tables` |
| 724 `do_reserve` (push) | `GOT` | `sz 48`, header `0x118`, `len = sp+0xb8`, `n = s0` | `rsvC 48 (vcap push t) (lenU t) (nfl false t) ≤ cOT t` (equal) | `OT.Vecs` (`0x118 = vcap push t`); `OT` `0xb8 = (blk rows t).1.length`; `Parts.blk_length` with `Fix`'s `rows.length = 6` (`= lenU t`); `n` read through `OT.Tl` (`tablesRust`) at `tP t + 0x20`'s length |
| 305 / 460 `allocate_first_fit` | `GUF` / `GLF` | `24 nf` | `alignSize (24 nf) = cF sd t j` | `UF` / `LF` `r .x8 = (fls sd t).length`; `counts_pos` (`nf > 0`, so `bufCost` is `alignSize`) |
| 347 / 502 `allocate_first_fit` | `GUC` / `GLC` | `40 nt` | `= cC sd t j k` | `UC` `r .x19 = fmP …` / `LC` `r .x9 = fmP …`, the form's terms read through `Tl`; `counts_pos` |
| 383 / 538 `allocate_first_fit` | `GUT` / `GLT` | `8 |mono q|` | `≤ cT sd t j k q` (`e = 0`) | `UT` `r .x18 = tmP …` / `LT` `r .x23 = tmP …` through `Tl` |
| 737 `do_reserve` (pull, last push term) | `GUT` | `sz 48`, header `0x130`, `len = sp+0x140`, `n = s0` | `cT q + rsvC 48 (vcap pull t) (lenL t) (nfl true t) ≤ cT q + cB false t j` (equal at `j + 1 = nfl false t`) | `UT.TLp.Vecs` (`0x130 = vcap pull t`); `UT` `0x140 = (blk rows t).2.1.length`; `Parts.blk_length`; `n` through `Tl` at `tP t + 0x38` |
| 747 `do_reserve` (count, last pull term) | `GLT` | `sz 48`, header `0x148`, `len = sp+0x158`, `n = s8` | `cT q + rsvC 48 (vcap count t) (lenC t) (ncc t) ≤ cT q + cB true t j` | `LT.TLp.Vecs` (`0x148`); `LT` `0x158 = (blk rows t).2.2.length`; `Parts.blk_length`; `n` from the per-opcode `COUNT_COLUMNS` (`Fx.dCC`, `dC0`, `dC2` to `dC5`) at `(tab t).opcode < 6` (`Parts.tab_facts`) |
| block writes after the reserves | `GUT`, `GLT`, `GCC` | none | `lenU t + j < vcap push (t + 1)`, `lenL t + j < vcap pull (t + 1)`, `lenC t + c < vcap count (t + 1)`; the exit cuts' capacities `vcap … (t + 1) = rsvCap …` | `Parts.vcap_ge`, `Parts.take_succ_tab` (`lenU (t + 1) = lenU t + nfl false t`), `Parts.vcap_succ`; `j < nfl`, `c < ncc` from the cuts' first conjuncts |
| 612, 626, 645, 659, 676 `allocate_first_fit` | `GCC` | `8, 40, 24, 40, 8` (the last `8 * 1`, `col(l, 0)`'s monomial) | running sums `≤ cCC`, total `= cCC` | constants in the code; `CC` `r .x9` (the column `l`) |
| 761 `allocate_first_fit` | `GKS` | `40` | `= cKS` | constant |
| 806, 824 into 1001 (`capacity_overflow`) | `GKT` | none | `8 w ≤ 0x7ffffffffffffff8` (branch not taken) | `KT` `r .x18 = 0x7ffffffffffffff8`; `KT` `TABLE_WIDTHS` at `r .x9`; `Parts.tab_facts` (`w = (tab t).width ≤ 92`) |
| 813 or 831 `allocate_first_fit` (one of the two, by `height = 0` at 805) | `GKT` | `8 w` | `alignSize (8 w) ≤ cKT t` (`e = 0`) | as the previous row; the opcode through `Tl` at `KT` `r .x10 = tP t` (at `w = 0`, 807/825, nothing is allocated and the charge is an upper bound) |
| 855 `do_reserve` (kappas) | `GKT` | `sz 8`, header `0x1c0`, `len = s6`, `n = s7 = w` | `alignSize (8 w) + rsvC 8 (capAfter 5 5 …) (5 + Σ widths) w ≤ cKT t` (equal); exit `KT (t + 1)`'s capacity `capAfter 5 5 (take (t + 1))` | `KT` `0x1c0 = capAfter 5 5 …`; `KT` `r .x22 = (kapE … t).length`; `Parts.kap_length`; `Parts.capAfter_append`, `Parts.take_succ_tab`, `Parts.capAfter_ge` (the `w` writes fit) |
| 909 `allocate_first_fit` | `GKD` | `32` | `= cKD` | constant |
| 958 `do_reserve` (index list) | `GFP`, `GFS` | `sz 8`, header `0x1c0`, `len = s9`, `n = 1` | `alignSize (8 max (max (2 pcap len) (len + 1)) 4) = cIx c`, called only when `len = pcap len`; `GFP` charges it for `c < 66` (`cFP`), `GFS` for the rest; exit cap `pcap (len + 1)` | `FP` / `FS` `0x1c0 = pcap len`, `r .x25 = len`, `r .x9 = c`; `Parts.pcap_succ` (`len ≤ pcap len`, the doubling); `Parts.ownCol_lt` (every `c < 66` pushes) |
| 970 `allocate_first_fit` | `GBI` | `8 nbk` | `= cBI` | `BI` `r .x25 = nbk`; `counts_pos` (`nbk > 0`) |
| 998 `stack_offsets` | `GSO` | peak `stackOffsetsP nbk` | `stackOffsetsP nbk ≤ cSO` | `SO` `r .x25 = nbk` (its `a2`); `Callees.stackOffsets` |
| 1000 into 1001 (`capacity_overflow`) | `GSO` | none | `s6 >> 59 = 0` (branch taken to 1020) | `Post1` `r .x22 = (kapE … 6).length`; `Parts.kap_length_six` (`158`) |
| 1038 `allocate_first_fit` | `GSO` | `16 s6 = 16 · 158` | `stackOffsetsP nbk + alignSize (16 · 158) = cSO` | as the previous row; `e = stackOffsetsP nbk` (`StackOffsetsC`'s drift) |
| 1017 `stack_offsets`, 1019 into 1001 | none | | dead: 1005 to 1019 is entered only from 1004 at `s6 = 0` | `KD` `r .x22 = (kapE … 6).length`; `Parts.kap_length_six` |
| 1198 `__rust_alloc` | `GFR` | `96`, align 8 | `alignSize 96 = cFR` (`e = 0`: only frees before) | constants; `FR`'s `HeapAt` |
| 1364 `do_reserve` (placements) | `GPL` | `sz 24`, header `0x160`, `len = a1 = c`, `n = 1` | `alignSize (24 max (max (2 pcap c) (c + 1)) 4) = cPL c`, called only when `c = pcap c`; exit cap `pcap (c + 1)` | `PL` `0x160 = pcap c`, `0x170 = c`, `c < 158`; `Parts.pcap_succ` |
| 561 into 1410 (`panic_bounds_check`) | `GCC` | none | `(tab t).opcode < 6` | `TLp`'s `Tl`; `Parts.tab_facts` |
| 752 into 1430 | `GKS` | none | `5 < sp+0x40 = 6` | `CX`'s `Tl` (`0x40 = 6`) |
| 797 into 1425 | `GKT` | none | `(tab t).opcode < sp+0x40 = 6` | `Post0`'s `Tl`; `Parts.tab_facts` |
| 984 into 1415, 1060 into 1420 | `GBK`, `GOF` | none | `idx < s6 = 158`, `idx ∈ stackedBlocksRust 158` | `BK` / `OF` the index list `BufW … (stackedBlocksRust 158)`; `Post1` `r .x22`; `Parts.kap_length_six`, `Parts.tab_facts` (`c ∈ stackedBlocksRust 158 → c < 158`) |
| 1337 into 1436, 1351 into 1442 | `GPL` | none | `c < 158`, `4 < 158` | `PL` `c < 158`, `r .x5 = 4`; `Pl0` `r .x22 = 158` |

No row needs a fact the cuts do not state. Several rows needed Model facts that `Parts.lean` did not prove; they are now proved there (with axiom pins): `kap_length`, `kap_length_six`, `blk_length`, `capAfter_ge`, `capAfter_append`, `take_succ_tab`, `vcap_succ`, `vcap_ge`, `pcap_succ`, `ownCol_lt`, `tab_facts`.

**Open link, owed by the part proof (`GLT`, the count reserve at 747, and `GCC`'s column reads).** The count `n = s8` and the columns come from the per-opcode `COUNT_COLUMNS` table in static data, not from the `Table` in the heap: `TableAtH` has no count columns, so `TablesC`'s exact post cannot give them. It gives only the opcode word, which selects the entry. `Model.TableRust.countColumns t` is by definition `countColumnsRust.getD t.opcode []`. What the part needs:

- the env data hypotheses, which `Fx` already states: `dCC` (the 96-byte table of six `(pointer, length)` pairs, with lengths `4, 4, 2, 4, 4, 27`) and `dC0`, `dC2`, `dC3`, `dC4`, `dC5` (the five slices; opcodes 0 and 1 share `d_c32_26fb1651`);
- the opcode from `Tl` (`TablesC`'s exact post), with `tab_facts` (`opcode < 6`);
- one closed fact, not yet proved: the slices' words, read through `d_c96_da3654e1_words`' pairs, equal `countColumnsRust` entry by entry. It is a `decide` over the GenF data lists and `countColumnsRust`. No new hypothesis on `env` is needed.

The twin's `charge` check compares the run's count `reserve` with `cB true t j` on every run that reaches it, `Fx.data` checks the data objects `Fx` names at every entry, and `Fx.dCC.countColumnsRust` checks this closed fact at every entry.

### Aimed stops, by site

From the `aim` logs, each line `site N: … Stops held, every cut before it held`. The part is the one between the last cut and the halt; `X.k` is the cut's first index.

| site | stopped | part(s) |
| --- | --- | --- |
| 91 `allocate_first_fit` | 3 of 3 | `E0->HH` |
| 188 `tables` (its first allocation above the mark) | 3 of 3 | `CH->OT` |
| 305, 347, 383 | 3 of 3 each | `UF.0->UC`, `UC.0->UT`, `UT.0->UC` |
| 460, 502, 538 | 3 of 3 each | `LF.0->LC`, `LC.0->LT`, `LT.0->LC` |
| 612, 626, 645, 659, 676 | 3 of 3 each | `CC.0->CC` (645: `CC.5->CC`) |
| 813 | 3 of 3 | `KT.0->KT`, `KT.5->KD` |
| 831 | 1 of 3 (the other two: below the mark) | `KT.0->KT` |
| 1038 | 3 of 3 | `SO->OF` |
| 724, 737, 747 `do_reserve` | 3 of 3 each | `OT.0->UF`, `UT.0->LF`, `LT.0->CC` |
| 855, 958, 1364 `do_reserve` | 3 of 3 each | `KT.0->KT`, `FP.64->FP`, `PL.32->PL` |
| 761, 909, 970 `allocate_first_fit`, 998 `stack_offsets`, 1198 `__rust_alloc` | not aimable, 0 of 3 | see below |
| 1017 `stack_offsets` (and 1019) | absent on every input | dead: section 6 |

**Five sites cannot be stopped by the heap's top.** These are `GKS`'s 761, `GKD`'s 909, `GBI`'s 970, `stack_offsets`' allocation inside `GSO` (998) and `GFR`'s 1198. On every input tried (three per site) their block lands below the high-water mark, in a hole freed earlier in `build_layout`; the logs give each block's end and the mark. A lower top makes an earlier allocation, at the mark, fail first. The twin found no entry heap that makes them fail, so they are not stopped in any run here. Their rows in section 6 are discharged by the same rule as the others (`galloc_none_not_room`, or `stack_offsets`' `HeapStop`, at `τ + D + e`), which does not depend on which hole the allocator picks. Precisely: the two lemmas the rule uses take only the upper bound `g.list.hi ≤ τ'`, never freshness. `galloc_none_not_room` (`ProofF/Heap/Step.lean`) turns a failed `galloc` under `GhostOk` and that bound into `¬ Room τ' (alignSize s)`. `galloc_hi` (`ProofF/Auto/Site.lean`) gives `g'.list.hi ≤ τ' + alignSize s` for every successful `galloc`, whether the block is carved from a freed hole below the mark (then `hi` does not move) or from the tail. `e` charges every allocation's `alignSize` whichever hole it lands in, and frees are not credited, so `hi ≤ τ + D + e` holds at each site on reuse as on fresh allocation; reuse only leaves slack. The 13 runs where the cut first fell on an earlier allocation (`hole cut to … failed earlier`) halted there with `Stops` holding too.

## 7. Answers to the cut review (`review-wl-cuts.md`)

### B1: `stack_offsets`' capacity is no longer pinned

`OF` and `FR` now state, in place of `r .x9 = BitVec.ofNat 64 nbk` and the `BufW … nbk …` of the offsets' result:

`∃ cs, nbk ≤ cs ∧ r .x9 = BitVec.ofNat 64 cs ∧ BufW 8 (fun M a w eb => M.getMem a = w ∧ eb = []) M (M.getMem (sl sp 0xc8)) cs (stackOffsetsRust (bks (kapE R0 m0 rows 6))).1 bS`

- Derivable at `GSO`'s hand-over into `OF 0`: `StackOffsetsPost` gives `U64VecAtH m' a0 (stackOffsetsRust ns).1 bufs`, that is `VecAtH 8` with an existential `cap`, whose fields are exactly `BufW 8`'s at `cap` (`xs.length ≤ cap`, `cap < 2^64`, `ptr + 8 cap < 2^64`, `BufH ptr (8 cap)`, the elements, `bs = buf ++ ebs.flatten`). `cs` is that `cap`; `nbk ≤ cs` is `xs.length ≤ cap` with `(stackOffsetsRust ns).1.length = ns.length = nbk`; `s1` is the capacity word the code loads after the call.
- `GOF` carries the conjunct unchanged (it writes only the offsets' buffer `s3`). `GFR`'s free of this buffer takes its size from `BufH ptr (8 cs) buf`, that is `alignSize (8 cs) = b.size`, for any `cs`. No other part reads `s1` or the capacity.
- Charges, `budget` and `total_of_parts` are untouched: the goals take the cuts as parameters, `cSO` charges `stackOffsetsP nbk` whatever `cs` is, and `Parts` builds (below).
- The twin checks `nbk ≤ s1` (conjuncts `OF.cs`, `FR.cs`) and reads the buffer at capacity `s1` (`OF.so`, `FR.so`). Mutation `regs` now also fails `OF.cs`/`FR.cs` (it asks `nbk + 8 ≤ s1`).

### B2: the `Err` word at `sret + 8`

1. `CEg` gains `(r .x11).toNat < errVariants` (`errVariants = 31`). Every path into label 163 sets `a1` first: 34 sets `1` (`log2_strict` fails), 162 sets `0xf` (the four other guards, at 33, 39, 47, 53).
2. `CR`'s `Err` disjunct is now `buildLayoutRust … = none ∧ M.getMem (R0 .x10) = buildLayoutErrTag ∧ ErrWordOk M (R0 .x10 + 8#64) ∧ B = []`. `GErr` gets it from `CEg`'s `a1` bound and the store at 165.
3. **The frozen contract is amended** (coordinator's sign-off, the campaign's `Err`-word policy; `walk` has no proof on this path). `BuildLayoutPost`'s `Err` arm in `Rv64mcFaithful/ProofF/Shared/Contracts/Layout.lean` reads:

   `(Model.buildLayoutRust (bytecodeLenAt m (regs .x11)) (regs .x12) rows = none ∧ m'.getMem (regs .x10) = buildLayoutErrTag ∧ ErrWordOk m' (regs .x10 + 8#64) ∧ live'.Perm live)`

   `ErrWordOk` is `Shared/Repr/Result.lean`'s, used as in `MerkleC`, `SumcheckC` and `Whir`'s contracts; the offset is the literal `8` because `GenF.Layouts` prints no layout of `Result<Layout, VerifierError>` (the tag is the niche in the first word, the payload the next). The module now imports `Shared.Repr.Result`. `BuildLayoutPost`'s and `buildLayoutErrTag`'s docstrings say where the payload is and what it names.

   Users of `BuildLayoutPost`, `BuildLayoutC` or its `Err` arm, found by grepping `Rv64mcFaithful/`, `Rv64mc/` and `campaign/`: in Lean only `Parts.lean` (`Rets`, `TotalOfPartsGoal`, which take the post as a whole, so unchanged); the contract fuzz `contract-fuzz/contracts/build_layout.py` (now checks `ErrWordOk` in its `Err` arm, mutation `bl-errword`), and its runner `run_build_layout.sh` (`b2`); the text in `maps/build_layout.md` (the post's line, the dead map's note) and `status.md` (the `build_layout` row). Older defences and reviews (`wl1b`, `wl3`, `wk3`) describe the contract at their time and are left as they are. `walk` has no Lean statement that names the `Err` arm.
4. The dead map `liveness/build_layout_cuts.dead` is empty. `liveness.py --cuts` gives gaps 0; a mutation without `CEg`'s new conjunct gives one gap, `x11` at 163 (`liveness/build_layout_cuts.txt`, all three runs).
5. The twin checks `CEg.x11` and `CR.Err.word`; mutation `errword` (the bound lowered to 1) fails at both on every run.

### N2: the label-747 link is a proved lemma

`Parts.lean`'s `countCols_data` (proved, axioms `propext`, `Classical.choice`, `Quot.sound`, pinned):

`theorem countCols_data {V : Ent} {L : Link} {need : Nat} (F : Fx V L need) {o : Nat} (ho : o < 6) : ∃ p ws, (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * o), p) ∈ V.env.data ∧ (L.d_c96_da3654e1.hi + L.d_c96_da3654e1.lo + BitVec.ofNat 64 (16 * o + 8), BitVec.ofNat 64 ws.length) ∈ V.env.data ∧ DataWords V.env p ws ∧ ws.map BitVec.toNat = countColumnsRust.getD o []`

The proof is the review's six-way split: `interval_cases o`, each case the pair from `Fx.dCC`, the slice from `Fx.dC0` (twice), `dC2` to `dC5`, and the list equation by `decide`. `GLT` and `GCC` use it at `o = (tab t).opcode` (`tab_facts`), and `TableRust.countColumns t = countColumnsRust.getD t.opcode []` by definition.

### N1: the guards' `Err` paths, fuzzed

The twin has a mode `err`: `shape` with the guards failing on every run, at one guard drawn per run with the others passing, so the code leaves at that guard; the run line names the guard and the summary counts the exits by guard and by `a1` at `CEg`. Seeds 1871 to 1878, each on the 24 fixtures that reach `build_layout` (`run_cut_build_layout_err_18{71..78}.log`): 192 runs, 0 failures, each `summary: 24 runs (0 never reach build_layout), cuts CEg@163 held 24, CR@166 held 24, entry@0 held 24, 0 failures`. Exits: label 34 (`log2_strict`, `a1 = 1`) 37, label 33 (`log_memory`, `0xf`) 58, label 47 (a row, `0xf`) 45, label 53 (`log_bytecode` outside `[4, 34]`, `0xf`) 52. `CEg.x11` and `CR.Err.word` held on all 192. The contract fuzz's mode `err` with the new check, seed 1895 (`run_build_layout_err_1895.log`): `239 calls checked, 0 failures`, Model route 239, 0 differ; its mutation `bl-errword`, seed 1896: 96 of 96 calls fail at `Err word …: ErrWordOk` (words `1` and `15` both seen).

### N3: the kappa bound

The parts must prove early, under `Guards`, that every entry of `columnKappasRust` is at most 40 (heights and `lm`, `lb` at most 30, `logSteps + slotBits` at most about 34), the premise of `stackRust_spec`: `GFR`, `GPL` and `GCW` close the placements' `Err` exits (1192, 1339, 1353, the niche at 1385) with it. It is a Model lemma with no machine state; it should be the first thing the parts' owner proves, before any of those three parts.

### N5: shifts by `stackLog`

`walk`'s cut plan must place every shift by `stackLog` (the layout's `stack_log`, unbounded above by `some l`) after `walk`'s own `require` (`16 ≤ stackLog ≤ 30`); a cut before that check may not state anything that depends on such a shift. This is a constraint on `walk`'s map, recorded here for its author.

### N6: the image theorem's `need`

Section 4's "80 ≤ need" for `deallocate` is the callee's own need. `Callees.dealloc` asks `∃ n, DeallocSpecTC env p L.deallocate.idx n ∧ 0x240 + n ≤ need`, as every other callee: the image theorem's `need` must cover `build_layout`'s frame (`0x240`) plus each callee's need.

### Reruns after the change

Seeds from 1881 (`run_cut_build_layout.sh b2`): the capture on every fixture (1881 to 1886, six shards), `shape` on three shards (1887 to 1889), `aim` at 1038 (`SO` to `OF`, the offsets' result), 1364 and 958 (1890 to 1892), the eight mutations on seed 1893 and `errword` in mode `err` on seed 1894.

- Capture 1881 to 1886 and `shape` 1887 to 1889: each `summary: 4 runs (0 never reach build_layout), … 0 failures`, `conjuncts failed: none`; `OF.cs` held 376 times and `FR.cs` 4 times per capture shard.
- `aim`: site 1038 stopped 3 of 3 in `SO->OF`, 1364 3 of 3 in `PL.32->PL`, 958 3 of 3 in `FP.64->FP`, each with `Stops` and every cut before it holding; 0 failures.
- Mutations on seed 1893 (heap, model, frame, saved, sret, cap, charge, regs): each fails at the conjunct it breaks, first failure as on seed 1831; `regs` now fails `OF.cs` 94 and `FR.cs` 1, where it failed `OF.x9`, `FR.x9` before. `errword` (1894): `conjuncts failed: CEg.x11 3, CR.Err.word 3`.

### Sweep: side conditions as instantiated, and callee outputs

Asked after W's finding (a length-32 predicate applied to 8-byte pieces, and capacity-equals-length conjuncts no post gives). Swept every cut of `Cut.lean` at `bc9bf365dd`.

**(1) Side conditions as instantiated.** The predicates with internal side conditions and where the twin checks each:

| predicate | side conditions | as instantiated | twin |
| --- | --- | --- | --- |
| `BufW sz El` | `xs.length ≤ c`, `c < 2^64`, `ptr + sz c < 2^64`, `BufH` (no block at `c = 0`, else one of `alignSize (sz c)`) | each `sz` is its element's `GenF.Layouts` size (48 `BusBlock`, 24 `Form`, 40 term, 8 `usize`, 16 `Option<u64>`, 24 `Option<Placement>`); lengths within capacity by `vcap_ge`, `capAfter_ge`, `pcap_succ`, `kap_length_six`, `blk_length`; `pcap 158 = 256`; `bks K` has length `nbk` since `K.length = 158` | `bufw`: `.len` checks all three bounds; `BufH` through `buf` and `HeapAt.perm` (blocks compared exactly with the live set); each element read and compared |
| `VecAtH` (`Tl`, `FormAtH`, `BusBlockAtH`'s coordinates, `TermAtH`'s monomial, `LayoutAtH`) | the same bounds on the header's capacity | from the frozen posts (`TablesPost`) or written by the code | `read_vec` raises on `len > cap` or the bound; blocks by `HeapAt.perm` |
| `UEl`, `TermAtH`'s `UsizeVecAtH`, `BusBlockAtH`, `TableAtH`, `OptPlacementAtH`, `LayoutAtH` | each number `< 2^64` | heights `≤ 34`, rows `≤ 2^30`, opcodes `< 6`, kappas, offsets, counts: all small Model constants | implicit: each is compared with a 64-bit word, so a value `≥ 2^64` fails the comparison (`model` mutation off) |
| `OEl`, `OptPlacementAtH` tags | tag `0` or `1` | the code's | `o_el`, `read_opt_pl` reject another tag |
| `ErrWordOk` | word `< errVariants` | `1` or `15` (`CEg`), stored at `sret + 8` | `err` mode at `CEg` and `CR` |
| `Guards`, `Fix` | `log2_strict`, bounds | the entry's | `guards`, `Fix.slots` |

No predicate here has a length or shape side condition that differs from the value it is given (nothing like a fixed-length digest on a shorter piece): every value is a Model list stated against its own Rust type's layout, and every capacity bound above holds by a proved `Parts.lean` fact or a post field.

**(2) Callee outputs.** Every conjunct about a callee's result, against the callee's frozen post:

- `tables` (188): `Tl`'s `VecAtH … tablesRust` is `TablesPost`. The three `6`s at `0x28`, `0x40`, `0x50` are copies of the length (label 189 loads `0x110`, the header's `len`, into `a1`, stored at 205; `0x40` is `s1`, stored at 202, a callee-saved register set before the call), not of the capacity, which stays existential. `0x60` copies the pointer (206, 207); `0xf8` is `s4`, the allocator's static.
- `stack_offsets` (998): `OF`/`FR` since B1: an existential `cs ≥ nbk`, the offsets and the log at `+ Vec.byteSize`, exactly `StackOffsetsPost`; the sizes' buffer `bB` by its `UsizeSliceH` restated. The second site (1017) is dead (section 6).
- `do_reserve_and_handle` (six sites): every capacity in `Vecs`, `KT`/`KD` (`capAfter`), `FP`/`FS`/`BI` and `PL`/`CW` (`pcap`) is the exact new capacity `DoReserveSpecT` gives (`max (max (2 cap) (len + n)) 4`, `rsvCap`), and is unchanged where the code skips the call (`n ≤ cap - len`). The elements carry over by `Copied`.
- `allocate_first_fit`, `__rust_alloc`: each buffer's capacity is the size the code requests (heights 6, clones `nf` and `nt`, kappas 5, offsets 158, blocks' kappas `nbk`), so `BufH`'s `alignSize (sz c)` is the allocated block.
- `memcpy`, `memset`: exact. `deallocate`, the drops: no output a cut states (the drops only on the dead `Err` tail).
- Data, not callees: `KT`'s widths and `CC`'s count columns are read from `env.data` (`countCols_data`, `widths_mem`; section 8 gives their static-data form).

No capacity-equals-length conjunct remains: the only capacities stated are the code's own requests and `do_reserve`'s exact results, and the one existential capacity (`stack_offsets`') is now carried as one.

## 8. `KT` and `CC` as static data (after the parts' workers)

The workers found `KT`'s and `CC`'s data conjuncts not inductive: `KT` stated `TABLE_WIDTHS` through `s1` without fixing `s1`, and `CC` stated the columns left from `s1` without tying `s1` to the opcode's entry, so no step re-established them from the code's own reads. The coordinator signed off the static-data form under three conditions; each is answered here.

**The change.** `KT` pins `r .x9 = 0xa0001258` and states `TABLE_WIDTHS`' six words as `(r .x9 + 8i, w_i) ∈ env.data`. `CC` states `∃ p, (0xa00010c0 + 16 opcode, p) ∈ env.data ∧ r .x9 = p + 8c ∧` each column left at `r .x9 + 8i` in `env.data`. `Fx` gains `hCCa` and `hWa`, the two link symbols' addresses. `KM` (`KKS`) carries the `x9` pin, `HLT`'s `S1146` the entry. `Lemmas.lean`'s `widths_mem` derives `KT`'s words from `Fx.dW` and `hWa`.

**(1) One spelling.** The conjuncts use `env.data` membership, the predicate `DataWords` (`Shared/Contracts/Hash.lean`) unfolds to, and `S1146` uses `DataWords` itself; every read goes through `env.static_data` (`Shared`). No new predicate or read lemma: `widths_mem` is a membership fact from `Fx`, not a read.

**(2) The base stays pinned.** `KT` fixes `x9` to the absolute address; `CC` fixes it as `p + 8c` with `p` the word at the opcode's entry, itself at an absolute address. The twin's new `base` mutation moves each base by one slot (`KT`: `x9 + 8`; `CC`: the next opcode's entry): `conjuncts failed: CC.ent 27, CC.x9 14, KT.x9 6`. `regs` still fails widely.

**(3) Discharge.** The parts take the membership facts from `Fx` only (`widths_mem`, `HLT`'s producers from `Fx.dCC` and `hCCa`). `Fx`'s fields are discharged in `total_image`: `hCCa` and `hWa` by `decide` over `Link.WF`'s kernel equations (`wf_d_c96_da3654e1`, `wf_d_c48_a47cc263`, `GenF/Link/Verifier/Layout.lean`), the data words by `decide` over GenF's word lists and the env's `static_data`: env facts only.

**Reruns.** `run_cut_build_layout.sh data`: capture on every fixture (1901 to 1906), `shape` (1907 to 1909), `base` and `regs` on seed 1910. Capture 1901 to 1906 and `shape` 1907 to 1909: each `0 failures`, `conjuncts failed: none`, `KT@794` held 24 and `CC@606` 180 times per full capture shard, as before the change. `base` (1910): `CC.ent 27, CC.x9 14, KT.x9 6`. `regs` (1910): 1975 failures, among them `KT.x9 6` and `CC.x9 45`. Liveness: the recorded command reruns with the main section identical, gaps 0. Every `BuildLayout` module rebuilds rc 0.
