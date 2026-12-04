# W2: `GluedWeight::evaluate`'s cuts, defence

The function is `Verifier.Whir.GluedWeight.Evaluate` (`GluedWeight::evaluate` with `induced_weight` and `Subspace::new` but `subspace_roots` inlined; 1,496 instructions, 9 call sites to 7 callees, frame `0x1c0`). Its frozen contract is `GluedEvalC` (`Rv64mcFaithful/ProofF/Whir/Callees.lean`), unchanged. Everything here is uncommitted in the worktree `/home/devops/leanEthereum/leanVM-t10/formal/rv64mc` (branch `formal/rv64mc-faithful-ww2`).

Files:

- map: `campaign/faithful/maps/glued_evaluate.md` (regions, call sites, slot table, liveness, parts, budget, findings);
- cuts: `Rv64mcFaithful/ProofF/Whir/GluedEval/Cuts.lean`; goals: `Rv64mcFaithful/ProofF/Whir/GluedEval/Parts.lean` (both build: `lake build Rv64mcFaithful.ProofF.Whir.GluedEval.Parts`, rc 0, no warning; log `scratchpad/w2parts/ge/parts_b3.log`);
- twin: `campaign/faithful/contract-fuzz/contracts/gluedeval_cuts.py`; fuzzer: `contract-fuzz/fuzz_ge.py`; capture wrapper: `contract-fuzz/capture_ge.py`;
- liveness: `contract-fuzz/liveness/glued_evaluate.args`, `liveness/glued_evaluate.dead`, log `contract-fuzz/liveness_gluedeval.log`.

## 1. Decisions and reasons

1. **Cut placement.** Cuts sit at the entry G0 (0), the inverses' loop head G2 (59), the inverses done G3 (83), the query body G4 (158), the inner head G5 (190), nine straight-line cuts I1 to I9 inside the inner body (318, 438, 575, 721, 840, 977, 1088, 1221, 1340), `what`'s free G7 (1437), the next query G8 (148), the queries done GE (1450) and the result stored GX (1479). The loop heads (59, 158 via 148, 190) and the joins (83, 1437, 1450, 1479) force a cut; the inner body (190 to 1428, 1,239 straight-line instructions with no call) is split into ten parts: nine of 111 to 146 instructions and the last (I10, 1340 to 1431, ending at the back-edge and the loop's exit) of 92. The parts outside the inner body are smaller than 100 where a loop head or a join forces the cut (B2 is the inverses' loop body of 9 instructions, B6 the 10-instruction latch): no merge of two of them is possible without a loop inside one part. Every part has at most 4 calls (B1: `eq_eval`, `subspace_roots`, `allocate_first_fit`, `halt`).
2. **The inner cuts name every live word as a term.** At each inner cut every live register and spill is stated as a term of the iteration's words `It` (`c0`, `c1` = `x[j]`'s limbs, `w` = `what_k[j]`, `p0`, `p1` = the product after `j` coordinates; `k = w ^^^ 1`, `f0 = 1 ^^^ baseMul c0 k`, `f1 = baseMul c1 k`) in the vocabulary of `clmul_low` (`cls`, `tm`, `zp`, `zq`, `zm`), `reverse_bits` (`sw4`, `sw2`, `shr1`, `shl1`) and `reduce` (`hiv`, `vv`). The cut points were chosen where every live value has such a name: `name.py` names each value by concrete simulation, `table.py` fixes the names by majority over 79 seeds and checks them on 199 with no mismatch. The terms are one generator's output (`scratchpad/w2parts/ge/gen.py`): `gen.py lean` regenerates `inner_lean.txt` byte for byte, the Lean's `I1At` .. `I9At` conjuncts equal it after whitespace normalisation, and the twin's `INNER` table equals `gen.py py`'s on 300 random iterations (the check script's output is quoted in section 3).
3. **The Model's running values.** `tot s x qw qs k` (the sum of the first `k` queries' terms), `prodJ s x qw qs k j` (query `k`'s product after `j` coordinates), `qTerm` and `whatK` are stated as left folds over the Model's own `inducedWeightRust` structure (`stepF product cv = product * (1 + mulKE cv.1 (1 + cv.2))`), so the latch parts close by `List.take_succ`/`foldl_append` and GE's `tot` at `q` is `inducedWeightRust`'s fold.
4. **Ghost indices.** `i`, `k`, `j` are universally quantified ghosts of the cuts; the twin reads each from the word the Lean pins it to (`x20 - x21 = 8 i`, `x13 = k` at G4, `0x68 = k`, `x11 - [0x60] = 8 j` at G5, `[0xc8] - [0x60] = 8 j` at the inner cuts) and then checks every other conjunct, including the bound (`i < n`, `k < q`, `j < min |x| |whatK|`).
5. **`QF0` at GE (found by the twin).** The `q = 0` path jumps from 98 to 1448 before the masks' slots are stored (136 to 146). The first twin run failed GE's `Mks` on exactly the `q = 0` cases. GE now states `QF0` (the query loop's frame without `Mks`) and `QF = QF0 ∧ Mks`; GE to GX reads none of the mask slots (the liveness at 1450 lists `0x8 0x10 0x18 0x20 0x38 0x110 0x118` and the saves). The Lean was rebuilt after the change (`parts_b3.log`).
6. **The budget `qδ ml n k = (48 ml + 128) + allocP (8 n) + k * allocP (8 n)`.** `subspace_roots`' `rootsP`, the inverses' buffer, and one `Subspace::at` buffer (`atP = abuf (8 n) = allocP (8 n)`) per query begun; no credit for frees, as the proofs credit none. At `k = q` it is `gluedP` (`subspaceP ml q` with `n = rootsLen ml`). GX states `Hp [] (gluedP g x)`, the contract's `P`.
7. **Capacities.** `roots` (from `subspace_roots`) and each `what` (from `Subspace::at`) are stated through `KVecAtH`, whose capacity is existential, as both posts give it; the frees read the capacity word the same `KVecAtH` states, so no capacity is pinned beyond the posts. The inverses' capacity is the code's own store of `n` (labels 90 to 92), stated as `0x128 = n`.
8. **`n = 0` is dead.** `subspace_roots` always returns its first root, so `n = ml + 1 >= 1`; the branch at 82 that skips the allocation is never taken. `G3`'s `roots = [] → x13 = 8` keeps the dead arm provable without an argument about `subspace_roots`.
9. **The `Ood` and `Err` paths** go from G0 to GX inside B1 (`eq_eval` at 72, the dimension check at 77); they own no block, so GX's `Hp []` holds with the entry's allocator (`gluedP` is `0` on both).

## 2. Evidence

All logs are in `campaign/faithful/contract-fuzz/` unless a path says otherwise.

| check | log | result |
| --- | --- | --- |
| Lean build of `Cuts.lean` and `Parts.lean` (with the B2 fix) | `scratchpad/w2parts/ge/parts_b4.log` | `lake build Rv64mcFaithful.ProofF.Whir.GluedEval.Parts` rc 0, no warning |
| round 2 (twin with GE1-2's stop-site inequalities and GE1-3's visit counters): fuzzer, 4 seeds by 600 | `run_ww2_ge_fuzz_5121.log` .. `run_ww2_ge_fuzz_5124.log` | 2,400 cases, 0 failures (0 failed visits); visits: G0 2400, G2 4103, G3 1118, G8 821, G4 822, G5 1474, I1 1474, I2 1474, I3 1474, I4 1474, I5 1474, I6 1474, I7 1474, I8 1474, I9 1474, G7 821, GE 1117, GX 1885 |
| round 2: `--bound`, 2 seeds by 500 | `run_ww2_ge_fuzz_bound_5221.log`, `run_ww2_ge_fuzz_bound_5222.log` | 1,000 cases, 0 failures; 11436 segments |
| round 2: mutations, the 14 and `ge-stop-s4`, `ge-cnt-j`, seed 5311 | `run_ww2_ge_fuzz_mut_r2_<name>.log` | 16 of 16 caught (`ge-delta-q` now caught at G4 by the s4 inequality as well as under `--bound`) |
| round 1: fuzzer, 4 seeds by 600 cases, every kind | `run_ww2_ge_fuzz_5101.log` .. `run_ww2_ge_fuzz_5104.log` | 2,400 cases, 0 failures; cut visits all held: G0 2400, G2 3809, G3 1072, G4 857, G5 1555, I1 .. I9 1555 each, G7 856, G8 856, GE 1071, GX 1890 |
| round 1: bound-carrying mode (`--bound`), 2 seeds by 500 | `run_ww2_ge_fuzz_bound_5201.log`, `run_ww2_ge_fuzz_bound_5202.log` | 1,000 cases, 0 failures; 11,587 cut-to-cut segments checked against the stated bound plus the callees' charges |
| round 1: capture on four guest inputs (real `Queries` and `Ood` weights; round 2's rerun `run_ww2_ge_capture_5421.log` was stopped unfinished) | `run_ww2_ge_capture_5401.log` | 4 runs, rc 0, 976 contract calls (GluedEvalC 18, of which 9 take the `Queries` path to GE), 0 failures; cut visits all held: G0 18, G2 87, G3 9, G4 804, G5 7620, I1 .. I9 7620 each, G7 804, G8 804, GE 9, GX 18 |
| round 1: mutations, one per conjunct class | `run_ww2_ge_fuzz_mut_<name>.log` | 14 of 14 caught (table below) |
| liveness and free pins | `liveness_gluedeval.log` | `gaps: 0`, `free pins missing: 0` |
| Lean inner terms = generator output; twin `INNER` = generator's Python | section 3's script output | equal; 0 mismatches on 300 random iterations; the twin's `base_mul` equals `whir.kmul` on 2,000 pairs |

The fuzzer (`fuzz_ge.py`) calls the function at its entry on random states meeting `GluedEvalPre` under `fuzz_whir.FCap` (capture's contract checks: `Pre`, post, frame, scoped heap, peak, exact stop, every access in a window) with all 18 cuts registered. Kinds: `ood` (equal lengths), `oodbad` (different lengths: the `gluedFail` stop inside `eq_eval`), `q` (`ml = |x|`, `|qs|`, `|qw|` independent, capacities above the lengths), `qmis` (`ml != |x|`: the `Err` path), `q0` (`qs` or `qw` empty: the `q = 0` path 98 to 1448), `ml0` (`ml = |x| = 0`: one root, `zl = 0`, the path 1432 skipping the inner loop). A quarter of the heaps leave no `Room` (`Gen.heap`'s filler), which gives the stops at `subspace_roots`, the allocation and `Subspace::at` (`q halt`, `q0 halt`, `ml0 halt` in the summaries); capture checks each against `GluedEvalC`'s stop.

Mutations (`--mutate`, each a 40-case run on the kinds that reach the conjunct):

| mutation | conjunct class | caught at |
| --- | --- | --- |
| `ge-fr-off` | `Fr` (a saved register's slot) | G2 `Fr: saved x18` |
| `ge-wt-len` | `Wt` (`GluedWeightAtH`) | G2 `Wt` |
| `ge-sl-8n` | `Sl` | G2 `Sl: 0x10 = 8 n` |
| `ge-mks-q` | `Mks` | G4 `Mks: 0x40 = q` |
| `ge-mk-x25` | `Mk` | G4 `Mk: x25` |
| `ge-inv-next` | `InvAt` (the inverses' words) | G2 `InvAt: word 0` |
| `ge-kvec-len` | `KVecAtH` (length, capacity side conditions) | G2 `KVecAtH length or capacity` |
| `ge-tot-k1` | the Model sum `tot` | G4 `tot k` |
| `ge-what-next` | `whatK` (`Subspace::at`'s result) | G5 `whatK at 0x140: KVecAtH word 0` |
| `ge-prod-j1` | the Model product `prodJ` | G5 `prodJ k j` |
| `ge-inner-cls` | an inner term (`I4`'s `x12`) | I4 `x12` |
| `ge-own-bw` | `Hp`'s own blocks (drop `bW`) | G5 `Hp: own blocks differ` |
| `ge-delta-q` | `Hp`'s budget (drop the per-query charge `k * allocP (8 n)`) | G5 under `--bound`: `ge-g4's stated bound plus 40 charged ... above ge-g5's` |
| `ge-gx-tag` | GX's result (`ResultEAtH none`) | GX `ResultEAtH none` |

The budget mutation is caught only in `--bound` mode: the real allocator reuses each freed `what` buffer, so the real top never grows per query; the bound-carrying twin charges `Subspace::at`'s `atP` per query as the proof does.

The twin checks each predicate's internal side conditions, not only values: `BufH` (zero size owns nothing, else one block in use of `alignSize` bytes), `ptr + size < 2^64`, `KVecAtH`'s `|xs| <= cap`, `i < n`, `k < q`, `j < min |x| |whatK|`, `x13 != 0` at G7, `ErrWordOk` (the discriminant below 31) at GX, `Hp`'s entry blocks unchanged, own blocks exactly the cut's list, `hi <= tau + delta`.

The twin caches its pure Model functions (`tot`, `prodJ`, `qTerm`, `whatK`, `SubspaceRust.new`) on their arguments, so the capture's long query lists stay tractable; `tot` and `prodJ` are computed as the Lean's `take`-folds one step at a time.

What the twin does not recheck: `FrameW` and `Static` (capture's continuous frame check covers every write outside the write set, the static data included), `GluedEvalPre` at G0 (capture's `Pre` check of the same call), and `M.code` (the emulator never writes code).

## 3. The terms' provenance check

Run from `scratchpad/w2parts/ge/` (standard-library Python):

- `python3 gen.py lean` reproduces `inner_lean.txt` byte for byte (`cmp`: same);
- the conjunct list of each `I<n>At` in `Cuts.lean`, whitespace-normalised, equals `inner_lean.txt`'s block (`lean == generator output: True`), and the stated words (registers and slots) of the twin's `INNER` are the Lean's in order (`word lists equal: True`);
- the twin's `INNER` evaluated against `gen.py py`'s terms on 300 random `It` values: `mismatches 0`.

## 4. Sweep 1: every callee-produced conjunct traced to the callee's frozen post

| conjunct (cut) | producing call | frozen post that gives it |
| --- | --- | --- |
| `KVecAtH M (X.at_ 0x140) (roots.map toBitVec) bR` with `subspaceRootsRust ml = some roots` (`PF`: G2, G3) | s0 `subspace_roots`, `a0 = sp + 0x140`, `a1 = ml` | `SubspaceRootsC`'s `RootsPost` (`Whir/Contracts.lean`): `KVecAtH m' (regs .x10) (roots.map ..) bufs ∧ FreshH live live' bufs` for `subspaceRootsRust (regs .x11).toNat = some roots` (its `none` arm is `False`); the capacity stays existential in `KVecAtH` |
| `bR` fresh and owned (`Hp`) | s0 | `RootsPost`'s `FreshH live live' bufs`, `ContractTH`'s heap post with drift `rootsP` |
| `InvAt M (r .x21) roots i bI`: `BufH ptr (8 n) bI`, `ptr + 8 n < 2^64` (G2, G3) | s1 `allocate_first_fit`, `a3 = 8 n`, `a2 = 8` | `AffSpecT`'s `AffPost` (`Alloc/AllocateFirstFitDefs.lean`): on `firstFit` success the pointer at `sret`, the align at `sret + 8`, `alignSize (8 n)` at `sret + 16`, the new hole list; the block `(p, alignSize (8 n))` is the hole `firstFit` cut, in the heap, so below `2^64`; on failure `sret + 8 = 0` and the holes unchanged, which the code sends to `halt` |
| the inverses' words `M.getMem (ptr + 8 t) = Model.kInv roots[t]` (`InvAt`) | s2 `K::inv` at 61, `a0 = roots[i]` loaded from the roots buffer | `KInvC`'s `KInv.Post` (`Shared/Contracts/Field.lean`): `a0 = Model.kInv a0`; stored at 64 to `x20` |
| `SubspaceAtH M (X.at_ 0x110) s (bR ++ bI)` with `SubspaceRust.new ml = some s` (`QF0`) | none (stores 86 to 92 of the roots' header and of `(n, ptr, n)`) | the roots' `KVecAtH` from `RootsPost` moved by the stores; `s.inverses = roots.map kInvK` (`SubspaceRust.new`) is `InvAt` at `i = n`; the inverses' capacity is the code's `n` |
| `KVecAtH M (X.at_ 0x140) ((whatK s qs k).map toBitVec) bW` (`IF`, G7) | s4 `Subspace::at`, `a0 = sp + 0x140`, `a1 = sp + 0x110`, `a2 = qs[k]` | `SubspaceAtC`'s `AtPost` (`Whir/Contracts.lean`): `KVecAtH m' (regs .x10) ((s.at (BF64.ofBitVec (regs .x12))).map ..) bufs ∧ FreshH live live' bufs`; `whatK s qs k = s.at (BF64.ofBitVec (qs.getD k 0))` with `qs.getD k 0 = qs[k]` for `k < q`; capacity existential |
| `x13 = [0x140] != 0` (G7) | s4 | not from the post: the code's branches at 1430 and 1435 test the capacity word and reach 1437 only where it is nonzero (else to 148, G8) |
| `bW` freed before G8 (`Hp` at G8 without `bW`) | s5 `deallocate`, size `8 [0x140]`, pointer `[0x60]` | `DeallocSpecTC` (`Alloc/DeallocateDefs.lean`) for the block `KVecAtH`'s `BufH` names (`alignSize (8 cap)` at `ptr`) |
| `bR`, `bI` freed before GX (`Hp []` at GX) | s6, s7 `deallocate` (the roots' `8 [0x110]` at `[0x118]` where `[0x110] != 0`; the inverses' `[0x10] = 8 n` at `[0x8]` where `[0x20] = n != 0`) | `DeallocSpecTC` for `SubspaceAtH`'s two `BufH` blocks; `0x8 = 0x130`, `0x10 = 8 n`, `0x20 = n`, `0x128 = n` are stated by `QF0` and `Sl` |
| GX `ResultEAtH (some v)` on `Ood` | s3 `eq_eval` | `EqEvalC`'s `EqEvalPost xs ys` (`Shared/Contracts/Multilinear.lean`): `eqEvalRust`'s limbs in `a0`, `a1`, stored at 74, 75 with the tag 0 at 73 |
| `¬ gluedFail` at GX, and the `Ood` mismatch stop | s3 | `EqEvalC`'s stop `EqEvalStop xs ys` (only where the Model fails, that is `gluedFail g x`); the contract's stop admits it (`Stops`) |
| the halts (1495) | s8 `halt` after s1's failure | `HaltH` (`a0 = 2`); `Stops` needs `¬ Room τ (gluedP g x)`, from `AffPost`'s failure arm with the cut's `hi <= τ + rootsP` (the `alloc_site_err` pattern) and `rootsP + allocP (8 n) <= gluedP` |

Budget derivability at every stop and growth site (the lesson of `ww2-freeze-defence.md` section 17):

- s0 (`subspace_roots`'s `HeapStop`): G0 gives `hi <= τ`; the callee stops only without `Room τ rootsP`, and `rootsP <= gluedP`, so `¬ Room τ gluedP`.
- s1 (the allocation's failure): after s0, `hi <= τ + rootsP`; `firstFit` none at `alignSize (8 n)` gives `¬ Room τ (rootsP + allocP (8 n))`, and `rootsP + allocP (8 n) = qδ ml n 0 <= gluedP`.
- s4 (`Subspace::at`'s `HeapStop`): G4 gives `Hp .. (qδ ml n k)` and `k < q`; `qδ ml n k + atP = qδ ml n (k + 1) <= qδ ml n q = gluedP` since `atP s = abuf (8 n) = allocP (8 n)` and `n = s.roots.length`.
- s3 (`eq_eval`): no heap; its only stop is `gluedFail`.
- growth: each part's end cut states `qδ` with the charge its calls add (B1: `qδ 0` after s0, s1; B4: `qδ (k + 1)` after s4; frees add nothing), which `--bound` checks segment by segment.

## 5. Sweep 2: every predicate's side conditions satisfiable as instantiated

| predicate (where) | side conditions | satisfiable because | fuzz evidence |
| --- | --- | --- | --- |
| `BufH ptr (8 n) bI` (`InvAt`: G2, G3) | `n = 0 ∧ bI = []` or one block of `alignSize (8 n)` at `ptr` | `n = ml + 1 >= 1`, the allocation's block | G2 3809, G3 1072 held |
| `KVecAtH` roots at `0x140` (`PF`), at `0x110` (`QF0`) | `|roots| <= cap`, the buffer's `BufH (8 cap)`, `ptr + 8 cap < 2^64` | `RootsPost` gives exactly a `KVecAtH` | G2 .. GE held |
| `KVecAtH` inverses at `0x128` (`QF0`) | `n <= cap = n`, `BufH (8 n)` | the code stores `(n, ptr, n)`; `InvAt` gives the block | G4 .. GE held |
| `KVecAtH` `whatK` at `0x140` (`IF`, G7) | `|whatK| <= cap`, `BufH` | `AtPost`; `|whatK| = n >= 1`, so `cap >= 1` (G7's `x13 != 0`) | G5, I1 .. I9 1555, G7 856 held |
| `i < roots.length` (G2) | `n >= 1` at `i = 0` | as above | G2 held, `ml0` kind included |
| `k < min |qw| |qs|` (G4, G5, I, G7, G8) | `q >= 1` | B3 goes to GE where `q = 0` (98 to 1448) | `q0` kind reaches GE without G4 |
| `j < min |x| |whatK|` (`IF`) | `zl >= 1` | B4 goes to G7 or G8 where `zl = 0` (1432) | `ml0` kind: G4 then G7 without G5 |
| `x13 != 0` (G7) | the capacity nonzero | `|whatK| >= 1` | G7 856 held; G8 856 equals G7's count, so the `cap = 0` arm of B4 and I10 is never taken but stays in the goal |
| `Hp` (every cut) | `lv.Perm (own ++ live)`, `own` fresh, `hi <= τ + δ` | the own blocks are exactly the callees' fresh blocks; `δ <= gluedP` at every cut | every visit held; `--bound` 0 failures |
| `ResultEAtH`, `ErrWordOk` (GX) | the discriminant below `errVariants = 31` | the code stores the discriminant 18 at `a0 + 8` and the tag 1 (77 to 80) | GX 1890 held, `qmis` kind |
| `roots = [] → x13 = 8` (G3) | none (an implication with a false premise) | `n >= 1` | G3 held |
| `Mks` (`QF`) | none beyond the words | stored 136 to 146 before the first G4 | G4 held; GE states `QF0` (decision 5) |

## 6. Not done here

No part is proved: parts start after the cuts freeze. The capture run is on the four guest inputs the VSO capture used; the fuzzer's `ml` is at most 10 (the guest's weights give larger ones in the capture).

## 7. Answers to review round 1 (`campaign/faithful/review-w2-ge-r1.md`)

- **GE1-1 (blocking): `B2Goal` was a tautology.** Accepted. The continuation hypothesis was the conclusion itself (`∀ i' r M, G2At .. i' .. → AtV .. 118 r M`), so the goal closed by its own hypothesis. The lead fixed `Parts.lean` in the form the review proposed: `i'` is quantified outside, the loop continuation is for `G2At .. (i' + 1) ..` only, and the exit continuation is G3's; Appendix B is the fixed file. Evidence: `lake build Rv64mcFaithful.ProofF.Whir.GluedEval.Parts` rc 0 (rebuilt here through lean-slot, `scratchpad/w2parts/ge/parts_b4.log`; its only warnings are the module-system notices of shared files outside `GluedEval/`); the reviewer's probe, `example env p i L n need : GluedEval.B2Goal env p i L n need := fun _ _ _ _ _ _ _ _ _ _ _ _ _ k _ => k`, now fails with `Type mismatch` (`k` has type `∀ r M, G2At .. (x + 1) .. → AtV .. 118 r M`, expected `∀ r M, G2At .. x .. → AtV .. 118 r M`), rerun here through `a17/run.sh` and lean-slot: `scratchpad/w2parts/ge/probe_b2.lean`, log `scratchpad/w2parts/ge/probe_b2.log` (rc 1, the one error). I also compared each of the 18 goals' continuation hypotheses with its conclusion's cut, index included: none is the conclusion. No other change to `Parts.lean` or `Cuts.lean` was needed for round 1.
- **GE1-2 (minor): the stop sites' budget inequalities.** Done in the twin (`stop_s0_s1`, `stop_s4` in `gluedeval_cuts.py`), checked on every visit from the cut's stated facts alone, not the real heap:
  - at G0, on the path that calls `subspace_roots` (`Queries`, `ml = |x|`): s0's `rootsP ml <= gluedP g x` and s1's `rootsP ml + allocP (8 n) = qδ ml n 0 <= gluedP g x` with `n = rootsLen ml`;
  - at G4 (with its stated `k < q`): s4's `qδ ml n k + atP = qδ ml n (k + 1) <= gluedP g x`, `atP = abuf (8 n)`.
  A new mutation `ge-stop-s4` (charge `at` 8 n bytes more than its `atP`) is caught at G4 (`run_ww2_ge_fuzz_mut_r2_ge-stop-s4.log`). A mutation of s0 or s1 by a few bytes is not caught because both inequalities have the slack of the later terms; that slack is the reason they hold.
- **GE1-3 (minor): independent visit counters for the ghost indices.** Done: the twin counts, per call (reset at G0), the G2 visits, the G4 visits, and each inner cut's visits since the last G4. It now requires `i` = the G2 visit number, `k` = the G4 visit number at G4, G5, I1 to I9, G7 and G8, and `j` = the cut's visit number since G4 at G5 and I1 to I9, besides the words the Lean pins them to. A new mutation `ge-cnt-j` (the counted `j` off by one) is caught at G5 (`run_ww2_ge_fuzz_mut_r2_ge-cnt-j.log`), which shows the counter is compared on every visit.
- **GE1-4 (doc).** Section 1 item 1 stands (B2 is a loop body and cannot be merged); the B2 goal's text is now in the `I10Goal`/`B6Goal` pattern, and the probe above fails as required.
- **Checked-and-holding points 1 to 7.** No change needed. The `cap.bound = {}` per-case reset in `fuzz_ge.py` (added for the review's 5211, 5212 reruns) is kept and is in force in the round-2 runs.
- **Out of scope.** The same tautology in `Closure1/Parts.lean`'s `B2Goal` belongs to that function's owner; not touched here.

## Appendix A: `Rv64mcFaithful/ProofF/Whir/GluedEval/Cuts.lean`, verbatim

```lean
/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.Cuts

  **The cut predicates of `GluedWeight::evaluate`** (`induced_weight` inlined; the map
  `campaign/faithful/maps/glued_evaluate.md`, section 5), at the program counters where its parts (`Parts.lean`) meet:
  the entry G0 (label 0), the inverses' loop head G2 (59), the subspace built G3 (83), a query's body G4 (158), the
  inner loop's head G5 (190) and its nine straight-line cuts I1 to I9 (318, 438, 575, 721, 840, 977, 1088, 1221,
  1340), a query's `what` freed G7 (1437) and the next query G8 (148), the queries done GE (1450) and the result
  stored GX (1479). The executor's pc is twice the label.

  Each cut names the frame's words and the registers the next part reads (the map's section 4 lists the liveness
  pass), the ghost allocator with the function's own blocks and the top's bound `τ + δ` (`qδ`: `subspace_roots`' peak,
  the inverses' buffer, one `Subspace::at` buffer per query begun, `gluedP`'s terms), and the Model's values so far:
  the queries' sum `tot`, the query's product `prodJ`. Inside the inner loop's body the cuts name every live word as a
  term over the iteration's words (`It`: the point's coordinate `c0`, `c1`, `what`'s value `w`, the product `p0`,
  `p1`) in the vocabulary of `clmul_low` (`cls`, `tm`, `zp`, `zq`, `zm`), `reverse_bits` (`bswap`, `sw4`, `sw2`, the
  last swap's halves `shr1`, `shl1`) and `reduce` (`hiv`, `vv`), the operands of the five carry-less products being
  `(c0, k)`, `(c1, k)` (`k = w + 1`, `mulKE`'s two `base_mul`s) and Karatsuba's `(p0, f0)`, `(p1, f1)`, `(p0 + p1, f0
  + f1)` (`f = 1 + mulKE c k`).

  `fuzz_ge.py` (`contracts/gluedeval_cuts.py`) checks the Python twin of each at every visit.

  ## Main definitions

  * `Ctx`, `Fr`, `Wt`, `Mks`, `Mk`, `Sl`, `Hp`, `PF`, `QF0`, `QF`, `IF`, `InvAt`, `qδ`
  * `stepF`, `qTerm`, `tot`, `whatK`, `prodJ`, `It`, `itOf`
  * `cls`, `tm`, `zp`, `zq`, `zm`, `sw4`, `sw2`, `shr1`, `shl1`, `hiv`, `vv`
  * `G0At`, `G2At`, `G3At`, `G4At`, `G5At`, `I1At` to `I9At`, `G7At`, `G8At`, `GEAt`, `GXAt`
-/

import Rv64mcFaithful.ProofF.Whir.Callees
import Rv64mcFaithful.ProofF.Whir.Repr
import Rv64mcFaithful.ProofF.Shared.Lemmas.FieldModel

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters Rv64mc.ProofF.Shared
open Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Shared.Contracts (EListAtH)

/-- **One call of `GluedWeight::evaluate`**: the entry's registers and memory and the contract's ghosts (the weight
and its blocks, the point, the blocks in use, the top's bound). -/
structure Ctx where
  env : EnvH
  regs : Reg → Word
  m : MachineState
  g : Model.GluedWeightRust
  gb : List Hole
  x : List E
  live : List Hole
  τ : Nat

namespace Ctx

variable (X : Ctx)

/-- The frame's base: the entry's `sp - 0x1c0`. -/
def sp : Word := X.regs .x2 + 0xfffffffffffffe40#64

/-- A frame slot. -/
def at_ (o : Nat) : Word := X.sp + BitVec.ofNat 64 o

/-- What the call may write (`GluedEvalC`'s `HeapW`). -/
def Wr : Word → Prop := HeapW X.env X.live [] (SlotOut GenF.Layouts.ResultE.byteSize) X.regs X.m

end Ctx

/-! ## The Model's values -/

/-- **One coordinate's step** of a query's product (`inducedWeightRust`'s inner fold, verbatim). -/
def stepF (product : E) (cv : E × K) : E := product * (1 + Model.mulKE cv.1 (1 + cv.2))

/-- **A query's term**: its weight times the product over the point zipped with `s.at(query)`. -/
def qTerm (s : Model.SubspaceRust) (x : List E) (wq : E × BitVec 64) : E :=
  (x.zip (s.at (BF64.ofBitVec wq.2))).foldl stepF wq.1

/-- **The sum of the first `k` queries' terms** (`inducedWeightRust`'s outer fold). -/
def tot (s : Model.SubspaceRust) (x : List E) (qw : List E) (qs : List (BitVec 64)) (k : Nat) : E :=
  ((qw.zip qs).take k).foldl (fun total wq => total + qTerm s x wq) 0

/-- **Query `k`'s `what`**: `s.at(qs[k])`. -/
def whatK (s : Model.SubspaceRust) (qs : List (BitVec 64)) (k : Nat) : List K := s.at (BF64.ofBitVec (qs.getD k 0))

/-- **Query `k`'s product after `j` coordinates**, from its weight. -/
def prodJ (s : Model.SubspaceRust) (x : List E) (qw : List E) (qs : List (BitVec 64)) (k j : Nat) : E :=
  ((x.zip (whatK s qs k)).take j).foldl stepF (qw.getD k 0)

/-- **The top's bound** at query `k` (`gluedP`'s terms): `subspace_roots`' peak, the inverses' buffer of `n` words,
`k` buffers of `Subspace::at`. -/
def qδ (ml n k : Nat) : Nat :=
  (48 * ml + 128) + allocP (GenF.Layouts.K.byteSize * n) + k * allocP (GenF.Layouts.K.byteSize * n)

/-! ## The inner body's vocabulary -/

/-- **`clmul_low`'s class `i`** of an operand. -/
def cls (a : Word) (i : Nat) : Word := a &&& Model.classMask i

/-- **Term `i` of `clmul_low`'s class-`k` sum**: `x_i * y_{(k - i) mod 4}`, the Rust's order. -/
def tm (a b : Word) (k i : Nat) : Word := cls a i * cls b ((k + 4 - i) % 4)

/-- **The first `q + 1` terms** of the class-`k` sum `z_k`. -/
def zp (a b : Word) (k : Nat) : Nat → Word
  | 0 => tm a b k 0
  | q + 1 => zp a b k q ^^^ tm a b k (q + 1)

/-- **Two terms** `i`, `j` of `z_k`. -/
def zq (a b : Word) (k i j : Nat) : Word := tm a b k i ^^^ tm a b k j

/-- **`z_k` masked to its class**, one of `clmul_low`'s four pieces. -/
def zm (a b : Word) (k : Nat) : Word := zp a b k 3 &&& Model.classMask k

/-- `reverse_bits`' first two stages: the byte swap, then the nibble swap. -/
def sw4 (x : Word) : Word := swapBits 4 0x0f0f0f0f0f0f0f0f#64 (bswap x)

/-- `reverse_bits`' third stage, the 2-bit swap. -/
def sw2 (x : Word) : Word := swapBits 2 0x3333333333333333#64 (sw4 x)

/-- The last stage's right half: `reverse = shr1 ||| shl1` (`reverse_net`). -/
def shr1 (x : Word) : Word := sw2 x >>> 1 &&& 0x5555555555555555#64

/-- The last stage's left half. -/
def shl1 (x : Word) : Word := (sw2 x &&& 0x5555555555555555#64) <<< 1

/-- **A carry-less product's high word**, as `clmul` computes it (`hi128 (Model.clmul a b)`). -/
def hiv (a b : Word) : Word := (Model.clmulLow a.reverse b.reverse).reverse >>> 1

/-- **`reduce`'s `v`**: the high word with its spill. -/
def vv (a b : Word) : Word := hiv a b ^^^ (hiv a b >>> 63 ^^^ hiv a b >>> 61 ^^^ hiv a b >>> 60)

/-- **One inner iteration's words**: the point's coordinate `c0`, `c1`, `what`'s value `w`, the product `p0`, `p1`. -/
structure It where
  c0 : Word
  c1 : Word
  w : Word
  p0 : Word
  p1 : Word

/-- `K(1) + value`. -/
def It.k (t : It) : Word := t.w ^^^ 1#64

/-- `ONE + challenge * (K(1) + value)`'s low limb. -/
def It.f0 (t : It) : Word := 1#64 ^^^ Model.baseMul t.c0 t.k

/-- Its high limb. -/
def It.f1 (t : It) : Word := Model.baseMul t.c1 t.k

/-- **Query `k`'s coordinate `j`**: `x[j]`, `what[j]` and the product after `j` coordinates. -/
def itOf (s : Model.SubspaceRust) (x : List E) (qw : List E) (qs : List (BitVec 64)) (k j : Nat) : It :=
  ⟨(Model.limbs (x.getD j 0)).1, (Model.limbs (x.getD j 0)).2, ((whatK s qs k).getD j 0).toBitVec,
    (Model.limbs (prodJ s x qw qs k j)).1, (Model.limbs (prodJ s x qw qs k j)).2⟩

/-! ## The frame -/

/-- **The frame** after the prologue: `sp`, the thirteen saved registers; the memory outside the entry's write set
kept, the static data, the code. -/
def Fr (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r .x2 = X.sp ∧
    M.getMem (X.at_ 0x1b8) = X.regs .x1 ∧ M.getMem (X.at_ 0x1b0) = X.regs .x8 ∧
    M.getMem (X.at_ 0x1a8) = X.regs .x9 ∧ M.getMem (X.at_ 0x1a0) = X.regs .x18 ∧
    M.getMem (X.at_ 0x198) = X.regs .x19 ∧ M.getMem (X.at_ 0x190) = X.regs .x20 ∧
    M.getMem (X.at_ 0x188) = X.regs .x21 ∧ M.getMem (X.at_ 0x180) = X.regs .x22 ∧
    M.getMem (X.at_ 0x178) = X.regs .x23 ∧ M.getMem (X.at_ 0x170) = X.regs .x24 ∧
    M.getMem (X.at_ 0x168) = X.regs .x25 ∧ M.getMem (X.at_ 0x160) = X.regs .x26 ∧
    M.getMem (X.at_ 0x158) = X.regs .x27 ∧
    FrameW X.Wr X.m M ∧ X.env.Static M ∧ M.code = X.m.code

/-- **The weight and the point**, kept: the weight at `a1` owning `gb`, `x`'s limbs at `a2`. -/
def Wt (X : Ctx) (M : MachineState) : Prop :=
  GluedWeightAtH M (X.regs .x11) X.g X.gb ∧ EListAtH M (X.regs .x12) (X.x.map Model.limbs)

/-- **The ghost allocator** with the function's blocks `own` (fresh) and the caller's in use, the top at most
`τ + δ`. -/
def Hp (X : Ctx) (M : MachineState) (own : List Hole) (δ : Nat) : Prop :=
  ∃ h lv, AllocAt X.env.alloc M h lv ∧ lv.Perm (own ++ X.live) ∧ (∀ b ∈ own, b ∉ X.live) ∧
    h.list.hi ≤ X.τ + δ

/-- **The slots of a `Queries` weight's call** (labels 20 to 39): the `sret` slot, the queries' and the weights'
pointers (the weight's), the allocator static, `n` and `8 n` for `n` roots. -/
def Sl (X : Ctx) (M : MachineState) (n : Nat) : Prop :=
  M.getMem (X.at_ 0x18) = X.regs .x10 ∧ M.getMem (X.at_ 0x58) = M.getMem (X.regs .x11 + 8#64) ∧
    M.getMem (X.at_ 0x50) = M.getMem (X.regs .x11 + 0x20#64) ∧
    M.getMem (X.at_ 0x38) = BitVec.ofNat 64 X.env.alloc.heap ∧ M.getMem (X.at_ 0x20) = BitVec.ofNat 64 n ∧
    M.getMem (X.at_ 0x10) = BitVec.ofNat 64 (GenF.Layouts.K.byteSize * n)

/-- **The masks' slots** (labels 136 to 146): the class masks, the bit reversal's masks, `ALLOC + 8`, the point's
cursor start, `|x|` and the zip's length `q`. -/
def Mks (X : Ctx) (M : MachineState) (q : Nat) : Prop :=
  M.getMem (X.at_ 0xe0) = 0x8888888888888888#64 ∧ M.getMem (X.at_ 0xf8) = 0x4444444444444444#64 ∧
    M.getMem (X.at_ 0xf0) = 0x2222222222222222#64 ∧ M.getMem (X.at_ 0xe8) = 0x1111111111111111#64 ∧
    M.getMem (X.at_ 0xd0) = 0x00000000ff000000#64 ∧ M.getMem (X.at_ 0xd8) = 0x0f0f0f0f0f0f0f0f#64 ∧
    M.getMem (X.at_ 0x108) = 0x3333333333333333#64 ∧ M.getMem (X.at_ 0x100) = 0x000000000000ff00#64 ∧
    M.getMem (X.at_ 0x80) = 0x0000000055555555#64 ∧
    M.getMem (X.at_ 0x28) = BitVec.ofNat 64 X.env.alloc.heap + 8#64 ∧
    M.getMem (X.at_ 0x30) = X.regs .x12 + 8#64 ∧ M.getMem (X.at_ 0x48) = X.regs .x13 ∧
    M.getMem (X.at_ 0x40) = BitVec.ofNat 64 q

/-- **The masks the query loop keeps in registers.** -/
def Mk (r : Reg → Word) : Prop :=
  r .x8 = 0x0000000000ff0000#64 ∧ r .x18 = 0x8888888888888888#64 ∧ r .x19 = 0x1111111111111111#64 ∧
    r .x20 = 0x2222222222222222#64 ∧ r .x21 = 0x00000000ff000000#64 ∧ r .x22 = 0x4444444444444444#64 ∧
    r .x25 = 0x0f0f0f0f0f0f0f0f#64

/-- **The inverses' buffer at `ptr`** owning `bI` (`8 n` bytes for `n` roots), its first `i` words the roots'
inverses (`K::inv`). -/
def InvAt (M : MachineState) (ptr : Word) (roots : List K) (i : Nat) (bI : List Hole) : Prop :=
  BufH ptr (GenF.Layouts.K.byteSize * roots.length) bI ∧
    ptr.toNat + GenF.Layouts.K.byteSize * roots.length < 2 ^ 64 ∧
    ∀ t (h : t < roots.length), t < i →
      M.getMem (ptr + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * t)) = Model.kInv (roots[t]).toBitVec

/-- **Before the subspace is built** (labels 33 to 83): the frame, the weight `Queries ml qs qw` with `ml = |x|`,
`subspace_roots(ml)`'s roots at `0x140` owning `bR`, the slots, and the registers the weight's fields went to:
`|qs|` in `x8`, `x`'s pointer in `x9`, `|qw|` in `x26`, `|x|` in `x27`. -/
def PF (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (roots : List K) (bR : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Wt X M ∧ X.g = .queries ml qs qw ∧ ml = X.x.length ∧ Model.subspaceRootsRust ml = some roots ∧
    Sl X M roots.length ∧ KVecAtH M (X.at_ 0x140) (roots.map BF64.toBitVec) bR ∧
    r .x8 = BitVec.ofNat 64 qs.length ∧ r .x9 = X.regs .x12 ∧ r .x26 = BitVec.ofNat 64 qw.length ∧
    r .x27 = X.regs .x13

/-- **The subspace built** (labels 92 to 1450): the frame, the weight, `ml = |x|`, the subspace `s` at `0x110` owning
`bR ++ bI` (the inverses' capacity `n`, their pointer again at `0x8`), the slots. -/
def QF0 (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ Wt X M ∧ X.g = .queries ml qs qw ∧ ml = X.x.length ∧ Model.SubspaceRust.new ml = some s ∧
    Sl X M s.roots.length ∧ SubspaceAtH M (X.at_ 0x110) s (bR ++ bI) ∧
    M.getMem (X.at_ 0x128) = BitVec.ofNat 64 s.roots.length ∧ M.getMem (X.at_ 0x8) = M.getMem (X.at_ 0x130)

/-- **The query loop's frame** (labels 147 to 1447): `QF0` and the masks' slots for `q` queries (the path with no
query, 98 to 1448, stores none). -/
def QF (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  QF0 X ml qs qw s bR bI r M ∧ Mks X M (min qw.length qs.length)

/-- **Inside query `k`, at coordinate `j`** (labels 190 to 1427): the query loop's frame, `k < q`, `j` below the
zip's length, `k` and the sum of the queries before at `0x68`, `0x70`, `0x78`, `what = s.at(qs[k])` at `0x140` owning
`bW`, its pointer at `0x60` and its zip's end at `0x88`, and the allocator after `k + 1` queries begun. -/
def IF (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ k < min qw.length qs.length ∧ j < min X.x.length (whatK s qs k).length ∧
    M.getMem (X.at_ 0x68) = BitVec.ofNat 64 k ∧ M.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1 ∧
    M.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2 ∧
    KVecAtH M (X.at_ 0x140) ((whatK s qs k).map BF64.toBitVec) bW ∧ M.getMem (X.at_ 0x60) = M.getMem (X.at_ 0x148) ∧
    M.getMem (X.at_ 0x88) =
      M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * min X.x.length (whatK s qs k).length) ∧
    Hp X M (bR ++ bI ++ bW) (qδ ml s.roots.length (k + 1))

/-! ## The cuts -/

/-- **G0, the entry** (label 0): the contract's `Pre` with the weight's blocks `gb`, the entry's registers and
memory, the allocator. -/
def G0At (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  r = X.regs ∧ M = X.m ∧ GluedEvalPre X.env X.g X.x X.live X.τ X.regs X.m ∧
    GluedWeightAtH X.m (X.regs .x11) X.g X.gb ∧ (∀ b ∈ X.gb, b ∈ X.live ∧ InHeapB X.env b) ∧
    (∃ h, AllocAt X.env.alloc X.m h X.live ∧ h.list.hi ≤ X.τ)

/-- **G2, the inverses' loop head** (label 59) at root `i < n`: the roots' cursor and end in `x18`, `x19`, the
buffer at `x21` with its first `i` inverses, its cursor in `x20`. -/
def G2At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (roots : List K) (i : Nat) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  PF X ml qs qw roots bR r M ∧ i < roots.length ∧ InvAt M (r .x21) roots i bI ∧
    r .x18 = M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * i) ∧
    r .x19 = M.getMem (X.at_ 0x148) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * roots.length) ∧
    r .x20 = r .x21 + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * i) ∧
    Hp X M (bR ++ bI) (qδ ml roots.length 0)

/-- **G3, the inverses done** (label 83): every inverse in the buffer at `x13` (`8`, owning nothing, where there are
no roots). -/
def G3At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (roots : List K) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  PF X ml qs qw roots bR r M ∧ InvAt M (r .x13) roots roots.length bI ∧ (roots = [] → r .x13 = 8#64) ∧
    Hp X M (bR ++ bI) (qδ ml roots.length 0)

/-- **G4, query `k`'s body** (label 158): `k < q` in `x13`, the sum of the queries before in `x15`, `x14`, `|x|` in
`x27`, the masks. -/
def G4At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k : Nat)
    (bR bI : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ Mk r ∧ k < min qw.length qs.length ∧ r .x13 = BitVec.ofNat 64 k ∧
    r .x15 = (Model.limbs (tot s X.x qw qs k)).1 ∧ r .x14 = (Model.limbs (tot s X.x qw qs k)).2 ∧
    r .x27 = X.regs .x13 ∧ Hp X M (bR ++ bI) (qδ ml s.roots.length k)

/-- **G5, the inner loop's head** (label 190) at coordinate `j`: `what`'s cursor in `x11`, the point's in `x12`
(eight past the coordinate's), the product after `j` coordinates in `x23`, `x26`, the masks. -/
def G5At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IF X ml qs qw s k j bR bI bW r M ∧ Mk r ∧
    r .x11 = M.getMem (X.at_ 0x60) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j) ∧
    r .x12 = X.regs .x12 + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * j) ∧
    r .x23 = (Model.limbs (prodJ s X.x qw qs k j)).1 ∧ r .x26 = (Model.limbs (prodJ s X.x qw qs k j)).2

/-- **An inner cut's frame**: `IF`, `what`'s cursor at `0xc8` and the point's at `0xa8`. -/
def IC (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IF X ml qs qw s k j bR bI bW r M ∧
    M.getMem (X.at_ 0xc8) = M.getMem (X.at_ 0x60) + BitVec.ofNat 64 (GenF.Layouts.K.byteSize * j) ∧
    M.getMem (X.at_ 0xa8) = X.regs .x12 + BitVec.ofNat 64 (8 + GenF.Layouts.E.byteSize * j)

/-- **I1** (label 318): `clmul_low(c0, k)`'s sixteen products summed into three spilled classes, `c0` and `k` reversed;
every live word a term of query `k`'s coordinate `j` (`itOf`). -/
def I1At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x1 = cls t.c0 3 ∧
    r .x5 = t.c1 ∧
    r .x6 = cls t.k 3 ∧
    r .x7 = cls t.c0 2 * cls t.k 1 ∧
    r .x13 = t.c0.reverse ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = cls t.k 0 ∧
    r .x17 = cls t.k 2 ∧
    r .x18 = 0x8888888888888888#64 ∧
    r .x26 = zp t.c0 t.k 3 1 ∧
    r .x30 = t.k.reverse ∧
    M.getMem (X.at_ 0x90) = zp t.c0 t.k 1 3 ∧
    M.getMem (X.at_ 0x98) = zp t.c0 t.k 0 3 ∧
    M.getMem (X.at_ 0xa0) = zp t.c0 t.k 2 3 ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xb8) = cls t.k 1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I2** (label 438): `clmul(c0, k)`: its low word and `reduce`'s `v` of its high word; every live word a term of
query `k`'s coordinate `j` (`itOf`). -/
def I2At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = t.c1 ∧
    r .x6 = cls t.k 3 ∧
    r .x10 = vv t.c0 t.k ∧
    r .x11 = Model.clmulLow t.c0 t.k ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = cls t.k 0 ∧
    r .x17 = cls t.k 2 ∧
    r .x28 = cls t.k.reverse 0 ∧
    r .x29 = cls t.k.reverse 1 ∧
    r .x30 = cls t.k.reverse 3 ∧
    r .x31 = cls t.k.reverse 2 ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xb8) = cls t.k 1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I3** (label 575): `base_mul(c0, k)` reduced; `clmul_low(c1, k)`'s classes and its reversed product; every live
word a term of query `k`'s coordinate `j` (`itOf`). -/
def I3At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x7 = Model.baseMul t.c0 t.k ∧
    r .x10 = zp t.c1 t.k 1 3 ∧
    r .x11 = zp t.c1 t.k 3 3 ∧
    r .x12 = zp t.c1 t.k 2 3 ∧
    r .x13 = Model.clmulLow t.c1.reverse t.k.reverse ∧
    r .x14 = zp t.c1 t.k 0 3 ∧
    r .x15 = 0x5555555555555555#64 ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I4** (label 721): `f0`, `base_mul(c1, k)`; `clmul_low(p0, f0)`'s classes, `p0` half reversed; every live word a
term of query `k`'s coordinate `j` (`itOf`). -/
def I4At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = zp t.p0 t.f0 3 2 ∧
    r .x7 = Model.baseMul t.c0 t.k ∧
    r .x10 = zp t.p0 t.f0 2 3 ∧
    r .x11 = zp t.p0 t.f0 1 3 ∧
    r .x12 = cls t.p0 3 * cls t.f0 0 ∧
    r .x13 = zp t.p0 t.f0 0 3 ∧
    r .x14 = sw4 t.p0 ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = t.f0 ∧
    r .x17 = Model.baseMul t.c1 t.k ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I5** (label 840): `clmul_low(p0, f0)`'s masked classes and its reversed product; every live word a term of query
`k`'s coordinate `j` (`itOf`). -/
def I5At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x10 = zm t.p0 t.f0 2 ∧
    r .x11 = zm t.p0 t.f0 1 ∧
    r .x12 = zp t.p0 t.f0 3 3 ∧
    r .x13 = zm t.p0 t.f0 0 ∧
    r .x14 = Model.clmulLow t.p0.reverse t.f0.reverse ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = t.f0 ∧
    r .x17 = Model.baseMul t.c1 t.k ∧
    M.getMem (X.at_ 0xb0) = t.p1 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I6** (label 977): `P0`'s low word and reversed product spilled; `clmul_low(p1, f1)`'s classes, `p1` half reversed;
every live word a term of query `k`'s coordinate `j` (`itOf`). -/
def I6At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = t.p1 ∧
    r .x6 = zp t.p1 t.f1 0 3 ∧
    r .x7 = zp t.p1 t.f1 3 1 ∧
    r .x10 = zp t.p1 t.f1 2 3 ∧
    r .x11 = zp t.p1 t.f1 1 3 ∧
    r .x12 = zq t.p1 t.f1 3 2 3 ∧
    r .x13 = sw2 t.p1 ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = t.f0 ∧
    r .x17 = Model.baseMul t.c1 t.k ∧
    M.getMem (X.at_ 0xa0) = (Model.clmulLow t.p0.reverse t.f0.reverse).reverse ∧
    M.getMem (X.at_ 0xb8) = Model.clmulLow t.p0 t.f0 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I7** (label 1088): `clmul_low(p1, f1)`'s pieces and its reversed product; every live word a term of query `k`'s
coordinate `j` (`itOf`). -/
def I7At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = t.p1 ∧
    r .x10 = zp t.p1 t.f1 2 3 ∧
    r .x11 = (zm t.p1 t.f1 0 ||| zm t.p1 t.f1 1) ∧
    r .x12 = zp t.p1 t.f1 3 3 ∧
    r .x13 = Model.clmulLow t.p1.reverse t.f1.reverse ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = t.f0 ∧
    r .x17 = Model.baseMul t.c1 t.k ∧
    M.getMem (X.at_ 0xa0) = (Model.clmulLow t.p0.reverse t.f0.reverse).reverse ∧
    M.getMem (X.at_ 0xb8) = Model.clmulLow t.p0 t.f0 ∧
    M.getMem (X.at_ 0xc0) = t.p0

/-- **I8** (label 1221): `P1`'s low word; the middle product's classes, `p0 + p1` half reversed; every live word a term
of query `k`'s coordinate `j` (`itOf`). -/
def I8At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = Model.clmulLow t.p1 t.f1 ∧
    r .x6 = zm t.p1 t.f1 3 ∧
    r .x7 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 0 3 ∧
    r .x12 = sw2 (t.p0 ^^^ t.p1) ∧
    r .x14 = sw2 (Model.clmulLow t.p1.reverse t.f1.reverse) ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x17 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 2 3 ∧
    r .x28 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 3 3 ∧
    r .x29 = (t.f0 ^^^ t.f1) ∧
    r .x30 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 1 3 ∧
    M.getMem (X.at_ 0xa0) = (Model.clmulLow t.p0.reverse t.f0.reverse).reverse ∧
    M.getMem (X.at_ 0xb8) = Model.clmulLow t.p0 t.f0

/-- **I9** (label 1340): the middle product's reversed product and pieces, `P0`'s high word, the masks reloaded; every
live word a term of query `k`'s coordinate `j` (`itOf`). -/
def I9At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k j : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  IC X ml qs qw s k j bR bI bW r M ∧ let t := itOf s X.x qw qs k j
    r .x5 = Model.clmulLow t.p1 t.f1 ∧
    r .x6 = zm t.p1 t.f1 3 ∧
    r .x8 = 0x0000000000ff0000#64 ∧
    r .x9 = 0x3333333333333333#64 ∧
    r .x10 = Model.clmulLow (t.p0 ^^^ t.p1).reverse (t.f0 ^^^ t.f1).reverse ∧
    r .x11 = shl1 (Model.clmulLow t.p1.reverse t.f1.reverse) ∧
    r .x12 = hiv t.p0 t.f0 ∧
    r .x13 = (zm (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 0 ||| zm (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 1) ∧
    r .x15 = 0x5555555555555555#64 ∧
    r .x16 = shr1 (Model.clmulLow t.p1.reverse t.f1.reverse) ∧
    r .x17 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 2 3 ∧
    r .x18 = 0x8888888888888888#64 ∧
    r .x19 = 0x1111111111111111#64 ∧
    r .x20 = 0x2222222222222222#64 ∧
    r .x21 = 0x00000000ff000000#64 ∧
    r .x22 = 0x4444444444444444#64 ∧
    r .x24 = 0x000000000000ff00#64 ∧
    r .x25 = 0x0f0f0f0f0f0f0f0f#64 ∧
    r .x28 = zp (t.p0 ^^^ t.p1) (t.f0 ^^^ t.f1) 3 3 ∧
    M.getMem (X.at_ 0xb8) = Model.clmulLow t.p0 t.f0

/-- **G7, `what`'s free** (label 1437): its capacity, nonzero, in `x13`; the query's term in `x23`, `x26`. -/
def G7At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k : Nat)
    (bR bI bW : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ Mk r ∧ k < min qw.length qs.length ∧ M.getMem (X.at_ 0x68) = BitVec.ofNat 64 k ∧
    M.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1 ∧
    M.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2 ∧
    KVecAtH M (X.at_ 0x140) ((whatK s qs k).map BF64.toBitVec) bW ∧ M.getMem (X.at_ 0x60) = M.getMem (X.at_ 0x148) ∧
    r .x13 = M.getMem (X.at_ 0x140) ∧ r .x13 ≠ 0#64 ∧
    r .x23 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).1 ∧
    r .x26 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).2 ∧
    Hp X M (bR ++ bI ++ bW) (qδ ml s.roots.length (k + 1))

/-- **G8, the next query** (label 148): query `k`'s term in `x23`, `x26`, its `what` freed, `k` and the sum before
it at `0x68`, `0x70`, `0x78`. -/
def G8At (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (k : Nat)
    (bR bI : List Hole) (r : Reg → Word) (M : MachineState) : Prop :=
  QF X ml qs qw s bR bI r M ∧ Mk r ∧ k < min qw.length qs.length ∧ M.getMem (X.at_ 0x68) = BitVec.ofNat 64 k ∧
    M.getMem (X.at_ 0x70) = (Model.limbs (tot s X.x qw qs k)).1 ∧
    M.getMem (X.at_ 0x78) = (Model.limbs (tot s X.x qw qs k)).2 ∧
    r .x23 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).1 ∧
    r .x26 = (Model.limbs (qTerm s X.x (qw.getD k 0, qs.getD k 0))).2 ∧
    Hp X M (bR ++ bI) (qδ ml s.roots.length (k + 1))

/-- **GE, the queries done** (label 1450): the sum of every query's term in `x15`, `x14`. -/
def GEAt (X : Ctx) (ml : Nat) (qs : List (BitVec 64)) (qw : List E) (s : Model.SubspaceRust) (bR bI : List Hole)
    (r : Reg → Word) (M : MachineState) : Prop :=
  QF0 X ml qs qw s bR bI r M ∧ r .x15 = (Model.limbs (tot s X.x qw qs (min qw.length qs.length))).1 ∧
    r .x14 = (Model.limbs (tot s X.x qw qs (min qw.length qs.length))).2 ∧
    Hp X M (bR ++ bI) (qδ ml s.roots.length (min qw.length qs.length))

/-- **GX, the result stored** (label 1479): the frame, the Model's `Option E` in the slot (`GluedEvalC`'s post), no
own block left. -/
def GXAt (X : Ctx) (r : Reg → Word) (M : MachineState) : Prop :=
  Fr X r M ∧ (match X.g.evaluate X.x with
    | some v => ResultEAtH M (X.regs .x10) (some v)
    | none => ResultEAtH M (X.regs .x10) none ∧
        ErrWordOk M (X.regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0) ∧ ¬ gluedFail X.g X.x) ∧
    Hp X M [] (gluedP X.g X.x)

end Rv64mc.ProofF.Whir.GluedEval
```

## Appendix B: `Rv64mcFaithful/ProofF/Whir/GluedEval/Parts.lean`, verbatim (with the B2 fix)

```lean
/-
  Rv64mcFaithful.ProofF.Whir.GluedEval.Parts

  **`GluedWeight::evaluate`'s parts as statements** (VSO's discipline, `StackedOpening/Parts.lean`: each part a
  `def …Goal : Prop`, proved later as a theorem of that type by its own agent). Each goal runs from one cut predicate
  of `Cuts.lean` to the next, in continuation form: from the cut's state at its pc, given a continuation from each
  cut it may reach, the run is total. The executor's pc is twice the listing's label.

  | goal | from (label) | to (labels) |
  | --- | --- | --- |
  | `B1Goal` | G0 (0) | GX (1479: `Ood`, the `Err`), G2 at root 0 (59), G3 (83, no roots) |
  | `B2Goal` | G2 (59) | G2 at root `i + 1`, G3 (83) |
  | `B3Goal` | G3 (83) | G4 at query 0 (158), GE (1450, no query) |
  | `B4Goal` | G4 (158) | G5 at coordinate 0 (190), G7 (1437), G8 (148), through 1432 where the zip is empty |
  | `I1Goal` .. `I9Goal` | G5 (190), I1 .. I8 | I1 (318) .. I9 (1340) |
  | `I10Goal` | I9 (1340) | G5 at coordinate `j + 1`, G7 (1437), G8 (148) |
  | `B5Goal` | G7 (1437) | G8 (148) |
  | `B6Goal` | G8 (148) | G4 at query `k + 1` (158), GE (1450) |
  | `B7Goal` | GE (1450) | GX (1479) |
  | `B8Goal` | GX (1479) | the return |

  ## Main definitions

  * `Fx`, `AtV`, `Stops`, `Rets`, `Entry`, `Hyp`, `B1Goal` to `B8Goal`, `I1Goal` to `I10Goal`
-/

import Rv64mcFaithful.ProofF.Whir.GluedEval.Cuts
import Rv64mcFaithful.ProofF.Whir.Contracts
import Rv64mcFaithful.ProofF.Shared.Contracts.Field
import Rv64mcFaithful.ProofF.Alloc.AllocateFirstFitDefs
import Rv64mcFaithful.ProofF.Alloc.DeallocateDefs
import Rv64mc.GenF.Tmpl.Verifier.Whir.GluedWeight.Evaluate

namespace Rv64mc.ProofF.Whir.GluedEval

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Heap Rv64mc.Heap.Llff
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts Rv64mc.ProofF.Whir
open Rv64mc.ProofF.Alloc.AllocateFirstFit (AffSpecT)
open Rv64mc.ProofF.Alloc.Deallocate (DeallocSpecTC)
open Rv64mc.GenF.Verifier.Whir.GluedWeight.Evaluate (Link tmpl)

/-- **The program and its callees**: the function's template at `i`, its links, the image's allocator, every callee's
contract (the map's section 7) at the one need `n`, and room for the frame (`0x1c0` bytes) and the deepest callee. -/
structure Fx (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n : Nat) (top : Word) (m : MachineState) :
    Prop where
  hp : p[i]? = some (tmpl L)
  hL : L.WF p
  hae : env.alloc = AllocEnv.image
  /-- The link's `ALLOCATOR` is the image's allocator static (the inlined `used` updates load it). -/
  hDA : L.d_ALLOCATOR.addr = 0xa0002008#64
  /-- The class mask `0x8888…` the prologue loads (label 105) is static data. -/
  hD8 : (L.d_c8_d07a1b83.addr, 0x8888888888888888#64) ∈ env.data
  hRoots : SubspaceRootsC env p L.subspaceRoots.idx n
  hA : AffSpecT env p L.allocateFirstFit.idx
  hInv : KInvC env p L.inv.idx n
  hEq : EqEvalC env p L.eqEval.idx n
  hAt : SubspaceAtC env p L.«at».idx n
  hD : DeallocSpecTC env p L.deallocate.idx n
  hH : HaltH env p L.halt.idx
  room : env.stackLimit.toNat + 0x1c0 + n ≤ top.toNat
  al : top.toNat % 16 = 0
  win : WindowsH env top m

/-- The run from the frame `⟨i, pc, ret, top⟩` is total. -/
abbrev AtV (p : Lprog (Op Reg) Reg) (i : Nat) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame)
    (pc : Nat) (r : Reg → Word) (M : MachineState) : Prop :=
  rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, pc, ret, top⟩ :: rest, r, M⟩

/-- **The stop continuation** `GluedEvalC` gives, its exact stop: `a0 = 2`, without `Room` at `gluedP` or at
`eq_eval`'s assertion (`gluedFail`). A part discharges its disjunct at each stop site by a named lemma (a callee's
stop condition to `¬ Room` at `gluedP` or `gluedFail`), never inside the `Ok` path. -/
def Stops (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) : Prop :=
  ∀ fr st r' m', r' .x10 = 2 ∧ (¬ Room X.env.alloc X.τ (gluedP X.g X.x) ∨ gluedFail X.g X.x) →
    rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ → Q ⟨fr :: st, r', m'⟩

/-- **The return continuation** `GluedEvalC` gives: its post with the blocks in use the entry's, under `HeapPost` at
no drift, the frame `HeapW`. -/
def Rets (X : Ctx) (p : Lprog (Op Reg) Reg) (Q : State rvIsa → Prop) (ret top : Word) (rest : List Frame) : Prop :=
  ∀ r' m', HoldsTH.post X.env
      (fun regs _m _r' m' => HeapPost X.env.alloc X.live [] X.τ 0
        (fun live' => live' = X.live ∧ (match X.g.evaluate X.x with
          | some v => ResultEAtH m' (regs .x10) (some v)
          | none => ResultEAtH m' (regs .x10) none ∧
              ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultE.Err.f0) ∧ ¬ gluedFail X.g X.x)) m')
      (HeapW X.env X.live [] (SlotOut GenF.Layouts.ResultE.byteSize)) ret top X.regs X.m r' m' →
    rvIsa.Total p stmtCtx (WinOk p) Q ⟨rest, r', m'⟩

/-- The entry's facts, as `GluedEvalC` gives them (`HoldsTH.pre`, own `[]`). -/
def Entry (X : Ctx) (need : Nat) (ret top : Word) : Prop :=
  HoldsTH.pre X.env need (fun regs m => (([] : List Hole) = [] ∧
    GluedEvalPre X.env X.g X.x X.live X.τ regs m) ∧ HeapPre X.env.alloc X.live [] X.τ m) ret top X.regs X.m

variable (env : EnvH) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (n need : Nat)

/-- What every goal assumes of the call: the context's environment, the program, the entry, the stop. -/
def Hyp (X : Ctx) (Q : State rvIsa → Prop) (ret top : Word) : Prop :=
  X.env = env ∧ Fx env p i L n top X.m ∧ Entry X need ret top ∧ Stops X p Q

/-- **B1** (labels 0 to 58, 68 to 82, 1494): the variant; `Ood`'s `eq_eval` and the dimension check's `Err` to GX;
`subspace_roots`, the inverses' buffer (its failure to `halt`), to the inverses' loop or, with no roots, past it. -/
def B1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top →
    (∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M) →
    (∀ ml qs qw roots bR bI r M, G2At X ml qs qw roots 0 bR bI r M → AtV p i Q ret top rest 118 r M) →
    (∀ ml qs qw roots bR bI r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M) →
    ∀ r M, G0At X r M → AtV p i Q ret top rest 0 r M

/-- **B2** (59 to 67): one inverse (`K::inv`). -/
def B2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw roots i' bR bI, Hyp env p i L n need X Q ret top →
    (∀ r M, G2At X ml qs qw roots (i' + 1) bR bI r M → AtV p i Q ret top rest 118 r M) →
    (∀ r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M) →
    ∀ r M, G2At X ml qs qw roots i' bR bI r M → AtV p i Q ret top rest 118 r M

/-- **B3** (83 to 147, 1448, 1449): the subspace at `0x110`, `q`, the masks; to query 0, or with no query to GE. -/
def B3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw roots bR bI, Hyp env p i L n need X Q ret top →
    (∀ s r M, G4At X ml qs qw s 0 bR bI r M → AtV p i Q ret top rest 316 r M) →
    (∀ s r M, GEAt X ml qs qw s bR bI r M → AtV p i Q ret top rest 2900 r M) →
    ∀ r M, G3At X ml qs qw roots bR bI r M → AtV p i Q ret top rest 166 r M

/-- **B4** (158 to 189, 1432 to 1436): query `k`'s weight and `Subspace::at`; to its first coordinate, or with an
empty zip to `what`'s free or the next query. -/
def B4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k bR bI, Hyp env p i L n need X Q ret top →
    (∀ bW r M, G5At X ml qs qw s k 0 bR bI bW r M → AtV p i Q ret top rest 380 r M) →
    (∀ bW r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M) →
    (∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M) →
    ∀ r M, G4At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 316 r M

/-- **I1** (190 to 317): the cursors spilled, `x[j]` and `what[j]` loaded, `clmul_low(c0, k)`'s products. -/
def I1Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I1At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 636 r M) →
    ∀ r M, G5At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 380 r M

/-- **I2** (318 to 437): `clmul(c0, k)`'s high word. -/
def I2Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I2At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 876 r M) →
    ∀ r M, I1At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 636 r M

/-- **I3** (438 to 574): `base_mul(c0, k)`; `clmul_low(c1, k)`. -/
def I3Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I3At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1150 r M) →
    ∀ r M, I2At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 876 r M

/-- **I4** (575 to 720): `base_mul(c1, k)`, `f`; `clmul_low(p0, f0)`. -/
def I4Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I4At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1442 r M) →
    ∀ r M, I3At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1150 r M

/-- **I5** (721 to 839): `clmul_low(p0, f0)`'s pieces, its reversed product. -/
def I5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I5At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1680 r M) →
    ∀ r M, I4At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1442 r M

/-- **I6** (840 to 976): `P0`'s words spilled; `clmul_low(p1, f1)`. -/
def I6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I6At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1954 r M) →
    ∀ r M, I5At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1680 r M

/-- **I7** (977 to 1087): `clmul_low(p1, f1)`'s reversed product. -/
def I7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I7At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2176 r M) →
    ∀ r M, I6At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 1954 r M

/-- **I8** (1088 to 1220): `P1`'s low word; the middle product's classes. -/
def I8Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I8At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2442 r M) →
    ∀ r M, I7At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2176 r M

/-- **I9** (1221 to 1339): the middle product's reversed product, the masks reloaded. -/
def I9Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, I9At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2680 r M) →
    ∀ r M, I8At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2442 r M

/-- **I10** (1340 to 1431): the three high words, Karatsuba's reductions (the product after `j + 1` coordinates),
the cursors advanced; to the next coordinate, or at the zip's end to `what`'s free or the next query. -/
def I10Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k j bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, G5At X ml qs qw s k (j + 1) bR bI bW r M → AtV p i Q ret top rest 380 r M) →
    (∀ r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M) →
    (∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M) →
    ∀ r M, I9At X ml qs qw s k j bR bI bW r M → AtV p i Q ret top rest 2680 r M

/-- **B5** (1437 to 1447): `what`'s free (`deallocate`, `used -= size`). -/
def B5Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k bR bI bW, Hyp env p i L n need X Q ret top →
    (∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M) →
    ∀ r M, G7At X ml qs qw s k bR bI bW r M → AtV p i Q ret top rest 2874 r M

/-- **B6** (148 to 157): the query's term added; to query `k + 1`, or after the last to GE. -/
def B6Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s k bR bI, Hyp env p i L n need X Q ret top →
    (∀ r M, G4At X ml qs qw s (k + 1) bR bI r M → AtV p i Q ret top rest 316 r M) →
    (∀ r M, GEAt X ml qs qw s bR bI r M → AtV p i Q ret top rest 2900 r M) →
    ∀ r M, G8At X ml qs qw s k bR bI r M → AtV p i Q ret top rest 296 r M

/-- **B7** (1450 to 1478): `Ok(total)` stored, the roots and the inverses freed. -/
def B7Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest ml qs qw s bR bI, Hyp env p i L n need X Q ret top →
    (∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M) →
    ∀ r M, GEAt X ml qs qw s bR bI r M → AtV p i Q ret top rest 2900 r M

/-- **B8** (1479 to 1493): the epilogue, to the return. -/
def B8Goal : Prop :=
  ∀ (X : Ctx) Q ret top rest, Hyp env p i L n need X Q ret top → Rets X p Q ret top rest →
    ∀ r M, GXAt X r M → AtV p i Q ret top rest 2958 r M

end Rv64mc.ProofF.Whir.GluedEval
```
