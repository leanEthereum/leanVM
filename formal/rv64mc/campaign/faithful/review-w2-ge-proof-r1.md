# Review: GluedEval proofs (012f094fd2) and VSO's last callee (178c9174ec), round 1

Scope: `git diff 000be4ed4d..178c9174ec`, 23 files (22 new in `Whir/GluedEval/`, `Whir/StackedOpening/Image.lean`).

Verdict: no blocking findings. Two medium heartbeat margins, one medium for 13 unneeded `maxRecDepth` raises, one
medium dedup, and low items.

## What holds

- Frozen files untouched: `GluedEval/Cuts.lean`, `GluedEval/Parts.lean` and `Whir/Callees.lean` (`GluedEvalC`) are
  not in the diff.
- `GluedEval.total_image` takes only `hae`, `hd` (`0x8888…` at `0xa0000348`) and `hneed`. Every callee comes from a
  proved image: `SubspaceRoots`, `AllocateFirstFit`, `KInv`, `EqEval`, `SubspaceAt` (with `Clmul`), `Deallocate`,
  `halt`, and `memmove`/`memcpy` from `Mem.Closure`.
- VSO's `total_image` keeps exactly these hypotheses: `hae` (allocator), `hdata` (`KeccakFData`, three `DataWords`
  in `env.data`), `hsl` (stack limit 8-aligned), `hd`, `hmul`, `htabS`, `htabM`, `hcfg` (`DeriveConfig.data`, which
  is `WHIR_QUERIES`), `hnich` (all membership in `env.data`), `hda` (`MaskAData`, membership in `env.data`) and the
  need `hn`. All of them are environment facts. None is a contract. `hGl` is gone and `GluedEval.total_image hae hd`
  replaces it.
- Loop measures in `GluedEval.lean`: `invs` uses `roots.length - i'`, `coords` uses
  `min X.x.length (whatK s qs k).length - j` and `queries` uses `min qw.length qs.length - k`. Each decreases from
  the cut's own bound (`h.2.1`, `h.1.2.2.1`, `h.2.2.1`), and the list each one measures stays fixed across the
  recursion.
- B1's `n = 0` branch is proved unreachable. `B1.roots_len` proves `subspaceRootsRust ml` has `ml + 1` roots, by
  induction through `rootsLoop_some`. `roots_of` and `n41_of` carry this into `N41`'s `0 < roots.length`. `sA` runs
  `rv_symTH … stop [118]` with `hpos`/`hrl` in context, so the branch to G3 is discharged. The `_` for `k3` in
  `b1_proof` is therefore sound.
- `(b1_proof (n := 688))`: `b1_proof` and every other part are generic in `n`. `688 = 1136 - 0x1c0` with
  `GenF.Needs…GluedWeight.Evaluate = 1136`, and `total`'s `n` is shared, so all parts run at the same `n`.
- The bans hold: no `sorry`, `axiom`, `native_decide`, `bv_decide`, `implemented_by`, em dash or en dash. Every line
  is at most 120 characters, counted in code points. A byte count (`awk length`) flags 25 lines that contain Unicode,
  but none is over 120 characters.
- Pins: the `#print axioms` on `total`, `total_image`, `b1_proof`, `b4_proof` and VSO's `total_image` all report
  `[propext, Classical.choice, Quot.sound]` and pass `#guard_msgs`.
- Probe: `goal-taut-probe.sh --selftest` returns all 8 controls as expected. On `GluedEval/Parts.lean` it reports 18
  goals, 18 ok, 0 tautologies, 0 inconclusive. With `THEOREMS=1` over all 22 new modules it reports 230 ok and 0
  tautologies.
- Each file compiles once, synchronously (`lake env lean --tstack=400000 -DautoImplicit=false
  -DrelaxedAutoImplicit=false -DElab.async=false`, through `lean-slot.sh`). All 23 exit with rc 0 and print no
  warnings.

## Heartbeats

Measured with `#count_heartbeats in` on scratch copies, before every declaration. The largest are:

| declaration | file | heartbeats | limit |
| --- | --- | --- | --- |
| `i1_proof` | P1 | 392,259 | 600,000 (1.53x, fine) |
| `b3_proof` | PB3 | 169,678 | default 200,000 |
| `B1.sR` | PB1 | 163,863 | default 200,000 |
| `B1.sOod` | PB1 | 131,772 | default 200,000 |
| `b4_tail` | PB4 | 88,975 | default |
| `b4_proof` | PB4 | 83,577 | default |
| `B1.s1` | PB1 | 80,285 | default |

B1's six runs measure `s0` 2,536, `s1` 80,285, `sOod` 131,772, `sErr` 8,320, `sR` 163,863 and `sA` 30,793. No
declaration exceeds 1M.

## Findings

### M1 (medium): `b3_proof` at about 170k heartbeats with no raise

`Rv64mcFaithful/ProofF/Whir/GluedEval/PB3.lean:186`. It uses 169,678 of the default 200,000, a 15% margin.

Fix: split the stretch, for example the subspace stores before `qf0_of`/`g4_of`/`ge_of` into their own run.
Otherwise add `set_option maxHeartbeats 260000 in -- one symbolic run over the stretch` (about 1.5x).

### M2 (medium): `B1.sR` at about 164k heartbeats with no raise

`Rv64mcFaithful/ProofF/Whir/GluedEval/PB1.lean:676`. It uses 163,863, an 18% margin.

Fix: as for M1. Split the run (labels 20 to 40) around `subspace_roots`' call, or add `set_option maxHeartbeats
250000 in` with a reason. `B1.sOod` (`PB1.lean:311`, 131,772) is within the 1.5x rule and needs nothing.

### M3 (medium): all 13 `maxRecDepth 20000` raises are unneeded

There are 13 raises, not 12: `P1.lean:89`, `P2.lean:21`, `P3.lean:21`, `P4.lean:22`, `P5.lean:22`, `P6.lean:22`,
`P7.lean:22`, `P8.lean:21`, `P9.lean:22`, `P10.lean:151`, `PB3.lean:184`, `PB4.lean:519` and `PB4.lean:704`.
Scratch copies of these 12 files with every `set_option maxRecDepth 20000 in` line removed compile with rc 0 and no
errors, under the same flags. The comments ("the executor's nested chain of register updates …") therefore state a
need that does not exist.

Fix: delete the 13 lines.

### M4 (medium): duplicated helpers within GluedEval/

- `B1.hi_post` (`PB1.lean:446`) and `q4_hi_post` (`PB4.lean:207`) have the same statement with the arguments
  reordered, and the same proof. Fix: keep one, in `Lemmas.lean` (or `PB7.lean`, which both files import
  transitively), and drop the other.
- `B1.shl3` (`PB1.lean:458`) is `shl3_toNat` (`PB7.lean:153`) verbatim (`K.byteSize = 8`), and `shl3_toNat` is
  already in scope in PB1 (PB1, PB2, PB7). `B1.shl3_eq` (`PB1.lean:462`) is a hypothesis-guarded special case of
  `q4_shl3` (`PB4.lean:321`), which holds unconditionally modulo `2^64`. Fix: keep one unconditional `shl3` (the
  `q4_shl3` statement) in `Lemmas.lean` and derive the `toNat` form at its two uses, then delete `B1.shl3`,
  `B1.shl3_eq` and `q4_shl3`.
- `B1.pf_keepS` (`PB1.lean:801`, about 55 lines) is `pf_keep` (`PB2.lean:25`, about 50 lines) with a weaker `hfr`
  that exempts the slot `0x110 .. 0x128`. `pf_keep` follows from it with `hfr := fun o ho _ => hfr o ho`. Fix: move
  `pf_keepS` to PB2 as `pf_keep` and adapt its one caller (`PB2.lean:111`). It then needs `fr_keepW` instead of
  `B1.fr_keep`, which `PB2.lean:43` already does.
- Deferred to dedup pass 2 (Shared): `hi_post` also exists as `StackedOpening/PA1.lean:775` (`hi_post1`),
  `StackedOpening/PA3.lean:285` and `Bus/TableSumcheck/OkStops.lean:55`.

### L1 (low): dead declarations

- `hiv_shr63` (`P10.lean:50`) has no use anywhere in `Rv64mcFaithful`.
- `own_disj` (`PB2.lean:77`) has no use anywhere in `Rv64mcFaithful`.

Fix: delete both.

### L2 (low): near-duplicates that could be unified

- `B1.fr_keep` (`PB1.lean:113`) and `fr_keepW` (`PB7.lean:77`) prove the same `Fr` from different frame hypotheses.
- `qf_keep` (`Free.lean:164`) and `qf_keepW` (`PB4.lean:49`) prove the same `QF` from different frame hypotheses.

Fix: optional. One generalized form, with `W` and a slot-wise `hsl`, would subsume each pair. Leave them if the
callers would need glue.

### L3 (low): the `q4_` prefix and the restated binders

PB4's helpers carry the parallel-writing prefix `q4_` (`PB4.lean:35` onward), while PB1 uses `namespace B1`. Fix:
rename them to plain names in `namespace B4`, or drop the prefix where nothing clashes, so that the naming does not
record how the files were written. Likewise, `b1_proof` (`PB1.lean:1046`) restates its binders because the
`variable`s live in `namespace B1`. That is acceptable.

### L4 (low): part pins missing in 16 files

`P1` to `P10`, `PB2`, `PB3` and `PB5` to `PB8` have no `#print axioms` pin for their part, while `PB1` and `PB4` do,
as does every part in `ReadOod/`, `NovelEval/`, `Closure1/` and `StackedOpening/`. Soundness is covered
transitively by `total_image`'s pin. Fix: add the `/-- info: … -/ #guard_msgs in #print axioms …` trailer to each,
for consistency and local failure attribution.

### L5 (low): docstrings

- `PB1.lean:961` (`sA`) writes `allocate_first_fit(8 n, 8)`. The module doc (`PB1.lean:7`) writes
  `allocate_first_fit(ALLOC + 8, 8, 8 n)`, and the contract's order is (self, align, size). Fix: make the docstring
  `allocate_first_fit(ALLOC + 8, 8, 8 n)`.
- `GluedEval/Image.lean:44`: the `(n := 688)` would read better on `total`, as `total (n := 688) b1_proof …`,
  mirroring VSO's `total (n := 1536)`. Style only.
- VSO's `Image.lean` module doc and theorem docstring are accurate. They list every remaining hypothesis and drop
  the `GluedEvalC` mention. I found no measurements or history in the comments of the 23 files.

## Not checked

- I did not rebuild the dependency cone with `lake build`. Each file was elaborated against the existing `.olean`s
  of its imports.
