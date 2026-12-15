/-
  LeanVM.Guest.B1.VerifySub.Template

  `verify_sub`'s body as a template, section by section.
-/

module

public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.B1.Tables.InterfaceP
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Common.Atoms
public import Mathlib.Tactic.Continuity
public import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.B1.Sig.Frame
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# `verify_sub` as a template

The sections, in order (G = `lean_ethereum.py`), on raw value numbers (the parameters `0 .. 5`:
`pi_0`, `pi_1`, `iv_0`, `iv_1`, `g_squares`, `defer_out`):

* `vsHeadT`: the pool (`6`), the padding run (`7 .. 11`), the seed's permutation (`keccak_cells`
  over the zero state, its run `12 .. 24`), the stream (`25`), `table_rows` (`26`);
* `vsReadsT`: the eight announced words (`fs_next`, word `k` at `vsRB k`), the row counts stored in
  `table_rows`, a permutation after the first four;
* `vsSizesT`: the rate and the memory's log-size as `g`-powers, their range checks, `dims_g`
  (`119`), `kb` in the frame (`132 .. 139`) and `kappa_base` (`131`);
* `vsPushT`: the push blocks' total `g_squares[kb[src]·g^adj]`, the bus depth `g^μ` (`313`),
  `zeta` (`314`);
* `vsRootsT`: the last announced words' permutation, the root's two halves read (`fs_next_cell`,
  `328`, `331`);
* `vsPlaceT`: `certify_placement` (`334`, `335`), the stack's log `g^m` (`336`) and
  `size_sel = g^(m - 20)` (`338`) range-checked;
* `vsOodT`: the out-of-domain sample: the root's halves absorbed by the permutation drawing the
  point's first coordinate (`358`), the point (`squeeze_point_from`, at `ood_z = 359`), the value
  (`362`), whose permutation draws the first slot weight (`391`);
* `vsDepthT`: the bus depth's range check, `g^(μ - 20)` below `g^SIZE_BITS`;
* `vsFpwT`: the sixteen slot weights (`fp_w = 398`), then `β` (`654`) and its run's address (`655`);
* `vsCallsT`: `verify_bus_gkr`, `idx_tab` (`662`), `verify_tables`, the table's point copied into
  `rho` (`verify_sub_loop0`), `keccak_claims`, `verify_keccak`, which returns the ring map's first
  challenge (`719`);
* `vsMapsT`: the ring map's other fifteen challenges, stored with the first in `map_challenges`
  (`981`);
* `vsCtabT`: their Frobenius coefficients `c_table` (`982`), and `ring_switch_target` (`1495`);
* `vsLamT`: the batching challenge (`1511`) and the target: the claims but the `KECCAK` virtual
  columns', read from `claim_pool` and `col_eval_words`, and the out-of-domain value last (`2109`);
* `vsTailT`: the address of the batching challenge's run, the dispatch to `open_stacked` on the
  stack's size, the terminal, the deferred claim.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## Atoms on numbered values -/

/-- `d = p[off]`. -/
def vsLd (d p off : ℕ) : Stmt := .atom (.load (.n d) (.n p) off)

/-- `d = c`. -/
def vsConst (d : ℕ) (c : E) : Stmt := .atom (.const (.n d) c)

/-- `d = a · b`. -/
def vsMul (d a b : ℕ) : Stmt := .atom (.mul (.n d) (.n a) (.n b))

/-- `d = a + b`. -/
def vsAdd (d a b : ℕ) : Stmt := .atom (.add (.n d) (.n a) (.n b))

/-- `d = s`. -/
def vsCopy (d s : ℕ) : Stmt := .atom (.copy (.n d) (.n s))

/-- A fresh buffer of `n` words at `d`. -/
def vsAlloc (d n : ℕ) : Stmt := .atom (.hint (.alloc (.n d) n))

/-- `assert log x < log k` through `y`, `t1`, `t2`. -/
def vsRange (x y t1 t2 k : ℕ) : Stmt := .atom (.rangeCheck (.n x) (.n y) (.n t1) (.n t2) (.n k))

/-- A call on numbered values. -/
def vsCall (f : FnId) (args rets : List ℕ) : Stmt := .call f (args.map .n) (rets.map .n)

/-- The values `b, …, b + n - 1`. -/
def vsRun (b n : ℕ) : List V := (List.range n).map fun k ↦ .n (b + k)

/-- `g^WIN_TAB_AT`, the window table's offset in the exponent tables (`tabs = g_squares·g^…`). -/
def vsWinWord : E := word 133823759239872512 0

/-- `tabs` into `d`: the constant at `c`, then `g_squares · c`. -/
def vsTabsT (c d : ℕ) : List Stmt := [vsConst c vsWinWord, vsMul d 4 c]

/-- The rate values of a permutation with nothing waiting: the padding run's zeros. -/
def vsZeroRate : List V := rateIns 0 [] 8

/-! ## The sections -/

/-- The pool, the padding run, the seed (the IV and the public input over the zero state), the
stream, `table_rows`. -/
def vsHeadT : List Stmt :=
  [vsAlloc 6 Tables.nClaims] ⧺ padRunT 7 ⧺
  [permA [.n 2, .n 3, .n 0, .n 1, .n 8, .n 9, .n 10, .n 11, .n 8, .n 8, .n 9, .n 10, .n 11] (vRun 12 13) 8,
    vsAlloc 25 8192, .atom (.hint (.witness "stream" (.heap (.n 25) 0 8192))), vsAlloc 26 Tables.nTables]

/-- Announced word `k`'s value. -/
def vsRB (k : ℕ) : ℕ := 27 + 9 * k + 13 * (k / 4)

/-- Announced word `k` read; a row count (`1 ≤ k ≤ N_TABLES`) stored in `table_rows`. -/
def vsRead (k : ℕ) : List Stmt :=
  fsNextT (.n 25) k (vsRB k) ⧺ if 1 ≤ k ∧ k ≤ Tables.nTables then [vsLd (vsRB k) 26 (k - 1)] else []

/-- The rate cells of announced words `4 i .. 4 i + 3` (`fs_pack`'s, `fsNextT`'s `b + 6`, `b + 8`). -/
def vsRateOf (i : ℕ) : List V :=
  (List.range 4).flatMap fun j ↦ [.n (vsRB (4 * i + j) + 6), .n (vsRB (4 * i + j) + 8)]

/-- The eight announced words, a permutation after the first four (the next four wait for the
root's). -/
def vsReadsT : List Stmt :=
  (List.range 4).flatMap vsRead ⧺ [permA (vsRateOf 0 ++ vRun 20 5) (vRun 63 13) 8] ⧺
    (List.range 4).flatMap (fun k ↦ vsRead (4 + k))

/-- The rate and the memory's log as `g`-powers, `dims_g`, `kb` in the frame and
`kappa_base`. -/
def vsSizesT : List Stmt :=
  [vsCall fn_idx% «g_power_of_word» [vsRB 7] [112], vsConst 113 (word 2 0), vsMul 112 114 113,
    vsConst 115 (word 8 0), vsRange 114 116 117 118 115, vsAlloc 119 (Tables.nTables + 1),
    vsCall fn_idx% «g_power_of_word» [vsRB 0] [120], vsConst 121 (word 1073741824 0),
    vsRange 120 122 123 124 121, vsConst 125 (word 4294967296 0), vsConst 126 (word 2 0),
    vsMul 120 127 126, vsRange 127 128 129 130 125, vsLd 120 119 0,
    .atom (.hint (.witness "table_logs" (.heap (.n 119) 1 Tables.nTables))), vsAlloc 131 (Tables.nTables + 2),
    vsConst 132 (word 1 0), vsCopy 133 120] ⧺
  (List.range Tables.nTables).map (fun t ↦ vsLd (134 + t) 119 (1 + t)) ⧺
  (List.range (Tables.nTables + 2)).map (fun i ↦ vsLd (132 + i) 131 i)

/-- The running product after push block `b`. -/
def vsPV (b : ℕ) : ℕ := 141 + 3 * b

/-- Push block `b`: `g_squares[kb[src] · g^adj]`, multiplied in. -/
def vsPushStep (b : ℕ) : List Stmt :=
  if b = 0 then [vsMul 140 4 (132 + Tables.blockKappaSrc.getD 0 0), vsLd 141 140 (Tables.blockKappaAdj 0)]
  else [vsMul (139 + 3 * b) 4 (132 + Tables.blockKappaSrc.getD b 0),
    vsLd (140 + 3 * b) (139 + 3 * b) (Tables.blockKappaAdj b),
    vsMul (vsPV b) (vsPV (b - 1)) (140 + 3 * b)]

/-- The push blocks' total, the bus depth, `zeta`. -/
def vsPushT : List Stmt :=
  (List.range nPush).flatMap vsPushStep ⧺
    [vsCall fn_idx% «log2_ceil_in_the_exponent__L0_L34» [vsPV (nPush - 1), 4] [vsPV (nPush - 1) + 1],
      vsAlloc (vsPV (nPush - 1) + 2) 34]

/-- The last four announced words' permutation, then the root's two halves read. -/
def vsRootsT : List Stmt :=
  permA (vsRateOf 1 ++ vRun 71 5) (vRun 315 13) 8 :: fsNextCellT (.n 25) 8 328 ⧺ fsNextCellT (.n 25) 9 331

/-- `LIG_MIN_SHIFT_INV = g^-20`. -/
def vsGinv20 : E := word 14347465658197868555 0

/-- The placement, the stack's log `g^m`, `size_sel = g^(m - 20)` below `g^10`. -/
def vsPlaceT : List Stmt :=
  [vsCall fn_idx% «certify_placement» [131, 4] [334, 335],
    vsCall fn_idx% «log2_ceil_in_the_exponent__L16_L34» [334, 4] [336], vsConst 337 vsGinv20,
    vsMul 338 336 337, vsConst 339 (word 1024 0), vsRange 338 340 341 342 339]

/-- `squeeze_point_from`'s specializations for the stack logs `20 .. 30`. -/
def vsSqpNames : List FnId :=
  [fn_idx% «squeeze_point_from__L20», fn_idx% «squeeze_point_from__L21», fn_idx% «squeeze_point_from__L22»,
    fn_idx% «squeeze_point_from__L23», fn_idx% «squeeze_point_from__L24», fn_idx% «squeeze_point_from__L25»,
    fn_idx% «squeeze_point_from__L26», fn_idx% «squeeze_point_from__L27», fn_idx% «squeeze_point_from__L28»,
    fn_idx% «squeeze_point_from__L29», fn_idx% «squeeze_point_from__L30»]

/-- The out-of-domain sample: the root's halves absorbed by the permutation that draws the point's
first coordinate, its run's address, the point at `ood_z` (`squeeze_point_from`, dispatched on the
stack's size), the value read, and its permutation over the state the point's last permutation
wrote, which draws the first slot weight. -/
def vsOodT : List Stmt :=
  [permA (rateIns 2 [.n 329, .n 330, .n 332, .n 333] 8 ++ vRun 323 5) (vRun 343 13) 8] ⧺
    challengeT (.n 343) (.n 344) 356 ⧺
  [vsAlloc 359 30, addrT 360 (vRun 343 13), .dispatch (.n 338) vsSqpNames [.n 360, .n 358, .n 359] [.n 361]] ⧺
    fsNextT (.n 25) 10 362 ⧺ stLoadT (.n 361) 371 ⧺
  [permA (rateIns 1 [.n 368, .n 370] 8 ++ vRun 371 5) (vRun 376 13) 8] ⧺ challengeT (.n 376) (.n 377) 389

/-- `INV_GEN^BUS_MIN_MU = g^-20`. -/
def vsGinvBus : E := word 14347465658197868555 0

/-- The bus depth: `g^(μ - 20)` below `g^SIZE_BITS`. -/
def vsDepthT : List Stmt :=
  [vsConst 392 (word 8589934592 0), vsConst 393 vsGinvBus, vsMul 394 (vsPV (nPush - 1) + 1) 393,
    vsRange 394 395 396 397 392]

/-- The output run a slot weight's squeeze continues: the out-of-domain value's, then the previous
squeeze's. -/
def vsFpPrev (i : ℕ) : ℕ := if i = 0 then 376 else 383 + 16 * i

/-- The sixteen slot weights: the first drawn by the out-of-domain value's permutation, the others
squeezed, each stored in `fp_w`; then `β`, and the address of `β`'s run. -/
def vsFpwT : List Stmt :=
  [vsAlloc 398 16, vsLd 391 398 0] ⧺
  (List.range 15).flatMap (fun i ↦ [permA (vsZeroRate ++ vRun (vsFpPrev i + 8) 5) (vRun (399 + 16 * i) 13) 8] ⧺
    challengeT (.n (399 + 16 * i)) (.n (400 + 16 * i)) (412 + 16 * i) ⧺ [vsLd (414 + 16 * i) 398 (i + 1)]) ⧺
  [permA (vsZeroRate ++ vRun 631 5) (vRun 639 13) 8] ⧺ challengeT (.n 639) (.n 640) 652 ⧺
    [addrT 655 (vRun 639 13)]

/-- `INDEX_MLE_FACTORS`: `1 + g^(2^t)`, `t < 34`, as low limbs. -/
def vsIdxWords : List ℕ :=
  [3, 5, 17, 257, 65537, 4294967297, 26, 324, 69648, 4311744768, 281474976776219, 111669150021,
    69053, 4300293457, 18696262193434, 72058698282434911, 98799108396552526, 7508852687479268,
    313291816297575, 6076785667380547346, 13470757684146121987, 12749500389507444803,
    16291502563427555124, 5203926764172326182, 13174495406275522403, 12024447909651637748,
    13393486797395263462, 16251283266509727113, 1733189407169659335, 1771135578840730302,
    5532544551272160804, 16371482399015699131, 6656922126492271876, 13359044734667447756]

/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS) = g^110`. -/
def vsOutWord : E := word 1899956092796928 0

/-- The bus's GKR at the cursor past the eleven words read, `idx_tab`, the tables, the table's point
copied into `rho` (`verify_sub_loop0`), the Keccak reduction's claims (`keccak_claims`) and the
Keccak reduction, which returns the ring map's first challenge. -/
def vsCallsT : List Stmt :=
  [vsConst 656 (word 2048 0), vsMul 657 25 656,
    vsCall fn_idx% «verify_bus_gkr» [655, 657, vsPV (nPush - 1) + 1, vsPV (nPush - 1) + 2, 25] [658, 659, 660],
    vsAlloc 661 34, vsAlloc 662 34] ⧺
  (List.range 34).flatMap (fun t ↦ [vsConst (663 + t) (word (vsIdxWords.getD t 0) 0), vsLd (663 + t) 662 t]) ⧺
  [vsAlloc 697 4,
    vsCall fn_idx% «verify_tables» [658, 659, 0, 1, 314, 313, 119, 26, 4, 398, 654, 6, 661, 662, 660,
      697, 25] [698, 699, 700, 701, 702, 703],
    vsLd 704 119 6, vsAlloc 705 39, vsAlloc 706 64, vsAlloc 707 35, vsConst 708 (word 1 0),
    vsAdd 709 708 704, vsConst 710 (word 1 0),
    .callIf (.n 709) fn_idx% «verify_sub_loop0» [.n 710, .n 704, .n 707, .n 661],
    vsAlloc 711 (guest_const% KECCAK_OUT_WORDS + guest_const% KECCAK_IN_WORDS), vsConst 712 vsOutWord, vsMul 713 703 712,
    vsCall fn_idx% «keccak_claims» [698, 713, 711] [714, 715, 716],
    vsCall fn_idx% «verify_keccak» [714, 699, 704, 707, 711, 715, 716, 705, 706, 25] [717, 718, 719]]

/-- The value of the ring map's challenge `i`. -/
def vsCh (i : ℕ) : ℕ := if i = 0 then 720 else 725 + 17 * i

/-- The output run the ring map's squeeze `i` continues: the five words loaded through the Keccak
reduction's pointer, then the previous squeeze's. -/
def vsMapPrev (i : ℕ) : ℕ := if i = 0 then 721 else 717 + 17 * i

/-- The ring map's sixteen challenges: the first the Keccak reduction's, copied; the state its
pointer names loaded, fifteen squeezed, each copied; then stored in `map_challenges`. -/
def vsMapsT : List Stmt :=
  vsCopy 720 719 :: stLoadT (.n 717) 721 ⧺
  (List.range 15).flatMap (fun i ↦ [permA (vsZeroRate ++ vRun (vsMapPrev i) 5) (vRun (726 + 17 * i) 13) 8] ⧺
    challengeT (.n (726 + 17 * i)) (.n (727 + 17 * i)) (739 + 17 * i) ⧺ [vsCopy (742 + 17 * i) (741 + 17 * i)]) ⧺
  vsAlloc 981 16 :: (List.range 16).map (fun i ↦ vsLd (vsCh i) 981 i)

/-- The squarings of `c_table`'s term `q + 1` in block `b` (from `s`), from the previous power. -/
def vsSqT (b s q : ℕ) : List Stmt :=
  (List.range 8).map fun k ↦
    let t := s + 1 + 9 * q
    let x := if k = 0 then (if q = 0 then vsCh (8 + b) else t - 2) else t + k - 1
    vsMul (t + k) x x

/-- Block `b` of `c_table` (from `s = 983 + 64 b`): `c[8p + b] = f_p · g_b^(2^(8p))`. -/
def vsCtabBlock (b : ℕ) : List Stmt :=
  let s := 983 + 64 * b
  [vsMul s (vsCh 0) (vsCh (8 + b)), vsLd s 982 b] ⧺
  (List.range 7).flatMap fun q ↦
    let t := s + 1 + 9 * q
    vsSqT b s q ⧺ [vsMul (t + 8) (vsCh (q + 1)) (t + 7), vsLd (t + 8) 982 (8 * (q + 1) + b)]

/-- `c_table`, then `ring_switch_target`. -/
def vsCtabT : List Stmt :=
  vsAlloc 982 64 :: (List.range 8).flatMap vsCtabBlock ⧺
    [vsCall fn_idx% «ring_switch_target» [706, 981] [1495]]

/-- The virtual claims' first slot, `KECCAK_OUT_POOL`. -/
abbrev vsVirtAt : ℕ := guest_const% KECCAK_OUT_POOL

/-- The virtual claims (the `KECCAK` virtual columns'). -/
abbrev vsVirtN : ℕ := keccakVirtualColumns.length

/-- The claim of the `i`-th batched one: the `KECCAK` virtual columns' (`vsVirtN` from `vsVirtAt`)
are left out. -/
def vsKept (i : ℕ) : ℕ := if i < vsVirtAt then i else i + vsVirtN

/-- Where claim `j`'s value is: the bus's and the public input's in `claim_pool` (`6`), the
tables' column evaluations at `col_eval_words` (`703`), from `j - N_BUS_CLAIMS`. -/
def vsClaimAt (j : ℕ) : ℕ × ℕ :=
  if Tables.nBusClaims ≤ j ∧ j < Tables.nPooled then (703, j - Tables.nBusClaims) else (6, j)

/-- The power of `λ` before batched claim `i`: `λ` itself (`1511`) before the first. -/
def vsPw (i : ℕ) : ℕ := if i = 0 then 1511 else 1511 + 4 * i

/-- The target before batched claim `i`: the ring switch's (`1495`) before the first. -/
def vsTg (i : ℕ) : ℕ := if i = 0 then 1495 else 1510 + 4 * i

/-- Batched claim `i`: its value read, the target and the power updated. -/
def vsLamStep (i : ℕ) : List Stmt :=
  [vsLd (1512 + 4 * i) (vsClaimAt (vsKept i)).1 (vsClaimAt (vsKept i)).2,
    vsMul (1513 + 4 * i) (vsPw i) (1512 + 4 * i), vsAdd (1514 + 4 * i) (vsTg i) (1513 + 4 * i),
    vsMul (1515 + 4 * i) (vsPw i) 1511]

/-- The batched claims: all but the virtual columns'. -/
abbrev vsBatched : ℕ := Tables.nClaims - vsVirtN

/-- The batching challenge, squeezed from the state the ring map's last permutation wrote, and the
target: the ring switch's, the `vsBatched` batched claims, the out-of-domain value. -/
def vsLamT : List Stmt :=
  permA (vsZeroRate ++ vRun 972 5) (vRun 1496 13) 8 :: challengeT (.n 1496) (.n 1497) 1509 ⧺
    (List.range vsBatched).flatMap vsLamStep ⧺ [vsMul 2108 2107 362, vsAdd 2109 2106 2108]

/-- `open_stacked`'s specializations, in dispatch order. -/
def vsOpenNames : List FnId :=
  [fn_idx% «open_stacked__L0», fn_idx% «open_stacked__L1», fn_idx% «open_stacked__L2», fn_idx% «open_stacked__L3»,
    fn_idx% «open_stacked__L4», fn_idx% «open_stacked__L5», fn_idx% «open_stacked__L6», fn_idx% «open_stacked__L7»,
    fn_idx% «open_stacked__L8», fn_idx% «open_stacked__L9», fn_idx% «open_stacked__L10»]

/-- The address of `λ`'s run, the dispatch to `open_stacked` on the stack's size `size_sel`, the
rate `rate_sel` its first argument, the terminal, the deferred claim. -/
def vsTailT : List Stmt :=
  [addrT 2110 (vRun 1496 13)] ⧺ vsTabsT 2111 2112 ⧺
  [.dispatch (.n 338) vsOpenNames
      [.n 114, .n 2110, .n 2109, .n 328, .n 331, .n 334, .n 718, .n 2112, .n 4] (vsRun 2113 5),
    vsCall fn_idx% «check_opening_terminal» [4, 314, 661, 702, 313, 700, 120, 704, 131, 1511, 335,
      705, 982, 2114, 2115, 2116, 2117, 2113, 359, 336] []] ⧺
  (List.range 19).flatMap (fun k ↦ [vsLd (2118 + k) 314 k, vsLd (2118 + k) 5 k]) ⧺
  (List.range 4).flatMap (fun k ↦ [vsLd (2137 + k) 697 k, vsLd (2137 + k) 5 (19 + k)]) ⧺
  [vsLd 701 5 23, .ret []]

/-- **`verify_sub`'s body as a template.** -/
def vsT : List Stmt :=
  vsHeadT ⧺ vsReadsT ⧺ vsSizesT ⧺ vsPushT ⧺ vsRootsT ⧺ vsPlaceT ⧺ vsOodT ⧺ vsDepthT ⧺ vsFpwT ⧺
    vsCallsT ⧺ vsMapsT ⧺ vsCtabT ⧺ vsLamT ⧺ vsTailT

set_option maxRecDepth 100000 in
/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`'s word. -/
theorem vsOutWord_eq : vsOutWord = gen ^ 110 := by
  rw [vsOutWord, word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound; omega)]
  congr 1

/-- `LIG_MIN_SHIFT_INV = INV_GEN^BUS_MIN_MU = g^-20`. -/
theorem vsGinv20_mul : vsGinv20 * gen ^ 20 = 1 := by
  rw [show vsGinv20 = ofK (K.ofBits 14347465658197868555) by rw [vsGinv20, word_eOfNat]; rfl,
    gen_pow_eq_ofK, ← ofK_mul,
    show K.ofBits 14347465658197868555 * Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

end
end LeanVM.Guest.B1.VerifySub
