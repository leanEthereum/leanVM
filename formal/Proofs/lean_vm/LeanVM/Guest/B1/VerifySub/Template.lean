/-
  LeanVM.Guest.B1.VerifySub.Template

  `verify_sub`'s body as a template, section by section.
-/

module

public import LeanVM.Guest.KernelLit
public import LeanVM.Guest.B1.Fs.Templates
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
public import LeanVM.Guest.B1.Tables.InterfaceP
import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Common.Atoms
public import LeanVM.Guest.B1.Eq.EqTree
public import Mathlib.Tactic.Continuity
public import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.B1.Sig.Frame
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Guest.LitRef
import LeanVM.Facts.LayoutNumbers

/-!
# `verify_sub` as a template

The sections, in order (G = `Guest/Program`), on raw value numbers (the parameters `0 .. 5`:
`pi_0`, `pi_1`, `iv_0`, `iv_1`, `g_squares`, `defer_out`):

* `vsHeadT`: the pool (`6`), the padding run (`7 .. 11`), the seed's permutation (`keccak_cells`
  over the zero state, its run `12 .. 24`), the `stream`, `table_rows`;
* `vsReadsT`: the eight announced words (`fs_next`, word `k` at `vsRB k`), the row counts stored in
  `table_rows`, a permutation after the first four;
* `vsSizesT`: the rate and the memory's log-size as `g`-powers, their range checks, `dims_g`
  (`dims_g`), `kb` in the frame (`kb[0]` to `kb[7]`) and `kappa_base`;
* `vsPushT`: the push blocks' total `g_squares[kb[src]·g^adj]`, the bus depth `g^μ` (`g_bus_mu`),
  `zeta`;
* `vsRootsT`: the last announced words' permutation, the root's two halves read (`fs_next_cell`,
  `x@9`, `x@10`);
* `vsPlaceT`: `certify_placement` (`g_total`, `col_offsets`), the stack's log `g^m` (`gmv`) and
  `size_sel = g^(m - 20)` (`size_sel`) range-checked;
* `vsOodT`: the out-of-domain sample: the root's halves absorbed by the permutation drawing the
  point's first coordinate (`ood_r`), the point (`squeeze_point_from`, at `ood_z`), the value
  (`x@11`), whose permutation draws the slot point's first challenge (`slot_ch[0]`);
* `vsDepthT`: the bus depth's range check, `g^(μ - 20)` below `g^SIZE_BITS`;
* `vsFpwT`: the slot point (`bc_point`), the slot weights `eq(bc_point, ·)` (`eqtree` into
  `fp_tree`, `fp_w` its last level), then `β` (`beta`) and its run's address (`fs0@2~4`);
* `vsCallsT`: `verify_bus_gkr`, `idx_tab`, `verify_tables` (`fp_w`), the table's
  point copied into `rho` (`verify_sub_loop0`), `keccak_claims`, `verify_keccak`, which returns the
  ring map's first challenge (`map_first`);
* `vsMapsT`: the ring map's other fifteen challenges, stored with the first in `map_challenges`
  (`map_challenges`);
* `vsCtabT`: their Frobenius coefficients `c_table`, and `ring_switch_target` (`target@1`);
* `vsLamT`: the batching challenge (`lambda`) and the target: the claims but the `KECCAK` virtual
  columns', read from `claim_pool` and `col_eval_words`, and the out-of-domain value last (`batch_target`);
* `vsTailT`: the address of the batching challenge's run, the dispatch to `open_stacked` on the
  stack's size, the terminal, the deferred claim.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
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
def vsWinWord : E := word 535295036959490048 0

/-- `tabs` into `d`: the constant at `c`, then `g_squares · c`. -/
def vsTabsT (c d : ℕ) : List Stmt := [vsConst c vsWinWord, vsMul d v% "g_squares" c]

/-- The rate values of a permutation with nothing waiting: the padding run's zeros. -/
def vsZeroRate : List V := rateIns 0 [] 8

/-! ## The sections -/

/-- The pool, the padding run, the seed (the IV and the public input over the zero state), the
stream, `table_rows`. -/
def vsHeadT : List Stmt :=
  [vsAlloc v% "claim_pool" Tables.nClaims] ⧺ padRunT 7 ⧺
  [permA (.n v% "iv_0" :: .n v% "iv_1" :: .n v% "pi_0" :: .n v% "pi_1" :: List.replicate 6 (.n v% "zero") ++ vRun
      (v% "zero" + 1) 2) (vRun 11 12),
    vsAlloc v% "stream" 4096, .atom (.hint (.witness "stream" (.heap (.n v% "stream") 0 4096))),
        vsAlloc v% "table_rows" Tables.nTables]

/-- Announced word `k`'s value. -/
def vsRB (k : ℕ) : ℕ := v% "x@1" + 9 * k + 12 * (k / 4)

/-- Announced word `k` read; a row count (`1 ≤ k ≤ N_TABLES`) stored in `table_rows`. -/
def vsRead (k : ℕ) : List Stmt :=
  fsNextT (.n v% "stream") k (vsRB k) ⧺ if 1 ≤ k ∧ k ≤ Tables.nTables then [vsLd (vsRB k) v% "table_rows" (k - 1)] else
      []

/-- The rate cells of announced words `4 i .. 4 i + 3` (`fs_pack`'s, `fsNextT`'s `b + 6`, `b + 8`). -/
def vsRateOf (i : ℕ) : List V :=
  (List.range 4).flatMap fun j ↦ [.n (vsRB (4 * i + j) + 6), .n (vsRB (4 * i + j) + 8)]

/-- The eight announced words, a permutation after the first four (the next four wait for the
root's). -/
def vsReadsT : List Stmt :=
  (List.range 4).flatMap vsRead ⧺ [permA (vsRateOf 0 ++ vRun 19 4) (vRun v% "reads_run[0]" 12)] ⧺
    (List.range 4).flatMap (fun k ↦ vsRead (4 + k))

/-- The rate and the memory's log as `g`-powers, `dims_g`, `kb` in the frame and
`kappa_base`. -/
def vsSizesT : List Stmt :=
  [vsCall fn_idx% «g_power_of_word» [vsRB 7] [v% "rate_sel~0"], vsConst v% "rate_sel~1" (word 2 0),
    vsMul v% "rate_sel~0" v% "rate_sel" v% "rate_sel~1",
    vsConst v% "s13#0" (word 8 0), vsRange v% "rate_sel" v% "s13#1" v% "s13#2" v% "s13#3" v% "s13#0",
        vsAlloc v% "dims_g" (Tables.nTables + 1),
    vsCall fn_idx% «g_power_of_word» [vsRB 0] [v% "g_log_mem"], vsConst v% "s16#0" (word 1073741824 0),
    vsRange v% "g_log_mem" v% "s16#1" v% "s16#2" v% "s16#3" v% "s16#0", vsConst v% "s17#0" (word 4294967296 0),
        vsConst v% "s17#1" (word 2 0),
    vsMul v% "g_log_mem" v% "s17#2" v% "s17#1", vsRange v% "s17#2" v% "s17#3" v% "s17#4" v% "s17#5" v% "s17#0",
        vsLd v% "g_log_mem" v% "dims_g" 0,
    .atom (.hint (.witness "table_logs" (.heap (.n v% "dims_g") 1 Tables.nTables))),
    vsAlloc v% "kappa_base" (Tables.nTables + 2),
    vsConst v% "kb[0]" (word 1 0), vsCopy v% "kb[1]" v% "g_log_mem"] ⧺
  (List.range Tables.nTables).map (fun t ↦ vsLd (v% "kb[2]" + t) v% "dims_g" (1 + t)) ⧺
  (List.range (Tables.nTables + 2)).map (fun i ↦ vsLd (v% "kb[0]" + i) v% "kappa_base" i)

/-- The running product after push block `b`. -/
def vsPV (b : ℕ) : ℕ := v% "push_acc[0]" + 3 * b

/-- Push block `b`: `g_squares[kb[src] · g^adj]`, multiplied in. -/
def vsPushStep (b : ℕ) : List Stmt :=
  if b = 0 then [vsMul v% "push_ptr[0]" v% "g_squares" (v% "kb[0]" + Tables.blockKappaSrc.getD 0 0),
      vsLd v% "push_acc[0]" v% "push_ptr[0]" (Tables.blockKappaAdj 0)]
  else [vsMul (lit% (v% "push_ptr[0]" - 1) + 3 * b) v% "g_squares" (v% "kb[0]" + Tables.blockKappaSrc.getD b 0),
    vsLd (v% "push_ptr[0]" + 3 * b) (lit% (v% "push_ptr[0]" - 1) + 3 * b) (Tables.blockKappaAdj b),
    vsMul (vsPV b) (vsPV (b - 1)) (v% "push_ptr[0]" + 3 * b)]

/-- The push blocks' total, the bus depth, `zeta`. -/
def vsPushT : List Stmt :=
  (List.range nPush).flatMap vsPushStep ⧺
    [vsCall fn_idx% «log2_ceil_in_the_exponent__L0_L34» [vsPV (nPush - 1), v% "g_squares"] [vsPV (nPush - 1) + 1],
      vsAlloc (vsPV (nPush - 1) + 2) 34]

/-- The last four announced words' permutation, then the root's two halves read. -/
def vsRootsT : List Stmt :=
  permA (vsRateOf 1 ++ vRun v% "reads_cap" 4) (vRun v% "reads_run[1]" 12) :: fsNextCellT (.n v% "stream") 8 v% "x@9" ⧺
      fsNextCellT (.n v% "stream") 9 v% "x@10"

/-- `LIG_MIN_SHIFT_INV = g^-20`. -/
def vsGinv20 : E := word 14347465658197868555 0

/-- The placement, the stack's log `g^m`, `size_sel = g^(m - 20)` below `g^12`. -/
def vsPlaceT : List Stmt :=
  [vsCall fn_idx% «certify_placement» [v% "kappa_base", v% "g_squares"] [v% "g_total", v% "col_offsets"],
    vsCall fn_idx% «log2_ceil_in_the_exponent__L16_L34» [v% "g_total", v% "g_squares"] [v% "gmv"],
        vsConst v% "size_sel~0" vsGinv20,
    vsMul v% "size_sel" v% "gmv" v% "size_sel~0", vsConst v% "s37#0" (word 4096 0),
        vsRange v% "size_sel" v% "s37#1" v% "s37#2" v% "s37#3" v% "s37#0"]

/-- `squeeze_point_from`'s specializations for the stack logs `20 .. 32`. -/
def vsSqpNames : List FnId :=
  [fn_idx% «squeeze_point_from__L20», fn_idx% «squeeze_point_from__L21», fn_idx% «squeeze_point_from__L22»,
    fn_idx% «squeeze_point_from__L23», fn_idx% «squeeze_point_from__L24», fn_idx% «squeeze_point_from__L25»,
    fn_idx% «squeeze_point_from__L26», fn_idx% «squeeze_point_from__L27», fn_idx% «squeeze_point_from__L28»,
    fn_idx% «squeeze_point_from__L29», fn_idx% «squeeze_point_from__L30», fn_idx% «squeeze_point_from__L31»,
    fn_idx% «squeeze_point_from__L32»]

/-- The out-of-domain sample: the root's halves absorbed by the permutation that draws the point's
first coordinate, its run's address, the point at `ood_z` (`squeeze_point_from`, dispatched on the
stack's size), the value read, and its permutation over the state the point's last permutation
wrote, which draws the slot point's first challenge. -/
def vsOodT : List Stmt :=
  [permA (rateIns 2 [.n v% "rate[0]@3", .n v% "rate[1]@3", .n v% "rate[2]@3", .n v% "rate[3]@3"] 8 ++ vRun
      v% "root_cap" 5) (vRun v% "ood_run" 12)] ⧺
    challengeT (.n v% "ood_run") (.n v% "ood_run[1]") v% "ood_r~0" ⧺
  [vsAlloc v% "ood_z" 32, addrT v% "fs0@1~1" (vRun v% "ood_run" 12),
    .dispatch (.n v% "size_sel") vsSqpNames [.n v% "fs0@1~1", .n v% "ood_r", .n v% "ood_z"] [.n v% "fs0@1"]] ⧺
    fsNextT (.n v% "stream") 10 v% "x@11" ⧺ stLoadT (.n v% "fs0@1") v% "value_cap" ⧺
  [permA (rateIns 1 [.n v% "rate[0]@4", .n v% "rate[1]@4"] 8 ++ vRun v% "value_cap" 4)
      (vRun v% "slot_run[0]" 12)] ⧺ challengeT (.n v% "slot_run[0]") (.n v% "slot_run[0][1]") v% "slot_ch[0]~0"

/-- `INV_GEN^BUS_MIN_MU = g^-20`. -/
def vsGinvBus : E := word 14347465658197868555 0

/-- The bus depth: `g^(μ - 20)` below `g^SIZE_BITS`. -/
def vsDepthT : List Stmt :=
  [vsConst v% "s45#0" (word 8589934592 0), vsConst v% "s45#1" vsGinvBus,
    vsMul v% "s45#2" (vsPV (nPush - 1) + 1) v% "s45#1",
    vsRange v% "s45#2" v% "s45#3" v% "s45#4" v% "s45#5" v% "s45#0"]

/-- The output run a slot challenge's squeeze continues: the out-of-domain value's, then the
previous squeeze's. -/
def vsFpPrev (i : ℕ) : ℕ := if i = 0 then v% "slot_run[0]" else lit% (v% "slot_run[1]" - 15) + 15 * i

/-- One slot challenge's squeeze, challenge and store. -/
def vsFpwBlk (i : ℕ) : List Stmt :=
  [permA (vsZeroRate ++ vRun (vsFpPrev i + 8) 4) (vRun (v% "slot_run[1]" + 15 * i) 12)] ⧺
    challengeT (.n (v% "slot_run[1]" + 15 * i)) (.n (v% "slot_run[1][1]" + 15 * i)) (v% "slot_ch[1]~0" + 15 * i) ⧺
    [vsLd (v% "slot_ch[1]" + 15 * i) v% "bc_point" (i + 1)]

/-- The slot point `bc_point`: its first challenge drawn by the out-of-domain value's
permutation, the other three squeezed, each stored; the slot weights `eq(bc_point, ·)`, an
`eqtree` into `fp_tree` (`fp_tree`, from `fp_tree~0`), whose last level is `fp_w`; then `β`, and the address
of `β`'s run. -/
def vsFpwT : List Stmt :=
  [vsAlloc v% "bc_point" busBits, vsLd v% "slot_ch[0]" v% "bc_point" 0] ⧺
  (List.range (busBits - 1)).flatMap vsFpwBlk ⧺
  [vsAlloc v% "fp_tree" (2 * 2 ^ busBits - 2)] ⧺ eqtreeT (.n v% "bc_point") (.n v% "fp_tree") 0 v% "fp_tree~0" busBits ⧺
  [permA (vsZeroRate ++ vRun v% "beta_cap" 4) (vRun v% "beta_run" 12)] ⧺
      challengeT (.n v% "beta_run") (.n v% "beta_run[1]") v% "beta~0" ⧺
    [addrT v% "fs0@2~4" (vRun v% "beta_run" 12)]

/-- `INDEX_MLE_FACTORS`: `1 + g^(2^t)`, `t < 34`, as low limbs. -/
def vsIdxWords : List ℕ :=
  [3, 5, 17, 257, 65537, 4294967297, 26, 324, 69648, 4311744768, 281474976776219, 111669150021,
    69053, 4300293457, 18696262193434, 72058698282434911, 98799108396552526, 7508852687479268,
    313291816297575, 6076785667380547346, 13470757684146121987, 12749500389507444803,
    16291502563427555124, 5203926764172326182, 13174495406275522403, 12024447909651637748,
    13393486797395263462, 16251283266509727113, 1733189407169659335, 1771135578840730302,
    5532544551272160804, 16371482399015699131, 6656922126492271876, 13359044734667447756]

/-- `g^(N_TUPLE_SLOTS - 2) = g^14`, `fp_w`'s offset in `fp_tree`. -/
def vsFpwWord : E := word 16384 0

/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`, as the data writes it. -/
kernel_lit compiled vsOutWordN : ℕ := (gpowK Tables.virtEval).lane.toNat

/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)` (`vsOutWord_eq`). -/
def vsOutWord : E := word (lit% vsOutWordN) 0

/-- The bus's GKR at the cursor past the eleven words read, `idx_tab`, the tables, the table's point
copied into `rho` (`verify_sub_loop0`), the Keccak reduction's claims (`keccak_claims`) and the
Keccak reduction, which returns the ring map's first challenge. -/
def vsCallsT : List Stmt :=
  [vsConst v% "fs0@2~5" (word 2048 0), vsMul v% "fs0@2~6" v% "stream" v% "fs0@2~5",
    vsCall fn_idx% «verify_bus_gkr» [v% "fs0@2~4", v% "fs0@2~6", vsPV (nPush - 1) + 1, vsPV (nPush - 1) + 2,
        v% "stream"] [v% "fs0@2", v% "cursor@1", v% "gkr_leaves"],
    vsAlloc v% "chi" 34, vsAlloc v% "idx_tab" 34] ⧺
  (List.range 34).flatMap (fun t ↦ [vsConst (v% "idx[0]" + t) (word (vsIdxWords.getD t 0) 0),
      vsLd (v% "idx[0]" + t) v% "idx_tab" t]) ⧺
  [vsConst v% "fp_w~0" vsFpwWord, vsMul v% "fp_w" v% "fp_tree" v% "fp_w~0",
    vsCall fn_idx% «verify_tables» [v% "fs0@2", v% "cursor@1", v% "pi_0", v% "pi_1", v% "zeta", v% "g_bus_mu",
        v% "dims_g", v% "table_rows", v% "g_squares", v% "fp_w", v% "beta", v% "claim_pool", v% "chi",
        v% "idx_tab", v% "gkr_leaves",
      v% "stream"] [v% "fs0@3", v% "cursor@2", v% "g_zc_n", v% "bc_value", v% "r_word", v% "col_eval_words"],
    vsLd v% "tau_keccak_g" v% "dims_g" 6, vsAlloc v% "z_vals" 39, vsAlloc v% "slices" 64, vsAlloc v% "rho" 35,
        vsConst v% "s63#0" (word 1 0),
    vsAdd v% "s63#1" v% "s63#0" v% "tau_keccak_g", vsConst v% "s63#2" (word 1 0),
    .callIf (.n v% "s63#1") fn_idx% «verify_sub_loop0» [.n v% "s63#2", .n v% "tau_keccak_g", .n v% "rho", .n v% "chi"],
    vsAlloc v% "word_weights" (guest_const% KECCAK_OUT_WORDS + guest_const% KECCAK_IN_WORDS),
        vsConst v% "out_weights~0" vsOutWord, vsMul v% "out_weights" v% "col_eval_words" v% "out_weights~0",
    vsCall fn_idx% «keccak_claims» [v% "r_word", v% "out_weights", v% "word_weights"] [v% "out_claim", v% "in_claim"],
    vsCall fn_idx% «verify_keccak» [v% "fs0@3", v% "cursor@2", v% "tau_keccak_g", v% "rho", v% "word_weights",
        v% "out_claim", v% "in_claim", v% "z_vals", v% "slices", v% "stream"] [v% "sp", v% "cursor@3", v% "map_first"]]

/-- The value of the ring map's challenge `i`. -/
def vsCh (i : ℕ) : ℕ := if i = 0 then v% "map_ch[0]" else lit% (v% "map_ch[1]" - 16) + 16 * i

/-- The output run the ring map's squeeze `i` continues: the four words loaded through the Keccak
reduction's pointer, then the previous squeeze's. -/
def vsMapPrev (i : ℕ) : ℕ := if i = 0 then v% "map_cap" else
    lit% (v% "map_run[1]" + 8 - 16) + 16 * i

/-- The block of the ring map's squeeze `i`: the permutation, its challenge copied. -/
def vsMapSqz (i : ℕ) : List Stmt :=
  [permA (vsZeroRate ++ vRun (vsMapPrev i) 4) (vRun (v% "map_run[1]" + 16 * i) 12)] ⧺
    challengeT (.n (v% "map_run[1]" + 16 * i)) (.n (v% "map_run[1][1]" + 16 * i)) (v% "map_ch[1]~0" + 16 * i) ⧺
    [vsCopy (v% "map_ch[1]" + 16 * i) (v% "map_ch[1]~2" + 16 * i)]

/-- The ring map's sixteen challenges: the first the Keccak reduction's, copied; the state its
pointer names loaded, fifteen squeezed, each copied; then stored in `map_challenges`. -/
def vsMapsT : List Stmt :=
  vsCopy v% "map_ch[0]" v% "map_first" :: stLoadT (.n v% "sp") v% "map_cap" ⧺
  (List.range 15).flatMap vsMapSqz ⧺
  vsAlloc v% "map_challenges" 16 :: (List.range 16).map (fun i ↦ vsLd (vsCh i) v% "map_challenges" i)

/-- The squarings of `c_table`'s term `q + 1` in block `b` (from `s`), from the previous power. -/
def vsSqT (b s q : ℕ) : List Stmt :=
  (List.range 8).map fun k ↦
    let t := s + 1 + 9 * q
    let x := if k = 0 then (if q = 0 then vsCh (8 + b) else t - 2) else t + k - 1
    vsMul (t + k) x x

/-- Block `b` of `c_table` (from `s`): `c[8p + b] = f_p · g_b^(2^(8p))`. -/
def vsCtabBlock (b : ℕ) : List Stmt :=
  let s := v% "c_term[0]" + 64 * b
  [vsMul s (vsCh 0) (vsCh (8 + b)), vsLd s v% "c_table" b] ⧺
  (List.range 7).flatMap fun q ↦
    let t := s + 1 + 9 * q
    vsSqT b s q ⧺ [vsMul (t + 8) (vsCh (q + 1)) (t + 7), vsLd (t + 8) v% "c_table" (8 * (q + 1) + b)]

/-- `c_table`, then `ring_switch_target`. -/
def vsCtabT : List Stmt :=
  vsAlloc v% "c_table" 64 :: (List.range 8).flatMap vsCtabBlock ⧺
    [vsCall fn_idx% «ring_switch_target» [v% "slices", v% "map_challenges"] [v% "target@1"]]

/-- The claim of the `i`-th batched one: the `KECCAK` virtual columns' (`nVirtualCols` from
`Tables.virtAt`) are left out. -/
def vsKept (i : ℕ) : ℕ := if i < Tables.virtAt then i else i + lit% nVirtualCols

/-- Where claim `j`'s value is: the bus's in `claim_pool` (`6`), the
tables' column evaluations at `col_eval_words`, from `j - N_BUS_CLAIMS`. -/
def vsClaimAt (j : ℕ) : ℕ × ℕ :=
  if Tables.nBusClaims ≤ j then (v% "col_eval_words", j - Tables.nBusClaims) else (6, j)

/-- The power of `λ` before batched claim `i`: `λ` itself (`lambda`) before the first. -/
def vsPw (i : ℕ) : ℕ := if i = 0 then v% "lambda" else lit% (v% "lam_pow[1]" - 4) + 4 * i

/-- The target before batched claim `i`: the ring switch's (`target@1`) before the first. -/
def vsTg (i : ℕ) : ℕ := if i = 0 then v% "target@1" else lit% (v% "lam_target[1]" - 4) + 4 * i

/-- Batched claim `i`: its value read, the target and the power updated. -/
def vsLamStep (i : ℕ) : List Stmt :=
  [vsLd (v% "lam_claim[0]" + 4 * i) (vsClaimAt (vsKept i)).1 (vsClaimAt (vsKept i)).2,
    vsMul (v% "lam_prod[0]" + 4 * i) (vsPw i) (v% "lam_claim[0]" + 4 * i),
        vsAdd (v% "lam_target[1]" + 4 * i) (vsTg i) (v% "lam_prod[0]" + 4 * i),
    vsMul (v% "lam_pow[1]" + 4 * i) (vsPw i) v% "lambda"]

/-- The batched claims: all but the virtual columns'. -/
abbrev vsBatched : ℕ := Tables.nClaims - lit% nVirtualCols

/-- The batching challenge, squeezed from the state the ring map's last permutation wrote, and the
target: the ring switch's, the `vsBatched` batched claims, the out-of-domain value. -/
def vsLamT : List Stmt :=
  permA (vsZeroRate ++ vRun v% "lambda_cap" 4) (vRun v% "lambda_run" 12) :: challengeT (.n v% "lambda_run")
      (.n v% "lambda_run[1]") v% "lambda~0" ⧺
    (List.range vsBatched).flatMap vsLamStep ⧺ [vsMul lit% (vsPw vsBatched + 1) lit% (vsPw vsBatched) v% "x@11",
        vsAdd v% "batch_target" lit% (vsTg vsBatched) lit% (vsPw vsBatched + 1)]

/-- `open_stacked`'s specializations, in dispatch order. -/
def vsOpenNames : List FnId :=
  [fn_idx% «open_stacked__L0», fn_idx% «open_stacked__L1», fn_idx% «open_stacked__L2», fn_idx% «open_stacked__L3»,
    fn_idx% «open_stacked__L4», fn_idx% «open_stacked__L5», fn_idx% «open_stacked__L6», fn_idx% «open_stacked__L7»,
    fn_idx% «open_stacked__L8», fn_idx% «open_stacked__L9», fn_idx% «open_stacked__L10», fn_idx% «open_stacked__L11»,
    fn_idx% «open_stacked__L12»]

/-- The address of `λ`'s run, the dispatch to `open_stacked` on the stack's size `size_sel`, the
rate `rate_sel` its first argument, the terminal, the deferred claim. -/
def vsTailT : List Stmt :=
  [addrT v% "sumcheck_target~1" (vRun v% "lambda_run" 12)] ⧺ vsTabsT v% "tabs_at" v% "sumcheck_target~3" ⧺
  [.dispatch (.n v% "size_sel") vsOpenNames
      [.n v% "rate_sel", .n v% "sumcheck_target~1", .n v% "batch_target", .n v% "x@9", .n v% "x@10", .n v% "g_total",
        .n v% "cursor@3", .n v% "sumcheck_target~3", .n v% "g_squares"] (vsRun v% "sumcheck_target" 5),
    vsCall fn_idx% «check_opening_terminal» [v% "g_squares", v% "zeta", v% "chi", v% "g_bus_mu", v% "g_zc_n",
        v% "tau_keccak_g", v% "kappa_base", v% "lambda", v% "col_offsets",
      v% "z_vals", v% "c_table", v% "point", v% "point1", v% "inner_total", v% "yr_at_tail", v% "sumcheck_target",
          v% "ood_z", v% "gmv"] []] ⧺
  (List.range 19).flatMap (fun k ↦ [vsLd (v% "zeta_word[0]" + k) v% "zeta" k,
      vsLd (v% "zeta_word[0]" + k) v% "defer_out" k]) ⧺
  (List.range 4).flatMap (fun k ↦ [vsLd (v% "bc_word[0]" + k) v% "bc_point" k,
      vsLd (v% "bc_word[0]" + k) v% "defer_out" (19 + k)]) ⧺
  [vsLd v% "bc_value" v% "defer_out" 23, .ret []]

/-- **`verify_sub`'s body as a template.** -/
def vsT : List Stmt :=
  vsHeadT ⧺ vsReadsT ⧺ vsSizesT ⧺ vsPushT ⧺ vsRootsT ⧺ vsPlaceT ⧺ vsOodT ⧺ vsDepthT ⧺ vsFpwT ⧺
    vsCallsT ⧺ vsMapsT ⧺ vsCtabT ⧺ vsLamT ⧺ vsTailT

/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`'s word. -/
theorem vsOutWord_eq : vsOutWord = gen ^ lit% Tables.virtEval := by
  rw [vsOutWord, word_eOfNat, gen_pow_eq_ofK, ← gpowK_eq (by unfold u128Bound; omega)]
  exact congrArg ofK (by decide +kernel : K.ofBits lit% vsOutWordN = gpowK lit% Tables.virtEval)

/-- `fp_w`'s offset in `fp_tree`. -/
theorem vsFpwWord_eq : vsFpwWord = gen ^ (2 ^ busBits - 2) := by
  rw [vsFpwWord, show (16384 : ℕ) = 2 ^ (2 ^ busBits - 2) from rfl]
  exact word_two_pow (by decide)

/-- `LIG_MIN_SHIFT_INV = INV_GEN^BUS_MIN_MU = g^-20`. -/
theorem vsGinv20_mul : vsGinv20 * gen ^ 20 = 1 := by
  rw [show vsGinv20 = ofK (K.ofBits 14347465658197868555) by rw [vsGinv20, word_eOfNat]; rfl,
    gen_pow_eq_ofK, ← ofK_mul,
    show K.ofBits 14347465658197868555 * Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

end
end LeanVM.Guest.B1.VerifySub
