/-
  LeanVM.Guest.B1.VerifySub.C.Vals

  `verify_sub`'s honest valuation: the values its body computes from the arguments, the oracle's
  words and the words it reads, section by section.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Hon
public import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.B1.VerifySub.Front
import LeanVM.Guest.B1.Digest.PairComplete
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_sub»
import LeanVM.Guest.LitRef

/-!
# The values, honestly

On the honest valuation `vsσ rd w args` (`ς`) every statement satisfies its equations (`vs_goodS`),
so its values follow from the oracle's (`w`: the allocations, the `frameAddr`s, the callees'
returns, the grinds' windows), the arguments and the words read. The values:

* `vs_ws`: the stream's words `0 .. 10` (`vsWv k`);
* `vs_sizesV`: `g^(rate - 1)`, `g^(logMem - 1)`, their bounds, `kb` in the frame;
* `vs_pushP`: the push blocks' pointers `g_squares · kb[src]`;
* `vs_sel`, `vs_depthSel`: `size_sel = g^(m - 20)` below `g^12`, `g^(d - 20)` below `g^33`;
* `vs_tabsV`: `tabs = g_squares · g^WIN_TAB_AT`;
* `vs_callsV`: the calls' other derived arguments;
* `vs_zetaV`: the deferred claim's words.
-/

namespace LeanVM.Guest.B1.VerifySub

set_option guest.valFn "verify_sub"

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Guest.B1.Fwd LeanVM.Guest.B1.Tables
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-! ## One atom's equations -/

section
variable {rd : Reader} {S : List Atom} {w : ℕ → E} {σ : Val}

theorem vsg_const {d : ℕ} {e : E} (h : GoodS rd S w σ (.atom (.const (.n d) e))) : σ (.n d) = e := h

theorem vsg_copy {d s : ℕ} (h : GoodS rd S w σ (.atom (.copy (.n d) (.n s)))) : σ (.n d) = σ (.n s) := h

theorem vsg_add {d x y : ℕ} (h : GoodS rd S w σ (.atom (.add (.n d) (.n x) (.n y)))) :
    σ (.n d) = σ (.n x) + σ (.n y) := h

theorem vsg_mul {d x y : ℕ} (hx : x < d) (hy : y < d) (h : GoodS rd S w σ (.atom (.mul (.n d) (.n x) (.n y)))) :
    σ (.n d) = σ (.n x) * σ (.n y) := by
  simp only [GoodS, Good] at h
  rwa [ite_pos' (show (V.n x).idx < (V.n d).idx ∧ (V.n y).idx < (V.n d).idx from ⟨hx, hy⟩)] at h

theorem vsg_quot {d x y : ℕ} (hx : d < x) (h : GoodS rd S w σ (.atom (.mul (.n d) (.n x) (.n y)))) :
    σ (.n x) = σ (.n d) * (σ (.n y))⁻¹ := by
  simp only [GoodS, Good] at h
  rwa [ite_neg' (show ¬((V.n x).idx < (V.n d).idx ∧ (V.n y).idx < (V.n d).idx) from
    fun h' ↦ by simp only at h'; omega)] at h

/-- A load into a fresh value reads the memory. -/
theorem vsg_rdAt {d p : V} {off : ℕ} (hg : GoodS rd S w σ (.atom (.load d p off)))
    (hS : Atom.load d p off ∉ S) : σ d = rdAt rd (σ p) off := by
  simp only [GoodS, Good] at hg
  exact hg.resolve_left hS

end

/-! ## Words -/

theorem vs_ginvBus : vsGinvBus = vsGinv20 := rfl

/-- `g^(m - 20)` from `g^m`, `20 ≤ m`. -/
theorem vs_shift20 {m : ℕ} (hm : 20 ≤ m) : gen ^ m * vsGinv20 = gen ^ (m - 20) := by
  rw [show m = (m - 20) + 20 by omega, pow_add, Nat.add_sub_cancel, mul_assoc, mul_comm (gen ^ 20),
    vsGinv20_mul, mul_one]

/-- `g^(a - 1)` from `g^a`, `1 ≤ a`. -/
theorem vs_div_gen {a : ℕ} (ha : 1 ≤ a) : gen ^ a * gen⁻¹ = gen ^ (a - 1) := by
  rw [show a = (a - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel, mul_inv_cancel_right₀ gen_ne_zero]

/-! ## The sections' equations -/

variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

theorem vsHeadT_mem : ∀ s ∈ vsHeadT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 0) (by decide +kernel) hs

theorem vsReadsT_mem : ∀ s ∈ vsReadsT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "x@1") (by decide +kernel) hs

theorem vsSizesT_mem : ∀ s ∈ vsSizesT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "rate_sel~0") (by decide +kernel) hs

theorem vsSizesT_good (hl : args.length = 6) : ∀ s ∈ vsSizesT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsSizesT_mem s hs)

theorem vsPushT_mem : ∀ s ∈ vsPushT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "push_ptr[0]") (by decide +kernel) hs

theorem vsPushT_good (hl : args.length = 6) : ∀ s ∈ vsPushT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsPushT_mem s hs)

theorem vsRootsT_mem : ∀ s ∈ vsRootsT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "reads_run[1]") (by decide +kernel) hs

theorem vsPlaceT_mem : ∀ s ∈ vsPlaceT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "g_total") (by decide +kernel) hs

theorem vsPlaceT_good (hl : args.length = 6) : ∀ s ∈ vsPlaceT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsPlaceT_mem s hs)

theorem vsOodT_mem : ∀ s ∈ vsOodT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "ood_run") (by decide +kernel) hs

theorem vsOodT_good (hl : args.length = 6) : ∀ s ∈ vsOodT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsOodT_mem s hs)

theorem vsFpwT_mem : ∀ s ∈ vsFpwT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "bc_point") (by decide +kernel) hs

theorem vsCallsT_mem : ∀ s ∈ vsCallsT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "fs0@2~5") (by decide +kernel) hs

theorem vsCallsT_good (hl : args.length = 6) : ∀ s ∈ vsCallsT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsCallsT_mem s hs)

theorem vsMapsT_mem : ∀ s ∈ vsMapsT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "map_ch[0]") (by decide +kernel) hs

theorem vsMapsT_good (hl : args.length = 6) : ∀ s ∈ vsMapsT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsMapsT_mem s hs)

theorem vsCtabT_mem : ∀ s ∈ vsCtabT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "c_table") (by decide +kernel) hs

theorem vsCtabT_good (hl : args.length = 6) : ∀ s ∈ vsCtabT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsCtabT_mem s hs)

theorem vsLamT_mem : ∀ s ∈ vsLamT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := pos% «verify_sub» "lambda_run") (by decide +kernel) hs

/-! ## The values -/

theorem vs_p4 (hl : args.length = 6) : ς (.n v% "g_squares") = args.getD 4 0 := vsC_param hl (by omega)

theorem vs_p5 (hl : args.length = 6) : ς (.n v% "defer_out") = args.getD 5 0 := vsC_param hl (by omega)

/-- The padding run's zero. -/
theorem vs_zero (hl : args.length = 6) : ς (.n v% "zero") = 0 := by
  have hg := vs_goodL (rd := rd) (w := w) hl (n := 2) (blk := [vsConst v% "zero" (word 0 0)]) (by decide +kernel)
  exact (vsg_const (hg _ List.mem_cons_self)).trans word_zero

/-- The value the stream's word `k < 11` is read into. -/
def vsWv (k : ℕ) : ℕ :=
  if k < 8 then vsRB k
  else if k = 8 then v% "x@9" else if k = 9 then v% "x@10" else v% "x@11"

/-- The position of the stream's word `k`'s read. -/
def vsWpos (k : ℕ) : ℕ :=
  [9, 19, 30, 41, 53, 64, 75, 86, pos% «verify_sub» "x@9", pos% «verify_sub» "x@10", pos% «verify_sub» "x@11"].getD k 0

theorem vs_wsAt : ∀ k < 11, stmtsEqb [vsLd (vsWv k) v% "stream" k] ((vsCPre.drop (vsWpos k)).take 1) = true ∧
    Atom.load (.n (vsWv k)) (.n v% "stream") k ∉ vsSL := by decide +kernel

/-- **The stream's word `k`**, `k < 11`. -/
theorem vs_ws (hl : args.length = 6) {k : ℕ} (hk : k < 11) : ς (.n (vsWv k)) = rdAt rd (w v% "stream") k := by
  obtain ⟨h1, h2⟩ := vs_wsAt k hk
  rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]

/-- **The sizes**: `g`, `g^(rate - 1)` and its bound `g^3`, `g^logMem`'s bound `g^30`, `g^(logMem - 1)`
and its bound `g^32`, `kb[0] = 1`, `kb[1] = g^logMem`, `kb[2 + t]` read from `dims_g`. -/
theorem vs_sizesV (hl : args.length = 6) {rate logMem : ℕ} (hr : 1 ≤ rate) (hm : 1 ≤ logMem)
    (h112 : w v% "rate_sel~0" = gen ^ rate) (h120 : w v% "g_log_mem" = gen ^ logMem) :
    ς (.n v% "rate_sel~1") = gen ∧ ς (.n v% "rate_sel") = gen ^ (rate - 1) ∧ ς (.n v% "s13#0") = gen ^ 3 ∧
        ς (.n v% "g_log_mem") = gen ^ logMem ∧
      ς (.n v% "s16#0") = gen ^ 30 ∧ ς (.n v% "s17#0") = gen ^ 32 ∧ ς (.n v% "s17#1") = gen ∧
          ς (.n v% "s17#2") = gen ^ (logMem - 1) ∧
      ς (.n v% "kb[0]") = 1 ∧ ς (.n v% "kb[1]") = gen ^ logMem ∧ ∀ t < 6,
          ς (.n (v% "kb[2]" + t)) = rdAt rd (w v% "dims_g") (1 + t) := by
  have hG := vsSizesT_good (rd := rd) (w := w) hl
  have m : ∀ s ∈ vsSizesT, GoodS rd vsSL w ς s := hG
  have e113 : ς (.n v% "rate_sel~1") = gen := (vsg_const (m _
      (show vsConst v% "rate_sel~1" (word 2 0) ∈ vsSizesT by simp [vsSizesT]))).trans word_gen
  have e126 : ς (.n v% "s17#1") = gen := (vsg_const (m _ (show vsConst v% "s17#1" (word 2 0) ∈ vsSizesT by simp
      [vsSizesT]))).trans word_gen
  have e120 : ς (.n v% "g_log_mem") = gen ^ logMem := by rw [vs_w hl (by decide), h120]
  have e112 : ς (.n v% "rate_sel~0") = gen ^ rate := by rw [vs_w hl (by decide), h112]
  have e114 := vsg_quot (by omega) (m _ (show vsMul v% "rate_sel~0" v% "rate_sel" v% "rate_sel~1" ∈ vsSizesT by simp
      [vsSizesT]))
  have e127 := vsg_quot (by omega) (m _ (show vsMul v% "g_log_mem" v% "s17#2" v% "s17#1" ∈ vsSizesT by simp [vsSizesT]))
  have e133 := vsg_copy (m _ (show vsCopy v% "kb[1]" v% "g_log_mem" ∈ vsSizesT by simp [vsSizesT]))
  refine ⟨e113, by rw [e114, e112, e113, vs_div_gen hr], ?_, e120, ?_, ?_, e126,
    by rw [e127, e120, e126, vs_div_gen hm],
    (vsg_const (m _ (show vsConst v% "kb[0]" (word 1 0) ∈ vsSizesT by simp [vsSizesT]))).trans word_one,
    e133.trans e120, fun t ht ↦ ?_⟩
  · rw [vsg_const (m _ (show vsConst v% "s13#0" (word 8 0) ∈ vsSizesT by simp [vsSizesT])),
      show (8 : ℕ) = 2 ^ 3 from rfl, word_two_pow (by omega)]
  · rw [vsg_const (m _ (show vsConst v% "s16#0" (word 1073741824 0) ∈ vsSizesT by simp [vsSizesT])),
      show (1073741824 : ℕ) = 2 ^ 30 from rfl, word_two_pow (by omega)]
  · rw [vsg_const (m _ (show vsConst v% "s17#0" (word 4294967296 0) ∈ vsSizesT by simp [vsSizesT])),
      show (4294967296 : ℕ) = 2 ^ 32 from rfl, word_two_pow (by omega)]
  · have hs : vsLd (v% "kb[2]" + t) v% "dims_g" (1 + t) ∈ vsSizesT := by
      simp only [vsSizesT, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    have hn : ∀ t < 6, Atom.load (.n (v% "kb[2]" + t)) (.n v% "dims_g") (1 + t) ∉ vsSL := by decide +kernel
    rw [vsg_rdAt (m _ hs) (hn t ht), vs_w hl (by decide)]

/-- Push block `b`'s pointer and value. -/
def vsPushP (b : ℕ) : ℕ := if b = 0 then v% "push_ptr[0]" else lit% (v% "push_ptr[0]" - 1) + 3 * b
def vsPushD (b : ℕ) : ℕ := if b = 0 then v% "push_acc[0]" else v% "push_ptr[0]" + 3 * b

theorem vs_pushMem {b : ℕ} (hb : b < nPush) :
    vsMul (vsPushP b) v% "g_squares" (v% "kb[0]" + Tables.blockKappaSrc.getD b 0) ∈ vsPushT ∧
      vsLd (vsPushD b) (vsPushP b) (Tables.blockKappaAdj b) ∈ vsPushT := by
  have hm : ∀ s ∈ vsPushStep b, s ∈ vsPushT := fun s hs ↦ by
    simp only [vsPushT, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨b, hb, hs⟩
  refine ⟨hm _ ?_, hm _ ?_⟩ <;> by_cases h0 : b = 0 <;> simp [vsPushStep, vsPushP, vsPushD, h0]

/-- **Push block `b`'s pointer**: `g_squares · kb[src]`. -/
theorem vs_pushP (hl : args.length = 6) {b : ℕ} (hb : b < nPush) :
    ς (.n (vsPushP b)) = ς (.n v% "g_squares") * ς (.n (v% "kb[0]" + Tables.blockKappaSrc.getD b 0)) := by
  have hsrc : ∀ b < nPush, 4 < vsPushP b ∧ v% "kb[0]" + Tables.blockKappaSrc.getD b 0 < vsPushP b := by decide +kernel
  exact vsg_mul (hsrc b hb).1 (hsrc b hb).2 (vsPushT_good hl _ (vs_pushMem hb).1)

theorem vs_pushNotS : ∀ b < nPush,
    Atom.load (.n (vsPushD b)) (.n (vsPushP b)) (Tables.blockKappaAdj b) ∉ vsSL := by decide +kernel

/-- **The push blocks' total**: the product of the squares the push blocks read at
`g_squares · kb[src] · g^adj`. -/
theorem vs_pushProd (hl : args.length = 6) : ∀ b < nPush, ς (.n (vsPV b)) = ((List.range (b + 1)).map fun c ↦
    rdAt rd (ς (.n v% "g_squares") * ς (.n (v% "kb[0]" + Tables.blockKappaSrc.getD c 0)))
        (Tables.blockKappaAdj c)).prod := by
  have hld : ∀ b < nPush, ς (.n (vsPushD b)) =
      rdAt rd (ς (.n v% "g_squares") * ς (.n (v% "kb[0]" + Tables.blockKappaSrc.getD b 0))) (Tables.blockKappaAdj b) :=
          fun b hb ↦ by
    rw [vsg_rdAt (vsPushT_good hl _ (vs_pushMem hb).2) (vs_pushNotS b hb), vs_pushP hl hb]
  intro b hb
  induction b with
  | zero => simpa [vsPV, vsPushD] using hld 0 hb
  | succ b ih =>
    have hm : vsMul (vsPV (b + 1)) (vsPV b) (v% "push_ptr[0]" + 3 * (b + 1)) ∈ vsPushT := by
      simp only [vsPushT, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨b + 1, hb, by simp [vsPushStep, vsPV]⟩
    rw [vsg_mul (by simp [vsPV]) (by simp [vsPV]) (vsPushT_good hl _ hm), ih (by omega),
      List.range_succ (n := b + 1), List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← hld (b + 1) hb]
    simp [vsPushD]

/-- **The size selector**: `g^(m - 20)` from the stack's log `g^m`, its bound `g^12`. -/
theorem vs_sel (hl : args.length = 6) {m : ℕ} (hm : 20 ≤ m) (h339 : w v% "gmv" = gen ^ m) :
    ς (.n v% "size_sel") = gen ^ (m - 20) ∧ ς (.n v% "s37#0") = gen ^ 12 := by
  have hG := vsPlaceT_good (rd := rd) (w := w) hl
  refine ⟨?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hG _ (show vsMul v% "size_sel" v% "gmv" v% "size_sel~0" ∈ vsPlaceT by simp
        [vsPlaceT])),
      vsg_const (hG _ (show vsConst v% "size_sel~0" vsGinv20 ∈ vsPlaceT by simp [vsPlaceT])), vs_w hl (by decide), h339,
      vs_shift20 hm]
  · rw [vsg_const (hG _ (show vsConst v% "s37#0" (word 4096 0) ∈ vsPlaceT by simp [vsPlaceT])),
      show (4096 : ℕ) = 2 ^ 12 from rfl, word_two_pow (by omega)]

/-- **The bus depth's check**: `g^(d - 20)` from the bus depth `g^d`, its bound `g^33`. -/
theorem vs_depthSel (hl : args.length = 6) {d : ℕ} (hd : 20 ≤ d) (h316 : w v% "g_bus_mu" = gen ^ d) :
    ς (.n v% "s45#2") = gen ^ (d - 20) ∧ ς (.n v% "s45#0") = gen ^ 33 := by
  have hG := vs_goodL (rd := rd) (w := w) hl (n := pos% «verify_sub» "s45#0")
    (blk := [vsConst v% "s45#0" (word 8589934592 0), vsConst v% "s45#1" vsGinvBus,
        vsMul v% "s45#2" v% "g_bus_mu" v% "s45#1"]) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hG _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      vsg_const (hG _ (List.mem_cons_of_mem _ List.mem_cons_self)), vs_w hl (by decide), h316, vs_ginvBus,
      vs_shift20 hd]
  · rw [vsg_const (hG _ List.mem_cons_self), show (8589934592 : ℕ) = 2 ^ 33 from rfl, word_two_pow (by omega)]

/-- **`fp_w`**, `verify_tables`' slot weights: `fp_tree`'s last level. -/
theorem vs_fpwV (hl : args.length = 6) : ς (.n v% "fp_w") = ς (.n v% "fp_tree") * gen ^ (2 ^ busBits - 2) := by
  have hC := vsCallsT_good (rd := rd) (w := w) hl
  rw [vsg_mul (by omega) (by omega) (hC _ (show vsMul v% "fp_w" v% "fp_tree" v% "fp_w~0" ∈ vsCallsT by simp
      [vsCallsT])),
    vsg_const (hC _ (show vsConst v% "fp_w~0" vsFpwWord ∈ vsCallsT by simp [vsCallsT])), vsFpwWord_eq]

/-- `tabs` at a position. -/
theorem vs_tabsAt (hl : args.length = 6) {c d n : ℕ} (hc : c < d) (h4 : 4 < d)
    (h : stmtsEqb (vsTabsT c d) ((vsCPre.drop n).take (vsTabsT c d).length) = true) :
    ς (.n d) = args.getD 4 0 * gen ^ winTabAt := by
  have hG := vs_goodL (rd := rd) (w := w) hl h
  rw [vsg_mul h4 hc (hG _ (List.mem_cons_of_mem _ List.mem_cons_self)), vsg_const (hG _ List.mem_cons_self),
    vsWinWord_eq, vs_p4 hl]

/-- **`tabs`**: `open_stacked`'s. -/
theorem vs_tabsV (hl : args.length = 6) : ς (.n v% "sumcheck_target~3") = args.getD 4 0 * gen ^ winTabAt :=
  vs_tabsAt hl (c := v% "tabs_at") (d := v% "sumcheck_target~3") (n := (pos% «verify_sub» "tabs_at")) (by omega)
      (by omega) (by decide +kernel)

/-- **The calls' other derived arguments**: the stream's pointer past the eleven words before the
bus `stream·g^11`, `τ`'s word read from `dims_g[6]`, the conditional call's condition `1 + τ'`, its
first argument `1`, the `KECCAK` claims' pointer
`col_eval_words·g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`. -/
theorem vs_callsV (hl : args.length = 6) :
    ς (.n v% "fs0@2~6") = w v% "stream" * gen ^ 11 ∧ ς (.n v% "tau_keccak_g") = rdAt rd (w v% "dims_g") 6 ∧
        ς (.n v% "s63#1") = 1 + rdAt rd (w v% "dims_g") 6 ∧
      ς (.n v% "s63#2") = 1 ∧ ς (.n v% "out_weights") = w v% "col_eval_words" * gen ^ lit% Tables.virtEval := by
  have hC := vsCallsT_good (rd := rd) (w := w) hl
  have e571 : ς (.n v% "tau_keccak_g") = rdAt rd (w v% "dims_g") 6 := by
    rw [vsg_rdAt (hC _ (show vsLd v% "tau_keccak_g" v% "dims_g" 6 ∈ vsCallsT by simp [vsCallsT])) (by decide +kernel),
        vs_w hl (by decide)]
  refine ⟨?_, e571, ?_, ?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hC _ (show vsMul v% "fs0@2~6" v% "stream" v% "fs0@2~5" ∈ vsCallsT by simp
        [vsCallsT])),
      vsg_const (hC _ (show vsConst v% "fs0@2~5" (word 2048 0) ∈ vsCallsT by simp [vsCallsT])), vs_w hl (by decide),
      show (2048 : ℕ) = 2 ^ 11 from rfl, word_two_pow (by omega)]
  · rw [vsg_add (hC _ (show vsAdd v% "s63#1" v% "s63#0" v% "tau_keccak_g" ∈ vsCallsT by simp [vsCallsT])),
      vsg_const (hC _ (show vsConst v% "s63#0" (word 1 0) ∈ vsCallsT by simp [vsCallsT])), word_one, e571]
  · rw [vsg_const (hC _ (show vsConst v% "s63#2" (word 1 0) ∈ vsCallsT by simp [vsCallsT])), word_one]
  · rw [vsg_mul (by omega) (by omega) (hC _ (show vsMul v% "out_weights" v% "col_eval_words" v% "out_weights~0" ∈ vsCallsT
        by simp [vsCallsT])),
      vsg_const (hC _ (show vsConst v% "out_weights~0" vsOutWord ∈ vsCallsT by simp [vsCallsT])), vsOutWord_eq,
          vs_w hl (by decide)]

theorem vs_zetaAt : (∀ k < 19, stmtsEqb [vsLd (v% "zeta_word[0]" + k) v% "zeta" k]
    ((vsCPre.drop ((pos% «verify_sub» "zeta_word[0]") + 2 * k)).take 1) = true ∧
      Atom.load (.n (v% "zeta_word[0]" + k)) (.n v% "zeta") k ∉ vsSL) ∧
    (∀ k < 4, stmtsEqb [vsLd (v% "bc_word[0]" + k) v% "bc_point" k]
        ((vsCPre.drop ((pos% «verify_sub» "bc_word[0]") + 2 * k)).take 1) = true ∧
      Atom.load (.n (v% "bc_word[0]" + k)) (.n v% "bc_point") k ∉ vsSL) := by decide +kernel

/-- **The deferred claim's words**: `zeta`'s first nineteen, `bc_point`'s four. -/
theorem vs_zetaV (hl : args.length = 6) :
    (∀ k < 19, ς (.n (v% "zeta_word[0]" + k)) = rdAt rd (w v% "zeta") k) ∧
        (∀ k < 4, ς (.n (v% "bc_word[0]" + k)) = rdAt rd (w v% "bc_point") k) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := vs_zetaAt.1 k hk
    rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]
  · obtain ⟨h1, h2⟩ := vs_zetaAt.2 k hk
    rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]

end
end LeanVM.Guest.B1.VerifySub
