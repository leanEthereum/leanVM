/-
  Guest.Functions.VerifySub.Completeness.Vals

  `verify_sub`'s honest valuation: the values its body computes from the arguments, the oracle's
  words and the words it reads, section by section.
-/

module

public import Guest.Functions.VerifySub.Completeness.Hon
public import Guest.Functions.VerifySub.Sizes
import Guest.Functions.VerifySub.Front

/-!
# The values, honestly

On the honest valuation `vsσ rd w args` (`ς`) every statement satisfies its equations (`vs_goodS`),
so its values follow from the oracle's (`w`: the allocations, the `frameAddr`s, the callees'
returns, the grinds' windows), the arguments and the words read. `vsHeadT_good` .. `vsTailP_good`:
the sections' equations by their positions. The values:

* `vs_ws`: the stream's words `0 .. 10` (`vsWv k`);
* `vs_sizesV`: `g^(rate - 1)`, `g^(logMem - 1)`, their bounds, `kb` in the frame;
* `vs_pushP`: the push blocks' pointers `g_squares · kb[src]`;
* `vs_sel`, `vs_busSel`: `size_sel = g^(m - 20)` below `g^10`, `g^(d - 20)` below `g^13`;
* `vs_tabsV`: `tabs = g_squares · g^WIN_TAB_AT`, five times;
* `vs_callsV`: the calls' other derived arguments;
* `vs_zetaV`: the deferred claim's words.
-/

namespace LeanVM.Guest.Functions.VerifySub

open LeanVM.Protocol.Verifier LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Functions
  Common Common.Parameters
open LeanVM.Guest.Functions.ForwardEval LeanVM.Guest.Functions.Tables
open LeanVM.Protocol Snark.KeccakHash LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Common Common.KeccakHash Common.Parameters Common.Transcript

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

theorem rdAt_of_load {rd : Reader} {p : E} {k : ℕ} {v : E} (h : LoadHolds rd p k v) : rdAt rd p k = v := by
  unfold rdAt; rw [h.2]; rfl

/-! ## Words -/

theorem vs_word2 : word 2 0 = gen := word_gen

/-- `LIG_MIN_SHIFT_INV = INV_GEN^BUS_MIN_MU = g^-20`. -/
theorem vs_ginv20 : vsGinv20 * gen ^ 20 = 1 := by
  rw [show vsGinv20 = ofK (K.ofBits 14347465658197868555) by rw [vsGinv20, word_eOfNat]; rfl,
    gen_pow_eq_ofK, ← ofK_mul,
    show K.ofBits 14347465658197868555 * Common.Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

theorem vs_ginvBus : vsGinvBus = vsGinv20 := rfl

set_option maxRecDepth 100000 in
/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`'s word. -/
theorem vs_outWord : vsOutWord = gen ^ 102 := by
  rw [vsOutWord, word_eOfNat, gen_pow_eq_ofK, eOfNat, ← gpowK_eq (by unfold u128Bound; omega)]
  congr 1

/-- `g^(m - 20)` from `g^m`, `20 ≤ m`. -/
theorem vs_shift20 {m : ℕ} (hm : 20 ≤ m) : gen ^ m * vsGinv20 = gen ^ (m - 20) := by
  rw [show m = (m - 20) + 20 by omega, pow_add, Nat.add_sub_cancel, mul_assoc, mul_comm (gen ^ 20),
    vs_ginv20, mul_one]

/-- `g^(a - 1)` from `g^a`, `1 ≤ a`. -/
theorem vs_div_gen {a : ℕ} (ha : 1 ≤ a) : gen ^ a * gen⁻¹ = gen ^ (a - 1) := by
  rw [show a = (a - 1) + 1 by omega, pow_succ, Nat.add_sub_cancel, mul_inv_cancel_right₀ gen_ne_zero]

/-! ## The sections' equations -/

variable {rd : Reader} {w : ℕ → E} {args : List E}

local notation "ς" => vsσ rd w args

/-- The tail but its `ret`. -/
def vsTailP : List Stmt := vsTailT.dropLast

theorem vsHeadT_good (hl : args.length = 6) : ∀ s ∈ vsHeadT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 0) (by decide +kernel)

theorem vsReadsT_good (hl : args.length = 6) : ∀ s ∈ vsReadsT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 10) (by decide +kernel)

theorem vsSizesT_good (hl : args.length = 6) : ∀ s ∈ vsSizesT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 41) (by decide +kernel)

theorem vsPushT_good (hl : args.length = 6) : ∀ s ∈ vsPushT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 73) (by decide +kernel)

theorem vsRootsT_good (hl : args.length = 6) : ∀ s ∈ vsRootsT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 248) (by decide +kernel)

theorem vsPlaceT_good (hl : args.length = 6) : ∀ s ∈ vsPlaceT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 255) (by decide +kernel)

theorem vsOodT_good (hl : args.length = 6) : ∀ s ∈ vsOodT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 261) (by decide +kernel)

theorem vsBusGrindT_good (hl : args.length = 6) : ∀ s ∈ vsBusGrindT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 318) (by decide +kernel)

theorem vsFpwT_good (hl : args.length = 6) : ∀ s ∈ vsFpwT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 325) (by decide +kernel)

theorem vsCallsT_good (hl : args.length = 6) : ∀ s ∈ vsCallsT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 364) (by decide +kernel)

theorem vsMapsT_good (hl : args.length = 6) : ∀ s ∈ vsMapsT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 456) (by decide +kernel)

theorem vsCtabT_good (hl : args.length = 6) : ∀ s ∈ vsCtabT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 555) (by decide +kernel)

theorem vsLamT_good (hl : args.length = 6) : ∀ s ∈ vsLamT, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 1133) (by decide +kernel)

theorem vsTailP_good (hl : args.length = 6) : ∀ s ∈ vsTailP, GoodS rd vsSL w ς s :=
  vs_goodL hl (n := 1693) (by decide +kernel)

/-! ## The values -/

theorem vs_p4 (hl : args.length = 6) : ς (.n 4) = args.getD 4 0 := vsC_param hl (by omega)

theorem vs_p5 (hl : args.length = 6) : ς (.n 5) = args.getD 5 0 := vsC_param hl (by omega)

/-- The padding run's zeros, the `KECCAK`s' value slots. -/
theorem vs_zero (hl : args.length = 6) : ς (.n 8) = 0 ∧ ς (.n 9) = 0 := by
  have hg := vs_goodL (rd := rd) (w := w) hl (n := 2) (blk := [vsConst 8 (word 0 0), vsConst 9 (word 0 0)])
    (by decide +kernel)
  exact ⟨(vsg_const (hg _ List.mem_cons_self)).trans word_zero,
    (vsg_const (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans word_zero⟩

/-- The value the stream's word `k < 11` is read into. -/
def vsWv (k : ℕ) : ℕ := if k < 8 then vsRB k else if k = 8 then 280 else if k = 9 then 283 else 295

/-- The position of the stream's word `k`'s read. -/
def vsWpos (k : ℕ) : ℕ := [10, 13, 17, 21, 26, 30, 34, 38, 249, 252, 261].getD k 0

theorem vs_wsAt : ∀ k < 11, stmtsEqb [vsLd (vsWv k) 25 k] ((vsCPre.drop (vsWpos k)).take 1) = true ∧
    Atom.load (.n (vsWv k)) (.n 25) k ∉ vsSL := by decide +kernel

/-- **The stream's word `k`**, `k < 11`. -/
theorem vs_ws (hl : args.length = 6) {k : ℕ} (hk : k < 11) : ς (.n (vsWv k)) = rdAt rd (w 25) k := by
  obtain ⟨h1, h2⟩ := vs_wsAt k hk
  rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]

/-- **The sizes**: `g`, `g^(rate - 1)` and its bound `g^3`, `g^logMem`'s bound `g^30`, `g^(logMem - 1)`
and its bound `g^32`, `kb[0] = 1`, `kb[1] = g^logMem`, `kb[2 + t]` read from `dims_g`. -/
theorem vs_sizesV (hl : args.length = 6) {rate logMem : ℕ} (hr : 1 ≤ rate) (hm : 1 ≤ logMem)
    (h64 : w 64 = gen ^ rate) (h72 : w 72 = gen ^ logMem) :
    ς (.n 65) = gen ∧ ς (.n 66) = gen ^ (rate - 1) ∧ ς (.n 67) = gen ^ 3 ∧ ς (.n 72) = gen ^ logMem ∧
      ς (.n 73) = gen ^ 30 ∧ ς (.n 77) = gen ^ 32 ∧ ς (.n 78) = gen ∧ ς (.n 79) = gen ^ (logMem - 1) ∧
      ς (.n 84) = 1 ∧ ς (.n 85) = gen ^ logMem ∧ ∀ t < 6, ς (.n (86 + t)) = rdAt rd (w 71) (1 + t) := by
  have hG := vsSizesT_good (rd := rd) (w := w) hl
  have m : ∀ s ∈ vsSizesT, GoodS rd vsSL w ς s := hG
  have e65 : ς (.n 65) = gen := (vsg_const (m _ (by simp [vsSizesT, vsConst]))).trans vs_word2
  have e78 : ς (.n 78) = gen := (vsg_const (m _ (by simp [vsSizesT, vsConst]))).trans vs_word2
  have e72 : ς (.n 72) = gen ^ logMem := by rw [vs_w hl (by decide), h72]
  have e64 : ς (.n 64) = gen ^ rate := by rw [vs_w hl (by decide), h64]
  have e66 := vsg_quot (by omega) (m _ (show vsMul 64 66 65 ∈ vsSizesT by simp [vsSizesT]))
  have e79 := vsg_quot (by omega) (m _ (show vsMul 72 79 78 ∈ vsSizesT by simp [vsSizesT]))
  have e85 := vsg_copy (m _ (show vsCopy 85 72 ∈ vsSizesT by simp [vsSizesT]))
  refine ⟨e65, by rw [e66, e64, e65, vs_div_gen hr], ?_, e72, ?_, ?_, e78, by rw [e79, e72, e78, vs_div_gen hm],
    (vsg_const (m _ (by simp [vsSizesT, vsConst]))).trans word_one, e85.trans e72, fun t ht ↦ ?_⟩
  · rw [vsg_const (m _ (show vsConst 67 (word 8 0) ∈ vsSizesT by simp [vsSizesT])),
      show (8 : ℕ) = 2 ^ 3 from rfl, word_two_pow (by omega)]
  · rw [vsg_const (m _ (show vsConst 73 (word 1073741824 0) ∈ vsSizesT by simp [vsSizesT])),
      show (1073741824 : ℕ) = 2 ^ 30 from rfl, word_two_pow (by omega)]
  · rw [vsg_const (m _ (show vsConst 77 (word 4294967296 0) ∈ vsSizesT by simp [vsSizesT])),
      show (4294967296 : ℕ) = 2 ^ 32 from rfl, word_two_pow (by omega)]
  · have hs : vsLd (86 + t) 71 (1 + t) ∈ vsSizesT := by
      simp only [vsSizesT, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    have hn : ∀ t < 6, Atom.load (.n (86 + t)) (.n 71) (1 + t) ∉ vsSL := by decide +kernel
    rw [vsg_rdAt (m _ hs) (hn t ht), vs_w hl (by decide)]

/-- Push block `b`'s pointer and value. -/
def vsPushP (b : ℕ) : ℕ := if b = 0 then 92 else 91 + 3 * b
def vsPushD (b : ℕ) : ℕ := if b = 0 then 93 else 92 + 3 * b

theorem vs_pushMem {b : ℕ} (hb : b < nPush) :
    vsMul (vsPushP b) 4 (84 + Tables.blockKappaSrc.getD b 0) ∈ vsPushT ∧
      vsLd (vsPushD b) (vsPushP b) (Tables.blockKappaAdj b) ∈ vsPushT := by
  have hm : ∀ s ∈ vsPushStep b, s ∈ vsPushT := fun s hs ↦ by
    simp only [vsPushT, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨b, hb, hs⟩
  refine ⟨hm _ ?_, hm _ ?_⟩ <;> by_cases h0 : b = 0 <;> simp [vsPushStep, vsPushP, vsPushD, h0]

/-- **Push block `b`'s pointer**: `g_squares · kb[src]`. -/
theorem vs_pushP (hl : args.length = 6) {b : ℕ} (hb : b < nPush) :
    ς (.n (vsPushP b)) = ς (.n 4) * ς (.n (84 + Tables.blockKappaSrc.getD b 0)) := by
  have hsrc : ∀ b < nPush, 4 < vsPushP b ∧ 84 + Tables.blockKappaSrc.getD b 0 < vsPushP b := by decide +kernel
  exact vsg_mul (hsrc b hb).1 (hsrc b hb).2 (vsPushT_good hl _ (vs_pushMem hb).1)

theorem vs_pushNotS : ∀ b < nPush,
    Atom.load (.n (vsPushD b)) (.n (vsPushP b)) (Tables.blockKappaAdj b) ∉ vsSL := by decide +kernel

/-- **The push blocks' total**: the product of the squares the push blocks read at
`g_squares · kb[src] · g^adj`. -/
theorem vs_pushProd (hl : args.length = 6) : ∀ b < nPush, ς (.n (vsPV b)) = ((List.range (b + 1)).map fun c ↦
    rdAt rd (ς (.n 4) * ς (.n (84 + Tables.blockKappaSrc.getD c 0))) (Tables.blockKappaAdj c)).prod := by
  have hld : ∀ b < nPush, ς (.n (vsPushD b)) =
      rdAt rd (ς (.n 4) * ς (.n (84 + Tables.blockKappaSrc.getD b 0))) (Tables.blockKappaAdj b) := fun b hb ↦ by
    rw [vsg_rdAt (vsPushT_good hl _ (vs_pushMem hb).2) (vs_pushNotS b hb), vs_pushP hl hb]
  intro b hb
  induction b with
  | zero => simpa [vsPV, vsPushD] using hld 0 hb
  | succ b ih =>
    have hm : vsMul (vsPV (b + 1)) (vsPV b) (92 + 3 * (b + 1)) ∈ vsPushT := by
      simp only [vsPushT, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨b + 1, hb, by simp [vsPushStep, vsPV]⟩
    rw [vsg_mul (by simp [vsPV]) (by simp [vsPV]) (vsPushT_good hl _ hm), ih (by omega),
      List.range_succ (n := b + 1), List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← hld (b + 1) hb]
    simp [vsPushD]

/-- **The size selector**: `g^(m - 20)` from the stack's log `g^m`, its bound `g^10`. -/
theorem vs_sel (hl : args.length = 6) {m : ℕ} (hm : 20 ≤ m) (h288 : w 288 = gen ^ m) :
    ς (.n 290) = gen ^ (m - 20) ∧ ς (.n 291) = gen ^ 10 := by
  have hG := vsPlaceT_good (rd := rd) (w := w) hl
  refine ⟨?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hG _ (show vsMul 290 288 289 ∈ vsPlaceT by simp [vsPlaceT])),
      vsg_const (hG _ (show vsConst 289 vsGinv20 ∈ vsPlaceT by simp [vsPlaceT])), vs_w hl (by decide), h288,
      vs_shift20 hm]
  · rw [vsg_const (hG _ (show vsConst 291 (word 1024 0) ∈ vsPlaceT by simp [vsPlaceT])),
      show (1024 : ℕ) = 2 ^ 10 from rfl, word_two_pow (by omega)]

/-- **The bus grind's selector**: `g^(d - 20)` from the bus depth `g^d`, its bound `g^13`. -/
theorem vs_busSel (hl : args.length = 6) {d : ℕ} (hd : 20 ≤ d) (h265 : w 265 = gen ^ d) :
    ς (.n 380) = gen ^ (d - 20) ∧ ς (.n 381) = gen ^ 13 := by
  have hG := vs_goodL (rd := rd) (w := w) hl (n := 318)
    (blk := [vsConst 379 vsGinvBus, vsMul 380 265 379, vsConst 381 (word 8192 0)]) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hG _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      vsg_const (hG _ List.mem_cons_self), vs_w hl (by decide), h265, vs_ginvBus, vs_shift20 hd]
  · rw [vsg_const (hG _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      show (8192 : ℕ) = 2 ^ 13 from rfl, word_two_pow (by omega)]

/-- `tabs` at a position. -/
theorem vs_tabsAt (hl : args.length = 6) {c d n : ℕ} (hc : c < d) (h4 : 4 < d)
    (h : stmtsEqb (vsTabsT c d) ((vsCPre.drop n).take (vsTabsT c d).length) = true) :
    ς (.n d) = args.getD 4 0 * gen ^ winTabAt := by
  have hG := vs_goodL (rd := rd) (w := w) hl h
  rw [vsg_mul h4 hc (hG _ (List.mem_cons_of_mem _ List.mem_cons_self)), vsg_const (hG _ List.mem_cons_self),
    vsWinWord_eq, vs_p4 hl]

/-- **`tabs`, five times**: the bus grind's, `verify_bus_gkr`'s, `verify_tables`', `verify_keccak`'s,
`open_stacked`'s. -/
theorem vs_tabsV (hl : args.length = 6) :
    ς (.n 386) = args.getD 4 0 * gen ^ winTabAt ∧ ς (.n 604) = args.getD 4 0 * gen ^ winTabAt ∧
      ς (.n 646) = args.getD 4 0 * gen ^ winTabAt ∧ ς (.n 667) = args.getD 4 0 * gen ^ winTabAt ∧
      ς (.n 2047) = args.getD 4 0 * gen ^ winTabAt :=
  ⟨vs_tabsAt hl (c := 385) (d := 386) (n := 322) (by omega) (by omega) (by decide +kernel),
    vs_tabsAt hl (c := 603) (d := 604) (n := 364) (by omega) (by omega) (by decide +kernel),
    vs_tabsAt hl (c := 645) (d := 646) (n := 438) (by omega) (by omega) (by decide +kernel),
    vs_tabsAt hl (c := 666) (d := 667) (n := 453) (by omega) (by omega) (by decide +kernel),
    vs_tabsAt hl (c := 2046) (d := 2047) (n := 1696) (by omega) (by omega) (by decide +kernel)⟩

/-- **The calls' other derived arguments**: the stream's pointer past the out-of-domain words
`stream·g^11`, `τ`'s word read from `dims_g[6]`, the conditional call's condition `1 + τ'`, its first
argument `1`, the `KECCAK` claims' pointer `col_eval_words·g^102`, the rate selector `2·g`. -/
theorem vs_callsV (hl : args.length = 6) :
    ς (.n 374) = w 25 * gen ^ 11 ∧ ς (.n 653) = rdAt rd (w 71) 6 ∧ ς (.n 658) = 1 + rdAt rd (w 71) 6 ∧
      ς (.n 659) = 1 ∧ ς (.n 662) = w 652 * gen ^ 102 ∧ ς (.n 2045) = w 669 * gen := by
  have hO := vsOodT_good (rd := rd) (w := w) hl
  have hC := vsCallsT_good (rd := rd) (w := w) hl
  have e653 : ς (.n 653) = rdAt rd (w 71) 6 := by
    rw [vsg_rdAt (hC _ (show vsLd 653 71 6 ∈ vsCallsT by simp [vsCallsT])) (by decide +kernel), vs_w hl (by decide)]
  refine ⟨?_, e653, ?_, ?_, ?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hO _ (show vsMul 374 25 373 ∈ vsOodT by simp [vsOodT])),
      vsg_const (hO _ (show vsConst 373 (word 2048 0) ∈ vsOodT by simp [vsOodT])), vs_w hl (by decide),
      show (2048 : ℕ) = 2 ^ 11 from rfl, word_two_pow (by omega)]
  · rw [vsg_add (hC _ (show vsAdd 658 657 653 ∈ vsCallsT by simp [vsCallsT])),
      vsg_const (hC _ (show vsConst 657 (word 1 0) ∈ vsCallsT by simp [vsCallsT])), word_one, e653]
  · rw [vsg_const (hC _ (show vsConst 659 (word 1 0) ∈ vsCallsT by simp [vsCallsT])), word_one]
  · rw [vsg_mul (by omega) (by omega) (hC _ (show vsMul 662 652 661 ∈ vsCallsT by simp [vsCallsT])),
      vsg_const (hC _ (show vsConst 661 vsOutWord ∈ vsCallsT by simp [vsCallsT])), vs_outWord, vs_w hl (by decide)]
  · have hg := vs_goodL (rd := rd) (w := w) hl (n := 1694) (blk := [vsConst 2044 (word 2 0), vsMul 2045 669 2044])
      (by decide +kernel)
    rw [vsg_mul (by omega) (by omega) (hg _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      vsg_const (hg _ List.mem_cons_self), vs_word2, vs_w hl (by decide)]

theorem vs_zetaAt : (∀ k < 19, stmtsEqb [vsLd (2053 + k) 266 k] ((vsCPre.drop (1700 + 2 * k)).take 1) = true ∧
      Atom.load (.n (2053 + k)) (.n 266) k ∉ vsSL) ∧
    (∀ k < 4, stmtsEqb [vsLd (2072 + k) 644 k] ((vsCPre.drop (1738 + 2 * k)).take 1) = true ∧
      Atom.load (.n (2072 + k)) (.n 644) k ∉ vsSL) := by decide +kernel

/-- **The deferred claim's words**: `zeta`'s first nineteen, `bc_point`'s four. -/
theorem vs_zetaV (hl : args.length = 6) :
    (∀ k < 19, ς (.n (2053 + k)) = rdAt rd (w 266) k) ∧ (∀ k < 4, ς (.n (2072 + k)) = rdAt rd (w 644) k) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := vs_zetaAt.1 k hk
    rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]
  · obtain ⟨h1, h2⟩ := vs_zetaAt.2 k hk
    rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]

end
end LeanVM.Guest.Functions.VerifySub
