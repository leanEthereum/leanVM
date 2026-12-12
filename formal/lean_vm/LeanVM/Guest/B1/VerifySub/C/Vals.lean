/-
  LeanVM.Guest.B1.VerifySub.C.Vals

  `verify_sub`'s honest valuation: the values its body computes from the arguments, the oracle's
  words and the words it reads, section by section.
-/

module

public import LeanVM.Guest.B1.VerifySub.C.Hon
public import LeanVM.Guest.B1.VerifySub.Sizes
import LeanVM.Guest.B1.VerifySub.Front

/-!
# The values, honestly

On the honest valuation `vsσ rd w args` (`ς`) every statement satisfies its equations (`vs_goodS`),
so its values follow from the oracle's (`w`: the allocations, the `frameAddr`s, the callees'
returns, the grinds' windows), the arguments and the words read. `vsHeadT_good` .. `vsTailP_good`:
the sections' equations by their positions. The values:

* `vs_ws`: the stream's words `0 .. 10` (`vsWv k`);
* `vs_sizesV`: `g^(rate - 1)`, `g^(logMem - 1)`, their bounds, `kb` in the frame;
* `vs_pushP`: the push blocks' pointers `g_squares · kb[src]`;
* `vs_sel`, `vs_depthSel`: `size_sel = g^(m - 20)` below `g^10`, `g^(d - 20)` below `g^33`;
* `vs_tabsV`: `tabs = g_squares · g^WIN_TAB_AT`;
* `vs_callsV`: the calls' other derived arguments;
* `vs_zetaV`: the deferred claim's words.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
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

theorem rdAt_of_load {rd : Reader} {p : E} {k : ℕ} {v : E} (h : LoadHolds rd p k v) : rdAt rd p k = v := by
  unfold rdAt; rw [h.2]; rfl

/-! ## Words -/

theorem vs_word2 : word 2 0 = gen := word_gen

/-- `LIG_MIN_SHIFT_INV = INV_GEN^BUS_MIN_MU = g^-20`. -/
theorem vs_ginv20 : vsGinv20 * gen ^ 20 = 1 := by
  rw [show vsGinv20 = ofK (K.ofBits 14347465658197868555) by rw [vsGinv20, word_eOfNat]; rfl,
    gen_pow_eq_ofK, ← ofK_mul,
    show K.ofBits 14347465658197868555 * Parameters.addressOfIndex 20 = 1 by decide +kernel]
  exact map_one (algebraMap K E)

theorem vs_ginvBus : vsGinvBus = vsGinv20 := rfl

set_option maxRecDepth 100000 in
/-- `g^(KECCAK_OUT_POOL - N_BUS_CLAIMS)`'s word. -/
theorem vs_outWord : vsOutWord = gen ^ 108 := by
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

theorem vsHeadT_mem : ∀ s ∈ vsHeadT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 0) (by decide +kernel) hs

theorem vsHeadT_good (hl : args.length = 6) : ∀ s ∈ vsHeadT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsHeadT_mem s hs)

theorem vsReadsT_mem : ∀ s ∈ vsReadsT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 10) (by decide +kernel) hs

theorem vsReadsT_good (hl : args.length = 6) : ∀ s ∈ vsReadsT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsReadsT_mem s hs)

theorem vsSizesT_mem : ∀ s ∈ vsSizesT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 97) (by decide +kernel) hs

theorem vsSizesT_good (hl : args.length = 6) : ∀ s ∈ vsSizesT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsSizesT_mem s hs)

theorem vsPushT_mem : ∀ s ∈ vsPushT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 129) (by decide +kernel) hs

theorem vsPushT_good (hl : args.length = 6) : ∀ s ∈ vsPushT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsPushT_mem s hs)

theorem vsRootsT_mem : ∀ s ∈ vsRootsT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 304) (by decide +kernel) hs

theorem vsRootsT_good (hl : args.length = 6) : ∀ s ∈ vsRootsT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsRootsT_mem s hs)

theorem vsPlaceT_mem : ∀ s ∈ vsPlaceT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 311) (by decide +kernel) hs

theorem vsPlaceT_good (hl : args.length = 6) : ∀ s ∈ vsPlaceT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsPlaceT_mem s hs)

theorem vsOodT_mem : ∀ s ∈ vsOodT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 317) (by decide +kernel) hs

theorem vsOodT_good (hl : args.length = 6) : ∀ s ∈ vsOodT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsOodT_mem s hs)

theorem vsDepthT_mem : ∀ s ∈ vsDepthT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 343) (by decide +kernel) hs

theorem vsDepthT_good (hl : args.length = 6) : ∀ s ∈ vsDepthT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsDepthT_mem s hs)

theorem vsFpwT_mem : ∀ s ∈ vsFpwT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 347) (by decide +kernel) hs

theorem vsFpwT_good (hl : args.length = 6) : ∀ s ∈ vsFpwT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsFpwT_mem s hs)

theorem vsCallsT_mem : ∀ s ∈ vsCallsT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 429) (by decide +kernel) hs

theorem vsCallsT_good (hl : args.length = 6) : ∀ s ∈ vsCallsT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsCallsT_mem s hs)

theorem vsMapsT_mem : ∀ s ∈ vsMapsT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 517) (by decide +kernel) hs

theorem vsMapsT_good (hl : args.length = 6) : ∀ s ∈ vsMapsT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsMapsT_mem s hs)

theorem vsCtabT_mem : ∀ s ∈ vsCtabT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 615) (by decide +kernel) hs

theorem vsCtabT_good (hl : args.length = 6) : ∀ s ∈ vsCtabT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsCtabT_mem s hs)

theorem vsLamT_mem : ∀ s ∈ vsLamT, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 1193) (by decide +kernel) hs

theorem vsLamT_good (hl : args.length = 6) : ∀ s ∈ vsLamT, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsLamT_mem s hs)

theorem vsTailP_mem : ∀ s ∈ vsTailP, s ∈ vsCPre :=
  fun _ hs ↦ vs_mem_slice (n := 1787) (by decide +kernel) hs

theorem vsTailP_good (hl : args.length = 6) : ∀ s ∈ vsTailP, GoodS rd vsSL w ς s :=
  fun s hs ↦ vs_goodS hl (vsTailP_mem s hs)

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
def vsWv (k : ℕ) : ℕ := if k < 8 then vsRB k else if k = 8 then 328 else if k = 9 then 331 else 362

/-- The position of the stream's word `k`'s read. -/
def vsWpos (k : ℕ) : ℕ := [10, 20, 31, 42, 54, 65, 76, 87, 305, 308, 324].getD k 0

theorem vs_wsAt : ∀ k < 11, stmtsEqb [vsLd (vsWv k) 25 k] ((vsCPre.drop (vsWpos k)).take 1) = true ∧
    Atom.load (.n (vsWv k)) (.n 25) k ∉ vsSL := by decide +kernel

/-- **The stream's word `k`**, `k < 11`. -/
theorem vs_ws (hl : args.length = 6) {k : ℕ} (hk : k < 11) : ς (.n (vsWv k)) = rdAt rd (w 25) k := by
  obtain ⟨h1, h2⟩ := vs_wsAt k hk
  rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]

/-- **The sizes**: `g`, `g^(rate - 1)` and its bound `g^3`, `g^logMem`'s bound `g^30`, `g^(logMem - 1)`
and its bound `g^32`, `kb[0] = 1`, `kb[1] = g^logMem`, `kb[2 + t]` read from `dims_g`. -/
theorem vs_sizesV (hl : args.length = 6) {rate logMem : ℕ} (hr : 1 ≤ rate) (hm : 1 ≤ logMem)
    (h112 : w 112 = gen ^ rate) (h120 : w 120 = gen ^ logMem) :
    ς (.n 113) = gen ∧ ς (.n 114) = gen ^ (rate - 1) ∧ ς (.n 115) = gen ^ 3 ∧ ς (.n 120) = gen ^ logMem ∧
      ς (.n 121) = gen ^ 30 ∧ ς (.n 125) = gen ^ 32 ∧ ς (.n 126) = gen ∧ ς (.n 127) = gen ^ (logMem - 1) ∧
      ς (.n 132) = 1 ∧ ς (.n 133) = gen ^ logMem ∧ ∀ t < 6, ς (.n (134 + t)) = rdAt rd (w 119) (1 + t) := by
  have hG := vsSizesT_good (rd := rd) (w := w) hl
  have m : ∀ s ∈ vsSizesT, GoodS rd vsSL w ς s := hG
  have e113 : ς (.n 113) = gen := (vsg_const (m _ (show vsConst 113 (word 2 0) ∈ vsSizesT by simp [vsSizesT]))).trans vs_word2
  have e126 : ς (.n 126) = gen := (vsg_const (m _ (show vsConst 126 (word 2 0) ∈ vsSizesT by simp [vsSizesT]))).trans vs_word2
  have e120 : ς (.n 120) = gen ^ logMem := by rw [vs_w hl (by decide), h120]
  have e112 : ς (.n 112) = gen ^ rate := by rw [vs_w hl (by decide), h112]
  have e114 := vsg_quot (by omega) (m _ (show vsMul 112 114 113 ∈ vsSizesT by simp [vsSizesT]))
  have e127 := vsg_quot (by omega) (m _ (show vsMul 120 127 126 ∈ vsSizesT by simp [vsSizesT]))
  have e133 := vsg_copy (m _ (show vsCopy 133 120 ∈ vsSizesT by simp [vsSizesT]))
  refine ⟨e113, by rw [e114, e112, e113, vs_div_gen hr], ?_, e120, ?_, ?_, e126,
    by rw [e127, e120, e126, vs_div_gen hm],
    (vsg_const (m _ (show vsConst 132 (word 1 0) ∈ vsSizesT by simp [vsSizesT]))).trans word_one,
    e133.trans e120, fun t ht ↦ ?_⟩
  · rw [vsg_const (m _ (show vsConst 115 (word 8 0) ∈ vsSizesT by simp [vsSizesT])),
      show (8 : ℕ) = 2 ^ 3 from rfl, word_two_pow (by omega)]
  · rw [vsg_const (m _ (show vsConst 121 (word 1073741824 0) ∈ vsSizesT by simp [vsSizesT])),
      show (1073741824 : ℕ) = 2 ^ 30 from rfl, word_two_pow (by omega)]
  · rw [vsg_const (m _ (show vsConst 125 (word 4294967296 0) ∈ vsSizesT by simp [vsSizesT])),
      show (4294967296 : ℕ) = 2 ^ 32 from rfl, word_two_pow (by omega)]
  · have hs : vsLd (134 + t) 119 (1 + t) ∈ vsSizesT := by
      simp only [vsSizesT, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨t, ht, rfl⟩)
    have hn : ∀ t < 6, Atom.load (.n (134 + t)) (.n 119) (1 + t) ∉ vsSL := by decide +kernel
    rw [vsg_rdAt (m _ hs) (hn t ht), vs_w hl (by decide)]

/-- Push block `b`'s pointer and value. -/
def vsPushP (b : ℕ) : ℕ := if b = 0 then 140 else 139 + 3 * b
def vsPushD (b : ℕ) : ℕ := if b = 0 then 141 else 140 + 3 * b

theorem vs_pushMem {b : ℕ} (hb : b < nPush) :
    vsMul (vsPushP b) 4 (132 + Tables.blockKappaSrc.getD b 0) ∈ vsPushT ∧
      vsLd (vsPushD b) (vsPushP b) (Tables.blockKappaAdj b) ∈ vsPushT := by
  have hm : ∀ s ∈ vsPushStep b, s ∈ vsPushT := fun s hs ↦ by
    simp only [vsPushT, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl ⟨b, hb, hs⟩
  refine ⟨hm _ ?_, hm _ ?_⟩ <;> by_cases h0 : b = 0 <;> simp [vsPushStep, vsPushP, vsPushD, h0]

/-- **Push block `b`'s pointer**: `g_squares · kb[src]`. -/
theorem vs_pushP (hl : args.length = 6) {b : ℕ} (hb : b < nPush) :
    ς (.n (vsPushP b)) = ς (.n 4) * ς (.n (132 + Tables.blockKappaSrc.getD b 0)) := by
  have hsrc : ∀ b < nPush, 4 < vsPushP b ∧ 132 + Tables.blockKappaSrc.getD b 0 < vsPushP b := by decide +kernel
  exact vsg_mul (hsrc b hb).1 (hsrc b hb).2 (vsPushT_good hl _ (vs_pushMem hb).1)

theorem vs_pushNotS : ∀ b < nPush,
    Atom.load (.n (vsPushD b)) (.n (vsPushP b)) (Tables.blockKappaAdj b) ∉ vsSL := by decide +kernel

/-- **The push blocks' total**: the product of the squares the push blocks read at
`g_squares · kb[src] · g^adj`. -/
theorem vs_pushProd (hl : args.length = 6) : ∀ b < nPush, ς (.n (vsPV b)) = ((List.range (b + 1)).map fun c ↦
    rdAt rd (ς (.n 4) * ς (.n (132 + Tables.blockKappaSrc.getD c 0))) (Tables.blockKappaAdj c)).prod := by
  have hld : ∀ b < nPush, ς (.n (vsPushD b)) =
      rdAt rd (ς (.n 4) * ς (.n (132 + Tables.blockKappaSrc.getD b 0))) (Tables.blockKappaAdj b) := fun b hb ↦ by
    rw [vsg_rdAt (vsPushT_good hl _ (vs_pushMem hb).2) (vs_pushNotS b hb), vs_pushP hl hb]
  intro b hb
  induction b with
  | zero => simpa [vsPV, vsPushD] using hld 0 hb
  | succ b ih =>
    have hm : vsMul (vsPV (b + 1)) (vsPV b) (140 + 3 * (b + 1)) ∈ vsPushT := by
      simp only [vsPushT, List.mem_append, List.mem_flatMap, List.mem_range]
      exact Or.inl ⟨b + 1, hb, by simp [vsPushStep, vsPV]⟩
    rw [vsg_mul (by simp [vsPV]) (by simp [vsPV]) (vsPushT_good hl _ hm), ih (by omega),
      List.range_succ (n := b + 1), List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      ← hld (b + 1) hb]
    simp [vsPushD]

/-- **The size selector**: `g^(m - 20)` from the stack's log `g^m`, its bound `g^10`. -/
theorem vs_sel (hl : args.length = 6) {m : ℕ} (hm : 20 ≤ m) (h336 : w 336 = gen ^ m) :
    ς (.n 338) = gen ^ (m - 20) ∧ ς (.n 339) = gen ^ 10 := by
  have hG := vsPlaceT_good (rd := rd) (w := w) hl
  refine ⟨?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hG _ (show vsMul 338 336 337 ∈ vsPlaceT by simp [vsPlaceT])),
      vsg_const (hG _ (show vsConst 337 vsGinv20 ∈ vsPlaceT by simp [vsPlaceT])), vs_w hl (by decide), h336,
      vs_shift20 hm]
  · rw [vsg_const (hG _ (show vsConst 339 (word 1024 0) ∈ vsPlaceT by simp [vsPlaceT])),
      show (1024 : ℕ) = 2 ^ 10 from rfl, word_two_pow (by omega)]

/-- **The bus depth's check**: `g^(d - 20)` from the bus depth `g^d`, its bound `g^33`. -/
theorem vs_depthSel (hl : args.length = 6) {d : ℕ} (hd : 20 ≤ d) (h313 : w 313 = gen ^ d) :
    ς (.n 394) = gen ^ (d - 20) ∧ ς (.n 392) = gen ^ 33 := by
  have hG := vs_goodL (rd := rd) (w := w) hl (n := 343)
    (blk := [vsConst 392 (word 8589934592 0), vsConst 393 vsGinvBus, vsMul 394 313 393]) (by decide +kernel)
  refine ⟨?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hG _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
      vsg_const (hG _ (List.mem_cons_of_mem _ List.mem_cons_self)), vs_w hl (by decide), h313, vs_ginvBus,
      vs_shift20 hd]
  · rw [vsg_const (hG _ List.mem_cons_self), show (8589934592 : ℕ) = 2 ^ 33 from rfl, word_two_pow (by omega)]

/-- `tabs` at a position. -/
theorem vs_tabsAt (hl : args.length = 6) {c d n : ℕ} (hc : c < d) (h4 : 4 < d)
    (h : stmtsEqb (vsTabsT c d) ((vsCPre.drop n).take (vsTabsT c d).length) = true) :
    ς (.n d) = args.getD 4 0 * gen ^ winTabAt := by
  have hG := vs_goodL (rd := rd) (w := w) hl h
  rw [vsg_mul h4 hc (hG _ (List.mem_cons_of_mem _ List.mem_cons_self)), vsg_const (hG _ List.mem_cons_self),
    vsWinWord_eq, vs_p4 hl]

/-- **`tabs`**: `open_stacked`'s. -/
theorem vs_tabsV (hl : args.length = 6) : ς (.n 2104) = args.getD 4 0 * gen ^ winTabAt :=
  vs_tabsAt hl (c := 2103) (d := 2104) (n := 1788) (by omega) (by omega) (by decide +kernel)

/-- **The calls' other derived arguments**: the stream's pointer past the eleven words before the
bus `stream·g^11`, `τ`'s word read from `dims_g[6]`, the conditional call's condition `1 + τ'`, its
first argument `1`, the `KECCAK` claims' pointer `col_eval_words·g^108`. -/
theorem vs_callsV (hl : args.length = 6) :
    ς (.n 657) = w 25 * gen ^ 11 ∧ ς (.n 704) = rdAt rd (w 119) 6 ∧ ς (.n 709) = 1 + rdAt rd (w 119) 6 ∧
      ς (.n 710) = 1 ∧ ς (.n 713) = w 703 * gen ^ 108 := by
  have hC := vsCallsT_good (rd := rd) (w := w) hl
  have e704 : ς (.n 704) = rdAt rd (w 119) 6 := by
    rw [vsg_rdAt (hC _ (show vsLd 704 119 6 ∈ vsCallsT by simp [vsCallsT])) (by decide +kernel), vs_w hl (by decide)]
  refine ⟨?_, e704, ?_, ?_, ?_⟩
  · rw [vsg_mul (by omega) (by omega) (hC _ (show vsMul 657 25 656 ∈ vsCallsT by simp [vsCallsT])),
      vsg_const (hC _ (show vsConst 656 (word 2048 0) ∈ vsCallsT by simp [vsCallsT])), vs_w hl (by decide),
      show (2048 : ℕ) = 2 ^ 11 from rfl, word_two_pow (by omega)]
  · rw [vsg_add (hC _ (show vsAdd 709 708 704 ∈ vsCallsT by simp [vsCallsT])),
      vsg_const (hC _ (show vsConst 708 (word 1 0) ∈ vsCallsT by simp [vsCallsT])), word_one, e704]
  · rw [vsg_const (hC _ (show vsConst 710 (word 1 0) ∈ vsCallsT by simp [vsCallsT])), word_one]
  · rw [vsg_mul (by omega) (by omega) (hC _ (show vsMul 713 703 712 ∈ vsCallsT by simp [vsCallsT])),
      vsg_const (hC _ (show vsConst 712 vsOutWord ∈ vsCallsT by simp [vsCallsT])), vs_outWord, vs_w hl (by decide)]

theorem vs_zetaAt : (∀ k < 19, stmtsEqb [vsLd (2110 + k) 314 k] ((vsCPre.drop (1792 + 2 * k)).take 1) = true ∧
      Atom.load (.n (2110 + k)) (.n 314) k ∉ vsSL) ∧
    (∀ k < 4, stmtsEqb [vsLd (2129 + k) 697 k] ((vsCPre.drop (1830 + 2 * k)).take 1) = true ∧
      Atom.load (.n (2129 + k)) (.n 697) k ∉ vsSL) := by decide +kernel

/-- **The deferred claim's words**: `zeta`'s first nineteen, `bc_point`'s four. -/
theorem vs_zetaV (hl : args.length = 6) :
    (∀ k < 19, ς (.n (2110 + k)) = rdAt rd (w 314) k) ∧ (∀ k < 4, ς (.n (2129 + k)) = rdAt rd (w 697) k) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := vs_zetaAt.1 k hk
    rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]
  · obtain ⟨h1, h2⟩ := vs_zetaAt.2 k hk
    rw [vsg_rdAt (vs_goodL hl h1 _ List.mem_cons_self) h2, vs_w hl (by decide)]

end
end LeanVM.Guest.B1.VerifySub
