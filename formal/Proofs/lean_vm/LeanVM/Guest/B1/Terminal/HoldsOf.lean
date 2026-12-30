/-
  LeanVM.Guest.B1.Terminal.HoldsOf

  **`check_opening_terminal` is sound**, given its callees' meanings.
-/

module

public import LeanVM.Guest.B1.Terminal.Template
public import LeanVM.Guest.CoreData
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.check_opening_terminal
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Selectors.Interface
import LeanVM.Guest.B1.Terminal.Claims
import LeanVM.Guest.B1.Terminal.PiChain
import LeanVM.ToMathlib.List
public import LeanVM.Guest.B1.Terminal.Interface
public import LeanVM.Guest.B1.Ring.Interface
public import LeanVM.Guest.B1.Eq.Meaning
public import LeanVM.Guest.B1.Terminal.Layout
public import LeanVM.Guest.B1.Terminal.EqMath
public import LeanVM.Guest.B1.Terminal.Blocks
import LeanVM.Guest.B1.Terminal.Weights
import LeanVM.Guest.B1.Placement.Kappas
import LeanVM.Core.Value.FieldBits
import LeanVM.Facts.Layout
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import LeanVM.Guest.LitRef

/-!
## `check_opening_terminal`'s body is the template `termT`, by kernel evaluation.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Core LeanVM.Guest.B1

@[expose] public section

/-- The function's parameters. -/
def termParams : List V :=
  [.n (val% «check_opening_terminal» "g_squares"), .n (val% «check_opening_terminal» "zeta"), .n (val% «check_opening_terminal» "chi"), .n (val% «check_opening_terminal» "rm"), .n (val% «check_opening_terminal» "g_bus_mu"), .n (val% «check_opening_terminal» "g_zc_n"), .n (val% «check_opening_terminal» "g_log_mem"), .n (val% «check_opening_terminal» "tau_keccak_g"), .n (val% «check_opening_terminal» "kappa_base"), .n (val% «check_opening_terminal» "lam_cl"), .n (val% «check_opening_terminal» "col_offsets"), .n (val% «check_opening_terminal» "z_vals"), .n (val% «check_opening_terminal» "c_table"),
      .n (val% «check_opening_terminal» "point"), .n (val% «check_opening_terminal» "point1"), .n (val% «check_opening_terminal» "inner_total"), .n (val% «check_opening_terminal» "yr_at_tail"), .n (val% «check_opening_terminal» "sumcheck_target"), .n (val% «check_opening_terminal» "ood_z"), .n (val% «check_opening_terminal» "gmv")]

/-- The function, found by index, has the twenty parameters and the template's body. -/
noncomputable def termCheck : Bool :=
  fnIs coreProgram (fn_idx% «check_opening_terminal») termParams
    termT

theorem termCheck_eq : termCheck = true := by decide +kernel

theorem termFound : ∃ fn : Fn, coreProgram.find? fn_idx% «check_opening_terminal» = some fn ∧
    fn.params = termParams ∧ fn.body = termT := by
  exact fnIs_sound termCheck_eq

/-- The template's claims end at value `slot_w`, the sum at `claims_sum`, `lam_out` at `lam_pow@149`. -/
theorem termClaims_end : termClaims.2 = ((val% «check_opening_terminal» "slot_w"), (val% «check_opening_terminal» "claims_sum"), (val% «check_opening_terminal» "lam_pow@149")) := by
  decide +kernel

end
end LeanVM.Guest.B1.VerifySub

/-!
## What `check_opening_terminal`'s head computes, from its callees' meanings: the prefix chains,  the public input's chain, the column selectors.
-/

/-!
# The head's values

* `chain_value`: `eq_prefix_chain(chain, 1, a, point1, g^|A|)` over the words `A` at `a` makes
  `chain[m]` the weight of `A`'s first `m` words against `x`'s (`chain_value_seed`: seeded with
  `s`, `s` times it);
* `sel_value`: committed column `c`'s selector is `selProd` of its offset's bits above its size,
  the offset a multiple of `2^κ`;
* the sizes of `columnKappas` (`kappas_small`, `kappas_keccak`, `committedKappas_small`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier Finset

@[expose] public section

variable {rd : Reader}

theorem readsAt_take {p : E} {xs : List E} (h : ReadsAt rd p xs) (n : ℕ) :
    ReadsAt rd p (xs.take n) := fun k hk ↦ by
  simp only [List.getElem_take]; exact h k (by simp at hk; omega)

theorem readsAt_getD {p : E} {xs : List E} (h : ReadsAt rd p xs) {k : ℕ} (hk : k < xs.length) :
    LoadHolds rd p k (xs.getD k 0) := by
  rw [List.getD_eq_getElem _ _ hk]; exact h k hk

theorem x1_getD {x : List E} (hx : x.length ≤ termPointCap) {i : ℕ} (hi : i < termPointCap) :
    ((padPoint x).map (1 + ·)).getD i 0 = 1 + x.getD i 0 := by
  rw [getD_map_one (by rw [padPoint_length hx]; exact hi), padPoint_getD]

theorem prefixProd_seed (s : E) (as bs : List E) (j : ℕ) :
    prefixProd s as bs j = s * prefixProd 1 as bs j := by
  rw [prefixProd, prefixProd, List.foldl_mul_eq_mul_prod, List.foldl_mul_eq_mul_prod, one_mul]

/-- **A prefix chain's values**, seeded with `s`. -/
theorem chain_value_seed {chain s a b1 cg : E} {A x : List E}
    (h : MeaningEqPrefixChain rd [chain, s, a, b1, cg] []) (hcg : cg = gen ^ A.length)
    (hA : A.length ≤ 40) (hAr : ReadsAt rd a A) (hx : x.length ≤ termPointCap)
    (hx1 : ReadsAt rd b1 ((padPoint x).map (1 + ·))) :
    ∀ m ≤ A.length, m ≤ x.length → valOf rd chain m = s * eqEval (A.take m) (x.take m) := by
  obtain ⟨-, -, n, hn, hcg', as, bs, hal, hbl, har, hbr, hch⟩ := h
  have hnA : n = A.length := gen_pow_inj_le (by omega) (by omega) (hcg'.symm.trans hcg)
  subst hnA
  have hasA : as = A := readsAt_unique har hAr hal
  subst hasA
  intro m hm hmx
  rw [valOf_eq (hch m hm), prefixProd_seed]
  refine congrArg (s * ·) (prefixProd_eq hm (by omega) hmx fun i hi ↦ ?_)
  have hpl : ((padPoint x).map (1 + ·)).length = termPointCap := by simp [padPoint_length hx]
  have hi40 : i < ((padPoint x).map (1 + ·)).length := by
    rw [hpl]; simp only [termPointCap] at hx ⊢; omega
  have e := loadHolds_unique (readsAt_getD hbr (by omega)) (readsAt_getD hx1 hi40)
  rw [e, x1_getD hx (by rw [hpl] at hi40; exact hi40)]

/-- **A prefix chain's values.** -/
theorem chain_value {chain a b1 cg : E} {A x : List E}
    (h : MeaningEqPrefixChain rd [chain, 1, a, b1, cg] []) (hcg : cg = gen ^ A.length)
    (hA : A.length ≤ 40) (hAr : ReadsAt rd a A) (hx : x.length ≤ termPointCap)
    (hx1 : ReadsAt rd b1 ((padPoint x).map (1 + ·))) :
    ∀ m ≤ A.length, m ≤ x.length → valOf rd chain m = eqEval (A.take m) (x.take m) := by
  obtain ⟨-, -, n, hn, hcg', as, bs, hal, hbl, har, hbr, hch⟩ := h
  have hnA : n = A.length := gen_pow_inj_le (by omega) (by omega) (hcg'.symm.trans hcg)
  subst hnA
  have hasA : as = A := readsAt_unique har hAr hal
  subst hasA
  intro m hm hmx
  rw [valOf_eq (hch m hm)]
  refine prefixProd_eq hm (by omega) hmx fun i hi ↦ ?_
  have hpl : ((padPoint x).map (1 + ·)).length = termPointCap := by simp [padPoint_length hx]
  have hi40 : i < ((padPoint x).map (1 + ·)).length := by
    rw [hpl]; simp only [termPointCap] at hx ⊢; omega
  have e := loadHolds_unique (readsAt_getD hbr (by omega)) (readsAt_getD hx1 hi40)
  rw [e, x1_getD hx (by rw [hpl] at hi40; exact hi40)]

/-! ## The sizes -/

theorem six_of_length {hs : List ℕ} (hl : hs.length = Tables.nPlaceTables) :
    ∃ h0 h1 h2 h3 h4 h5, hs = [h0, h1, h2, h3, h4, h5] := by
  match hs, hl with
  | [h0, h1, h2, h3, h4, h5], _ => exact ⟨h0, h1, h2, h3, h4, h5, rfl⟩

/-- `KECCAK`'s columns (global `71 ..`) have its log-height. -/
theorem kappas_keccak {lm lb : ℕ} {hs : List ℕ} (hl : hs.length = Tables.nPlaceTables) {g : ℕ}
    (h1 : 71 ≤ g) (h2 : g < Tables.nGlobalCols) : (columnKappas lm lb hs).getD g 0 = hs.getD 5 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ := six_of_length hl
  rw [Tables.nGlobalCols_eq] at h2
  rw [columnKappas_eq, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by simp only [List.length_append, List.length_cons,
      List.length_nil, List.length_replicate]; omega), List.getElem?_replicate]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]
  split
  · rfl
  · omega

theorem kappas_small {lm lb : ℕ} {hs : List ℕ} (hl : hs.length = Tables.nPlaceTables) :
    (columnKappas lm lb hs).take 6 = [lm, lm, lm, lm, lb, hs.getD 5 0 + 6] := by
  obtain ⟨a0, a1, a2, a3, a4, a5, rfl⟩ := six_of_length hl
  rw [columnKappas_eq]
  rfl

theorem committedKappas_small {kappas : List ℕ} (hl : kappas.length = Tables.nGlobalCols) {c : ℕ}
    (hc : c < 71) : (Tables.committedKappas kappas).getD c 0 = kappas.getD c 0 := by
  have hc' : c < Tables.nCommittedCols := by show c < lit% Tables.nCommittedCols; omega
  have hlen : c < (Tables.committedCols Tables.nGlobalCols).length := by
    rw [Tables.committedCols_length]; exact hc'
  rw [Tables.committedKappas, hl, List.getD_eq_getElem _ _ (by simpa using hlen), List.getElem_map,
    ← List.getD_eq_getElem _ 0 hlen, committedCols_getD hc']
  simp [colOfCommitted, hc]

theorem stackOffsets_length (sizes : List ℕ) : (stackOffsets sizes).1.length = sizes.length := by
  unfold stackOffsets
  simp only
  have : ∀ (order : List ℕ) (acc : List ℕ × ℕ),
      (order.foldl (fun (acc : List ℕ × ℕ) i ↦ (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0))
        acc).1.length = acc.1.length := by
    intro order
    induction order with
    | nil => intro acc; rfl
    | cons k order ih => intro acc; rw [List.foldl_cons, ih, List.length_set]
  rw [this]; simp

/-! ## The selectors -/

/-- **Committed column `c`'s selector**, its `g^κ` at `kb[src]·g^adj`, its offset `g^o` with `o` a
multiple of `2^κ` (`stackOffsets` lays the blocks out largest first). -/
theorem sel_value (hcs : Tables.column_selector_Spec) (hst : Tables.selector_tables_Spec)
    {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) {rd : Reader} (hrd : rd = Lm.read)
    {σ : Val} {c κ o L : ℕ} {x : List E} {kret : List E → Prop}
    (h : Stmt.HoldsList (coreProgram.Rel rd) rd σ (selBlockT c) True kret)
    (hstc : coreProgram.Rel rd fn_idx% «selector_tables» [σ (.n (val% «check_opening_terminal» "point")), σ (.n (val% «check_opening_terminal» "point1"))] [σ (.n (val% «check_opening_terminal» "sel_eq"))])
    (hgt : Tables.GTabsAt rd (σ (.n (val% «check_opening_terminal» "g_squares")) * gen ^ 34))
    (hadj : colAdjT c < 64) (hkap : σ (.n (kbV (colSrcT c))) * gen ^ colAdjT c = gen ^ κ)
    (hoff : LoadHolds rd (σ (.n (val% «check_opening_terminal» "col_offsets"))) c (gen ^ o)) (hdvd : 2 ^ κ ∣ o)
    (hκ : κ ≤ L) (hL : L ≤ 32) (ho : o < 2 ^ L) (hx : x.length = L)
    (hpt : ReadsAt rd (σ (.n (val% «check_opening_terminal» "point"))) (padPoint x))
    (hpt1 : ReadsAt rd (σ (.n (val% «check_opening_terminal» "point1"))) ((padPoint x).map (1 + ·))) :
    σ (.n (selV c)) = selProd o κ (L - κ) x := by
  simp only [selBlockT, holdsList_append, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨loff, h⟩ := h
  obtain ⟨hkv, h⟩ := kapT_sound (src := colSrcT c) (r := selStart c + 1) (rest := [])
    hadj (by rw [List.append_nil]; exact h)
  simp only [Stmt.HoldsList, List.map_cons, List.map_nil] at h
  obtain ⟨c34, m35, ⟨j, hj, hkj, hcall⟩, -⟩ := h
  have hjl : j < 32 := by simpa [colSelNames] using hj
  have hkv' : σ (.n (selKap c).2.1) = gen ^ κ := hkv.trans hkap
  rw [hkv', ← gen_pow_eq_ofK] at hkj
  have hjκ : κ = j := gen_pow_inj_le (by omega) (by omega) hkj
  subst hjκ
  simp only [colSelNames, List.getElem_map, List.getElem_range] at hcall
  have hsg : σ (.n ((selKap c).2.2 + 1)) = σ (.n (val% «check_opening_terminal» "g_squares")) * gen ^ 34 := by
    rw [m35, c34, show (17179869184 : ℕ) = 2 ^ 34 from rfl, word_two_pow (by decide)]
  rw [hsg] at hcall
  have hout := hcs κ hjl μ hμ Lm rd hrd _ _ hcall
  have hxl : x.length ≤ termPointCap := by simp only [termPointCap]; omega
  have hpl : (padPoint x).length = termPointCap := padPoint_length hxl
  have htabs := hst rd _ _ hstc ((padPoint x).take 32) (((padPoint x).map (1 + ·)).take 32)
    (by simp [hpl, termPointCap]) (by simp [hpl, termPointCap]) (readsAt_take hpt 32)
    (readsAt_take hpt1 32)
  obtain ⟨o', ho', -, hoff', hsel⟩ := hout hgt
  have e := loadHolds_unique loff hoff
  rw [e] at hoff'
  have ho2 : o < 2 ^ 32 := lt_of_lt_of_le ho (Nat.pow_le_pow_right (by decide) hL)
  have hoo : o = o' :=
    gen_pow_inj (lt_trans ho2 (by norm_num)) (lt_trans ho' (by norm_num)) hoff'
  subst hoo
  rw [hsel hdvd _ _ (by simp [hpl, termPointCap]) (by simp [hpl, termPointCap]) htabs,
    bitsEq_sel o (by omega) hxl, selProd_pad hx ho hκ (by omega)]

end
end LeanVM.Guest.B1.VerifySub

/-!
# `check_opening_terminal`, assembled

The body is the template (`termFound`); its head gives the chains, the slot points, the public
input's chain, the base `kappa_base` and the selector tables, its selectors' blocks each committed
column's selector (`Terminal/Support`, the offsets aligned by `stackOffsets_dvd`), its claims'
blocks the sum of the claims' terms at their powers of `λ` (`claimsT_sound`), each its batched
weight (`claimTerm_eq`), and its tail the outputs' claim, the ring switch's and the out-of-domain
claim's chain, seeded with the next power of `λ` (`chain_value_seed`); with `stackWeight_eq` the
last check is the WHIR terminal.

The callees' meanings are hypotheses here (`eq_prefix_chain_Spec`, `ring_switch_weight_Spec`,
discharged in `Terminal/Holds`), as are the selectors (`column_selector_Spec`,
`selector_tables_Spec`); `column_selector`'s holds on a memory image of at most `2^32` words.
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier Finset

@[expose] public section

/-- **A `mul_range` loop, soundness**: if the helper's relation at depth `d + 1` at `x` gives the
body's meaning `B x` and, when `x·g ≠ N`, the call at `x·g` one level shallower, then from `g^k`
to `N = g^m` (`m` below the order of `g`) the body holds at every `g^j`, `k ≤ j < m`. -/
private theorem termLoop_sound {rd : Reader} {P : Core.Program} {f : FnId} {ps : List E} {N : E} {B : E → Prop}
    {m : ℕ} (hstep : ∀ d x, P.relN rd (d + 1) f (x :: ps) [] →
      B x ∧ (x * gen + N ≠ 0 → P.relN rd d f (x * gen :: ps) []))
    (hN : N = gen ^ m) (hm : m < ordG) :
    ∀ k, P.Rel rd f (gen ^ k :: ps) [] → ∀ j, k ≤ j → j < m → B (gen ^ j) := by
  rintro k ⟨d, hd⟩
  induction d generalizing k with
  | zero => exact hd.elim
  | succ d ih =>
    obtain ⟨hB, hnext⟩ := hstep d _ hd
    intro j hkj hjm
    rcases Nat.eq_or_lt_of_le hkj with rfl | hlt
    · exact hB
    · have hne : gen ^ k * gen + N ≠ 0 := by
        intro h0
        rw [gen_pow_add_eq_zero_iff, hN] at h0
        have := gen_pow_inj hm (by unfold ordG at hm; omega) h0
        omega
      have := hnext hne
      rw [gen_pow_mul_gen] at this
      exact ih (k + 1) this j hlt hjm

theorem kapT_noRet (src adj r : ℕ) : Stmt.noRetList (kapT src adj r).1 = true := by
  unfold kapT; split <;> rfl

theorem selBlockT_noRet (c : ℕ) : Stmt.noRetList (selBlockT c) = true := by
  simp only [selBlockT, Core.noRetList_append, selKap, kapT_noRet]; rfl

theorem claimT_noRet (j r acc lr : ℕ) : Stmt.noRetList (claimT j r acc lr).1 = true := by
  unfold claimT
  split <;> simp only [Core.noRetList_append, claimKap, kapT_noRet] <;> rfl

theorem claimsT_noRet :
    ∀ (js : List ℕ) (r acc lr : ℕ), Stmt.noRetList (claimsT js r acc lr).1 = true
  | [], _, _, _ => rfl
  | j :: js, r, acc, lr => by
    simp only [claimsT, Core.noRetList_append, claimsT_noRet js, claimT_noRet, Bool.and_true]

theorem getD_take_nat {l : List ℕ} {n k : ℕ} (h : k < n) : (l.take n).getD k 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, h]

/-- The base's words are the `g`-powers of its exponents. -/
theorem kb_words {lm : ℕ} {hs : List ℕ} (hl : hs.length = Tables.nPlaceTables) {i : ℕ} (hi : i < kbLen) :
    (1 :: gen ^ lm :: hs.map (gen ^ ·))[i]'(by have : kbLen = Tables.nPlaceTables + 2 := rfl; simp [hl]; omega) =
      gen ^ ([0, lm] ++ hs).getD i 0 := by
  have e : (1 :: gen ^ lm :: hs.map (gen ^ ·)) = ([0, lm] ++ hs).map (gen ^ ·) := by
    simp
  simp only [e, List.getElem_map]
  rw [List.getD_eq_getElem _ _ (by have : kbLen = Tables.nPlaceTables + 2 := rfl; simp [hl]; omega)]

/-- The base's loads, `kappa_base[i]` into `kbV i` for `i < n`. -/
theorem kbLoads_holds {C : CallRel} {rd : Reader} {σ : Val} {p : ℕ} :
    ∀ (n : ℕ) {rest : List Stmt} {next : Prop} {kret : List E → Prop},
      Stmt.HoldsList C rd σ ((List.range n).map (fun i ↦ .atom (.load (.n (kbV i)) (.n p) i)) ++ rest)
        next kret →
      (∀ i < n, LoadHolds rd (σ (.n p)) i (σ (.n (kbV i)))) ∧ Stmt.HoldsList C rd σ rest next kret
  | 0, _, _, _, h => ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _), h⟩
  | n + 1, rest, next, kret, h => by
    rw [List.range_succ, List.map_append, List.append_assoc] at h
    obtain ⟨h1, h⟩ := kbLoads_holds n h
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, Stmt.HoldsList,
      Stmt.Holds, Atom.Holds] at h
    obtain ⟨hl, h⟩ := h
    refine ⟨fun i hi ↦ ?_, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact h1 i hi
    · exact hl

/-- The claims kept before `j + 1`. -/
theorem poolRank_succ {j : ℕ} (hj : j < Tables.nClaims) :
    poolRank (j + 1) = poolRank j + if termKind j < 4 then 1 else 0 := by
  unfold poolRank
  rw [List.range_succ, List.filter_append, List.length_append, Nat.add_left_cancel_iff]
  have h5 := termKind_lt hj
  by_cases h : termKind j = 4
  · have hm := (claimCol_out hj).mpr h
    have hk : ¬ termKind j < 4 := by omega
    simp only [List.filter_cons, List.filter_nil, hm, not_true_eq_false, decide_false,
      Bool.false_eq_true, ↓reduceIte, hk, List.length_nil]
  · have hm : Tables.claimColumns.getD j 0 ∉ keccakVirtualColumns :=
      fun hm ↦ h ((claimCol_out hj).mp hm)
    have hk : termKind j < 4 := by omega
    simp only [List.filter_cons, List.filter_nil, hm, not_false_eq_true, decide_true,
      ↓reduceIte, hk, List.length_singleton]

/-- **`check_opening_terminal` is sound**, given its callees' meanings and the selectors, on a
memory image of at most `2^32` words. -/
theorem check_opening_terminal_holds_of (hep : eq_prefix_chain_Spec)
    (hrsw : ring_switch_weight_Spec) (hcs : Tables.column_selector_Spec)
    (hst : Tables.selector_tables_Spec) {μ : ℕ} (hμ : μ ≤ 32) (Lm : MemoryImage μ) (rd : Reader)
    (hrd : rd = Lm.read) : check_opening_terminal_Spec rd := by
  intro args rets h
  obtain ⟨fn, hf, hpar0, hbody⟩ := termFound
  obtain ⟨σ, hpar, hb⟩ := (rel_iff_sem hf args rets).mp h
  rw [hpar0] at hpar
  simp only [termParams, List.map_cons, List.map_nil] at hpar
  subst hpar
  rw [hbody, termT, holdsList_append, holdsList_append, holdsList_append, termHeadT,
    holdsList_append, holdsList_append] at hb
  simp only [Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil] at hb
  obtain ⟨-, e21, hcz, -, e23, hcr, e24, e25, -, -, -, l28, e29, l29, e30, e31, e32, -, hloop, e33,
    l34, hb⟩ := hb
  obtain ⟨hkbl, hb⟩ := kbLoads_holds kbLen hb
  simp only [Stmt.HoldsList] at hb
  obtain ⟨hstc, hb⟩ := hb
  change Stmt.HoldsList _ _ σ ((List.range Tables.nCommittedCols).map selBlockT).flatten _ _ at hb
  rw [holdsList_range_flatten Tables.nCommittedCols selBlockT selBlockT_noRet] at hb
  obtain ⟨hsels, hb⟩ := hb
  rw [holdsList_noRet termClaims.1 (claimsT_noRet _ _ _ _)] at hb
  obtain ⟨hcl, hb⟩ := hb
  rw [termClaims_end] at hb
  simp only [termTailT, qkCol, Stmt.HoldsList, Stmt.Holds, Atom.Holds, List.map_cons, List.map_nil,
    Nat.reduceAdd] at hb
  obtain ⟨e1574, e1575, hrw, e1577, e1578, -, hood, e1580, l1581, e1582, e1583, afin, hret⟩ := hb
  refine ⟨hret.symm, ?_⟩
  intro layout bus claims lam ringPoint coeffs oodPoint x hpre
  simp only [TermPre] at hpre
  obtain ⟨hT, hPC, -, hP, hSL, hSL30, hlm1, -, hbus40, hHL, -, hglm, hgtau, hkbR, hgt, hlamC,
    hrpl, hrp, hcfl, hct, hxl, hpt, hpt1, hodl, hodR, hgm⟩ := hpre
  have hHL6 : layout.tableLogHeights.length = 6 := hHL
  have hSL28 : layout.stackLog ≤ 32 := by omega
  obtain ⟨chis, hzR, hgmu, hchR, hgzc, hchL, -, hcols, hpts⟩ := hT
  obtain ⟨hkap, hOr⟩ := hPC
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  -- names
  set kappas := columnKappas layout.logMemory Tables.guestLogBytecode layout.tableLogHeights
    with hkdef
  set KC := Tables.committedKappas kappas with hKCdef
  set τ := layout.tableLogHeights.getD opKeccak 0 with hτ
  have hKC : KC = (List.range Tables.nCommittedCols).map fun c ↦
      (0 :: layout.logMemory :: layout.tableLogHeights).getD (Tables.colKappaSrc c) 0 +
        Tables.colKappaAdj c :=
    Tables.committedKappas_columnKappas layout.logMemory layout.tableLogHeights hHL
  have hKClen : KC.length = Tables.nCommittedCols := Tables.committedKappas_length _ hkap
  have hLdef : layout.stackLog = max Whir.minLogStack (stackOffsets KC).2 := by
    rw [hSL, placementsOf_snd]
  have hK : ∀ c < Tables.nCommittedCols, KC.getD c 0 ≤ layout.stackLog := fun c hc ↦ by
    have := size_le_stackOffsets KC (i := c) (by omega); rw [hLdef]; omega
  have hO : ∀ c, (stackOffsets KC).1.getD c 0 < 2 ^ layout.stackLog := fun c ↦
    lt_of_lt_of_le (stackOffsets_lt KC c) (Nat.pow_le_pow_right (by decide) (by rw [hLdef]; omega))
  -- the base
  have hkb : ∀ i < kbLen, σ (.n (kbV i)) = gen ^ kbExp layout i := by
    intro i hi
    have hk := hkbl i hi
    have hr := hkbR i (by simp [hHL6]; have : kbLen = 8 := rfl; omega)
    rw [kb_words hHL hi] at hr
    exact loadHolds_unique hk hr
  have hKCv : ∀ c < Tables.nCommittedCols, KC.getD c 0 =
      kbExp layout (Tables.colKappaSrc c) + Tables.colKappaAdj c := fun c hc ↦ by
    rw [hKC, List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]
    rfl
  have hkapc : ∀ c < Tables.nCommittedCols,
      σ (.n (kbV (colSrcT c))) * gen ^ colAdjT c = gen ^ KC.getD c 0 := fun c hc ↦ by
    obtain ⟨hs, ha⟩ := colT_eq hc
    rw [hkb _ (colT_bounds hc).1, hKCv c hc, hs, ha, pow_add]
  have hoff' : ∀ c < Tables.nCommittedCols,
      LoadHolds rd (σ (.n (val% «check_opening_terminal» "col_offsets"))) c (gen ^ (stackOffsets KC).1.getD c 0) := fun c hc ↦ by
    have hl : c < (stackOffsets KC).1.length := by rw [stackOffsets_length]; omega
    have := hOr c (by simpa using hl)
    rw [List.getElem_map] at this
    rw [List.getD_eq_getElem _ _ hl]; exact this
  have hselc := fun c (hc : c < Tables.nCommittedCols) ↦ sel_value hcs hst hμ Lm hrd (hsels c hc) hstc
    hgt (colT_bounds hc).2 (hkapc c hc) (hoff' c hc) (stackOffsets_dvd KC c) (hK c hc) hSL28 (hO c) hxl hpt hpt1
  -- sizes
  have hk6 : kappas.take 6 = [layout.logMemory, layout.logMemory, layout.logMemory, layout.logMemory,
      Tables.guestLogBytecode, τ + 6] := kappas_small hHL
  have hksmall : ∀ c < 6, kappas.getD c 0 =
      [layout.logMemory, layout.logMemory, layout.logMemory, layout.logMemory, Tables.guestLogBytecode,
        τ + 6].getD c 0 := fun c hc ↦ by
    rw [← hk6, getD_take_nat hc]
  have hK4 : KC.getD 5 0 = τ + 6 := by
    rw [committedKappas_small hkap (by decide), hksmall 5 (by decide)]; rfl
  have hmem : ∀ c < 3, KC.getD c 0 = layout.logMemory := fun c hc ↦ by
    rw [committedKappas_small hkap (by omega), hksmall c (by omega)]
    interval_cases c <;> rfl
  have hK4L := hK 5 (by decide)
  rw [hK4] at hK4L
  have hxl40 : x.length ≤ termPointCap := by simp only [termPointCap]; omega
  have hpl40 : ((padPoint x).map (1 + ·)).length = termPointCap := by
    simp [padPoint_length hxl40]
  -- the chains
  rw [e21, word_one] at hcz
  rw [e23, word_one] at hcr
  have hzc := chain_value ((hep _ _ _).mp hcz) hgmu hbus40 hzR hxl40 hpt1
  have hrc := chain_value ((hep _ _ _).mp hcr) hgzc (by omega) hchR hxl40 hpt1
  -- the slot points
  have hs1 : ∀ k < 6, valOf rd (σ (.n (val% «check_opening_terminal» "slot_point"))) k = x.getD (τ + k) 0 := fun k hk ↦ by
    have l := readsAt_getD hpt (k := τ + k)
      (by rw [padPoint_length hxl40]; simp only [termPointCap]; omega)
    rw [← loadHolds_mul_gen_pow, ← hgtau, ← e24] at l
    rw [valOf_eq l, padPoint_getD]
  have hs0 : ∀ k < 6, valOf rd (σ (.n (val% «check_opening_terminal» "slot_point1"))) k = 1 + x.getD (τ + k) 0 := fun k hk ↦ by
    have l := readsAt_getD hpt1 (k := τ + k) (by rw [hpl40]; simp only [termPointCap]; omega)
    rw [← loadHolds_mul_gen_pow, ← hgtau, ← e25] at l
    rw [valOf_eq l, x1_getD hxl40 (by simp only [termPointCap]; omega)]
  -- the public input's chain
  have hlmL : layout.logMemory ≤ layout.stackLog := by
    have := hK 0 (by decide); rw [hmem 0 (by decide)] at this; exact this
  have hstep : ∀ k, 1 ≤ k → k < layout.logMemory →
      PiStep rd (σ (.n (val% «check_opening_terminal» "pi_chain"))) (σ (.n (val% «check_opening_terminal» "point1"))) (gen ^ k) := by
    intro k hk1 hk2
    have hne : σ (.n (val% «check_opening_terminal» "s9#1")) ≠ 0 := by
      rw [e31, e30, word_gen, hglm]
      intro h0
      have := gen_pow_inj_le (a := 1) (b := layout.logMemory) (by omega) (by omega)
        (by rw [pow_one]; exact e_add_eq_zero_iff.mp h0)
      omega
    have hc : coreProgram.Rel rd fn_idx% «check_opening_terminal_loop0»
        (gen ^ 1 :: [σ (.n (val% «check_opening_terminal» "g_log_mem")), σ (.n (val% «check_opening_terminal» "pi_chain")), σ (.n (val% «check_opening_terminal» "point1"))]) [] := by
      rw [pow_one, ← word_gen, ← e32]; exact hloop hne
    exact termLoop_sound (P := coreProgram) (f := fn_idx% «check_opening_terminal_loop0») (ps := [σ (.n
        (val% «check_opening_terminal» "g_log_mem")), σ (.n (val% «check_opening_terminal» "pi_chain")), σ (.n (val% «check_opening_terminal» "point1"))])
      (N := σ (.n (val% «check_opening_terminal» "g_log_mem"))) (B := PiStep rd (σ (.n (val% «check_opening_terminal» "pi_chain"))) (σ (.n (val% «check_opening_terminal» "point1")))) (m := layout.logMemory)
      (fun d y h ↦ loop15_step d y _ _ _ h) hglm (by unfold ordG; omega) 1 hc k hk1 hk2
  have hx1_0 := loadHolds_unique l28 (readsAt_getD hpt1 (k := 0) (by rw [hpl40]; decide))
  have h1 : LoadHolds rd (σ (.n (val% «check_opening_terminal» "pi_chain"))) 1 (σ (.n (val% «check_opening_terminal» "rm")) + ((padPoint x).map (1 + ·)).getD 0 0) := by
    rw [← hx1_0, ← e29]; exact l29
  have hpi := piChain_value hpt1 (m := layout.logMemory)
    (by rw [hpl40]; simp only [termPointCap]; omega) h1 hstep layout.logMemory hlm1 le_rfl
  rw [e33, hglm, loadHolds_mul_gen_pow, Nat.add_zero] at l34
  have h34 : σ (.n (val% «check_opening_terminal» "pi_eq")) = eqEval (σ (.n (val% «check_opening_terminal» "rm")) :: List.replicate (layout.logMemory - 1) 0)
      (x.take layout.logMemory) := by
    rw [loadHolds_unique l34 hpi, x1_getD hxl40 (by decide), ← piChain_eq hlm1 (by omega)]
    refine congrArg (_ * ·) (prod_congr rfl fun i hi ↦ ?_)
    rw [x1_getD hxl40 (by have := (mem_Ico.mp hi).2; simp only [termPointCap]; omega)]
  -- the claims' points and the batching powers
  have hS := claims_sizes
  have hclen : claims.length = Tables.nClaims := by
    rw [← List.length_map (f := (·.column)), hcols, claimColumns_eq]; simp
  have hptj : ∀ j < Tables.nClaims, (claims.map (·.point))[j]? = some (claims.getD j default).point :=
    fun j hj ↦ by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
        List.getD_eq_getElem _ _ (by omega)]
      rfl
  rw [termClaims, List.range_eq_range'] at hcl
  obtain ⟨hsum, hlamO, -⟩ := claimsT_sound (C := coreProgram.Rel rd) hkb (rk := poolRank)
    hlamC Tables.nClaims 0 claimsStart 15 9 (fun j hj ↦ poolRank_succ (by omega))
    (by rw [hlamC]; simp [poolRank]) hcl
  rw [show (claimsT (List.range' 0 Tables.nClaims) claimsStart 15 9).2 = ((val% «check_opening_terminal» "slot_w"), (val% «check_opening_terminal» "claims_sum"), (val% «check_opening_terminal» "lam_pow@149")) by
    rw [← termClaims_end, termClaims, List.range_eq_range']] at hsum hlamO
  simp only [zero_add] at hsum hlamO
  have hmem0 : (layout.placement memory0).variableCount = layout.logMemory := by
    have := placement_committed hkap hP (cc := 0) (by decide)
    rw [committedCols_getD (by decide)] at this
    rw [show memory0 = 0 from rfl, show colOfCommitted 0 = 0 from rfl] at *
    rw [this, hmem 0 (by decide)]
  have T : ClaimsCtx rd σ layout kappas claims bus.point chis x (σ (.n (val% «check_opening_terminal» "rm"))) :=
    { hkap := hkap, hKC := hKC, hP := hP, hx := hxl, hL := hSL28, hK := hK,
      hq := stackOffsets_dvd KC 5, hK4 := hK4,
      hlane := fun g h1 h2 ↦ kappas_keccak hHL h1 (by rw [Tables.nGlobalCols_eq]; omega), hmem := hmem,
      hlm := hlm1, hmem0 := hmem0, hcols := hcols, hzs := hbus40, hchis := hchL,
      hpz := fun j hj ↦ (hpts j _ (hptj j (by omega))).2.1 hj,
      hpc := fun j h1 h2 ↦ (hpts j _ (hptj j (by omega))).2.2.1 h1 h2,
      hpp := fun j h1 h2 ↦ (hpts j _ (hptj j h2)).2.2.2 h1,
      hlen := fun j hj ↦ (hpts j _ (hptj j (by omega))).1 hj,
      hsel := fun c hc ↦ hselc c hc,
      hzc := fun n h1 h2 ↦ hzc n h1 (by rw [hxl]; exact h2),
      hrc := fun n h1 h2 ↦ hrc n h1 (by rw [hxl]; exact h2),
      hs1 := hs1, hs0 := hs0, hpi := h34 }
  -- the tail: the ring switch's claim
  have hq4 := placement_committed hkap hP (cc := 5) (by decide)
  rw [committedCols_getD (by decide), show colOfCommitted 5 = 5 from rfl] at hq4
  have hw64 : slotW = gen ^ 6 := word_two_pow (a := 6) (by decide)
  obtain ⟨n, hn, hng, rs, ps, cs, hrsl, hpsl, hcsl, hrsR, hpsR, hcsR, hret'⟩ :=
    hrsw _ _ _ hrw
  have hn6 : n = τ + 6 := by
    rw [e1575, e1574, hw64, hgtau, ← pow_add] at hng
    exact gen_pow_inj_le (by omega) (by omega) hng.symm
  subst hn6
  have hrs : rs = ringPoint :=
    readsAt_unique hrsR hrp (by rw [hrsl, hrpl, Tables.qkeccakSlotBits_eq])
  have hps : ps = ((padPoint x).map (1 + ·)).take (τ + 6) :=
    readsAt_unique hpsR (readsAt_take hpt1 _)
      (by rw [hpsl, List.length_take, hpl40]; simp only [termPointCap]; omega)
  have hcs : cs = coeffs := readsAt_unique hcsR hct (by rw [hcsl, hcfl])
  simp only [List.cons.injEq, and_true] at hret'
  rw [hrs, hps, hcs, map_one_take (by omega)] at hret'
  -- the out-of-domain claim, its chain seeded with the next power of `λ`
  rw [hlamO, hgm] at hood
  have hodc := chain_value_seed ((hep _ _ _).mp hood) (A := oodPoint) (by rw [hodl])
    (by omega) hodR hxl40 hpt1
  rw [e1580, hgm, loadHolds_mul_gen_pow, Nat.add_zero] at l1581
  have hoodEq : σ (.n lit% (val% «check_opening_terminal» "slot_w" + 7)) = lam ^ (1 + poolRank Tables.nClaims) * eqEval oodPoint x := by
    rw [eq_valOf l1581, hodc _ (by rw [hodl]) (by rw [hxl]), List.take_of_length_le hodl.le,
      List.take_of_length_le hxl.le]
  -- the terminal check
  have hfin : σ (.n lit% (val% «check_opening_terminal» "slot_w" + 9)) = σ (.n (val% «check_opening_terminal» "sumcheck_target")) :=
    e_add_eq_zero_iff.mp afin
  rw [stackWeight_eq layout ringPoint coeffs oodPoint lam x hcols, ← hfin, e1583, e1582, hoodEq,
    e1578, hsum, e1577, hret']
  rw [sum_congr rfl fun j hj ↦ claimTerm_eq T (mem_range.mp hj),
    ringClaim_eq (show layout.placement qkeccak = _ from hq4) hxl, hselc 5 (by decide), hK4]
  ring

end
end LeanVM.Guest.B1.VerifySub
