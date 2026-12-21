/-
  LeanVM.Guest.B1.Tables.VtC.ATExact

  `verify_tables`' own computed hints exact at its honest valuation (`VtHonest.vtQ`): the heap digits
  and bits are its offsets' at their tables' heights, the limbs its evaluation's.
-/

module

public import LeanVM.Guest.B1.Tables.VtC.AObl
public import LeanVM.Guest.Exact.Atoms
import LeanVM.Guest.Exact.Ok
public import LeanVM.Guest.Exact.Free
public import LeanVM.Guest.Exact.Pins
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«verify_tables»
import LeanVM.Guest.B1.Tables.VtC.BStack
import LeanVM.Guest.B1.Tables.VtC.SSortAll
import LeanVM.Guest.B1.Tables.Vt.SelsAll
import Mathlib.Data.List.GetD

/-!
# The own buffers and the computed hints

`vtQ_param`, `vtQ_alloc`, `vtQ_own`: on the honest valuation the parameters are the arguments, an
allocation the allocator's pointer, and the memory holds own buffer `j`'s words there. `vtQ_sort`: the
`kappa_base` words and the blocks' offsets (`vtS_sort`).

`vtTSites`: the computed hints not pinned by the next atom: the three framework blocks' offset bits
(`vtTBitA`), the `104` table blocks' offset digits (`vtTDigA`) and the two limbs (`vt_sites_okT`, by the
kernel). `vtT_root_exact`: a valid `verify_tables` node at the honest valuation is exact.
-/

namespace LeanVM.Guest.B1.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Fwd
open LeanVM.Protocol.Verifier (gen kToNat)
open LeanVM.Guest.B1.Main (MemL)
open LeanVM.Guest.B1.VerifySub (ptr)

@[expose] public section

attribute [local instance high] LeanVM.Core.instDecidableEqAtom

/-! ## The own buffers' words -/

section
variable (H : VtHonest) (B : VtBases) (tr : ℕ → E)

/-- A list index bound, by the lists' lengths. -/
local macro "len_omega" : tactic => `(tactic| (simp -failIfUnchanged only [List.length_cons, List.length_nil,
  List.length_append, List.length_map, List.length_range, VtHonest.shW_length]; omega))

theorem ownW_getD_headT {j : ℕ} (hj : j < 4) : (H.ownW B tr).getD j [] =
    [vtGKeyW H.lm H.τ, vtGSizeW H.lm H.τ, vtGBaseW H.lm H.τ, vtGOrdW H.lm H.τ].getD j [] := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append _ _ _ _ (by len_omega)]

theorem ownW_getD_FT {b : ℕ} (hb : b < 3) : (H.ownW B tr).getD (18 + b) [] = offBits (H.offP.getD b 0) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega), List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, VtHonest.shW_length, show 18 + b - 4 - 12 - 2 = b by omega, hb]

theorem ownW_getD_PT {i : ℕ} (hi : i < 56) : (H.ownW B tr).getD (21 + i) [] =
    offDigits (H.offP.getD (3 + i) 0) (H.τ (vtPushSel.getD i default).2.2.2.1) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, VtHonest.shW_length, show 21 + i - 4 - 12 - 2 - 3 = i by omega, hi]

theorem ownW_getD_CT {i : ℕ} (hi : i < 49) : (H.ownW B tr).getD (77 + i) [] =
    offDigits (H.offC.getD i 0) (H.τ (vtCountSel.getD i default).2.2.2.1) := by
  unfold VtHonest.ownW
  simp only [List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega), List.getD_append_right _ _ _ _ (by len_omega),
    List.getD_append_right _ _ _ _ (by len_omega), List.getD_append _ _ _ _ (by len_omega)]
  simp [List.getD_eq_getElem?_getD, VtHonest.shW_length, show 77 + i - 4 - 12 - 2 - 3 - 56 = i by omega, hi]

end

/-! ## The honest valuation's facts -/

theorem vtAllocVars_range : ∀ j < 130,
    vtAllocVars.getD j 0 < (val% «verify_tables» "bfs0@1") ∨ (val% «verify_tables» "x@9") ≤ vtAllocVars.getD j 0 := by
  decide

theorem vtAllocVars_head4 : vtAllocVars.getD 0 0 = val% «verify_tables» "group_key" ∧
    vtAllocVars.getD 1 0 = val% «verify_tables» "group_size" ∧ vtAllocVars.getD 2 0 = val% «verify_tables» "group_base" ∧
    vtAllocVars.getD 3 0 = val% «verify_tables» "group_order" := by decide

/-- The allocations hold the oracle's words. -/
theorem vt_alloc_valsT {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 17) :
    ∀ x ∈ vtPre.filterMap LeanVM.Core.Memory.Stmt.allocSz, vtσ rd w args x.1 = w x.1.idx := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have hg := vt_goodS (rd := rd) (w := w) hl hs
  cases s with
  | atom a =>
    cases a with
    | hint hk =>
      cases hk with
      | alloc d n =>
        simp only [LeanVM.Core.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx; exact hg
      | allocDyn d n =>
        simp only [LeanVM.Core.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx; exact hg
      | _ => simp [LeanVM.Core.Memory.Stmt.allocSz] at hsx
    | _ => simp [LeanVM.Core.Memory.Stmt.allocSz] at hsx
  | _ => simp [LeanVM.Core.Memory.Stmt.allocSz] at hsx

theorem vt_alloc_varT {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 17) {v : ℕ}
    (hv : v ∈ vtAllocVars) : vtσ rd w args (.n v) = w v := by
  have : V.n v ∈ (vtPre.filterMap LeanVM.Core.Memory.Stmt.allocSz).map (fun x ↦ x.1) := by
    rw [vt_allocs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.mp this
  have := vt_alloc_valsT (rd := rd) (w := w) hl x hx
  rw [e] at this
  exact this

theorem vtAllocVars_mem {j : ℕ} (hj : j < 130) : vtAllocVars.getD j 0 ∈ vtAllocVars := by
  rw [List.getD_eq_getElem _ _ (by rw [vtAllocVars_length]; exact hj)]; exact List.getElem_mem _

section
variable {H : VtHonest} {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ} {S₀ : KeccakState} {fp : ℕ}
  {fps : List ℕ} {rd : Reader} {σ : Val}

theorem vtQ_param (hq : H.vtQ B cert fs S₀ fp fps rd σ) {i : ℕ} (hi : i < 17) : σ (.n i) = (H.args B).getD i 0 := by
  rw [hq.1]; exact vt_param rfl hi

/-- **An allocation is the allocator's pointer.** -/
theorem vtQ_alloc (hq : H.vtQ B cert fs S₀ fp fps rd σ) {j : ℕ} (hj : j < 130) :
    σ (.n (vtAllocVars.getD j 0)) = ptr (H.ownJ fs fp j) := by
  rw [hq.1, vt_alloc_varT rfl (vtAllocVars_mem hj)]
  rcases vtAllocVars_range j hj with h | h
  · rw [vtWo_lt H B cert fs fp fps h, vtWo_alloc H cert fs fp hj]
  · rw [vtWo_ge H B cert fs fp fps h, vtWo_alloc H cert fs fp hj]

/-- **The memory holds own buffer `j`'s words.** -/
theorem vtQ_own (hq : H.vtQ B cert fs S₀ fp fps rd σ) {j : ℕ} (hj : j < 130) :
    ReadsAt rd (ptr (H.ownJ fs fp j)) ((H.ownF B cert fs fp fps).getD j []) := by
  have hl : (H.ownF B cert fs fp fps).length = 130 := by
    have := congrArg List.length (H.ownW_lengths B (vtTr fs cert fp (fps.getD 126 0)))
    rw [List.length_map, H.sizes_length] at this
    exact this
  have hb : (bases (fp + fs fn_idx% «verify_tables») H.sizes).length = 130 := by
    rw [length_bases, H.sizes_length]
  have hmem : ((bases (fp + fs fn_idx% «verify_tables») H.sizes).getD j 0, (H.ownF B cert fs fp fps).getD j []) ∈
      bufL (fp + fs fn_idx% «verify_tables») H.sizes (H.ownF B cert fs fp fps) := by
    rw [bufL, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact List.mem_iff_getElem.mpr ⟨j, by simp [hl, hb, hj], by simp⟩
  exact hq.2.2.2.2.1 _ hmem

/-- The memory holds the caller's buffer `q`. -/
theorem vtQ_lin (hq : H.vtQ B cert fs S₀ fp fps rd σ) {q : ℕ × List E} (hm : q ∈ (H.linL B).tail) :
    ReadsAt rd (ptr q.1) q.2 :=
  hq.2.2.1 q (List.mem_cons_of_mem _ hm)

/-- **The `kappa_base` words and the blocks' offsets**, on the honest valuation. -/
theorem vtQ_sort (hs : VtShape H) (hq : H.vtQ B cert fs S₀ fp fps rd σ) :
    (∀ i < 8, σ (.n ((val% «verify_tables» "kb[0]") + i)) = gen ^ ([0, H.lm] ++ vtTauList H.τ).getD i 0) ∧
      (∀ x < 59, σ (.n (vtBoffV x)) = gen ^ H.offP.getD x 0) ∧
      (∀ x < 49, σ (.n (vtBoffV (118 + x))) = gen ^ H.offC.getD x 0) := by
  have hq' := hq
  obtain ⟨rfl, hlow, -, -, -, -⟩ := hq'
  have hl : (H.args B).length = 17 := rfl
  have p : ∀ i < 17, (vtσ rd (vtWo H B cert fs fp fps) (H.args B)) (.n i) = (H.args B).getD i 0 :=
    fun i hi ↦ vt_param hl hi
  have mDims : ReadsAt rd (ptr B.dims) H.dimsW := vtQ_lin hq (q := (B.dims, H.dimsW)) (by simp [VtHonest.linL])
  have mSq : ReadsAt rd (ptr B.sq) expTableWordsW := vtQ_lin hq (q := (B.sq, expTableWordsW)) (by simp [VtHonest.linL])
  obtain ⟨a0, a1, a2, a3⟩ := vtAllocVars_head4
  have ow : ∀ j < 4, ReadsAt rd (vtWo H B cert fs fp fps (vtAllocVars.getD j 0))
      ([vtGKeyW H.lm H.τ, vtGSizeW H.lm H.τ, vtGBaseW H.lm H.τ, vtGOrdW H.lm H.τ].getD j []) := fun j hj ↦ by
    have e := vtQ_alloc hq (j := j) (by omega)
    rw [hq.1, vt_alloc_varT hl (vtAllocVars_mem (by omega))] at e
    rw [e, ← ownW_getD_headT H B (vtTr fs cert fp (fps.getD 126 0)) hj]
    exact vtQ_own hq (by omega)
  have hτ33 : ∀ t < 6, H.τ t < 33 := fun t ht ↦ by have := hs.hτ31 t ht; simp only [VtHonest.τ]; omega
  obtain ⟨-, hkb, -, hP, hC⟩ :=
    vtS_sort (rd := rd) (w := vtWo H B cert fs fp fps) (args := H.args B) hl (fun i hi ↦ hlow i hi) hs.hlm hτ33
      (by rw [p _ (by decide)]; exact mDims) (by rw [p _ (by decide)]; exact vt_expTablesAt mSq)
      (by have := ow 0 (by norm_num); rw [a0] at this; exact this) (by have := ow 1 (by norm_num); rw [a1] at this; exact this)
      (by have := ow 2 (by norm_num); rw [a2] at this; exact this) (by have := ow 3 (by norm_num); rw [a3] at this; exact this)
  rw [vt_sizesP_eq] at hP
  rw [vt_sizesC_eq] at hC
  exact ⟨hkb, hP, hC⟩

end

/-! ## The computed hints -/

/-- A table block's digits hint: block `b`, buffer `w`, table `t`. -/
def vtTDigA (b w t : ℕ) : Atom :=
  .hint (.digitsExp (.n (vtBoffV b)) 34 9 4 0 (some (.n ((val% «verify_tables» "kb[2]") + t))) (.heap (.n w) 0 9))

/-- A framework block's bits hint. -/
def vtTBitA (b : ℕ) : Atom := .hint (.bitsExp (.n (vtBoffV b)) 34 (.heap (.n (vtFwW b + 6)) 0 34))

/-- The two limbs hints. -/
def vtTLimbA : List Atom := [.hint (.limbs (.n (val% «verify_tables» "pi_0")) [.n (val% «verify_tables» "lo[0]@1")]),
    .hint (.limbs (.n (val% «verify_tables» "pi_1")) [.n (val% «verify_tables» "lo[0]@2")])]

/-- **`verify_tables`' computed hints `pinsAll` does not pin.** -/
def vtTSites : List Atom :=
  (List.range 3).map vtTBitA ++
    (List.range 56).map (fun i ↦ vtTDigA (vtPushSel.getD i default).1 (vtPushSel.getD i default).2.2.1
      (vtPushSel.getD i default).2.2.2.1) ++
    (List.range 49).map (fun i ↦ vtTDigA (vtCountSel.getD i default).1 (vtCountSel.getD i default).2.2.1
      (vtCountSel.getD i default).2.2.2.1) ++ vtTLimbA

theorem vt_sites_okT : Stmt.blockPinOk (fun a => isComputed a && !decide (a ∈ vtTSites)) pinsAll []
    (core% «verify_tables» body) = true := by
  decide +kernel

theorem vt_sel_dataT : (∀ i < 56, (vtPushSel.getD i default).1 = 3 + i ∧ (vtPushSel.getD i default).2.2.2.1 < 6 ∧
      (vtPushSel.getD i default).2.2.1 = vtAllocVars.getD (21 + i) 0) ∧
    (∀ i < 49, (vtCountSel.getD i default).1 = 118 + i ∧ (vtCountSel.getD i default).2.2.2.1 < 6 ∧
      (vtCountSel.getD i default).2.2.1 = vtAllocVars.getD (77 + i) 0) ∧
    ∀ b < 3, vtFwW b + 6 = vtAllocVars.getD (18 + b) 0 := by
  decide

/-- A heap hint's words where the memory holds them. -/
theorem words_heap_readsT {rd : Reader} {σ : Val} {p : V} {P : E} {ws : List E} (hp : σ p = P)
    (hr : ReadsAt rd P ws) : Dest.words rd σ (.heap p 0 ws.length) = ws :=
  List.ext_getElem (by simp [Dest.words]) fun k _ h2 => by simp [Dest.words, hp, (hr k h2).2]

/-- `offDigits` is the executor's digits of an offset from a shift below `96`. -/
theorem offDigits_eqT {off τ : ℕ} (hτ : τ < 96) :
    offDigits off τ = (List.range 9).map fun j ↦ ofK (g ^
      (if 128 ≤ τ + 4 * j then 0 else (off >>> (τ + 4 * j)) % 2 ^ 4)) := by
  apply List.ext_getElem (by rw [offDigits_length]; simp)
  intro j h1 _
  rw [offDigits_length] at h1
  simp only [offDigits, nibDigits, selBitsOf_length, List.getElem_map, List.getElem_range]
  simp only [show ¬ 128 ≤ τ + 4 * j by omega, ↓reduceIte]
  rw [gen_pow_eq_ofK]
  congr 2
  rw [← bitsVal_testBit (Nat.mod_lt _ (by norm_num : 0 < 2 ^ 4))]
  refine bitsVal_congr fun t ht ↦ ?_
  rw [Nat.testBit_mod_two_pow, decide_eq_true ht, Bool.true_and, Nat.testBit_shiftRight, selBitsOf,
    List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range]
  congr 1
  omega

/-- **A table block's digits hint is exact** where its offset is `g^off`, its shift word `g^τ` and its buffer
holds `offDigits off τ`. -/
theorem digits_exactT {rd : Reader} {σ : Val} {v c p : V} {off τ : ℕ} {P : E} (hoff : off < 2 ^ 34) (hτ : τ < 96)
    (hv : σ v = gen ^ off) (hc : σ c = gen ^ τ) (hp : σ p = P) (hr : ReadsAt rd P (offDigits off τ)) :
    (Hint.digitsExp v 34 9 4 0 (some c) (.heap p 0 9)).Exact rd σ := by
  refine ⟨off, τ, hoff, by rw [hv, gen_pow_eq_ofK], ⟨by omega, by rw [hc, gen_pow_eq_ofK]⟩, ?_⟩
  have e := words_heap_readsT hp hr
  rw [offDigits_length] at e
  rw [e, offDigits_eqT hτ]

/-- **A framework block's bits hint is exact** where its offset is `g^off` and its buffer holds `offBits off`. -/
theorem bitsExp_exactT {rd : Reader} {σ : Val} {v p : V} {off : ℕ} {P : E} (hoff : off < 2 ^ 34)
    (hv : σ v = gen ^ off) (hp : σ p = P) (hr : ReadsAt rd P (offBits off)) :
    (Hint.bitsExp v 34 (.heap p 0 34)).Exact rd σ := by
  refine ⟨off, hoff, by rw [hv, gen_pow_eq_ofK], ?_⟩
  have e := words_heap_readsT hp hr
  rw [offBits_length] at e
  rw [e, offBits]
  exact List.map_congr_left fun j _ ↦ bitE_eq_bitWord _

set_option maxRecDepth 20000 in
/-- **The limbs hints are exact** on the honest valuation: it evaluates them. -/
theorem vt_limbs_exactT {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 17) :
    ∀ a ∈ vtTLimbA, a.Exact rd (vtσ rd w args) := by
  have g1 := vt_goodAt (rd := rd) (w := w) hl (pos% «verify_tables» "lo[0]@1") (.atom (.hint (.limbs (.n
      (val% «verify_tables» "pi_0")) [.n (val% «verify_tables» "lo[0]@1")]))) (by decide +kernel)
  have g2 := vt_goodAt (rd := rd) (w := w) hl (pos% «verify_tables» "lo[0]@2") (.atom (.hint (.limbs (.n
      (val% «verify_tables» "pi_1")) [.n (val% «verify_tables» "lo[0]@2")]))) (by decide +kernel)
  generalize vtσ rd w args = σ at g1 g2 ⊢
  simp only [GoodS, fixNe, Good] at g1 g2
  intro a ha
  simp only [vtTLimbA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have := g1 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt] at this
    simp [Atom.Exact, Hint.Exact, this]
  · have := g2 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt] at this
    simp [Atom.Exact, Hint.Exact, this]

/-- **Every site is exact** on the honest valuation. -/
theorem vt_sites_exactT {H : VtHonest} (hs : VtShape H) {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ}
    {S₀ : KeccakState} {fp : ℕ} {fps : List ℕ} {rd : Reader} {σ : Val} (hq : H.vtQ B cert fs S₀ fp fps rd σ) :
    ∀ a ∈ vtTSites, a.Exact rd σ := by
  obtain ⟨hkb, hP, hC⟩ := vtQ_sort hs hq
  set tr := vtTr fs cert fp (fps.getD 126 0)
  have hμ := hs.hμ33
  have hfP : ∀ x < 59, H.offP.getD x 0 < 2 ^ 34 := fun x hx ↦
    lt_of_lt_of_le (vtB_stack_lt _ (by rw [vtSizesP_length]; exact hx) hs.hfitP)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hfC : ∀ x < 49, H.offC.getD x 0 < 2 ^ 34 := fun x hx ↦
    lt_of_lt_of_le (vtB_stack_lt _ (by rw [vtSizesC_length]; exact hx) hs.hfitC)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hkbt : ∀ t < 6, σ (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t := fun t ht ↦ by
    have := hkb (2 + t) (by omega)
    rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega,
      Nat.add_comm 2 t, vt_tau_getD H.lm H.τ ht] at this
    exact this
  have hτ : ∀ t < 6, H.τ t < 96 := fun t ht ↦ by have := hs.hτ31 t ht; simp only [VtHonest.τ]; omega
  have own : ∀ {j : ℕ}, j < 130 → ∀ {ws : List E}, (H.ownW B tr).getD j [] = ws →
      ReadsAt rd (σ (.n (vtAllocVars.getD j 0))) ws := fun hj _ e ↦ by
    rw [vtQ_alloc hq hj, ← e]; exact vtQ_own hq hj
  obtain ⟨dP, dC, dF⟩ := vt_sel_dataT
  intro a ha
  simp only [vtTSites, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with ((⟨b, hb, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ha
  · have hr := own (j := 18 + b) (by omega) (ownW_getD_FT H B tr hb)
    exact bitsExp_exactT (hfP b (by omega)) (hP b (by omega)) (by rw [dF b hb]) hr
  · obtain ⟨e1, ht, hav⟩ := dP i hi
    have hr := own (j := 21 + i) (by omega) (ownW_getD_PT H B tr hi)
    have hv : σ (.n (vtBoffV (vtPushSel.getD i default).1)) = gen ^ H.offP.getD (3 + i) 0 := by
      rw [e1]; exact hP _ (by omega)
    exact digits_exactT (hfP (3 + i) (by omega)) (hτ _ ht) hv (hkbt _ ht) (by rw [hav]) hr
  · obtain ⟨e1, ht, hav⟩ := dC i hi
    have hr := own (j := 77 + i) (by omega) (ownW_getD_CT H B tr hi)
    have hv : σ (.n (vtBoffV (vtCountSel.getD i default).1)) = gen ^ H.offC.getD i 0 := by
      rw [e1]; exact hC _ hi
    exact digits_exactT (hfC i hi) (hτ _ ht) hv (hkbt _ ht) (by rw [hav]) hr
  · rw [hq.1]; exact vt_limbs_exactT rfl a ha

/-- **`verify_tables`' own computed hints are exact at its honest valuation.** -/
theorem vtT_root_exact {H : VtHonest} (hs : VtShape H) {B : VtBases} {cert : FnId → V → ℕ} {fs : FnId → ℕ}
    {S₀ : KeccakState} {fp : ℕ} {fps : List ℕ} {rd : Reader} {σ : Val} (hq : H.vtQ B cert fs S₀ fp fps rd σ)
    {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «verify_tables» σ bufs ks).Valid coreProgram rd args rets) :
    ExactAt coreProgram rd fn_idx% «verify_tables» σ := by
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := hv
  obtain ⟨fn', hf', -, hb⟩ := vtFound
  have e : fn = fn' := Option.some.inj (hf.symm.trans hf')
  subst e
  have hpin : Stmt.blockPinOk (fun a => isComputed a && !decide (a ∈ vtTSites)) pinsAll [] fn.body = true := by
    rw [hb, ← verify_tables_body]; exact vt_sites_okT
  exact exactAt_of_walk hf hw (exact_of_pins_sites hpin hw hes fun a ha _ ↦ vt_sites_exactT hs hq a ha)

end
end LeanVM.Guest.B1.Tables
