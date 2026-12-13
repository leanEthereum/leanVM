/-
  Guest.Functions.Exact.VtOwn

  `verify_tables`' own computed hints exact at its honest valuation, on a memory holding its caller's
  buffers and its own: the heap digits and bits are its offsets' at their tables' heights, the limbs
  its evaluation's.
-/

module

public import Guest.Functions.Tables.VerifyTablesComplete.ADefs
public import Guest.Functions.Tables.VerifyTablesComplete.SSortAll
public import Guest.Exact.Atoms
public import Guest.Exact.Every
public import Guest.Data.NameStrings
public import Guest.Memory.Uniform
import Guest.Exact.Ok
import Guest.CoreRef
import Guest.ValRef
import Guest.Data.ValNames.verify_tables
import Guest.Functions.Tables.VerifyTablesComplete.BStack
import Guest.Functions.Tables.VerifyTables.SelsAll

/-!
# `verify_tables`' own computed hints, exact

`vtSites`: its computed hints not pinned by the next atom, its three framework blocks' offset bits
(`vtBitA`), its 104 table blocks' offset digits (`vtDigA`), the start shift of a block of table `t`
its `kappa_base` word `kb[2] + t`, and its two limbs; every other is an `inverse` followed by its
`assertNe` (`vt_sites_ok`, by the kernel). On the honest valuation `vtσ rd w` of a memory holding
the caller's buffers, with the oracle `w` placing the group buffers, the bits and the digits, the
offsets are `g^offP`, `g^offC` and the start words `g^τ_t` (`vtS_sort`), the buffers hold
`offBits`, `offDigits off τ_t`, which are the executor's formula of them (`digits_exact`,
`bitsExp_exact`), and the evaluation writes the limbs (`vt_limbs_exact`). `vt_own_exact`: so a
valid node of `verify_tables` at its honest valuation is exact.
-/

namespace LeanVM.Guest.Functions.Tables

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.ForwardEval
open Common.Parameters
open Common.Parameters (gen)
open LeanVM.Guest.Functions.Main (MemL)
open Common

@[expose] public section

attribute [local instance high] LeanVM.Guest.Core.instDecidableEqAtom

/-- A table block's digits hint: block `b`, buffer `w`, table `t`. -/
def vtDigA (b w t : ℕ) : Atom :=
  .hint (.digitsExp (.n (vtBoffV b)) 34 9 4 0 (some (.n ((val% «verify_tables» "kb[2]") + t))) (.heap (.n w) 0 9))

/-- A framework block's bits hint. -/
def vtBitA (b : ℕ) : Atom := .hint (.bitsExp (.n (vtBoffV b)) 34 (.heap (.n (vtFwW b + 6)) 0 34))

/-- The two limbs hints. -/
def vtLimbA : List Atom :=
  [.hint (.limbs (.n (val% «verify_tables» "pi_0")) [.n (val% «verify_tables» "lo[0]@1")]),
    .hint (.limbs (.n (val% «verify_tables» "pi_1")) [.n (val% «verify_tables» "lo[0]@2")])]

/-- `verify_tables`' computed hints not pinned by the next atom. -/
def vtSites : List Atom :=
  (List.range 3).map vtBitA ++
    (List.range 55).map (fun i ↦ vtDigA (vtPushSel.getD i default).1 (vtPushSel.getD i default).2.2.1
      (vtPushSel.getD i default).2.2.2.1) ++
    (List.range 49).map (fun i ↦ vtDigA (vtCountSel.getD i default).1 (vtCountSel.getD i default).2.2.1
      (vtCountSel.getD i default).2.2.2.1) ++ vtLimbA

theorem vt_sites_ok : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ vtSites)) pinsInverse
    (core% «verify_tables» body) = true := by
  decide +kernel

theorem vt_sel_data : (∀ i < 55, (vtPushSel.getD i default).1 = 3 + i ∧ (vtPushSel.getD i default).2.2.2.1 < 6) ∧
    ∀ i < 49, (vtCountSel.getD i default).1 = 116 + i ∧ (vtCountSel.getD i default).2.2.2.1 < 6 := by
  decide +kernel

/-- An allocation's value is the oracle's word. -/
theorem vt_alloc_vals {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 18) :
    ∀ x ∈ vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz, vtσ rd w args x.1 = w x.1.idx := by
  intro x hx
  obtain ⟨s, hs, hsx⟩ := List.mem_filterMap.mp hx
  have hg := vt_goodS (rd := rd) (w := w) hl hs
  cases s with
  | atom a =>
    cases a with
    | hint hk =>
      cases hk with
      | alloc d n =>
        simp only [LeanVM.Guest.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx; exact hg
      | allocDyn d n =>
        simp only [LeanVM.Guest.Memory.Stmt.allocSz, Option.some.injEq] at hsx
        subst hsx; exact hg
      | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx
    | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx
  | _ => simp [LeanVM.Guest.Memory.Stmt.allocSz] at hsx

/-- An allocated value is the oracle's word. -/
theorem vt_alloc_var {rd : Reader} {w : ℕ → E} {args : List E} (hl : args.length = 18) {v : ℕ}
    (hv : v ∈ vtAllocVars) : vtσ rd w args (.n v) = w v := by
  have : V.n v ∈ (vtPre.filterMap LeanVM.Guest.Memory.Stmt.allocSz).map (fun x ↦ x.1) := by
    rw [vt_allocs]; exact List.mem_map.mpr ⟨v, hv, rfl⟩
  obtain ⟨x, hx, e⟩ := List.mem_map.mp this
  have := vt_alloc_vals (rd := rd) (w := w) hl x hx
  rw [e] at this
  exact this

theorem vt_allocVars_mem : (∀ i < 55, (vtPushSel.getD i default).2.2.1 ∈ vtAllocVars) ∧
    (∀ i < 49, (vtCountSel.getD i default).2.2.1 ∈ vtAllocVars) ∧ ∀ b < 3, vtFwW b + 6 ∈ vtAllocVars := by
  decide +kernel

/-- A heap hint's words where the memory holds them. -/
theorem words_heap_reads {rd : Reader} {σ : Val} {p : V} {P : E} {ws : List E} (hp : σ p = P)
    (hr : ReadsAt rd P ws) : Dest.words rd σ (.heap p 0 ws.length) = ws :=
  List.ext_getElem (by simp [Dest.words]) fun k _ h2 => by simp [Dest.words, hp, (hr k h2).2]

/-- `offDigits` is the executor's digits of an offset from a shift below `96`. -/
theorem offDigits_eq {off τ : ℕ} (hτ : τ < 96) :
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

/-- **A table block's digits hint is exact** where its offset is `g^off`, its shift word `g^τ` and its buffer holds
`offDigits off τ`. -/
theorem digits_exact {rd : Reader} {σ : Val} {v c p : V} {off τ : ℕ} {P : E} (hoff : off < 2 ^ 34) (hτ : τ < 96)
    (hv : σ v = gen ^ off) (hc : σ c = gen ^ τ) (hp : σ p = P) (hr : ReadsAt rd P (offDigits off τ)) :
    (Hint.digitsExp v 34 9 4 0 (some c) (.heap p 0 9)).Exact rd σ := by
  refine ⟨off, τ, hoff, by rw [hv, gen_pow_eq_ofK], ⟨by omega, by rw [hc, gen_pow_eq_ofK]⟩, ?_⟩
  have e := words_heap_reads hp hr
  rw [offDigits_length] at e
  rw [e, offDigits_eq hτ]

/-- **A framework block's bits hint is exact** where its offset is `g^off` and its buffer holds `offBits off`. -/
theorem bitsExp_exact {rd : Reader} {σ : Val} {v p : V} {off : ℕ} {P : E} (hoff : off < 2 ^ 34)
    (hv : σ v = gen ^ off) (hp : σ p = P) (hr : ReadsAt rd P (offBits off)) :
    (Hint.bitsExp v 34 (.heap p 0 34)).Exact rd σ := by
  refine ⟨off, hoff, by rw [hv, gen_pow_eq_ofK], ?_⟩
  have e := words_heap_reads hp hr
  rw [offBits_length] at e
  rw [e, offBits]
  exact List.map_congr_left fun j _ ↦ bitE_eq_bitWord _

section
variable {rd : Reader} {w : ℕ → E} {args : List E}

/-- **The limbs hints are exact** on the honest valuation: it evaluates them. -/
theorem vt_limbs_exact (hl : args.length = 18) : ∀ a ∈ vtLimbA, a.Exact rd (vtσ rd w args) := by
  have g1 := vt_goodL (rd := rd) (w := w) hl (pos% «verify_tables» "lo[0]@1")
    [.atom (.hint (.limbs (.n (val% «verify_tables» "pi_0")) [.n (val% «verify_tables» "lo[0]@1")]))]
    (by decide +kernel)
  have g2 := vt_goodL (rd := rd) (w := w) hl (pos% «verify_tables» "lo[0]@2")
    [.atom (.hint (.limbs (.n (val% «verify_tables» "pi_1")) [.n (val% «verify_tables» "lo[0]@2")]))]
    (by decide +kernel)
  generalize vtσ rd w args = σ at g1 g2 ⊢
  simp only [GoodL, GoodS, fixNe, Good, and_true] at g1 g2
  intro a ha
  simp only [vtLimbA, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · have := g1 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt] at this
    simp [Atom.Exact, Hint.Exact, this]
  · have := g2 0 (by simp)
    simp only [List.getElem_cons_zero, limbAt] at this
    simp [Atom.Exact, Hint.Exact, this]

end

/-- **What the memory holds of `verify_tables`' own buffers**, at the oracle's allocation words: the
block groups' four buffers, the framework blocks' offset bits, the push and count blocks' offset
digits at their tables' heights. -/
structure VtOwnReads (H : VtHonest) (rd : Reader) (w : ℕ → E) : Prop where
  hkey : ReadsAt rd (w (val% «verify_tables» "group_key")) (vtGKeyW H.lm H.τ)
  hsz : ReadsAt rd (w (val% «verify_tables» "group_size")) (vtGSizeW H.lm H.τ)
  hbase : ReadsAt rd (w (val% «verify_tables» "group_base")) (vtGBaseW H.lm H.τ)
  hord : ReadsAt rd (w (val% «verify_tables» "group_order")) (vtGOrdW H.lm H.τ)
  hbits : ∀ b < 3, ReadsAt rd (w (vtFwW b + 6)) (offBits (H.offP.getD b 0))
  hdigP : ∀ i < 55, ReadsAt rd (w (vtPushSel.getD i default).2.2.1)
    (offDigits (H.offP.getD (3 + i) 0) (H.τ (vtPushSel.getD i default).2.2.2.1))
  hdigC : ∀ i < 49, ReadsAt rd (w (vtCountSel.getD i default).2.2.1)
    (offDigits (H.offC.getD i 0) (H.τ (vtCountSel.getD i default).2.2.2.1))

/-- **Every site is exact** on the honest valuation of a memory holding the caller's buffers and the
own buffers at the oracle's words. -/
theorem vt_sites_exact {H : VtHonest} (hs : VtShape H) (B : VtBases) {S₀ : KeccakState} {rd : Reader}
    {w : ℕ → E} (hlow : LowDef 14 rd) (hlin : MemL rd (H.linLAt B S₀)) (ho : VtOwnReads H rd w) :
    ∀ a ∈ vtSites, a.Exact rd (vtσ rd w (H.args B)) := by
  have hl : (H.args B).length = 18 := rfl
  have p : ∀ i < 18, (vtσ rd w (H.args B)) (.n i) = (H.args B).getD i 0 := fun i hi ↦ vt_param hl hi
  have mDims : ReadsAt rd (ofK (addressOfIndex B.dims)) H.dimsW :=
    hlin (B.dims, H.dimsW) (by simp [VtHonest.linLAt, VtHonest.linL])
  have mSq : ReadsAt rd (ofK (addressOfIndex B.sq)) expTableWordsW :=
    hlin (B.sq, expTableWordsW) (by simp [VtHonest.linLAt, VtHonest.linL])
  have hτ33 : ∀ t < 6, H.τ t < 33 := fun t ht ↦ by have := hs.hτ31 t ht; simp only [VtHonest.τ]; omega
  obtain ⟨-, hkb, -, hP, hC⟩ :=
    vtS_sort (rd := rd) (w := w) (args := H.args B) hl hlow hs.hlm hτ33
      (by rw [p _ (by decide)]; exact mDims) (by rw [p _ (by decide)]; exact vt_expTablesAt mSq)
      ho.hkey ho.hsz ho.hbase ho.hord
  rw [vt_sizesP_eq] at hP
  rw [vt_sizesC_eq] at hC
  have hμ := hs.hμ33
  have hfP : ∀ x < 58, H.offP.getD x 0 < 2 ^ 34 := fun x hx ↦
    lt_of_lt_of_le (vtB_stack_lt _ (by rw [vtSizesP_length]; exact hx) hs.hfitP)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hfC : ∀ x < 49, H.offC.getD x 0 < 2 ^ 34 := fun x hx ↦
    lt_of_lt_of_le (vtB_stack_lt _ (by rw [vtSizesC_length]; exact hx) hs.hfitC)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP' : ∀ x < 58, vtσ rd w (H.args B) (.n (vtBoffV x)) = gen ^ H.offP.getD x 0 := hP
  have hC' : ∀ x < 49, vtσ rd w (H.args B) (.n (vtBoffV (116 + x))) = gen ^ H.offC.getD x 0 := hC
  have hkbt : ∀ t < 6, vtσ rd w (H.args B) (.n ((val% «verify_tables» "kb[2]") + t)) = gen ^ H.τ t :=
    fun t ht ↦ by
      have := hkb (2 + t) (by omega)
      rw [show val% «verify_tables» "kb[0]" + (2 + t) = val% «verify_tables» "kb[2]" + t by omega,
        Nat.add_comm 2 t, vt_tau_getD H.lm H.τ ht] at this
      exact this
  have hτ : ∀ t < 6, H.τ t < 96 := fun t ht ↦ by have := hτ33 t ht; omega
  obtain ⟨dP, dC⟩ := vt_sel_data
  obtain ⟨aP, aC, aF⟩ := vt_allocVars_mem
  intro a ha
  simp only [vtSites, List.mem_append, List.mem_map, List.mem_range] at ha
  rcases ha with ((⟨b, hb, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ha
  · exact bitsExp_exact (hfP b (by omega)) (hP' b (by omega)) (vt_alloc_var hl (aF b hb)) (ho.hbits b hb)
  · obtain ⟨e1, ht⟩ := dP i hi
    have hv : vtσ rd w (H.args B) (.n (vtBoffV (vtPushSel.getD i default).1)) =
        gen ^ H.offP.getD (3 + i) 0 := by rw [e1]; exact hP' _ (by omega)
    exact digits_exact (hfP (3 + i) (by omega)) (hτ _ ht) hv (hkbt _ ht) (vt_alloc_var hl (aP i hi))
      (ho.hdigP i hi)
  · obtain ⟨e1, ht⟩ := dC i hi
    have hv : vtσ rd w (H.args B) (.n (vtBoffV (vtCountSel.getD i default).1)) =
        gen ^ H.offC.getD i 0 := by rw [e1]; exact hC' _ hi
    exact digits_exact (hfC i hi) (hτ _ ht) hv (hkbt _ ht) (vt_alloc_var hl (aC i hi)) (ho.hdigC i hi)
  · exact vt_limbs_exact hl a ha

/-- **`verify_tables`' own computed hints are exact at its honest valuation**, on a memory holding
its caller's buffers and its own at the oracle's words. -/
theorem vt_own_exact {H : VtHonest} (hs : VtShape H) (B : VtBases) {S₀ : KeccakState} {rd : Reader}
    {w : ℕ → E} {bufs : List ℕ} {ks : List Tree} {args rets : List E} (hlow : LowDef 14 rd)
    (hlin : MemL rd (H.linLAt B S₀)) (ho : VtOwnReads H rd w)
    (hv : (Memory.Tree.node fn_idx% «verify_tables» (vtσ rd w (H.args B)) bufs ks).Valid coreProgram rd args
      rets) :
    ExactAt coreProgram rd fn_idx% «verify_tables» (vtσ rd w (H.args B)) := by
  obtain ⟨fn, hf, -, es, vs, hw, -, hes, -⟩ := hv
  obtain ⟨fn', hf', -, hb⟩ := vtFound
  have e : fn = fn' := Option.some.inj (hf.symm.trans hf')
  subst e
  have hpin : Stmt.blockNextOk (fun a => isComputed a && !decide (a ∈ vtSites)) pinsInverse fn.body = true := by
    rw [hb, ← verify_tables_body]; exact vt_sites_ok
  exact exactAt_of_walk hf hw (exact_of_sites hpin hw hes fun a ha _ ↦ vt_sites_exact hs B hlow hlin ho a ha)

end
end LeanVM.Guest.Functions.Tables
