/-
  LeanVM.Guest.B1.KeccakGkr.LayerSecA

  `keccak_layer`'s first sections: the head, the readers, the product read and
  absorbed, the projection check, and the squeeze of `s`.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerT
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases
import LeanVM.Guest.B1.Tables.Perms

/-!
# The product and `s`

`layerA_holds`: if `headT ++ prodT ++ checkT ++ sqT` holds, the product (the table's coefficients)
is read at the cursor, its projection plus `ι·κ` is the claim's value (`projectedOf`), and `s`
(value `layOff first + 828`) with the run of the state after it (from `layOff first + 813`) is
`layerSq` of the sponge the layer starts from; the padding run the product's first permutation sets holds its zeros. The readers (`headT`, a straight line of sums over the
instance weights) are, by kernel evaluation of their masks, the projection's (`reader_proj`).
-/

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakGkr Finset

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val}

/-! ## The head -/

theorem headT_holds {first : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (headT first) next kret) :
    (∀ i < 2 * first, σ (.n (11 + i)) = σ (.n (1 + i))) ∧
      (∀ i < 16, LoadHolds rd (σ (.n (valf% «keccak_layer» "claim"))) (6 + i) (σ (.n (muB first + i)))) ∧
      (∀ t < 111, σ (.n (muB first + 16 + t)) =
        σ (.n (muB first + projA.getD t 0)) + σ (.n (muB first + projB.getD t 0))) ∧ next := by
  rw [headT, holdsList_append, holdsList_append, holdsList_map_atoms, holdsList_map_atoms,
    holdsList_map_atoms] at h
  simp only [Atom.Holds] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-! ## The readers -/

/-- The readers' masks over the sixteen instance weights: weight `i` is bit `i`, reader `16 + t`
the `xor` of readers `projA t` and `projB t` (characteristic two). -/
def readerMasks (n : ℕ) : List ℕ :=
  (List.range n).foldl (fun acc t ↦ acc ++ [acc.getD (projA.getD t 0) 0 ^^^
    acc.getD (projB.getD t 0) 0]) ((List.range 16).map (2 ^ ·))

/-- A mask's sum of instance weights. -/
def linE (μ : ℕ → E) (m : ℕ) : E := ∑ j ∈ range 16, if m.testBit j then μ j else 0

theorem linE_xor (μ : ℕ → E) (a b : ℕ) : linE μ (a ^^^ b) = linE μ a + linE μ b := by
  simp only [linE, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [e_add_self]

theorem linE_pow (μ : ℕ → E) {i : ℕ} (hi : i < 16) : linE μ (2 ^ i) = μ i := by
  unfold linE
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun h ↦ absurd (Finset.mem_range.2 hi) h)]
  simp

theorem readerMasks_succ (n : ℕ) : readerMasks (n + 1) = readerMasks n ++
    [(readerMasks n).getD (projA.getD n 0) 0 ^^^ (readerMasks n).getD (projB.getD n 0) 0] := by
  simp only [readerMasks, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem readerMasks_length : ∀ n, (readerMasks n).length = 16 + n
  | 0 => by simp [readerMasks]
  | n + 1 => by rw [readerMasks_succ, List.length_append, readerMasks_length n]; simp; omega

theorem proj_lt : ∀ t < 111, projA.getD t 0 < 16 + t ∧ projB.getD t 0 < 16 + t := by
  native_decide

/-- **The readers' values**: reader `i` is its mask's sum of the instance weights. -/
theorem readers_val {m : ℕ}
    (hR : ∀ t < 111, σ (.n (m + 16 + t)) = σ (.n (m + projA.getD t 0)) + σ (.n (m + projB.getD t 0))) :
    ∀ n ≤ 111, ∀ i < 16 + n,
      σ (.n (m + i)) = linE (fun j ↦ σ (.n (m + j))) ((readerMasks n).getD i 0) := by
  intro n
  induction n with
  | zero =>
    intro _ i hi
    simp only [readerMasks, List.range_zero, List.foldl_nil]
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
      linE_pow _ (by omega)]
  | succ n ih =>
    intro hn i hi
    rw [readerMasks_succ]
    rcases Nat.lt_or_ge i (16 + n) with hi' | hi'
    · rw [List.getD_append _ _ _ _ (by rw [readerMasks_length]; exact hi')]
      exact ih (by omega) i hi'
    · obtain rfl : i = 16 + n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [readerMasks_length]), readerMasks_length,
        Nat.sub_self, List.getD_cons_zero, linE_xor, show m + (16 + n) = m + 16 + n by ring,
        hR n (by omega), ih (by omega) _ (proj_lt n (by omega)).1,
        ih (by omega) _ (proj_lt n (by omega)).2]

theorem readerMasks_proj : ∀ k < 47, ∀ j < 16,
    ((readerMasks 111).getD (projOut.getD k 0) 0).testBit j = (projectLit.getD j 0).testBit k := by
  native_decide

theorem projOut_lt : ∀ k < 47, projOut.getD k 0 < 127 := by native_decide

/-- **Coefficient `k`'s reader** is the sum of the instance weights whose projection mask has bit
`k` (`projIdx`). -/
theorem reader_proj {m : ℕ}
    (hR : ∀ t < 111, σ (.n (m + 16 + t)) = σ (.n (m + projA.getD t 0)) + σ (.n (m + projB.getD t 0)))
    {k : ℕ} (hk : k < 47) :
    ((projR k).map fun i ↦ σ (.n (m + i))).sum = ((projIdx k).map fun i ↦ σ (.n (m + i))).sum := by
  simp only [projR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [readers_val hR 111 le_rfl _ (by have := projOut_lt k hk; omega), projIdx,
    sum_filter_range _ _ 16, linE]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [readerMasks_proj k hk j (Finset.mem_range.1 hj)]

/-! ## The tables -/

/-- The waiting cells of a layer's start: the committed outputs' word's (`p0`, `p1`, copied to
`11`, `12`) for the first. -/
def pend0 (first : ℕ) : List (V × V) := if first = 1 then [(.n 11, .n 12)] else []

/-- The first value of the five loads through `fs0` before the product's first permutation. -/
def ldV (first : ℕ) : ℕ := if first = 1 then 173 else 182

theorem prodTab_facts (first : ℕ) (hf : first < 2) :
    (prodTab first).length = 47 ∧
    spChain (vRun (ldV first) 5, pend0 first) (prodTab first) = some (capF first, pendF first) ∧
    accOk projR none 0 (prodTab first) = true ∧ accLast none (prodTab first) = some (accL first) ∧
    (prodT (.n (valf% «keccak_layer» "sp@1")) (.n (valf% «keccak_layer» "cursor@1")) (muB first)
      (zeroV first) (prodTab first)).all isAtom = true ∧
    (prodTab first).any (fun p ↦ p.ld == some (ldV first)) = true := by
  interval_cases first
  · exact ⟨rfl, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide⟩
  · exact ⟨rfl, by native_decide, by native_decide, by native_decide, by native_decide,
      by native_decide⟩

/-! ## The product section -/

/-- **The product section**: the coefficients read, absorbed, and their running projection, from
a sponge whose values the positions' loads give; the padding run before the zeros `z`. -/
theorem prodT_sound {fs cur : V} {muB z : ℕ} {tab : List PPos} {st0 stF : List V × List (V × V)}
    {s : Fs} (hc : spChain st0 tab = some stF) (hacc : accOk projR none 0 tab = true)
    (hall : (prodT fs cur muB z tab).all isAtom = true) (hz1 : 1 ≤ z)
    (hld : ∃ p ∈ tab, ∃ b, p.ld = some b)
    (hs : (∀ p ∈ tab, ∀ b, p.ld = some b → StLoadOk rd σ fs b) → SpOk σ s st0) {next : Prop}
    {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (prodT fs cur muB z tab) next kret) :
    ReadsAt rd (σ cur) (tab.map fun p ↦ σ (.n p.a)) ∧
      SpOk σ (s.absorbAll (tab.map fun p ↦ σ (.n p.a)) dsObserve) stF ∧
      ov σ (accLast none tab) = ((List.range tab.length).map fun j ↦
        ((projR j).map fun i ↦ σ (.n (muB + i))).sum * σ (.n (tab.getD j default).a)).sum ∧
      PadRunOk σ (z - 1) ∧ next := by
  obtain ⟨H, hn⟩ := (holdsList_atoms (allAtoms_of_all hall) next kret).1 h
  have hL := prodTFrom_ld tab 0 H
  obtain ⟨p, hp, b, hb⟩ := hld
  have hpad := (hL p hp b hb).2
  have hz : σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0 := by
    have h1 := hpad.2.1
    have h2 := hpad.2.2.1
    rw [Nat.sub_add_cancel hz1] at h1
    rw [show z - 1 + 2 = z + 1 by omega] at h2
    exact ⟨h1, h2⟩
  refine ⟨fun k hk ↦ ?_, spChain_sound tab 0 st0 stF s hc
    (hs fun q hq c hc ↦ (hL q hq c hc).1) hz H, ?_, hpad, hn⟩
  · have := prodTFrom_loads tab 0 H k (by simpa using hk)
    simpa using this
  · have := accOk_sound tab none 0 hacc H
    simpa [ov] using this

/-- The projection of a table's coefficients, against `projectedOf`. -/
theorem proj_eq {muB : ℕ} {tab : List PPos} (hl : tab.length = 47) {c : KeccakClaim}
    (hmu : c.mu.length = 16) (hμ : ∀ i < 16, σ (.n (muB + i)) = c.mu.getD i 0) :
    ((List.range tab.length).map fun j ↦
        ((projIdx j).map fun i ↦ σ (.n (muB + i))).sum * σ (.n (tab.getD j default).a)).sum =
      projectedOf c (tab.map fun p ↦ σ (.n p.a)) := by
  rw [projectedOf, LeanVM.Protocol.KeccakGkr.sumE_eq_sum, hl, show productBits = 47 from rfl]
  refine congrArg List.sum (List.map_congr_left fun b hb ↦ ?_)
  have hb' : b < 47 := List.mem_range.1 hb
  have hz := sumE_zip_filterMap (fun mask ↦ mask.testBit b = true) c.mu rmfeProject
    (by rw [hmu, rmfeProject_length])
  have hz' : sumE ((List.zip c.mu rmfeProject).filterMap fun (m, mask) ↦
      if mask.testBit b then some m else none) =
      ∑ i ∈ range c.mu.length, if (rmfeProject.getD i 0).testBit b = true then c.mu.getD i 0
        else 0 := hz
  rw [hz', hmu, projIdx, sum_filter_range, rmfeProject_eq,
    List.getD_eq_getElem (tab.map _) _ (by simp [hl, hb']), List.getElem_map,
    List.getD_eq_getElem tab _ (by omega)]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i hi ↦ ?_)
  rw [hμ i (Finset.mem_range.1 hi)]

/-! ## The squeeze -/

/-- **The squeeze of `s`** (`sqT`): from the values the product leaves and the padding run, `s` is
`layOff first + 828` and the run from `layOff first + 813` is the state after, nothing waiting. -/
theorem sqT_holds {first : ℕ} (hfirst : first < 2) {s : Fs} (hs : SpOk σ s (capF first, pendF first))
    (hpad : PadRunOk σ (zeroV first - 1))
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (sqT first) next kret) :
    s.squeeze.1 = σ (.n (layOff first + 828)) ∧ s.squeeze.2.pend = [] ∧
      RunOf σ (vRun (layOff first + 813) 13) s.squeeze.2.state ∧ next := by
  have hlen := pendOk_length hs.2
  interval_cases first
  · simp only [zeroV, layOff, show (0 : ℕ) ≠ 1 by native_decide, ↓reduceIte] at h hpad ⊢
    simp only [sqT, show (0 : ℕ) ≠ 1 by native_decide, ↓reduceIte, holdsList_append, holds_tail3T,
      permA, Stmt.HoldsList, Stmt.Holds] at h
    obtain ⟨ht, hk, h⟩ := h
    rw [holds_challengeT] at h
    obtain ⟨hch, hn⟩ := h
    have hz : σ (.n 188) = 0 ∧ σ (.n (188 + 1)) = 0 := ⟨hpad.2.1, hpad.2.2.1⟩
    have hcl := permV_cells (by simp [rateIns, capF]) hz hk
    have hr : (rateIns 3 [.n 780, .n 782, .n 791, .n 793, .n 802, .n 804] 811).map σ =
        rateOf s.pend := by
      refine rateIns_words_three (by rw [hlen]; rfl) ht ?_
      have := pendOk_cells hs.2 fun v hv ↦ by
        simp only [pendF, show (0 : ℕ) ≠ 1 by native_decide, ↓reduceIte, pendCellsV, List.flatMap_cons,
          List.flatMap_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hcl _ (by simp [rateIns])
        · exact hcl _ (by simp [rateIns])
        · exact hcl _ (by simp [rateIns])
        · exact hcl _ (by simp [rateIns])
        · rw [← ht.1]; exact hcl _ (by simp [rateIns])
        · rw [← ht.2.1]; exact hcl _ (by simp [rateIns])
      simpa [pendF, pendCellsV] using this
    have hrun := permV hr hs.1 hz hk
    exact ⟨(Tables.runOf_challenge hrun hch).symm, rfl, hrun, hn⟩
  · simp only [zeroV, layOff, ↓reduceIte] at h hpad ⊢
    simp only [sqT, ↓reduceIte, holdsList_append, permA, Stmt.HoldsList, Stmt.Holds] at h
    obtain ⟨hk, h⟩ := h
    rw [holds_challengeT] at h
    obtain ⟨hch, hn⟩ := h
    have hz : σ (.n 179) = 0 ∧ σ (.n (179 + 1)) = 0 := ⟨hpad.2.1, hpad.2.2.1⟩
    have hrun := spOk_perm_full hs (by native_decide) hz hk
    exact ⟨(Tables.runOf_challenge hrun hch).symm, rfl, hrun, hn⟩

/-! ## The point -/

theorem word_pointOffset : word 2305843009213693952 0 = keccakPointOffset := by native_decide

theorem word_yInv : word 1 0 1 = yInv := by native_decide

/-- **The point** (`pointT`): `s` at `o + 834` is `keccakLayerPoint` of the challenge at
`o + 828`. -/
theorem pointT_holds {o : ℕ} {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (pointT o) next kret) :
    σ (.n (o + 834)) = keccakLayerPoint (σ (.n (o + 828))) ∧ next := by
  simp only [pointT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, hn⟩ := h
  refine ⟨?_, hn⟩
  rw [h6, h4, h2, h1, h3, h5, word_pointOffset, word_yInv, keccakLayerPoint]

/-- **The product and `s`**. -/
theorem layerA_holds {first : ℕ}
    (hfirst : first < 2) {y : ℕ} {c : KeccakClaim} {w : E} {S : KeccakState}
    (htok : PtrOf rd (σ (.n (valf% «keccak_layer» "sp@1"))) S)
    (hcr : ClaimRec rd (first = 1) (σ (.n (valf% «keccak_layer» "claim"))) c y)
    (hw : first = 1 → ∃ l, IsInK l ∧
      σ (.n (valf% «keccak_layer» "p0")) = w + Parameters.y * Parameters.y * l ∧
      σ (.n (valf% «keccak_layer» "p1")) = l + word 0 dsObserve)
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (headT first ++
      prodT (.n (valf% «keccak_layer» "sp@1")) (.n (valf% «keccak_layer» "cursor@1")) (muB first)
        (zeroV first) (prodTab first) ++
      checkT (accL first) ++ sqT first) next kret) :
    ReadsAt rd (σ (.n (valf% «keccak_layer» "cursor@1"))) ((prodTab first).map fun p ↦ σ (.n p.a)) ∧
      projectedOf c ((prodTab first).map fun p ↦ σ (.n p.a)) +
        σ (.n (valf% «keccak_layer» "iota")) * sumE c.mu = c.value ∧
      (layerSq (plainStart first S w) ((prodTab first).map fun p ↦ σ (.n p.a))).1 =
        σ (.n (layOff first + 828)) ∧
      (layerSq (plainStart first S w) ((prodTab first).map fun p ↦ σ (.n p.a))).2.pend = [] ∧
      RunOf σ (vRun (layOff first + 813) 13)
        (layerSq (plainStart first S w) ((prodTab first).map fun p ↦ σ (.n p.a))).2.state ∧
      PadRunOk σ (zeroV first - 1) ∧ next := by
  obtain ⟨hl, hch, hacc, hlast, hall, hld⟩ := prodTab_facts first hfirst
  obtain ⟨hmuL, -, hval, hkap, hmus, -, -⟩ := hcr
  rw [holdsList_append, holdsList_append, holdsList_append] at h
  obtain ⟨hcp, hmu, hR, h⟩ := headT_holds h
  have hs : (∀ p ∈ prodTab first, ∀ b, p.ld = some b →
      StLoadOk rd σ (.n (valf% «keccak_layer» "sp@1")) b) →
      SpOk σ (plainStart first S w) (vRun (ldV first) 5, pend0 first) := by
    intro hL
    obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 hld
    refine ⟨capV_of_load (hL p hp _ (by simpa using hpe)) htok, ?_⟩
    interval_cases first
    · simp [plainStart, pend0, PendOk]
    · simp only [plainStart, pend0, ↓reduceIte, PendOk, and_true]
      rw [hcp 0 (by omega), hcp 1 (by omega)]
      intro hz
      obtain ⟨l, hl, h0, h1⟩ := hw rfl
      rw [h0] at hz ⊢
      rw [h1]
      have hp := fsPack_pin hl hz dsObserve
      exact Prod.ext_iff.mpr hp
  obtain ⟨p, hp, hpe⟩ := List.any_eq_true.1 hld
  obtain ⟨hrd, hsp, hacc', hpad, h⟩ := prodT_sound hch hacc hall
    (by interval_cases first <;> native_decide) ⟨p, hp, _, by simpa using hpe⟩ hs h
  simp only [checkT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨hk, e2, e3, hv, heq, h⟩ := h
  obtain ⟨hsq1, hsq2, hsq3, hn⟩ := sqT_holds hfirst hsp hpad h
  have hμ : ∀ i < 16, σ (.n (muB first + i)) = c.mu.getD i 0 :=
    fun i hi ↦ loadHolds_unique (hmu i hi) (hmus i hi)
  refine ⟨hrd, ?_, hsq1, hsq2, hsq3, hpad, hn⟩
  have hp := proj_eq (muB := muB first) hl hmuL hμ
  rw [hlast, hl] at hacc'
  have hacc'' : ov σ (some (accL first)) = ((List.range 47).map fun j ↦
      ((projIdx j).map fun i ↦ σ (.n (muB first + i))).sum *
        σ (.n ((prodTab first).getD j default).a)).sum := by
    rw [hacc']
    refine congrArg List.sum (List.map_congr_left fun j hj ↦ ?_)
    rw [reader_proj hR (List.mem_range.1 hj)]
  rw [hl, ← hacc''] at hp
  simp only [ov] at hp
  rw [← hp, ← loadHolds_unique hk hkap, ← loadHolds_unique hv hval, ← e2, ← e3]
  exact eq_of_add_eq_zero' heq

end
end LeanVM.Guest.B1.VerifySub
