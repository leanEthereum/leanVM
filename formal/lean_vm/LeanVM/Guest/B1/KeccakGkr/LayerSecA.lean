/-
  LeanVM.Guest.B1.KeccakGkr.LayerSecA

  `keccak_layer`'s first sections: the head, the readers, the product read and
  absorbed, the projection check, and the squeeze of `s`.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.LayerT
public import LeanVM.Guest.B1.Bits.Grind
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.keccak_layer__L
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.IntervalCases

/-!
# The product and `s`

`layerA_holds`: if `headT ++ prodT ++ checkT ++ sqT` holds, the product (the table's coefficients)
is read at the cursor, its projection plus `ι·κ` is the claim's value (`projectedOf`),
the nonce at the cursor's word `47` passes the grind of `3` bits, and `s` (value
`layOff first + 531`) with the capacity after it (from `layOff first + 539`) is `layerSq` of the
sponge the layer starts from. The readers (`headT`, a straight line of sums over the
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
    (∀ i < 2 * first, σ (.n (12 + i)) = σ (.n (1 + i))) ∧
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
  decide +kernel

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
  decide +kernel

theorem projOut_lt : ∀ k < 47, projOut.getD k 0 < 127 := by decide +kernel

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
`12`, `13`) for the first. -/
def pend0 (first : ℕ) : List (V × V) := if first = 1 then [(.n 12, .n 13)] else []

/-- The token the product leaves. -/
def tokF (first : ℕ) : V := if first = 1 then .n 391 else .n 394

/-- The waiting cells the product leaves. -/
def pendF (first : ℕ) : List (V × V) :=
  if first = 1 then [(.n 392, .n 393), (.n 397, .n 398), (.n 402, .n 403), (.n 407, .n 408)]
  else [(.n 395, .n 396), (.n 400, .n 401), (.n 405, .n 406)]

/-- The value the grind's nonce is read into. -/
def nonceV (first : ℕ) : ℕ := if first = 1 then 418 else 413

theorem prodTab_facts (first : ℕ) (hf : first < 2) :
    (prodTab first).length = 47 ∧
    spChain (zeroV first) (.n 0, pend0 first) (prodTab first) = some (tokF first, pendF first) ∧
    accOk projR none 0 (prodTab first) = true ∧ accLast none (prodTab first) = some (accL first) ∧
    (prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first)).all isAtom = true ∧
    (prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first)).any
      (fun s ↦ stmtEqb s (.atom (.const (.n (zeroV first)) (word 0 0)))) = true ∧
    (prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first)).any
      (fun s ↦ stmtEqb s (.atom (.const (.n (zeroV first + 1)) (word 0 0)))) = true := by
  interval_cases first
  · exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩
  · exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel⟩

/-! ## The product section -/

/-- **The product section**: the coefficients read, absorbed, and their running projection; the
padding run's zeros. -/
theorem prodT_sound (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {z : ℕ} {cur : V} {muB : ℕ}
    {tab : List PPos} {st0 stF : V × List (V × V)}
    {s : Fs} (hc : spChain z st0 tab = some stF) (hacc : accOk projR none 0 tab = true)
    (hall : (prodT cur muB tab).all isAtom = true)
    (hz0 : (prodT cur muB tab).any (fun s ↦ stmtEqb s (.atom (.const (.n z) (word 0 0)))) = true)
    (hz1 : (prodT cur muB tab).any
      (fun s ↦ stmtEqb s (.atom (.const (.n (z + 1)) (word 0 0)))) = true)
    (hs : SpOk rd σ s st0) {next : Prop}
    {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (prodT cur muB tab) next kret) :
    ReadsAt rd (σ cur) (tab.map fun p ↦ σ (.n p.a)) ∧
      SpOk rd σ (s.absorbAll (tab.map fun p ↦ σ (.n p.a)) dsObserve) stF ∧
      ov σ (accLast none tab) = ((List.range tab.length).map fun j ↦
        ((projR j).map fun i ↦ σ (.n (muB + i))).sum * σ (.n (tab.getD j default).a)).sum ∧
      σ (.n z) = 0 ∧ σ (.n (z + 1)) = 0 ∧ next := by
  have e0 : σ (.n z) = 0 := by
    have := atom_of_block hall h _ hz0
    simpa [Atom.Holds, word_zero] using this
  have e1 : σ (.n (z + 1)) = 0 := by
    have := atom_of_block hall h _ hz1
    simpa [Atom.Holds, word_zero] using this
  obtain ⟨H, hn⟩ := (holdsList_atoms (allAtoms_of_all hall) next kret).1 h
  refine ⟨fun k hk ↦ ?_, spChain_sound hf hrows e0 tab 0 st0 stF s hc hs H, ?_, e0, e1, hn⟩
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

/-! ## The grind and the squeeze -/

/-- **The grind and the squeeze** (`sqT`): from the cells the product leaves, the nonce read at
the cursor's word `47`, the grind holds, `s` is `layOff first + 416` and the token
`layOff first + 418` names the state after, nothing waiting. -/
theorem sqT_holds (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {first : ℕ} (hfirst : first < 2)
    {s : Fs} (hs : SpOk rd σ s (tokF first, pendF first)) (hz0 : σ (.n (zeroV first)) = 0)
    (hz1 : σ (.n (zeroV first + 1)) = 0)
    (hG : GcSoundOn rd 3) (ht : WinTabs rd (σ (.n (valf% «keccak_layer» "tabs"))))
    {next : Prop} {kret : List E → Prop} (h : Stmt.HoldsList C rd σ (sqT first) next kret) :
    LoadHolds rd (σ (.n (valf% «keccak_layer» "cursor@1"))) 47 (σ (.n (nonceV first))) ∧
      s.GrindOk sGrindBits (σ (.n (nonceV first))) ∧
      (s.grindSqueeze sGrindBits (σ (.n (nonceV first)))).1 = σ (.n (layOff first + 416)) ∧
      (s.grindSqueeze sGrindBits (σ (.n (nonceV first)))).2.pend = [] ∧
      rd.TokenOf (σ (.n (layOff first + 418)))
        (s.grindSqueeze sGrindBits (σ (.n (nonceV first)))).2.state ∧ next := by
  have hlen := pendOk_length hs.2
  rw [sGrindBits_eq]
  interval_cases first
  · simp only [sqT, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, holdsList_append, holds_fsNonceT,
      holds_permA (show (sqIns 0).length = 9 from rfl)] at h
    obtain ⟨⟨hl, hp⟩, hk, hgi⟩ := h
    obtain ⟨hg', hn⟩ := hG ht hgi
    have hs' : SpOk rd σ (s.absorb (σ (.n 413)) dsPowNonce)
        (tokF 0, pendF 0 ++ [(.n 414, .n 415)]) := by
      have hne : s.pend.length ≠ rateScalars := by rw [hlen]; decide
      simp only [Fs.absorb, hne, ↓reduceIte]
      exact ⟨hs.1, pendOk_append hs.2 (fsPackT_cells hp)⟩
    obtain ⟨h0, h1, htk⟩ := spOk_perm hf hrows hs' hk (zs := [.n 160]) (by decide)
      (by simp only [zeroV, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at hz0; simp [pendF, hz0])
      (by decide)
    obtain ⟨hok, hc, hsq⟩ := grindSqueeze_cells (s := s) (by decide : (3 : ℕ) ≠ 0) _ _ _ h0 h1 hg'
    rw [show nonceV 0 = 413 from rfl, show layOff 0 + 416 = 416 from rfl,
      show layOff 0 + 418 = 418 from rfl]
    refine ⟨hl, hok, hc, by rw [hsq], by rw [hsq]; exact htk, hn⟩
  · simp only [sqT, ↓reduceIte, holdsList_append, holds_fsNonceT,
      holds_permA (show (sqIns 1).length = 9 from rfl),
      holds_permA (show (permIns 1 [.n 419, .n 420] 157).length = 9 from rfl)] at h
    obtain ⟨hk1, ⟨hl, hp⟩, hk2, hgi⟩ := h
    obtain ⟨hg', hn⟩ := hG ht hgi
    obtain ⟨-, -, htk1⟩ := spOk_perm hf hrows hs hk1 (zs := [.n 157]) (by decide)
      (by simp only [zeroV, ↓reduceIte] at hz0; simp [pendF, hz0]) (by decide)
    have hfull : s.pend.length = rateScalars := by rw [hlen]; decide
    have hs' : SpOk rd σ (s.absorb (σ (.n 418)) dsPowNonce) (.n 417, [(.n 419, .n 420)]) := by
      simp only [Fs.absorb, hfull, ↓reduceIte]
      exact ⟨htk1, fsPackT_cells hp, trivial⟩
    obtain ⟨h0, h1, htk⟩ := spOk_perm hf hrows hs' hk2
      (zs := [.n 157, .n 157, .n 157, .n 157, .n 157, .n 158, .n 157]) (by decide)
      (by simp only [zeroV, ↓reduceIte] at hz0 hz1; simp [hz0, hz1]) (by decide)
    obtain ⟨hok, hc, hsq⟩ := grindSqueeze_cells (s := s) (by decide : (3 : ℕ) ≠ 0) _ _ _ h0 h1 hg'
    rw [show nonceV 1 = 418 from rfl, show layOff 1 + 416 = 421 from rfl,
      show layOff 1 + 418 = 423 from rfl]
    refine ⟨hl, hok, hc, by rw [hsq], by rw [hsq]; exact htk, hn⟩

/-- **The product and `s`**. -/
theorem layerA_holds (hf : rd.free = false) (hrows : rd.rows ≤ 2 ^ 30) {first : ℕ}
    (hfirst : first < 2) {y : ℕ} {c : KeccakClaim} {w : E} {S : KeccakState}
    (htok : rd.TokenOf (σ (.n (valf% «keccak_layer» "fs0"))) S)
    (hcr : ClaimRec rd (first = 1) (σ (.n (valf% «keccak_layer» "claim"))) c y)
    (hw : first = 1 → (σ (.n (valf% «keccak_layer» "p0")), σ (.n (valf% «keccak_layer» "p1"))) =
      Keccak.scalarCells w dsObserve)
    (hG : GcSoundOn rd 3) (ht : WinTabs rd (σ (.n (valf% «keccak_layer» "tabs"))))
    {next : Prop} {kret : List E → Prop}
    (h : Stmt.HoldsList C rd σ (headT first ++
      prodT (.n (valf% «keccak_layer» "cursor@1")) (muB first) (prodTab first) ++
      checkT (accL first) ++ sqT first) next kret) :
    ReadsAt rd (σ (.n (valf% «keccak_layer» "cursor@1"))) ((prodTab first).map fun p ↦ σ (.n p.a)) ∧
      projectedOf c ((prodTab first).map fun p ↦ σ (.n p.a)) +
        σ (.n (valf% «keccak_layer» "iota")) * sumE c.mu = c.value ∧
      LoadHolds rd (σ (.n (valf% «keccak_layer» "cursor@1"))) 47 (σ (.n (nonceV first))) ∧
      ((plainStart first S w).absorbAll ((prodTab first).map fun p ↦ σ (.n p.a)) dsObserve).GrindOk
        sGrindBits (σ (.n (nonceV first))) ∧
      (layerSq (plainStart first S w) ((prodTab first).map fun p ↦ σ (.n p.a))
        (σ (.n (nonceV first)))).1 = σ (.n (layOff first + 416)) ∧
      (layerSq (plainStart first S w) ((prodTab first).map fun p ↦ σ (.n p.a))
        (σ (.n (nonceV first)))).2.pend = [] ∧
      rd.TokenOf (σ (.n (layOff first + 418)))
        (layerSq (plainStart first S w) ((prodTab first).map fun p ↦ σ (.n p.a))
          (σ (.n (nonceV first)))).2.state ∧
      σ (.n (zeroV first)) = 0 ∧ σ (.n (zeroV first + 1)) = 0 ∧ next := by
  obtain ⟨hl, hch, hacc, hlast, hall, hz0, hz1⟩ := prodTab_facts first hfirst
  obtain ⟨hmuL, -, hval, hkap, hmus, -, -⟩ := hcr
  rw [holdsList_append, holdsList_append, holdsList_append] at h
  obtain ⟨hcp, hmu, hR, h⟩ := headT_holds h
  have hs : SpOk rd σ (plainStart first S w) (.n 0, pend0 first) := by
    refine ⟨htok, ?_⟩
    interval_cases first
    · simp [plainStart, pend0, PendOk]
    · simp only [plainStart, pend0, ↓reduceIte, PendOk, and_true]
      rw [hcp 0 (by omega), hcp 1 (by omega)]
      exact hw rfl
  obtain ⟨hrd, hsp, hacc', e0, e1, h⟩ := prodT_sound hf hrows hch hacc hall hz0 hz1 hs h
  simp only [checkT, Stmt.HoldsList, Stmt.Holds, Atom.Holds] at h
  obtain ⟨hk, e2, e3, hv, heq, h⟩ := h
  obtain ⟨hnl, hok, hsq1, hsq2, hsq3, hn⟩ := sqT_holds hf hrows hfirst hsp e0 e1 hG ht h
  have hμ : ∀ i < 16, σ (.n (muB first + i)) = c.mu.getD i 0 :=
    fun i hi ↦ loadHolds_unique (hmu i hi) (hmus i hi)
  refine ⟨hrd, ?_, hnl, hok, hsq1, hsq2, hsq3, e0, e1, hn⟩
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
