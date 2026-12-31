/-
  LeanVM.Protocol.EndToEnd.Front.KeccakVirtual

  The `KECCAK` table's virtual columns and `q_keccak` of a candidate, in the Keccak reduction's
  terms: a virtual claim is the extension over the steps of the candidate's words, a claim on
  `QKECCAK` the extension of `q_keccak`, the instance's Keccak predicate `RegionValid` and, along a
  point, `midAgree`.
-/

module

public import LeanVM.Protocol.EndToEnd.Front.LayoutBridgeB
public import LeanVM.Protocol.EndToEnd.Front.KeccakLayout
public import LeanVM.Protocol.Keccak.Phase
import LeanVM.Protocol.LeanIsa.Read
import LeanVM.Protocol.Whir.Complete.Tables
import LeanVM.Protocol.EndToEnd.Front.LayoutArith
import LeanVM.Facts.LayoutNumbers

/-!
# The virtual columns on a candidate

A candidate `q` of the verifier's layout is read on the leanISA instance's stack by `toI`, and
its `q_keccak` words by `qkOf` (`qkOf_eq`). Word `x` of slot `slot` of the Keccak region is
`q_keccak`'s word `x + 2^τ · slot` (`word_eq_qkOf`), so the region's states are the reduction's
`inState` (`state_eq_inState`).

The virtual columns of `KECCAK` (`derivedCol k`, global column `keccakOutAt + k`) hold, at step `x`
(`virtCell`): output word `k` of twelve rounds from the committed middle state
(`k < keccakOutputWords`), and input word `k - keccakOutputWords`: a run word over the input lanes,
`F`, `part_b` and `part_a`, or a whole slot (`derived_getD`). So a virtual claim holds of a candidate exactly when the
extension of `virtCell k` over the steps is its value (`virtHolds_iff`), and a claim on `QKECCAK`
exactly when it is the extension of `q_keccak`. The instance's Keccak predicate is `RegionValid`,
every step's committed middle state twelve rounds of its input (`aux_iff_regionValid`); along a
point it is `midAgree` at the point's low `τ_KECCAK` coordinates (`auxAt_iff_midAgree`).
-/

namespace LeanVM.Protocol.EndToEnd.Front

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.LeanIsa CompPoly CMlPolynomialEval
open Finset

@[expose] public section

/-! ## Equality weights -/

/-- `eq_eval` at the cube point of `x` is the Keccak reduction's equality weight of `x`. -/
theorem eqAt_eq_eqEval : ∀ (pt : List E) (x : ℕ),
    KeccakGkr.eqAt pt x = eqEval pt (boolPoint pt.length x)
  | [], x => by simp [eqEval]
  | r :: rs, x => by
    rw [KeccakGkr.eqAt_cons, eqAt_eq_eqEval rs (x / 2), List.length_cons, Whir.Complete.boolPoint_succ,
      eqEval_eq_list_prod, eqEval_eq_list_prod, List.zipWith_cons_cons, List.prod_cons,
      Nat.testBit_zero]
    congr 1
    by_cases h : x % 2 = 1
    · simp only [h, ↓reduceIte, decide_true]
      rw [add_comm 1 r, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · simp [h]

/-- **A column's extension** is the sum of its cells weighted by the equality weights of the
point. -/
theorem eval₂Mle_eq_sum_eqAt {n : ℕ} (v : Vector K (2 ^ n)) (z : Vector E n) :
    eval₂Mle v (algebraMap K E) z =
      ∑ x ∈ range (2 ^ n), KeccakGkr.eqAt z.toList x * ofK (v.getD x 0) := by
  rw [← sum_eqEval_mul z ⟨v⟩, Finset.sum_range]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [eqAt_eq_eqEval, Vector.length_toList]

/-! ## Words -/

/-- A word of windows reads only its windows' slots. -/
theorem wordOf_congr {f g : ℕ → UInt64} :
    ∀ (ws : List Window), (∀ w ∈ ws, f w.slot = g w.slot) → wordOf ws f = wordOf ws g := by
  intro ws h
  unfold wordOf
  generalize (0 : UInt64) = acc
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.foldl_cons]
    rw [h w (List.mem_cons_self ..)]
    exact ih (fun w' hw ↦ h w' (List.mem_cons_of_mem _ hw)) _

/-- Output word `w` of the instance's words is the reduction's `outWord`. -/
theorem outWordsOf_getElem (S : KeccakState) (w : Fin lit% keccakOutputWords) :
    (outWordsOf S)[w] = KeccakGkr.outWord S w.val := by
  rw [outWordsOf, Fin.getElem_fin, Vector.getElem_ofFn, KeccakGkr.outWord_eq S w.isLt, K.ofBits,
    UInt64.ofNat_toNat]

/-- The run words read the input lanes and `q_keccak`'s slots `52`, `53` and `54` only. -/
theorem inputWindows_slots : ∀ v < keccakRunWords, ∀ win ∈ inputWordWindows v,
    win.slot < 25 ∨ win.slot = flagSlot ∨ win.slot = partBSlot ∨ win.slot = partASlot := by
  decide +kernel

/-- An input word past the run words is its slot whole. -/
theorem inputWordWindows_whole {v : ℕ} (hv : keccakRunWords ≤ v) :
    inputWordWindows v = [⟨wholeSlot v, 0, 64, 0⟩] := by
  have : keccakFlagCount ≤ iwPartLo ∧ iwPartLo ≤ keccakRunWords := by decide
  simp only [inputWordWindows, show ¬ v < keccakFlagCount by omega,
    show ¬ v < iwPartLo by omega, hv, ↓reduceIte]

/-- The word of a whole slot is the slot's lane. -/
theorem wordOf_whole (slot : ℕ) (f : ℕ → UInt64) : wordOf [⟨slot, 0, 64, 0⟩] f = f slot := by
  simp [wordOf]

/-- A whole-slot input word's slot is one of `q_keccak`'s. -/
theorem wholeSlot_lt {v : ℕ} (hv : v < keccakInputWords) : wholeSlot v < 64 := by
  have : keccakRunWords = 27 ∧ keccakInputWords = 66 ∧ qkeccakSlots = 50 := by decide
  unfold wholeSlot
  split_ifs
  all_goals omega

/-! ## `q_keccak` on a candidate -/

section Reading

variable (prog : LeanIsaProgram) (s : Sizes)

/-- `q_keccak`'s words on a candidate are its reading's cells past `QKECCAK`'s offset. -/
theorem qkOf_eq (q : Column (verifierLayout prog s).stackLog) (n : ℕ) :
    qkOf (verifierLayout prog s) q n =
      (toI prog s q).values.toArray.getD ((blocks prog s).offset (keccakBlock prog s) + n) 0 := by
  unfold qkOf
  rw [placement_qkeccak]
  rfl

/-- Word `x` of slot `slot` of the Keccak region of a candidate's reading is `q_keccak`'s word
`x + 2^τ · slot`. -/
theorem word_eq_qkOf (q : Column (verifierLayout prog s).stackLog) (slot : ℕ) (hslot : slot < 64)
    (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).word ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) slot x =
      qkOf (verifierLayout prog s) q (x.val + 2 ^ s.τ 5 * slot) := by
  have hlt := (blocks prog s).offset_add_pow_le_total (keccakBlock prog s)
  have hfit := blocks_fits prog s
  have h1 := slot_lt x slot hslot
  have h2 : 2 ^ (s.τ 5 + 6) = 2 ^ (blocks prog s).size (keccakBlock prog s) := by
    rw [size_keccakBlock]
  rw [word_keccakColumn prog s _ slot hslot, qkOf_eq, Array.getD_eq_getD_getElem?,
    Array.getElem?_eq_getElem (by rw [Vector.size_toArray]; omega), Option.getD_some]
  simp only [Vector.getElem_toArray]
  congr 1
  omega

/-- The state a slot range of the Keccak region of a candidate's reading holds is the Keccak
reduction's `inState` of `q_keccak`. -/
theorem state_eq_inState (q : Column (verifierLayout prog s).stackLog) (m : ℕ) (hm : m < 2)
    (x : Fin (2 ^ s.τ 5)) :
    (keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) (25 * m) x =
      KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) m x.val := by
  unfold KeccakRegion.state laneState KeccakGkr.inState
  exact congrArg Vector.ofFn (funext fun l ↦
    congrArg K.lane (word_eq_qkOf prog s q (25 * m + l) (by omega) x))

/-- Twelve rounds from the second segment of a candidate's reading: the region's slots `25 … 49`
hold `inState … 1`, and the second segment is rounds `12 … 23`. -/
theorem segment_state (q : Column (verifierLayout prog s).stackLog) (x : Fin (2 ^ s.τ 5)) :
    keccakSegment 1 ((keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn
        (keccakRegion prog s) (toI prog s q)) 25 x) =
      KeccakGkr.roundsFrom 12 12
        (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x.val) := by
  rw [show (25 : ℕ) = 25 * 1 from rfl, state_eq_inState prog s q 1 (by norm_num)]
  rfl

/-- Output word `w` of a candidate at step `x`: word `w` of twelve rounds from its committed
middle state (the Keccak phase's `keccakO`). -/
def outQ (q : Column (verifierLayout prog s).stackLog) (x w : ℕ) : K :=
  KeccakGkr.outWord (KeccakGkr.roundsFrom 12 12
    (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x)) w

/-- What virtual column `k` holds at step `x` of a candidate: output word `k`, then input word
`k - keccakOutputWords` (`inWord`, over the slots of `q_keccak`). -/
def virtCell (q : Column (verifierLayout prog s).stackLog) (k x : ℕ) : K :=
  if k < lit% keccakOutputWords then outQ prog s q x k
  else KeccakGkr.inWord (s.τ 5) (qkOf (verifierLayout prog s) q) x (k - lit% keccakOutputWords)

/-- The global column of virtual column `k` is `keccakOutAt + k`. -/
theorem refCol_derivedCol (k : Fin lit% nVirtualCols) :
    refCol (derivedCol k) = lit% keccakOutAt + k.val := by
  rw [derivedCol, refCol_opIdx 5,
    show globalColumnBases.getD ((5 : Fin 6) : ℕ) 0 = lit% keccakBase from keccakBase_eq]
  dsimp only
  omega

/-- The run words of a candidate's reading at step `x` are the reduction's `inWord`. -/
theorem inWordsOf_getElem (q : Column (verifierLayout prog s).stackLog)
    (v : Fin lit% keccakRunWords) (x : Fin (2 ^ s.τ 5)) :
    (inWordsOf ((keccakRegion prog s).state
          ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (toI prog s q)) 0 x)
        ((keccakRegion prog s).word
          ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (toI prog s q)) flagSlot x)
        ((keccakRegion prog s).word
          ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (toI prog s q)) partBSlot x)
        ((keccakRegion prog s).word
          ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (toI prog s q)) partASlot
            x))[v] =
      KeccakGkr.inWord (s.τ 5) (qkOf (verifierLayout prog s) q) x.val v.val := by
  have hv : v.val < keccakRunWords := v.isLt
  rw [inWordsOf, Fin.getElem_fin, Vector.getElem_ofFn, runWords, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some, K.ofBits, UInt64.ofNat_toNat,
    KeccakGkr.inWord, word_eq_qkOf prog s q flagSlot (by decide) x,
    word_eq_qkOf prog s q partBSlot (by decide) x, word_eq_qkOf prog s q partASlot (by decide) x]
  refine congrArg K.ofLane (wordOf_congr _ fun win hwin ↦ ?_)
  rcases inputWindows_slots v.val hv win hwin with hl | hf | hf | hf
  · have hfs : 25 ≤ flagSlot ∧ 25 ≤ partBSlot ∧ 25 ≤ partASlot := by decide +kernel
    have h52 : win.slot ≠ flagSlot := by omega
    have h53 : win.slot ≠ partBSlot := by omega
    have h54 : win.slot ≠ partASlot := by omega
    simp only [h52, h53, h54, ↓reduceIte]
    unfold KeccakRegion.state laneState
    rw [Keccak.lane, Vector.toArray_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hl, ↓reduceDIte, Option.getD_some]
    exact congrArg K.lane ((congrArg (fun i ↦ (keccakRegion prog s).word
      ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s) (toI prog s q)) i x)
      (Nat.zero_add win.slot)).trans (word_eq_qkOf prog s q win.slot (by omega) x))
  · simp only [hf, ↓reduceIte]
  · simp only [hf, show partBSlot ≠ flagSlot by decide, ↓reduceIte]
  · simp only [hf, show partASlot ≠ flagSlot by decide, show partASlot ≠ partBSlot by decide,
      ↓reduceIte]

/-- **The virtual columns of a candidate's reading** are its `virtCell`s. -/
theorem derived_getD (q : Column (verifierLayout prog s).stackLog) (k : Fin lit% nVirtualCols)
    {x : ℕ} (hx : x < 2 ^ s.τ 5) :
    ((leanIsaInstance prog s).column (toI prog s q) (derivedCol k)).values.getD x 0 =
      virtCell prog s q k.val x := by
  unfold virtCell
  by_cases hko : k.val < lit% keccakOutputWords
  · simp only [hko, ↓reduceIte]
    have hd : derivedCol k = outCol ⟨k.val, hko⟩ := by
      simp only [derivedCol, outCol, Sigma.mk.injEq, heq_eq_eq, true_and]
      ext; simp only; omega
    rw [hd, Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
      (by rw [Vector.size_toArray]; exact hx), Option.getD_some]
    refine (column_outCol prog s (toI prog s q) ⟨k.val, hko⟩ ⟨x, hx⟩).trans ?_
    rw [segment_state, outWordsOf_getElem]
    rfl
  simp only [hko, ↓reduceIte]
  by_cases hkr : k.val < lit% (keccakOutputWords + keccakRunWords)
  · have hd : derivedCol k = inwCol ⟨k.val - lit% keccakOutputWords, by omega⟩ := by
      simp only [derivedCol, inwCol, Sigma.mk.injEq, heq_eq_eq, true_and]
      ext; simp only; omega
    rw [hd, Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
      (by rw [Vector.size_toArray]; exact hx), Option.getD_some]
    exact (column_inwCol prog s (toI prog s q) ⟨k.val - lit% keccakOutputWords, by omega⟩
        ⟨x, hx⟩).trans
      (inWordsOf_getElem prog s q ⟨k.val - lit% keccakOutputWords, by omega⟩ ⟨x, hx⟩)
  -- A whole-slot input word: its column is its slot's word, and its windows read that slot alone.
  have hv : IsVirtual (derivedCol k) := ⟨rfl, by have := k.isLt; unfold derivedCol; dsimp only; omega⟩
  have hw : keccakRunWords ≤ k.val - lit% keccakOutputWords := by
    have : keccakRunWords = lit% keccakRunWords := by decide +kernel
    omega
  have hslot : wholeSlot (k.val - lit% keccakOutputWords) < 64 :=
    wholeSlot_lt (by
      have : keccakInputWords = lit% keccakInputWords := by decide +kernel
      omega)
  have hc : (derivedCol k).2.val - 36 = k.val - lit% keccakOutputWords := by
    simp only [derivedCol]; omega
  rw [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
      (by rw [Vector.size_toArray]; exact hx), Option.getD_some]
  refine (column_wholeSlot prog s (toI prog s q) (derivedCol k) hv
    (by simp only [derivedCol]; omega) ⟨x, hx⟩).trans ?_
  rw [hc, word_eq_qkOf prog s q _ hslot ⟨x, hx⟩, KeccakGkr.inWord, inputWordWindows_whole hw,
    wordOf_whole, K.ofLane_lane]

/-- **A virtual claim is the extension of the candidate's cells**: the program's claim on virtual
column `k` at `pt` (`τ_KECCAK` coordinates) holds of a candidate exactly when the extension over
the steps of `virtCell k` is the claimed value. -/
theorem virtHolds_iff (q : Column (verifierLayout prog s).stackLog) (k : Fin lit% nVirtualCols)
    (pt : List E) (hl : pt.length = s.τ 5) (v : E) :
    WireHolds prog s ⟨lit% keccakOutAt + k.val, pt, v⟩ q ↔
      KeccakGkr.stepMle (s.τ 5) pt (virtCell prog s q k.val) = v := by
  let z : Vector E (s.τ 5) := ⟨pt.toArray, by simpa using hl⟩
  have hz : z.toList = pt := by simp [z]
  have h := wireHolds_iff prog s (derivedCol k) z v q
  rw [refCol_derivedCol] at h
  refine (show WireHolds prog s ⟨lit% keccakOutAt + k.val, pt, v⟩ q ↔ _ from h).trans ?_
  have hs : ∀ x ∈ range (2 ^ s.τ 5), KeccakGkr.eqAt pt x *
      ofK (((leanIsaInstance prog s).column (toI prog s q) (derivedCol k)).values.getD x 0) =
      KeccakGkr.eqAt pt x * ofK (virtCell prog s q k.val x) :=
    fun x hx ↦ by rw [derived_getD prog s q k (Finset.mem_range.1 hx)]
  have hsum := (eval₂Mle_eq_sum_eqAt
    (((leanIsaInstance prog s).column (toI prog s q) (derivedCol k)).values) z).trans
    ((congrArg (fun p ↦ ∑ x ∈ range (2 ^ s.τ 5), KeccakGkr.eqAt p x *
      ofK (((leanIsaInstance prog s).column (toI prog s q) (derivedCol k)).values.getD x 0)) hz).trans
      (Finset.sum_congr rfl hs))
  exact ⟨fun h' ↦ hsum.symm.trans h', fun h' ↦ hsum.trans h'⟩

/-- **The instance's Keccak predicate is `RegionValid`**: every step's committed middle state is
twelve rounds of its input. -/
theorem aux_iff_regionValid (q : Column (verifierLayout prog s).stackLog) :
    (leanIsaInstance prog s).aux (toI prog s q) ↔
      KeccakGkr.RegionValid (s.τ 5) (qkOf (verifierLayout prog s) q) := by
  show (∀ r ∈ some (keccakRegion prog s), _) ↔ _
  simp only [Option.mem_def, Option.some.injEq, forall_eq']
  unfold KeccakRegion.Holds KeccakGkr.RegionValid
  have h1 := state_eq_inState prog s q 1 (by norm_num)
  have h0 := state_eq_inState prog s q 0 (by norm_num)
  simp only [Nat.mul_one, Nat.mul_zero] at h1 h0
  constructor
  · intro h x hx
    exact (h1 ⟨x, hx⟩).symm.trans ((h ⟨x, hx⟩).trans (congrArg (keccakSegment 0) (h0 ⟨x, hx⟩)))
  · intro h x
    exact (h1 x).trans ((h x.val x.isLt).trans (congrArg (keccakSegment 0) (h0 x)).symm)

/-- The zero test's equality weights are the reduction's. -/
theorem zeroEqAt_eq : ∀ (acc : List E) (w : ℕ), KeccakZero.eqAt acc w = KeccakGkr.eqAt acc w
  | [], _ => rfl
  | a :: acc, w => by
    simp only [KeccakZero.eqAt, KeccakGkr.eqAt_cons, zeroEqAt_eq acc]
    congr 1

/-- **The region's difference of a candidate's reading**, word `w` at step `x`: the reduction's
output word `w` of twelve rounds of the input, less that of the committed middle state. -/
theorem delta_eq (q : Column (verifierLayout prog s).stackLog) (w : Fin keccakOutputWords) {x : ℕ}
    (hx : x < 2 ^ s.τ 5) :
    (keccakRegion prog s).delta ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
        (toI prog s q)) w x =
      ofK (KeccakGkr.outWord (KeccakGkr.roundsFrom 0 12
          (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) 0 x)) w) -
        ofK (KeccakGkr.outWord (KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x) w) := by
  have hx' : x < 2 ^ (keccakRegion prog s).logSteps := hx
  have h0 : (keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
      (toI prog s q)) 0 ⟨x, hx'⟩ = KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) 0 x :=
    state_eq_inState prog s q 0 (by norm_num) ⟨x, hx⟩
  have h1 : (keccakRegion prog s).state ((leanIsaInstance prog s).keccakColumn (keccakRegion prog s)
      (toI prog s q)) 25 ⟨x, hx'⟩ = KeccakGkr.inState (s.τ 5) (qkOf (verifierLayout prog s) q) 1 x :=
    state_eq_inState prog s q 1 (by norm_num) ⟨x, hx⟩
  rw [KeccakRegion.delta, dite_eq_left hx', h0, h1, KeccakRegion.outWordE, KeccakRegion.outWordE, KeccakGkr.outWord_eq _ w.isLt,
    KeccakGkr.outWord_eq _ w.isLt]
  rfl

/-- Cell `n` of `QKECCAK` of a candidate's reading is `q_keccak`'s word `n`. -/
theorem keccakCol_getD (q : Column (verifierLayout prog s).stackLog) {n : ℕ}
    (hn : n < 2 ^ (s.τ 5 + 6)) :
    ((leanIsaInstance prog s).column (toI prog s q) keccakCol).values.getD n 0 =
      qkOf (verifierLayout prog s) q n := by
  have hlt := (blocks prog s).offset_add_pow_le_total (keccakBlock prog s)
  have hfit := blocks_fits prog s
  have h2 : 2 ^ (s.τ 5 + 6) = 2 ^ (blocks prog s).size (keccakBlock prog s) := by
    rw [size_keccakBlock]
  have h := column_committed prog s (toI prog s q) keccakCol not_isVirtual_keccakCol ⟨n, hn⟩
  rw [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
    (by rw [Vector.size_toArray]; exact hn), Option.getD_some, qkOf_eq,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
      (by rw [Vector.size_toArray]; unfold leanIsaμ at hfit ⊢; omega), Option.getD_some]
  refine h.trans ?_
  simp only [Vector.getElem_toArray]
  congr 1
  rw [Nat.add_comm]
  rfl

end Reading

end
end LeanVM.Protocol.EndToEnd.Front
