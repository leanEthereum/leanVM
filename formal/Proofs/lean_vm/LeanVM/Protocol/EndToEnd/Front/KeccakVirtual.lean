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
(`k < keccakOutputWords`), and input word `k - keccakOutputWords` over the slots of `q_keccak`
(`derived_getD`). So a virtual claim holds of a candidate exactly when the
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

/-- The input words read slots of `q_keccak`. -/
theorem inputWindows_lt : ∀ v < lit% keccakInputWords, ∀ win ∈ inputWordWindows v,
    win.slot < 64 := by
  decide +kernel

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

/-- **The virtual columns of a candidate's reading** are its `virtCell`s. -/
theorem derived_getD (q : Column (verifierLayout prog s).stackLog) (k : Fin lit% nVirtualCols)
    {x : ℕ} (hx : x < 2 ^ s.τ 5) :
    ((leanIsaInstance prog s).column (toI prog s q) (derivedCol k)).values.getD x 0 =
      virtCell prog s q k.val x := by
  have hv : IsVirtual (derivedCol k) := ⟨rfl, by simp only [derivedCol]; omega⟩
  have hc : (derivedCol k).2.val = k.val := by simp only [derivedCol]; omega
  unfold virtCell
  split_ifs with hko
  · have hd : derivedCol k = outCol ⟨k.val, hko⟩ :=
      Sigma.ext rfl (heq_of_eq (Fin.ext hc))
    rw [hd, Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
      (by rw [Vector.size_toArray]; exact hx), Option.getD_some]
    refine (column_outCol prog s (toI prog s q) ⟨k.val, hko⟩ ⟨x, hx⟩).trans ?_
    rw [segment_state]
    exact (KeccakGkr.outWord_eq _ (show k.val < keccakOutputWords from hko)).symm
  · rw [Vector.getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
      (by rw [Vector.size_toArray]; exact hx), Option.getD_some]
    refine (column_input prog s (toI prog s q) (derivedCol k) hv (by omega) ⟨x, hx⟩).trans ?_
    rw [hc]
    exact congrArg K.ofLane (wordOf_congr _ fun win hwin ↦ congrArg K.lane
      (word_eq_qkOf prog s q win.slot (inputWindows_lt _ (by omega) win hwin) ⟨x, hx⟩))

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
