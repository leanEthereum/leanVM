/-
  LeanVM.Guest.B1.Pcs.LevelVal

  `pcs_level`'s honest valuation on the caller's words: its body holds, its values are the
  accepted level's, its loads lie in the words it is given and its events are exact.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelKids
public import LeanVM.Guest.B1.Pcs.FlatExact
import LeanVM.Guest.B1.Bits.GrindData
import Mathlib.Tactic.IntervalCases

/-!
# `pcs_level`'s honest valuation

`completeAt_flatGRBK` asks, on every memory holding the caller's words, the function's runs and
buffers and what its callees return, for a valuation under which the body holds with its calls
unconstrained, its loads lie in those words and its events are exact.

* `levelW`: the words of the honest call of the accepted level `H`, entered at `fp`; the pointers
  `p1`, `p2`, `p3` the fold rounds, the out-of-domain point and the positions return are free.
* `LevelValAt`, `levelVal_at`: the honest valuation's values the composition reads.
* **`level_body_holds`**: on a memory defined below `2^16` holding the caller's words and the
  states behind the six pointers, the body holds at `levelVal rd (levelW …)` under the trivial
  call relation.
* `levelLoadOk`, `levelPre_loads`, **`level_loadsAt`**: every load of the body is through the
  record, the shape, the stream's cursor, a returned state's pointer or the inlined grind's table
  reads, and lies in the caller's words or a returned run.
* **`level_exact`**: the body's events are exact at the honest valuation.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (dsObserve dsPowNonce challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_limb loadHolds_ptr_add cellsList_length)
open LeanVM.Guest.B1.Whir (osParams zeroOf queryGrind FnIs)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The words -/

/-- **The words of the honest call** of the accepted level `H`, level `i` of `2^n` words, entered
at `fp`: the caller's record at `lvE`, shape at `lsE`, point at `ptE`, tables at `sqE`, sponge at
`fsE` and stream at `curE`; its two buffers and three runs where its frame puts them; the pointers
`p1`, `p2`, `p3` its fold rounds, its out-of-domain point and its positions return are free. -/
def levelW (cert : FnId → V → ℕ) (H : LevelHonest) (n i : ℕ) (lvE lsE ptE sqE fsE curE fp : ℕ) (p1 p2 p3 : E) :
    LevelWords where
  lv := ptr lvE
  ls := ptr lsE
  pt := ptr ptE
  tabs := ptr sqE * gen ^ winTabAt
  fs0 := ptr fsE
  cur := ptr curE
  claim := H.claim
  folds := levelFold i
  bits := levelFoldGrind n i
  sq := levelSqueezes n i - 2
  mm := levelVars n i - pcsMuMin
  pair := levelPair n i
  q := levelQueries n i
  wsel := gen ^ (levelWindows n i - 1)
  capsel := gen ^ (levelCapDepth n i - pcsCapMin)
  ood := ptr (levelOodAt i fp)
  queries := ptr (levelQueriesAt i fp)
  p1 := p1
  cur1 := ptr (curE + roundLen (levelFoldGrind n i) * levelFold i)
  claim1 := H.claim1
  S1 := H.S1
  x0 := H.x0
  x1 := H.x1
  q1 := ptr (levelRootRunAt cert i fp)
  p2 := p2
  S3 := H.S3 (levelVars n i)
  y0 := H.y0
  nn := H.nn
  q2 := ptr (levelQueryRunAt cert i fp)
  p3 := p3
  S5 := H.S5 (levelVars n i) (levelSqueezes n i)
  lamInv := H.lamInv (levelVars n i) (levelSqueezes n i)
  r0 := (digestOdd H.root).getD 0 0
  r1 := (digestOdd H.root).getD 1 0
  r2 := (digestOdd H.root).getD 2 0
  q3 := ptr (levelFsAt cert i fp)

/-! ## The valuation's values -/

/-- **The values of the honest valuation the composition reads**: the parameters, the record's
start, the selectors and the counts, the buffers, what the callees take and return, and the three
runs' pointers. -/
structure LevelValAt (σ : Val) (W : LevelWords) : Prop where
  n0 : σ (.n 0) = W.lv
  n1 : σ (.n 1) = W.ls
  n2 : σ (.n 2) = W.pt
  n3 : σ (.n 3) = W.tabs
  n4 : σ (.n 4) = W.fs0
  n5 : σ (.n 5) = W.cur
  n6 : σ (.n 6) = W.claim
  n7 : σ (.n 7) = gen ^ W.bits
  n9 : σ (.n 9) = gen ^ W.mm
  n10 : σ (.n 10) = gen ^ W.pair
  n11 : σ (.n 11) = gen ^ W.q
  n12 : σ (.n 12) = W.wsel
  n13 : σ (.n 13) = W.ood
  n14 : σ (.n 14) = W.queries
  n35 : σ (.n 35) = word (2 ^ W.folds) 0
  n36 : σ (.n 36) = W.p1
  n37 : σ (.n 37) = W.cur1
  n38 : σ (.n 38) = W.claim1
  n76 : σ (.n 76) = challengeOf W.S2
  n77 : σ (.n 77) = W.q1
  n78 : σ (.n 78) = W.p2
  n118 : σ (.n 118) = powLane W.Q
  n121 : σ (.n 121) = challengeOf W.Q
  n171 : σ (.n 171) = W.q2
  n173 : σ (.n 173) = gen ^ (W.sq + 2)
  n174 : σ (.n 174) = W.p3
  n195 : σ (.n 195) = W.lam
  n197 : σ (.n 197) = zeroOf W.lam
  n200 : σ (.n 200) = W.capsel
  n201 : σ (.n 201) = W.r0
  n202 : σ (.n 202) = W.r1
  n203 : σ (.n 203) = W.r2
  n212 : σ (.n 212) = W.lam ^ W.q
  n214 : σ (.n 214) = W.q3

/-- The query permutation's two lanes at the honest valuation: its challenge and its
proof-of-work lane. -/
theorem levelVal_lanes (rd : Reader) (W : LevelWords) :
    levelVal rd W (.n 121) = challengeOf W.Q ∧ levelVal rd W (.n 118) = powLane W.Q := by
  have H : ∀ k, k < 122 → levelVal rd W (.n k) = (levelHeadVals rd W).getD k 0 :=
    fun k hk ↦ levelVal_head hk
  have hcl : ChallengeLanesOk (levelVal rd W) (.n 102) (.n 103) 115 :=
    challengeLanesOk_of_vals (by rw [H 103 (by omega)]; rfl) fun i hi ↦ by
      rw [H (115 + i) (by omega), H 102 (by omega), H 103 (by omega)]
      interval_cases i <;> rfl
  exact challengeLanesT_values (S := W.Q) hcl ((H 102 (by omega)).trans rfl)
    ((H 103 (by omega)).trans rfl)

/-- **The honest valuation's values.** -/
theorem levelVal_at (rd : Reader) (W : LevelWords) : LevelValAt (levelVal rd W) W where
  n0 := (levelVal_head (by omega)).trans rfl
  n1 := (levelVal_head (by omega)).trans rfl
  n2 := (levelVal_head (by omega)).trans rfl
  n3 := (levelVal_head (by omega)).trans rfl
  n4 := (levelVal_head (by omega)).trans rfl
  n5 := (levelVal_head (by omega)).trans rfl
  n6 := (levelVal_head (by omega)).trans rfl
  n7 := (levelVal_head (by omega)).trans rfl
  n9 := (levelVal_head (by omega)).trans rfl
  n10 := (levelVal_head (by omega)).trans rfl
  n11 := (levelVal_head (by omega)).trans rfl
  n12 := (levelVal_head (by omega)).trans rfl
  n13 := (levelVal_head (by omega)).trans rfl
  n14 := (levelVal_head (by omega)).trans rfl
  n35 := (levelVal_head (by omega)).trans rfl
  n36 := (levelVal_head (by omega)).trans rfl
  n37 := (levelVal_head (by omega)).trans rfl
  n38 := (levelVal_head (by omega)).trans rfl
  n76 := (levelVal_head (by omega)).trans rfl
  n77 := (levelVal_head (by omega)).trans rfl
  n78 := (levelVal_head (by omega)).trans rfl
  n118 := (levelVal_lanes rd W).2
  n121 := (levelVal_lanes rd W).1
  n171 := (levelVal_tail (by omega) (by omega)).trans rfl
  n173 := (levelVal_tail (by omega) (by omega)).trans rfl
  n174 := (levelVal_tail (by omega) (by omega)).trans rfl
  n195 := (levelVal_tail (by omega) (by omega)).trans rfl
  n197 := (levelVal_tail (by omega) (by omega)).trans rfl
  n200 := (levelVal_tail (by omega) (by omega)).trans rfl
  n201 := (levelVal_tail (by omega) (by omega)).trans rfl
  n202 := (levelVal_tail (by omega) (by omega)).trans rfl
  n203 := (levelVal_tail (by omega) (by omega)).trans rfl
  n212 := (levelVal_tail (by omega) (by omega)).trans rfl
  n214 := (levelVal_tail (by omega) (by omega)).trans rfl

/-- The inlined grind's own values at the honest valuation. -/
theorem levelVal_gcVals {rd : Reader} {W : LevelWords} :
    ∀ k, 2 ≤ k → k < gcLen queryGrind →
      levelVal rd W (.n (122 + k - 2)) = gcVals rd queryGrind (powLane W.Q) W.tabs k :=
  fun k h2 hk ↦ levelVal_gc h2 (by rw [gcLen_queryGrind] at hk; exact hk)

/-! ## The body -/

private theorem load_of_memL {rd : Reader} {L : Layout} (h : MemL rd L) {b : ℕ} {ws : List E}
    (hq : (b, ws) ∈ L) {k : ℕ} (hk : k < ws.length) {v : E} (hv : ws.getD k 0 = v) :
    LoadHolds rd (ptr b) k v := by
  rw [← hv, List.getD_eq_getElem _ _ hk]
  exact h (b, ws) hq k hk

private theorem load_of_memL_add {rd : Reader} {L : Layout} (h : MemL rd L) {b j : ℕ}
    {ws : List E} (hq : (b + j, ws) ∈ L) {k : ℕ} (hk : k < ws.length) {v : E}
    (hv : ws.getD k 0 = v) : LoadHolds rd (ptr b) (j + k) v :=
  loadHolds_ptr_add.mp (load_of_memL h hq hk hv)

private theorem stream_at {rd : Reader} {L : Layout} (hL : MemL rd L) {curE : ℕ}
    {ws tl : List E} (hm : (curE, ws ++ tl) ∈ L) {m : ℕ} (hlen : ws.length = m) {j : ℕ}
    (hj : j < tl.length) {v : E} (hv : tl.getD j 0 = v) : LoadHolds rd (ptr (curE + m)) j v := by
  subst hlen
  refine loadHolds_ptr_add.mpr (load_of_memL hL hm (k := ws.length + j)
    (by rw [List.length_append]; omega) ?_)
  rw [← hv, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- **`pcs_level`'s body holds at its honest valuation, its calls unconstrained**: at level `i` of
`2^n` words on the accepted level `H`, entered at `fp`, on a memory defined below `2^16` that holds
the caller's tables, the level's start, glue cells and next start, the shape's cells and the
stream's words, with the states behind the three returned pointers and the three runs. -/
theorem level_body_holds {n i : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hi : i + 1 < levelCount n)
    (H : LevelHonest) (hok : H.Ok n i) {rd : Reader} (hlow : LowDef 16 rd)
    {lvE lsE ptE sqE fsE curE fp : ℕ} {L : Layout} (hL : MemL rd L)
    (hsq : (sqE, expTabAllWords) ∈ L)
    (hlv : (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1, (rootScalars H.root).2]) ∈ L)
    (hglue : (lvE + lvQueries, [ptr (levelQueriesAt i fp),
      H.lam (levelVars n i) (levelSqueezes n i), H.lamInv (levelVars n i) (levelSqueezes n i),
      H.lam (levelVars n i) (levelSqueezes n i) * H.lam (levelVars n i) (levelSqueezes n i) *
        H.lam (levelVars n i) (levelSqueezes n i) ^ levelQueries n i,
      ptr (levelOodAt i fp)]) ∈ L)
    (hnext : (lvE + pcsLv, [ptr (levelFsAt cert i fp),
      ptr (curE + roundLen (levelFoldGrind n i) * levelFold i + 4),
      H.claim1 + H.lam (levelVars n i) (levelSqueezes n i) * H.y0, H.x0, H.x1]) ∈ L)
    (hlsq : (lsE + lsQ, [gen ^ levelQueries n i]) ∈ L)
    (hls : (lsE + lsSqz, [gen ^ (levelSqueezes n i - 2), gen ^ levelFoldGrind n i,
      gen ^ levelPair n i, gen ^ (levelCapDepth n i - pcsCapMin),
      gen ^ (levelWindows n i - 1)]) ∈ L)
    (hlsm : (lsE + lsMusel, [gen ^ (levelVars n i - pcsMuMin), gen ^ levelVars n i]) ∈ L)
    (hcur : (curE, foldWords (levelFoldGrind n i) H.rounds ++ [H.x0, H.x1, H.y0, H.nn]) ∈ L)
    {p1 p2 p3 : E} (hp1 : PtrAt rd p1 H.S1) (hq1 : StateAt rd (ptr (levelRootRunAt cert i fp)) H.S2)
    (hp2 : PtrAt rd p2 (H.S3 (levelVars n i)))
    (hq2 : StateAt rd (ptr (levelQueryRunAt cert i fp)) (H.Q (levelVars n i)))
    (hp3 : PtrAt rd p3 (H.S5 (levelVars n i) (levelSqueezes n i)))
    (hq3 : StateAt rd (ptr (levelFsAt cert i fp)) (H.S6 (levelVars n i) (levelSqueezes n i))) :
    (osParams 4).map (levelVal rd (levelW cert H n i lvE lsE ptE sqE fsE curE fp p1 p2 p3)) =
      [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt] ∧
    Stmt.HoldsList (fun _ _ _ ↦ True) rd
      (levelVal rd (levelW cert H n i lvE lsE ptE sqE fsE curE fp p1 p2 p3))
      (levelBody (levelFold i) (treeFn i)) False (fun r ↦ r = []) := by
  have hin : i < levelCount n := by omega
  have hrow := levelTables h16 h32 hin
  have hQlt := hrow.queries_lt
  have hGlt := hrow.grind_lt
  have hPlt := hrow.pair_lt
  have hmu := hrow.vars_bounds
  obtain ⟨hmuMin, hmuMax⟩ := hmu hi
  have hmm : levelVars n i - pcsMuMin < pcsMus := by omega
  obtain ⟨hlo, hhi⟩ := digestOdd_scalars H.root (r0 := (digestOdd H.root).getD 0 0)
    (r1 := (digestOdd H.root).getD 1 0) (r2 := (digestOdd H.root).getD 2 0) rfl
  have lLo := load_of_memL hL hlv (k := 3) (by simp) (v := (rootScalars H.root).1) rfl
  have lHi := load_of_memL hL hlv (k := 4) (by simp) (v := (rootScalars H.root).2) rfl
  rw [← hlo] at lLo
  rw [← hhi] at lHi
  have hwt : WinTabs rd (ptr sqE * gen ^ winTabAt) := winTabs_of_expTab (memL_reads hL hsq)
  have hfw : (foldWords (levelFoldGrind n i) H.rounds).length =
      roundLen (levelFoldGrind n i) * levelFold i := by
    rw [length_foldWords, hok.rounds]
  have nCur : LoadHolds rd (ptr lvE) (pcsLv + lvCursor)
      (ptr (curE + roundLen (levelFoldGrind n i) * levelFold i) * gen ^ 4) := by
    rw [show ptr (curE + roundLen (levelFoldGrind n i) * levelFold i) * gen ^ 4 =
      ptr (curE + roundLen (levelFoldGrind n i) * levelFold i + 4) from
      ofK_addr_mul_gen_pow _ _]
    exact load_of_memL_add hL hnext (k := 1) (by simp) rfl
  set lam := H.lam (levelVars n i) (levelSqueezes n i)
  have hne : lam + zeroOf lam ≠ 0 := by
    unfold zeroOf
    split
    · rename_i h0
      rw [h0, zero_add]
      exact one_ne_zero
    · rename_i h0
      rw [add_zero]
      exact h0
  have hns : ((⟨H.S3 (levelVars n i), []⟩ : Fs).absorb H.y0 dsObserve).nonceState H.nn =
      queryState (H.S3 (levelVars n i)) H.y0 H.nn := rfl
  have hpow : ((powLane (queryState (H.S3 (levelVars n i)) H.y0 H.nn)).limb 0).lane.toNat %
      2 ^ queryGrind = 0 := by
    have h := (grindOk_iff H.nn).mp hok.grind
    rw [hns] at h
    exact h
  exact level_body_complete (κ := 16) (by norm_num) hlow (C := fun _ _ _ ↦ True)
    (levelW cert H n i lvE lsE ptE sqE fsE curE fp p1 p2 p3) (treeFn i) (levelFold_lt i)
    (load_of_memL hL hlv (k := 0) (by simp) rfl)
    (load_of_memL hL hlv (k := 1) (by simp) rfl)
    (load_of_memL hL hlv (k := 2) (by simp) rfl) lLo lHi
    (load_of_memL_add hL hglue (k := 0) (by simp) rfl)
    (load_of_memL_add hL hglue (k := 1) (by simp) rfl)
    (load_of_memL_add hL hglue (k := 2) (by simp) rfl)
    (load_of_memL_add hL hglue (k := 3) (by simp) rfl)
    (load_of_memL_add hL hglue (k := 4) (by simp) rfl)
    (load_of_memL_add hL hnext (k := 0) (by simp) rfl) nCur
    (load_of_memL_add hL hnext (k := 2) (by simp) rfl)
    (load_of_memL_add hL hnext (k := 3) (by simp) rfl)
    (load_of_memL_add hL hnext (k := 4) (by simp) rfl)
    (load_of_memL_add hL hls (k := 1) (by simp) rfl)
    (load_of_memL_add hL hls (k := 0) (by simp) rfl)
    (load_of_memL_add hL hlsm (k := 0) (by simp) rfl)
    (load_of_memL_add hL hls (k := 2) (by simp) rfl)
    (load_of_memL_add hL hlsq (k := 0) (by simp) rfl)
    (load_of_memL_add hL hls (k := 4) (by simp) rfl)
    (load_of_memL_add hL hls (k := 3) (by simp) rfl)
    hGlt hmm hPlt (levelSqueezes_lt h16 h32 hin) hQlt
    (stream_at hL hcur hfw (j := 0) (by simp) rfl) (stream_at hL hcur hfw (j := 1) (by simp) rfl)
    (stream_at hL hcur hfw (j := 2) (by simp) rfl) (stream_at hL hcur hfw (j := 3) (by simp) rfl)
    hok.x1 hp1 hq1 hp2 hq2 hp3 hq3 hwt hpow (inv_mul_cancel₀ hne).symm
    trivial trivial trivial trivial trivial trivial

/-! ## The loads -/

/-- A load of `pcs_level`'s body, by its pointer's value and its offset: through the record (its
start, its glue cells, the next start), the shape (the queries' count, the five cells from the
squeezes', the selector of the variables left), the stream's cursor after the fold rounds, one of
the three returned states' pointers, or a table read of the inlined grind. -/
def levelLoadOk (q : V × ℕ) : Bool :=
  (decide (q.1 = .n 0) && (decide (q.2 < 5) || decide (lvQueries ≤ q.2 ∧ q.2 < lvQueries + 5) ||
    decide (pcsLv ≤ q.2 ∧ q.2 < pcsLv + 5))) ||
  (decide (q.1 = .n 1) && (decide (q.2 = lsQ) || decide (lsSqz ≤ q.2 ∧ q.2 < lsSqz + 5) ||
    decide (lsMusel ≤ q.2 ∧ q.2 < lsMusel + 2))) ||
  (decide (q.1 = .n 37) && decide (q.2 < 4)) ||
  ((decide (q.1 = .n 36) || decide (q.1 = .n 78) || decide (q.1 = .n 174)) &&
    decide (8 ≤ q.2 ∧ q.2 < 13)) ||
  gcLoadOk queryGrind 122 q

/-- Every load of the body is one of `levelLoadOk`. -/
theorem levelPre_loads (folds : ℕ) (tree : FnId) :
    ((levelPre folds tree).filterMap Stmt.loadS).all levelLoadOk = true := rfl

/-- **The body's loads lie in the words it is given**, at a valuation whose pointers are the
honest ones: the caller's words `L` (the record's three entries, the shape's three, the stream's
words past the fold rounds', the exponent table) or one of the three returned runs. -/
theorem level_loadsAt {rd : Reader} {σ : Val} {lvE lsE sqE curE m a1 a2 a3 : ℕ} {w : E}
    {L L3 : Layout} {wlv wg wn w1 w5 w2 ws tl c1 c2 c3 : List E} (hlv : (lvE, wlv) ∈ L)
    (hlvl : wlv.length = 5) (hglue : (lvE + lvQueries, wg) ∈ L) (hgl : wg.length = 5)
    (hnext : (lvE + pcsLv, wn) ∈ L) (hnl : wn.length = 5) (hlsq : (lsE + lsQ, w1) ∈ L)
    (h1l : w1.length = 1) (hls : (lsE + lsSqz, w5) ∈ L) (h5l : w5.length = 5)
    (hlsm : (lsE + lsMusel, w2) ∈ L) (h2l : w2.length = 2) (hcur : (curE, ws ++ tl) ∈ L)
    (hwsl : ws.length = m) (htl : tl.length = 4) (hsq : (sqE, expTabAllWords) ∈ L)
    (hc1 : c1.length = 13) (hc2 : c2.length = 13) (h3 : (a3, c3) ∈ L3) (hc3 : c3.length = 13)
    (s0 : σ (.n 0) = ptr lvE) (s1 : σ (.n 1) = ptr lsE) (s37 : σ (.n 37) = ptr (curE + m))
    (s36 : σ (.n 36) = ptr a1) (s78 : σ (.n 78) = ptr a2) (s174 : σ (.n 174) = ptr a3)
    (G : ∀ j, 2 ≤ j → j < gcLen queryGrind →
      σ (.n (122 + j - 2)) = gcVals rd queryGrind w (ptr sqE * gen ^ winTabAt) j) {q : V × ℕ}
    (hq : levelLoadOk q = true) :
    ∃ j, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex j ∧
      (RegionL L j ∨ RegionL [(a1, c1)] j ∨ RegionL [(a2, c2)] j ∨ RegionL L3 j) := by
  obtain ⟨v, off⟩ := q
  simp only [levelLoadOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
  rcases hq with (((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩) | ⟨h36, h⟩) | h
  · -- the record
    refine ⟨lvE + off, by
      show (σ (.n 0)).limb 0 * addressOfIndex off = _
      rw [s0]
      exact ptr_limb _ off, Or.inl ?_⟩
    rcases h with (h | h) | h
    · exact regionL_within hlv le_rfl le_rfl (Nat.le_add_right _ _) (by omega)
    · exact regionL_within hglue le_rfl le_rfl (by omega) (by omega)
    · exact regionL_within hnext le_rfl le_rfl (by omega) (by omega)
  · -- the shape
    refine ⟨lsE + off, by
      show (σ (.n 1)).limb 0 * addressOfIndex off = _
      rw [s1]
      exact ptr_limb _ off, Or.inl ?_⟩
    rcases h with (h | h) | h
    · exact regionL_within hlsq le_rfl le_rfl (by omega) (by omega)
    · exact regionL_within hls le_rfl le_rfl (by omega) (by omega)
    · exact regionL_within hlsm le_rfl le_rfl (by omega) (by omega)
  · -- the stream's four words past the fold rounds'
    refine ⟨curE + m + off, by
      show (σ (.n 37)).limb 0 * addressOfIndex off = _
      rw [s37]
      exact ptr_limb _ off, Or.inl ?_⟩
    exact regionL_within hcur (Nat.le_add_right _ _)
      (show curE + m + 4 ≤ curE + (ws ++ tl).length by rw [List.length_append]; omega)
      (Nat.le_add_right _ _) (by omega)
  · -- a returned state's capacity
    rcases h36 with (rfl | rfl) | rfl
    · exact ⟨a1 + off, by
        show (σ (.n 36)).limb 0 * addressOfIndex off = _
        rw [s36]
        exact ptr_limb _ off, Or.inr (Or.inl ⟨_, List.mem_singleton_self _, Nat.le_add_right _ _,
          by show a1 + off < a1 + c1.length; omega⟩)⟩
    · exact ⟨a2 + off, by
        show (σ (.n 78)).limb 0 * addressOfIndex off = _
        rw [s78]
        exact ptr_limb _ off, Or.inr (Or.inr (Or.inl ⟨_, List.mem_singleton_self _,
          Nat.le_add_right _ _, by show a2 + off < a2 + c2.length; omega⟩))⟩
    · exact ⟨a3 + off, by
        show (σ (.n 174)).limb 0 * addressOfIndex off = _
        rw [s174]
        exact ptr_limb _ off, Or.inr (Or.inr (Or.inr ⟨_, h3, Nat.le_add_right _ _,
          by show a3 + off < a3 + c3.length; omega⟩))⟩
  · -- the inlined grind's table reads
    obtain ⟨j, e, hr⟩ := gc_loadAt (by decide) hsq G h
    exact ⟨j, e, Or.inl hr⟩

/-! ## Exactness -/

/-- The body before the inlined grind. -/
def levelPreA (folds : ℕ) : List Stmt :=
  levelHead folds ⧺
  ([.dispatch (.n 7) foldArms [.n 4, .n 5, .n 6, .n 2, .n 3, .n 35] [.n 36, .n 37, .n 38]] ⧺
  fsNextT (.n 37) 0 39 ⧺ fsNextCellT (.n 37) 1 48 ⧺ stLoadT (.n 36) 51 ⧺ padRunT 56 ⧺
  [permA ([.n 45, .n 47, .n 49, .n 50, .n 57, .n 58, .n 59, .n 60] ++ vRun 51 5) (vRun 61 13) 57] ⧺
  challengeT (.n 61) (.n 62) 74 ⧺
  [addrT 77 (vRun 61 13), .dispatch (.n 9) oodArms [.n 77, .n 76, .n 13] [.n 78]] ⧺
  fsNextT (.n 37) 2 79 ⧺ fsNonceT (.n 37) 3 88 ⧺ stLoadT (.n 78) 97 ⧺
  [permA ([.n 85, .n 87, .n 94, .n 96, .n 57, .n 58, .n 59, .n 60] ++ vRun 97 5) (vRun 102 13)
    57] ⧺
  challengeLanesT (.n 102) (.n 103) 115)

/-- The body after the inlined grind, before its `ret`. -/
def levelPreB (tree : FnId) : List Stmt :=
  ([addrT 171 (vRun 102 13), .atom (.const (.n 172) (word 4 0)),
    .atom (.mul (.n 173) (.n 8) (.n 172)),
    .dispatch (.n 10) positionsArms [.n 121, .n 171, .n 14, .n 3, .n 173] [.n 174]] : List Stmt) ⧺
  levelTailPre tree 175

-- An `rfl` over the template at any `folds` and `tree`: its length passes the default depth.
set_option maxRecDepth 100000 in
/-- The body before its `ret` around its inlined grind. -/
theorem levelPre_split (folds : ℕ) (tree : FnId) :
    levelPre folds tree =
      levelPreA folds ++ (gcInlineT queryGrind 122 (.n 118) (.n 3) ++ levelPreB tree) := rfl

theorem levelPreA_noWin (folds : ℕ) : (levelPreA folds).all noWinS = true := rfl

theorem levelPreB_noWin (tree : FnId) : (levelPreB tree).all noWinS = true := rfl

/-- **`pcs_level`'s events are exact at a valuation under which its body holds**, with the inlined
grind's honest values on its own. -/
theorem level_exact (i : ℕ) {C : CallRel} {rd rd0 : Reader} {σ : Val}
    (hdo : ∀ s ∈ levelPre (levelFold i) (treeFn i), DispOk σ s) {kret : List E → Prop}
    (hh : Stmt.HoldsList C rd σ (levelBody (levelFold i) (treeFn i)) False kret)
    (hv : ∀ k, 2 ≤ k → k < gcLen queryGrind →
      σ (.n (122 + k - 2)) = gcVals rd0 queryGrind (σ (.n 118)) (σ (.n 3)) k) :
    ∀ e ∈ (levelPre (levelFold i) (treeFn i)).flatMap (flEvs σ), e.Exact rd σ := by
  obtain ⟨fn, hfind, -, hbody⟩ := levelFn_is i
  have hpin : Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll []
      (levelBody (levelFold i) (treeFn i)) = true := by
    have h := levelBody_pins
    simp only [levelTable, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
    unfold levelFold treeFn
    split_ifs
    · exact h.1
    · exact h.2
  exact flat_exact_gc hfind (hbody.trans (levelBody_pre _ _)) (levelPre_flat _ _)
    (by rw [hbody]; exact hpin) (by decide) (levelPre_split _ _) (levelPreA_noWin _)
    (levelPreB_noWin _) hdo (by rw [hbody]; exact hh) hv

end
end LeanVM.Guest.B1.Pcs
