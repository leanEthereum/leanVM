/-
  LeanVM.Guest.B1.LeanPcs.FinalVal

  `lean_pcs_final`'s honest valuation on the caller's words: its body holds, whatever its callees
  return behind their pointers.
-/

module

public import LeanVM.Guest.B1.LeanPcs.FinalAt
public import LeanVM.Guest.B1.LeanPcs.GluedLeaves

/-!
# `lean_pcs_final`'s honest valuation

`completeAt_flatGRBK` asks, on every memory holding the caller's words, for a valuation under
which the body holds with its calls unconstrained.

* `finalW`: the words of the honest call of the accepted final level `H`, its two buffers'
  pointers and the pointers its callees return left free.
* **`final_body_holds`**: on a memory defined below `2^16` holding the caller's tables, record
  and shape cells, the body holds at a valuation with the honest values of `finalW`
  (`FinalValAt`), its calls unconstrained, and returns the closing claim and the polynomial at the
  closing challenges.
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Protocol.Compile (challengeOf)
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Whir (osParams)
open _root_.LeanPcs

@[expose] public noncomputable section

/-- **The words of the honest call** of the accepted final level `H`, for `2^n` words: the
caller's record at `lvE`, shape at `lsE`, point at `ptE`, tables at `sqE`, sponge at `fsE` and
stream at `curE`; the two buffers' pointers `fmsg`, `queries` and the pointers `p1`, `p2`, `p3`
the fold rounds, the message and the positions return are free. -/
def finalW (H : FinalHonest) (n : ℕ) (lvE lsE ptE sqE fsE curE : ℕ)
    (fmsg queries p1 p2 p3 : E) : FinalWords where
  lv := ptr lvE
  ls := ptr lsE
  pt := ptr ptE
  tabs := ptr sqE * gen ^ winTabAt
  fs0 := ptr fsE
  cur := ptr curE
  claim := H.claim
  bits := levelFoldGrind n (levelCount n - 1)
  sq := levelSqueezes n (levelCount n - 1) - 2
  pair := levelPair n (levelCount n - 1)
  q := levelQueries n (levelCount n - 1)
  yi := residualVars n - 1
  wsel := gen ^ (levelWindows n (levelCount n - 1) - 1)
  capsel := gen ^ (levelCapDepth n (levelCount n - 1) - leanPcsCapMin)
  fmsg := fmsg
  queries := queries
  p1 := p1
  cur1 := ptr (curE + roundLen (levelFoldGrind n (levelCount n - 1)) * leanPcsFold)
  claim1 := H.claim1
  word0 := challengeOf H.Q
  pow0 := powLane H.Q
  p2 := p2
  cur2 := ptr (curE + roundLen (levelFoldGrind n (levelCount n - 1)) * leanPcsFold +
    (2 ^ residualVars n + 1))
  p3 := p3
  r0 := (digestOdd H.root).getD 0 0
  r1 := (digestOdd H.root).getD 1 0
  r2 := (digestOdd H.root).getD 2 0
  claimF := H.claimF
  res := multilinearEval H.fold H.tail

/-- **`lean_pcs_final`'s body holds at an honest valuation, its calls unconstrained**: for `2^n`
words on the accepted final level `H`, on a memory defined below `2^16` that holds the caller's
tables, the level's start and the shape's cells, at a valuation with the honest values of the
words `finalW`, whatever the buffers' and the returned pointers. It returns the closing claim and
the polynomial at the closing challenges. -/
theorem final_body_holds {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (H : FinalHonest) (hok : H.Ok n)
    {rd : Reader} (hlow : LowDef 16 rd) {lvE lsE ptE sqE fsE curE : ℕ} {Lin : Layout}
    (hLin : MemL rd Lin) (hsq : (sqE, expTabAllWords) ∈ Lin)
    (hlv : (lvE, [ptr fsE, ptr curE, H.claim, (rootScalars H.root).1,
      (rootScalars H.root).2]) ∈ Lin)
    (hlsq : (lsE + lsQ, [gen ^ levelQueries n (levelCount n - 1)]) ∈ Lin)
    (hls : (lsE + lsSqz, [gen ^ (levelSqueezes n (levelCount n - 1) - 2),
      gen ^ levelFoldGrind n (levelCount n - 1), gen ^ levelPair n (levelCount n - 1),
      gen ^ (levelCapDepth n (levelCount n - 1) - leanPcsCapMin),
      gen ^ (levelWindows n (levelCount n - 1) - 1)]) ∈ Lin) (fmsg queries p1 p2 p3 : E) :
    ∃ σ : Val,
      (osParams 5).map σ =
        [ptr lvE, ptr lsE, ptr ptE, ptr sqE * gen ^ winTabAt, gen ^ (residualVars n - 1)] ∧
      Stmt.HoldsList (fun _ _ _ ↦ True) rd σ finalBody False
        (fun r ↦ r = [H.claimF, multilinearEval H.fold H.tail]) ∧
      FinalValAt rd σ (finalW H n lvE lsE ptE sqE fsE curE fmsg queries p1 p2 p3) := by
  obtain ⟨hc2, hc6⟩ := levelCount_bounds h16 h32
  have hi : levelCount n - 1 < levelCount n := by omega
  obtain ⟨-, hy1, hy5⟩ := levelVars_last h16 h32
  have hrow := levelTables h16 h32 hi
  obtain ⟨hlo, hhi⟩ := digestOdd_scalars H.root (r0 := (digestOdd H.root).getD 0 0)
    (r1 := (digestOdd H.root).getD 1 0) (r2 := (digestOdd H.root).getD 2 0) rfl
  have hyi : residualVars n - 1 < leanPcsYrCap := by
    have : leanPcsYrCap = 5 := rfl
    omega
  have lLo := load_of_memL hLin hlv (k := 3) (by simp) (v := (rootScalars H.root).1) rfl
  have lHi := load_of_memL hLin hlv (k := 4) (by simp) (v := (rootScalars H.root).2) rfl
  rw [← hlo] at lLo
  rw [← hhi] at lHi
  have hW : (finalW H n lvE lsE ptE sqE fsE curE fmsg queries p1 p2 p3).Ok :=
    { bits := hrow.grind_lt
      yi := hyi
      pair := hrow.pair_lt
      sq := levelSqueezes_lt h16 h32 hi
      q := hrow.queries_lt
      powK := powLane_isInK H.Q
      pow := (grindOk_iff H.nn).mp hok.grind }
  have hM : FinalMem rd (finalW H n lvE lsE ptE sqE fsE curE fmsg queries p1 p2 p3) :=
    { fs := load_of_memL hLin hlv (k := 0) (by simp) rfl
      cur := load_of_memL hLin hlv (k := 1) (by simp) rfl
      claim := load_of_memL hLin hlv (k := 2) (by simp) rfl
      rootLo := lLo
      rootHi := lHi
      sqz := load_of_memL_add hLin hls (k := 0) (by simp) rfl
      grind := load_of_memL_add hLin hls (k := 1) (by simp) rfl
      pair := load_of_memL_add hLin hls (k := 2) (by simp) rfl
      capsel := load_of_memL_add hLin hls (k := 3) (by simp) rfl
      wsel := load_of_memL_add hLin hls (k := 4) (by simp) rfl
      nq := load_of_memL_add hLin hlsq (k := 0) (by simp) rfl
      tabs := winTabs_of_expTab (VerifySub.memL_entry hLin hsq) }
  obtain ⟨hargs, hh⟩ := final_body_complete hlow hW hM
  exact ⟨_, hargs, hh, finalVal_at rd _⟩

end
end LeanVM.Guest.B1.LeanPcs
