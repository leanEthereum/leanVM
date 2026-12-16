module

public import LeanVM.Pcs.Complete.Switch

/-!
# The base case, honestly

Step 5 of ZOOK Construction 11.1 (`baseCase`) at the last level, after the rounds: the prover sends
`μ* = ⟨W', g⟩`, then `answer = g + γ* F`, grinds, runs the sumcheck of `⟨W', answer⟩` on the main
cells and opens the queried leaves. The sumcheck starts at the verifier's claim (in characteristic
two the aux part cancels), the terminal check holds (WP-W's terminal identity
`mainWeightAt_eq_multilinearEval`), and the completed leaf `P_answer(x) + γ* P_F(x)` is `P_g(x)`,
the three words the committed leaf ends with (`follows_baseCase`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Complete
open LeanVM.Prover (Script)
open Finset

/-- The three words of an element of `E`, its limbs. -/
def limbs (v : E) : List K := [v.c0, v.c1, v.c2]

/-- The pairing of two lists of `n` entries is the sum of their products. -/
theorem dot_eq_sum {a b : List E} {n : Nat} (ha : a.length = n) (hb : b.length = n) :
    dot a b = ∑ c ∈ range n, a.getD c 0 * b.getD c 0 := by
  subst ha
  exact Whir.Complete.dot_eq_sum a b (hb.symm ▸ rfl)

theorem getD_zipWith_add_mul {g F : List E} {n : Nat} (hg : g.length = n) (hF : F.length = n)
    (gamma : E) {c : Nat} (hc : c < n) :
    (List.zipWith (fun m x ↦ m + gamma * x) g F).getD c 0 = g.getD c 0 + gamma * F.getD c 0 := by
  have h1 : c < g.length := by omega
  have h2 : c < F.length := by omega
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2]

/-- **The lane polynomial is linear**: of `g + γ F`, cell by cell, it is `P_g + γ P_F`. -/
theorem lanePoly_add_mul (level : Level) {g F : List E} (hg : g.length = level.laneLen)
    (hF : F.length = level.laneLen) (gamma : E) (x : Nat) :
    lanePoly level (List.zipWith (fun m c ↦ m + gamma * c) g F) x =
      lanePoly level g x + gamma * lanePoly level F x := by
  have hL : (List.zipWith (fun m c ↦ m + gamma * c) g F).length = level.laneLen := by
    simp [hg, hF]
  have hw : level.laneLen ≤ 2 ^ (subspaceAtLeaf level x).length := by
    rw [level.length_subspaceAtLeaf]; exact level.laneLen_le
  unfold lanePoly
  rw [novelEval_toCoefficientOrder level _ _ hL hw, novelEval_toCoefficientOrder level _ _ hg hw,
    novelEval_toCoefficientOrder level _ _ hF hw, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c hc ↦ ?_
  rw [getD_zipWith_add_mul hg hF gamma (mem_range.mp hc)]
  ring

/-- Two tables of `2^n` entries folded at all `n` coordinates pair to the product of their
multilinear extensions there. -/
theorem dot_foldAllA_full {t u : Array E} {rs : List E} (ht : t.size = 2 ^ rs.length)
    (hu : u.size = 2 ^ rs.length) :
    dot (foldAllA rs t).toList (foldAllA rs u).toList =
      multilinearEval t.toList rs * multilinearEval u.toList rs :=
  dot_foldAllA rs t u ht hu

/-- **The base case follows the verifier's.** From a state after the rounds of the last level, the
folded weight its weight on `F`, the folded lane `F` the combination of the lanes at the fold
challenges, the claim their pairing, a mask lane `g` of a lane's length, and the level's commitment
holding at each leaf the lanes' polynomials, then `P_g`: the prover's base case meets the
verifier's. -/
theorem follows_baseCase {n : Nat} {level : Level} (hq : 1 ≤ level.queries) (index : Nat)
    (hidx : index ≠ 0) {s : WhirState} (hs : s.After n level) {alphas : List E}
    (halphas : alphas.length = level.fold) (lanes : List (List E))
    (hlen : lanes.length = 2 ^ level.fold) (hlane : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (W' F : Array E) (hW' : W'.toList = (List.range level.laneLen).map (s.denoteFolded level))
    (hF : F.size = level.laneLen)
    (hFfold : ∀ c < level.laneLen, F.toList.getD c 0 =
      ∑ u ∈ range (2 ^ level.fold), (eqKernel alphas).getD u 0 * (lanes.getD u []).getD c 0)
    (hclaim : s.claim = ∑ c ∈ range level.laneLen, s.denoteFolded level c * F.toList.getD c 0)
    (g : List E) (hg : g.length = level.laneLen) (cs : Commits) {rowLen : Nat} {Wl : Word}
    (hcs : cs[index]? = some (level.logDomain, rowLen, rowLen, Wl))
    (hleaf : ∀ x < 2 ^ level.logDomain, rowLen ≤ (Wl x).length ∧
      leafLanes index ((Wl x).take rowLen) = lanes.map (lanePoly level · x) ∧
      (Wl x).drop rowLen = limbs (lanePoly level g x)) :
    Follows (fun _ _ _ ↦ True) (Prover.baseCase level (W', F) g)
      (baseCase index level (eqKernel alphas) s) cs := by
  simp only [Prover.baseCase, baseCase, Script.bind_eq, PcsProgram.bind_eq',
    PcsProgram.pure_eq', Script.bind, PcsProgram.liftM_eq, PcsProgram.lift, PcsProgram.bind,
    Script.sendE, VerifierProgram.readScalar, Follows]
  simp only [Script.sampleE, VerifierProgram.sampleChallenge, PcsProgram.lift, Script.bind,
    PcsProgram.bind, Follows]
  intro gamma
  set answer := List.zipWith (fun maskCell cell ↦ maskCell + gamma * cell) g F.toList
  have hFlen : F.toList.length = level.laneLen := by simp [hF]
  have hans : answer.length = level.laneLen := by simp [answer, hg, hFlen]
  rw [← hans]
  refine Follows.bind (R' := fun cs' (_ : Unit) (b : List E) ↦ cs' = cs ∧ b = answer)
    (fun cs2 _ b h ↦ ?_) _ _ _
    (follows_lift (cs' := []) cs (fun a b h ↦ ⟨rfl, h.2⟩) _ _ (noOpen_readScalars _)
      (Whir.Complete.Follows.sendList_readN [] answer))
  obtain ⟨hcs2, rfl⟩ := h
  rw [hcs2]
  simp only [Script.grindBits, VerifierProgram.grindProofOfWork, Whir.queryGrindingBits,
    OfNat.ofNat_ne_zero, ↓reduceIte, PcsProgram.lift, Script.bind, PcsProgram.bind, Follows]
  refine ⟨sampleQueries_bind_eq_sample _ _ hq _, ?_⟩
  refine Follows.bind (R' := fun cs' (a b : List Nat) ↦ cs' = cs ∧ a = b ∧
      ∀ q ∈ b, q < 2 ^ level.logDomain) (fun cs2 queries b h ↦ ?_) _ _ _
    (follows_lift (cs' := []) cs (fun a b h ↦ ⟨rfl, h.2⟩) _ _ (noOpen_sampleQueriesAux _ _ _)
      (follows_sampleQueries _ _ []))
  obtain ⟨hcs2, rfl, hqs⟩ := h
  rw [hcs2]
  set main := 2 ^ level.mainVars
  have hmain : main < level.laneLen := Level.two_pow_mainVars_lt_laneLen level
  set Wm := W'.extract 0 main
  set Am := (answer.take main).toArray
  have hW'size : W'.size = level.laneLen := by
    rw [← Array.length_toList, hW', List.length_map, List.length_range]
  have hWm : Wm.toList = (List.range main).map (s.denoteFolded level) := by
    simp only [Wm, Array.toList_extract, hW', List.extract_eq_take_drop, List.drop_zero,
      ← List.map_take, List.take_range, Nat.sub_zero, Nat.min_eq_left hmain.le]
  have hAm : Am.toList = answer.take main := by simp [Am]
  have hWmsize : Wm.size = 2 ^ level.mainVars * 1 := by
    rw [mul_one, ← Array.length_toList, hWm, List.length_map, List.length_range]
  have hAmsize : Am.size = 2 ^ level.mainVars * 1 := by
    rw [mul_one, ← Array.length_toList, hAm, List.length_take, hans, Nat.min_eq_left hmain.le]
  have hstart : dot W'.toList g + gamma * s.claim + dot s.auxWeight (answer.drop main) =
      dot Wm.toList Am.toList := by
    have hc : ∀ c < level.laneLen, answer.getD c 0 = g.getD c 0 + gamma * F.toList.getD c 0 :=
      fun c hc ↦ getD_zipWith_add_mul hg hFlen gamma hc
    have hsum : dot W'.toList g + gamma * s.claim =
        ∑ c ∈ range level.laneLen, s.denoteFolded level c * answer.getD c 0 := by
      rw [dot_eq_sum (n := level.laneLen) (by rw [Array.length_toList, hW'size]) hg, hclaim,
        mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun c hc' ↦ ?_
      have hc'' := mem_range.mp hc'
      rw [hc c hc'', hW']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc'']
      simp only [Option.map_some, Option.getD_some]
      ring
    rw [hsum, sum_denoteFolded_mul hs hans, add_assoc, CharTwo.add_self_eq_zero, add_zero, hWm,
      hAm]
  rw [hstart]
  simp only [LeanVM.Prover.foldRoundsA, Script.bind_assoc, Script.bind]
  refine Follows.bind (R' := fun cs' (a : List E × (Array E × Array E)) (b : List E × E) ↦
      cs' = cs ∧ a.1 = b.1 ∧ b.1.length = level.mainVars ∧
        a.2 = (foldAllA b.1 Wm, foldAllA b.1 Am) ∧
        b.2 = dot (foldAllA b.1 Wm).toList (foldAllA b.1 Am).toList) (fun cs2 a b h ↦ ?_) _ _ _
    (follows_lift (cs' := []) cs (fun a b h ↦ ⟨rfl, h.2⟩) _ _ (noOpen_sumcheck 3 _ _)
      (follows_prodSumcheck [] level.mainVars 1 Wm Am hWmsize hAmsize))
  obtain ⟨hcs2, -, htail, -, hclaim2⟩ := h
  rw [hcs2]
  have hreq : List.foldl (fun weight glued ↦ weight + glued.scalar *
        glued.weightAt (List.drop glued.foldStart (s.alphas ++ b.1))) 0 s.glued *
      multilinearEval (List.take main answer) b.1 = b.2 := by
    rw [foldl_glued_eq_mainWeightAt, mainWeightAt_eq_multilinearEval hs htail, hclaim2,
      dot_foldAllA_full (by rw [hWmsize, mul_one, htail]) (by rw [hAmsize, mul_one, htail]),
      hWm, hAm]
  simp only [VerifierProgram.require, hreq, ↓reduceIte, PcsProgram.lift, PcsProgram.bind,
    PcsProgram.queryOpenings]
  change Follows _ (Script.query fun _ ↦ Script.ret ()) _ _
  simp only [Follows]
  refine ⟨_, hcs, fun q hq ↦ ⟨hqs q hq, (hleaf q (hqs q hq)).1, ?_⟩, trivial⟩
  obtain ⟨hl1, hl2, hl3⟩ := hleaf q (hqs q hq)
  have hP : dot (eqKernel alphas) (extRow ((Wl q).take rowLen)) = lanePoly level F.toList q := by
    simp only [leafLanes, hidx, ↓reduceIte] at hl2
    rw [hl2]
    exact dot_novelEval_toCoefficientOrder level _ lanes F.toList _ hlane hFlen
      (by rw [length_eqKernel, halphas, hlen]) (fun c hc ↦ by rw [hlen]; exact hFfold c hc)
  have hgx : novelEval (toCoefficientOrder level answer) (subspaceAtLeaf level q) +
      gamma * dot (eqKernel alphas) (extRow ((Wl q).take rowLen)) = lanePoly level g q := by
    rw [hP, show novelEval (toCoefficientOrder level answer) (subspaceAtLeaf level q) =
      lanePoly level answer q from rfl, lanePoly_add_mul level hg hFlen, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  rw [Nat.sub_self, List.replicate_zero, List.nil_append, hgx]
  show _ = Wl q
  conv_rhs => rw [← List.take_append_drop rowLen (Wl q), hl3]
  rfl

end LeanPcs.Complete

end
