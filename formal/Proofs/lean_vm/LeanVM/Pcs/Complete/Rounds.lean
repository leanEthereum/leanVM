module

public import LeanVM.Pcs.Complete.Moves
public import LeanVM.Pcs.Weights.Prover
public import LeanVM.Pcs.Zk.Mask
public import LeanVM.Protocol.Verifier.EqKernel
import LeanVM.ToMathlib.Finset
import LeanVM.Prover.Mle
import LeanVM.ToMathlib.List

/-!
# The rounds of a level, honestly

Steps 1 to 3 of ZOOK Construction 11.1 at a level (`sumcheckRounds`): the prover's mask sum, the
batching challenge `ε` and the sumcheck rounds on the lanes and their weights laid out a cell at a
time (`cellMajor`), lowest lane bit first. If the verifier's claim before the rounds is the pairing
of the prover's weights with the lanes, the rounds pass, and they end at the folded weight and the
folded lane, the claim their pairing (`follows_sumcheckRounds`).
-/

@[expose] public section

namespace LeanPcs.Complete

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.Whir.Complete
open LeanVM.Protocol.EndToEnd (boolPoint)
open LeanVM.Prover (Script sumcheckBy prodRound prodFold foldRoundsA)
open LeanPcs.Prover (cellMajor laneMaskWeight roundWeights)
open Finset

@[simp] theorem PcsProgram.pure_eq' {α : Type} (a : α) : (pure a : PcsProgram α) = .ret a := rfl

@[simp] theorem PcsProgram.bind_eq' {α β : Type} (p : PcsProgram α) (f : α → PcsProgram β) :
    p >>= f = p.bind f := rfl

theorem length_eqKernel (point : List E) : (eqKernel point).length = 2 ^ point.length :=
  eqKernel_length point

/-! ## Helpers on pairings and folds -/

theorem dot_eq_sum_zip (a b : List E) : dot a b = (List.zipWith (· * ·) a b).sum := by
  rw [dot, List.foldl_add_eq_add_sum, zero_add]

theorem dot_append {a b c d : List E} (h : a.length = c.length) :
    dot (a ++ b) (c ++ d) = dot a c + dot b d := by
  simp only [dot_eq_sum_zip, List.zipWith_append h, List.sum_append]

theorem dot_replicate_zero (n : Nat) (l : List E) : dot (List.replicate n 0) l = 0 := by
  induction n generalizing l with
  | zero => simp
  | succ n ih => cases l <;> simp [List.replicate_succ, dot_cons, ih]

theorem dot_zipWith_add_mul (epsilon : E) : ∀ (w p l : List E), p.length = w.length →
    l.length = w.length →
    dot (List.zipWith (fun a m ↦ epsilon * a + m) w p) l = epsilon * dot w l + dot p l
  | [], p, l, hp, hl => by
    obtain rfl := List.length_eq_zero_iff.mp hp
    obtain rfl := List.length_eq_zero_iff.mp hl
    simp
  | a :: w, [], l, hp, hl => by simp at hp
  | a :: w, m :: p, [], hp, hl => by simp at hl
  | a :: w, m :: p, x :: l, hp, hl => by
    simp only [List.zipWith_cons_cons, dot_cons]
    rw [dot_zipWith_add_mul epsilon w p l (by simpa using hp) (by simpa using hl)]
    ring

/-- `Σ_{i < L n} f i` by blocks of `n`. -/
theorem sum_range_mul_split (f : Nat → E) (n : Nat) :
    ∀ L, ∑ i ∈ range (L * n), f i = ∑ e ∈ range L, ∑ u ∈ range n, f (u + n * e)
  | 0 => by simp
  | L + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_succ, sum_range_mul_split f n L]
    refine congrArg _ (sum_congr rfl fun u _ ↦ ?_)
    rw [mul_comm]; ring_nf

theorem sum_map_range (n : Nat) (f : Nat → E) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp

/-- The partial evaluation `getD_foldAll`, for a table of `2^|r| M` entries. -/
theorem getD_foldAll_mul : ∀ (r t : List E) (M x : Nat), t.length = 2 ^ r.length * M → x < M →
    (foldAll t r).getD x 0 =
      ∑ j ∈ range (2 ^ r.length), eqEval (boolPoint r.length j) r * t.getD (j + 2 ^ r.length * x) 0
  | [], t, M, x, _, _ => by simp
  | c :: r, t, M, x, h, hx => by
    rw [foldAll_cons]
    have hlen : (foldPairs c t).length = 2 ^ r.length * M := by
      rw [length_foldPairs, h, List.length_cons, pow_succ, mul_comm (2 ^ r.length) 2, mul_assoc,
        Nat.mul_div_cancel_left _ (by norm_num)]
    rw [getD_foldAll_mul r _ M x hlen hx, List.length_cons, pow_succ, mul_comm (2 ^ r.length) 2,
      Finset.sum_range_two_mul]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj' := mem_range.mp hj
    have hlt : j + 2 ^ r.length * x < 2 ^ r.length * M := add_mul_lt hj' hx
    have hmul : 2 ^ r.length * x + 1 ≤ 2 ^ r.length * M := by
      have := Nat.mul_le_mul_left (2 ^ r.length) (Nat.succ_le_of_lt hx); omega
    rw [getD_foldPairs c t _ (by
      rw [h, List.length_cons, pow_succ, mul_comm (2 ^ r.length) 2, mul_assoc]
      generalize 2 ^ r.length * x = a at *; generalize 2 ^ r.length * M = b at *; omega),
      boolPoint_two_mul, boolPoint_two_mul_add_one, eqEval_cons, eqEval_cons]
    have e1 : 2 * (j + 2 ^ r.length * x) = 2 * j + 2 * 2 ^ r.length * x := by ring
    have e2 : 2 * (j + 2 ^ r.length * x) + 1 = 2 * j + 1 + 2 * 2 ^ r.length * x := by ring
    rw [e2, e1]
    linear_combination (-(eqEval (boolPoint r.length j) r *
      t.getD (2 * j + 1 + 2 * 2 ^ r.length * x) 0)) * two_eq_zero_E

/-! ## Tables a cell at a time -/

/-- `2^ℓ` lanes of `L` cells, a cell at a time, have `2^ℓ L` entries. -/
theorem size_cellMajor {lanes : List (List E)} {ℓ L : Nat} (hlen : lanes.length = 2 ^ ℓ)
    (hlane : ∀ lane ∈ lanes, lane.length = L) : (cellMajor lanes).size = 2 ^ ℓ * L := by
  rw [(LeanPcs.Mask.cellMajor_spec ℓ L lanes hlen hlane).1, mul_comm]

/-- **The pairing of two tables a cell at a time** is the sum over the lanes of their pairings. -/
theorem dot_cellMajor {A B : List (List E)} {ℓ L : Nat} (hA : A.length = 2 ^ ℓ)
    (hB : B.length = 2 ^ ℓ) (hAl : ∀ a ∈ A, a.length = L) (hBl : ∀ b ∈ B, b.length = L) :
    dot (cellMajor A).toList (cellMajor B).toList =
      ∑ u ∈ range (2 ^ ℓ), dot (A.getD u []) (B.getD u []) := by
  have hcA := LeanPcs.Mask.cellMajor_spec ℓ L A hA hAl
  have hcB := LeanPcs.Mask.cellMajor_spec ℓ L B hB hBl
  have hn : (cellMajor A).toList.length = L * 2 ^ ℓ := by rw [Array.length_toList, hcA.1]
  have hn' : (cellMajor B).toList.length = L * 2 ^ ℓ := by rw [Array.length_toList, hcB.1]
  rw [Whir.Complete.dot_eq_sum _ _ (hn.trans hn'.symm), hn, sum_range_mul_split, sum_comm]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  have hAu : (A.getD u []).length = L := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hAl _ (List.getElem_mem _)
  have hBu : (B.getD u []).length = L := by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact hBl _ (List.getElem_mem _)
  rw [Whir.Complete.dot_eq_sum _ _ (hAu.trans hBu.symm), hAu]
  refine sum_congr rfl fun e he ↦ ?_
  have hdiv : (u + 2 ^ ℓ * e) / 2 ^ ℓ = e := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos ℓ), Nat.div_eq_of_lt hu', zero_add]
  have hmod : (u + 2 ^ ℓ * e) % 2 ^ ℓ = u := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu']
  rw [← LeanVM.Prover.getD_toList, ← LeanVM.Prover.getD_toList]
  have h1 := congrFun hcA.2 (u + 2 ^ ℓ * e)
  have h2 := congrFun hcB.2 (u + 2 ^ ℓ * e)
  simp only [LeanPcs.Mask.flat, hdiv, hmod] at h1 h2
  rw [h1, h2]

/-- **A table a cell at a time, folded at the `ℓ` lane bits**, is the combination of the lanes with
the coefficients `eq(α, u)`. -/
theorem getD_foldAllA_cellMajor {lanes : List (List E)} {alphas : List E} {L : Nat}
    (hlen : lanes.length = 2 ^ alphas.length) (hlane : ∀ lane ∈ lanes, lane.length = L) {c : Nat}
    (hc : c < L) :
    (foldAllA alphas (cellMajor lanes)).toList.getD c 0 =
      ∑ u ∈ range (2 ^ alphas.length), (eqKernel alphas).getD u 0 * (lanes.getD u []).getD c 0 := by
  have hcm := LeanPcs.Mask.cellMajor_spec alphas.length L lanes hlen hlane
  have hsz : (cellMajor lanes).toList.length = 2 ^ alphas.length * L := by
    rw [Array.length_toList, hcm.1, mul_comm]
  rw [toList_foldAllA, getD_foldAll_mul alphas _ L c hsz hc]
  refine sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_range.mp hu
  have hdiv : (u + 2 ^ alphas.length * c) / 2 ^ alphas.length = c := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hu', zero_add]
  have hmod : (u + 2 ^ alphas.length * c) % 2 ^ alphas.length = u := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu']
  rw [getD_eqKernel _ _ hu', ← LeanVM.Prover.getD_toList]
  have h1 := congrFun hcm.2 (u + 2 ^ alphas.length * c)
  simp only [LeanPcs.Mask.flat, hdiv, hmod] at h1
  rw [h1]

theorem size_foldAllA_cellMajor {lanes : List (List E)} {alphas : List E} {L : Nat}
    (hlen : lanes.length = 2 ^ alphas.length) (hlane : ∀ lane ∈ lanes, lane.length = L) :
    (foldAllA alphas (cellMajor lanes)).size = L :=
  size_foldAllA alphas _ L (size_cellMajor hlen hlane)

/-! ## The weights of the rounds -/

theorem length_laneMaskWeight (level : Level) (hmask : level.MaskOK) (u : Nat) :
    (laneMaskWeight level u).length = level.maskLen := by
  rw [laneMaskWeight, LeanPcs.length_maskWeight _ _ hmask.2]; have := hmask.1; omega

/-- The mask weight of lane `u`, laid over the cells of a lane. -/
theorem length_paddedMaskWeight (level : Level) (hmask : level.MaskOK) (u : Nat) :
    (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
      List.replicate level.auxLen 0).length = level.laneLen := by
  simp only [List.length_append, List.length_replicate, length_laneMaskWeight level hmask]
  simp [Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]; omega

/-- Lane `u` of `roundWeights`. -/
theorem getD_roundWeights_eq (level : Level) (weights : List (List E)) (epsilon : E) (u : Nat) :
    (roundWeights level weights epsilon).getD u [] =
      List.zipWith (fun claimWeight maskEntry ↦ epsilon * claimWeight + maskEntry)
        (weights.getD u [])
        (List.replicate (2 ^ level.mainVars + level.seedLen) 0 ++ laneMaskWeight level u ++
          List.replicate level.auxLen 0) := by
  by_cases hu : u < weights.length
  · simp [roundWeights, List.getD_eq_getElem?_getD, hu]
  · simp [roundWeights, List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hu)]

/-- **A lane of `roundWeights`** has `level.laneLen` cells, given the claim weight does. -/
theorem length_getD_roundWeights' (level : Level) (hmask : level.MaskOK)
    (weights : List (List E)) (epsilon : E) {u : Nat}
    (hw : (weights.getD u []).length = level.laneLen) :
    ((roundWeights level weights epsilon).getD u []).length = level.laneLen := by
  rw [getD_roundWeights_eq, List.length_zipWith, hw, length_paddedMaskWeight level hmask]
  simp

theorem length_of_mem_roundWeights (level : Level) (hmask : level.MaskOK)
    (weights : List (List E)) (epsilon : E) (hw : ∀ w ∈ weights, w.length = level.laneLen)
    {w : List E} (h : w ∈ roundWeights level weights epsilon) : w.length = level.laneLen := by
  unfold roundWeights at h
  obtain ⟨⟨x, u⟩, hx, rfl⟩ := List.mem_map.mp h
  have hxw : x ∈ weights := by
    obtain ⟨-, -, h3⟩ := List.mem_zipIdx hx
    rw [h3]
    exact List.getElem_mem _
  simp only [List.length_zipWith, length_paddedMaskWeight level hmask, hw x hxw, min_self]

/-- **The pairing of a lane with its weight in the rounds**: `ε` times its claim weight, plus its
mask weight against its mask cells, the mask sum's term. -/
theorem dot_roundWeights (level : Level) (weights lanes : List (List E)) (epsilon : E) {u : Nat}
    (hw : (weights.getD u []).length = level.laneLen)
    (hl : (lanes.getD u []).length = level.laneLen) (hmask : level.MaskOK) :
    dot ((roundWeights level weights epsilon).getD u []) (lanes.getD u []) =
      epsilon * dot (weights.getD u []) (lanes.getD u []) +
        dot (laneMaskWeight level u)
          (((lanes.getD u []).drop (2 ^ level.mainVars + level.seedLen)).take level.maskLen) := by
  rw [getD_roundWeights_eq, dot_zipWith_add_mul epsilon _ _ _
    (by rw [length_paddedMaskWeight level hmask, hw]) (by rw [hl, hw])]
  congr 1
  set l := lanes.getD u []
  set ms := 2 ^ level.mainVars + level.seedLen
  have hlm := length_laneMaskWeight level hmask u
  have hlL : ms + level.maskLen + level.auxLen = level.laneLen := by
    simp [ms, Level.laneLen, Level.seedMaskAuxLen, Level.seedMaskLen]; omega
  have hsplit : l = l.take ms ++ ((l.drop ms).take level.maskLen ++ (l.drop ms).drop level.maskLen) := by
    simp
  have h1 : (l.take ms).length = ms := by simp; omega
  have h2 : ((l.drop ms).take level.maskLen).length = level.maskLen := by simp; omega
  conv_lhs => rw [hsplit, List.append_assoc]
  rw [dot_append (by simp [h1]), dot_append (by rw [hlm, h2]), dot_replicate_zero,
    dot_replicate_zero, zero_add, add_zero]

/-! ## The rounds -/

/-- **The rounds of a level follow the verifier's.** For `2^ℓ` lanes and as many claim weights of
a lane's length, where the verifier's claim before the rounds is the pairing of the weights with
the lanes for every `ε`, the prover's mask sum, `ε` and its sumcheck rounds meet the verifier's.
They end at the folded weight and the folded lane at the fold challenges `α`, the verifier at
`eq(α, ·)` and the state after the rounds, its claim their pairing. -/
theorem follows_sumcheckRounds (level : Level) (hmask : level.MaskOK) (lanes : List (List E))
    (weightsOf : E → List (List E)) (stateOf : E → WhirState) (cs : Commits)
    (hlen : lanes.length = 2 ^ level.fold) (hlane : ∀ lane ∈ lanes, lane.length = level.laneLen)
    (hwlen : ∀ ε, (weightsOf ε).length = 2 ^ level.fold)
    (hwlane : ∀ ε, ∀ w ∈ weightsOf ε, w.length = level.laneLen)
    (hclaim : ∀ ε, (stateOf ε).claim =
      ∑ u ∈ range (2 ^ level.fold), dot ((weightsOf ε).getD u []) (lanes.getD u [])) :
    Follows (fun cs' (a : Array E × Array E) (b : List E × WhirState) ↦ cs' = cs ∧
        ∃ ε alphas claim, alphas.length = level.fold ∧
          b = (eqKernel alphas, roundsState level (stateOf ε) ε alphas claim) ∧
          a = (foldAllA alphas (cellMajor (roundWeights level (weightsOf ε) ε)),
            foldAllA alphas (cellMajor lanes)) ∧
          claim = dot a.1.toList a.2.toList)
      (Prover.sumcheckRounds level lanes weightsOf) (sumcheckRounds level stateOf) cs := by
  rw [Prover.sumcheckRounds_eq, sumcheckRounds_eq]
  simp only [Script.sendE, Script.sampleE, foldRoundsA, Script.bind_eq, PcsProgram.bind_eq',
    PcsProgram.pure_eq', Script.bind]
  intro ε
  beta_reduce
  simp only [PcsProgram.lift, PcsProgram.bind]
  have hsizeW : (cellMajor (roundWeights level (weightsOf ε) ε)).size =
      2 ^ level.fold * level.laneLen := by
    exact size_cellMajor (by rw [Prover.length_roundWeights, hwlen])
      fun w hw ↦ length_of_mem_roundWeights level hmask _ _ (hwlane ε) hw
  have hsizeL : (cellMajor lanes).size = 2 ^ level.fold * level.laneLen := size_cellMajor hlen hlane
  have hstart : sumE (lanes.zipIdx.map fun x ↦ dot (laneMaskWeight level x.2)
      (List.take level.maskLen (List.drop (2 ^ level.mainVars + level.seedLen) x.1))) +
        ε * (stateOf ε).claim =
      dot (cellMajor (roundWeights level (weightsOf ε) ε)).toList (cellMajor lanes).toList := by
    have hW : ∀ u < 2 ^ level.fold, (weightsOf ε).getD u [] ∈ weightsOf ε := fun u hu ↦ by
      rw [List.getD_eq_getElem _ _ (by rw [hwlen]; exact hu)]; exact List.getElem_mem _
    have hL : ∀ u < 2 ^ level.fold, lanes.getD u [] ∈ lanes := fun u hu ↦ by
      rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact hu)]; exact List.getElem_mem _
    rw [dot_cellMajor (ℓ := level.fold) (L := level.laneLen)
      (by rw [Prover.length_roundWeights, hwlen]) hlen
      (fun w hw ↦ length_of_mem_roundWeights level hmask _ _ (hwlane ε) hw) hlane]
    rw [sum_congr rfl fun u hu ↦ dot_roundWeights level (weightsOf ε) lanes ε
      (hwlane ε _ (hW u (mem_range.mp hu))) (hlane _ (hL u (mem_range.mp hu))) hmask,
      sum_add_distrib, ← mul_sum, ← hclaim ε, add_comm]
    congr 1
    have hz : lanes.zipIdx.map (fun x ↦ dot (laneMaskWeight level x.2)
        (List.take level.maskLen (List.drop (2 ^ level.mainVars + level.seedLen) x.1))) =
        (List.range (2 ^ level.fold)).map fun u ↦ dot (laneMaskWeight level u)
          (List.take level.maskLen (List.drop (2 ^ level.mainVars + level.seedLen)
            (lanes.getD u []))) := by
      refine List.ext_getElem (by simp [hlen]) fun i h1 h2 ↦ ?_
      have : i < lanes.length := by simpa using h1
      simp [List.getElem?_eq_getElem this]
    rw [hz, sumE_eq, sum_map_range]
  rw [hstart]
  set W := cellMajor (roundWeights level (weightsOf ε) ε)
  set G := cellMajor lanes
  refine Follows.bind (R' := fun cs' (a : List E × (Array E × Array E)) (b : List E × E) ↦
      cs' = cs ∧ a.1 = b.1 ∧ b.1.length = level.fold ∧ a.2 = (foldAllA b.1 W, foldAllA b.1 G) ∧
        b.2 = dot (foldAllA b.1 W).toList (foldAllA b.1 G).toList) (fun cs' a b h ↦ ?_) _ _ _
    (follows_lift (cs' := []) cs (fun a b h ↦ ⟨rfl, h.2⟩) _ _ (noOpen_sumcheck 3 _ _)
      (follows_prodSumcheck [] level.fold level.laneLen W G hsizeW hsizeL))
  obtain ⟨rfl, -, hl, ha, hb⟩ := h
  exact ⟨rfl, ε, b.1, b.2, hl, rfl, ha, by rw [ha]; exact hb⟩

end LeanPcs.Complete

end
