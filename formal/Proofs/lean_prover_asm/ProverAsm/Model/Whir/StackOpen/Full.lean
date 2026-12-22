module

public import ProverAsm.Model.Whir.StackOpen.OpenEq
public import ProverAsm.Model.Whir.StackOpen.LiftEq
public import ProverAsm.Model.Whir.StackOpen.Project
public import ProverAsm.Model.Whir.Induce.LanesSpec

/-!
# The stacked opening with its recursive prover is the specification's

`recursiveOf`: `recursive_prover_with_prepared_basis` on a basis, level 0's rounds on the lanes
(`ProverAsm.Model.Whir.Induce`) of the stack's projections onto the basis's terms and the lift of
its last row, then the recursive prover's levels (`ProverAsm.Model.Whir.Recursive`). The state
carries the specification's tables beside the lanes, a ghost the prover's moves do not read.

`recursiveOf_eq`: on the opening's basis, it sends what `levelsA` sends from the weight table the
basis stands for. `stackedOpening_eq`: the stacked opening, with it, sends what `ringFast` followed
by `openingFast` sends. Both take the projection's meaning (`ProjectSpec`) as a hypothesis.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier Finset

/-- **What `Terms::project` computes**: row `l` of the stack's lanes, term `t`, is
`Σ_x lane(l, x)·K_t(x)`. -/
def ProjectSpec (T : Terms) (threads : Nat) (stack : Array K) : Prop :=
  (T.project threads stack).size = stack.size / 2 ^ T.laneVars * T.nTerms ∧
  ∀ l < stack.size / 2 ^ T.laneVars, ∀ t < T.nTerms,
    (T.project threads stack).getD (l * T.nTerms + t) 0 =
      sumRange (2 ^ T.laneVars) fun x ↦ ofK (stack.getD (l * 2 ^ T.laneVars + x) 0) * T.kernel t x

/-- The weight table a basis stands for, in WHIR order. -/
def InitialBasis.table (B : InitialBasis) (μ : Nat) : Array E :=
  Array.ofFn (n := 2 ^ μ) fun i ↦ B.weight (i.val % 2 ^ 6) (i.val / 2 ^ 6)

/-- **`recursive_prover_with_prepared_basis`** on the basis `B`: `LaneRounds::new` projects the
stack onto its terms, level 0's rounds run on the lanes, `finish` lifts the last row, then the
levels. The state's second component is the specification's tables, a ghost. -/
def recursiveOf (config : List Whir.Level) (μ threads nLanes : Nat) (chunkOf : Nat → Nat)
    (stack : Array K) (B : InitialBasis) (target : E) : Script Unit :=
  Recursive.recursiveProver config μ (Induce.lanesOf B.terms.lift)
    (Induce.LaneRounds.new stack (2 ^ B.terms.laneVars) B.terms.nTerms B.a
      (B.terms.project threads stack), (B.table μ, stackTableA μ stack)) target nLanes chunkOf

theorem ofK_zero' : ofK 0 = 0 := by rw [ofK_def, E.zero_def]

/-- The stack table is the stack's `nL` lanes, zero past them. -/
theorem stackTableA_lanes (μ lv nL : Nat) (stack : Array K) (hlv : lv = μ - 6) (h6 : 6 ≤ μ)
    (hs : stack.size = nL * 2 ^ lv) (x l : Nat) (hx : x < 2 ^ lv) (hl : l < 2 ^ 6) :
    (stackTableA μ stack).getD (x * 2 ^ 6 + l) 0 =
      if l < nL then ofK (stack.getD (l * 2 ^ lv + x) 0) else 0 := by
  have hidx : x * 2 ^ 6 + l < 2 ^ μ := by
    have := lt_stack lv 6 x l hx hl
    rwa [hlv, Nat.sub_add_cancel h6] at this
  have hq : (x * 2 ^ 6 + l) / 2 ^ 6 = x := by omega
  have hr : (x * 2 ^ 6 + l) % 2 ^ 6 = l := by omega
  simp only [stackTableA, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hidx, dite_true,
    Option.getD_some, hq, hr, ← hlv]
  rw [show x + 2 ^ lv * l = l * 2 ^ lv + x by ring]
  split_ifs with h
  · rfl
  · rw [← Array.getD_eq_getD_getElem?, getD_of_size_le' stack _ (by
      rw [hs]; have := Nat.mul_le_mul_right (2 ^ lv) (Nat.le_of_not_lt h); omega), ofK_zero']
where
  getD_of_size_le' (a : Array K) (p : Nat) (h : a.size ≤ p) : a.getD p 0 = 0 := by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none h]

/-- **The recursive prover on the opening's basis is the specification's levels** from the weight
table the basis stands for. -/
theorem recursiveOf_eq (config : List Whir.Level) (μ R threads nLanes : Nat) (chunkOf : Nat → Nat)
    (hlad : Whir.ladder μ R = some config) (h6 : 6 ≤ μ) (stack : Array K) (nL : Nat)
    (hs : stack.size = nL * 2 ^ (μ - 6)) (hnL : nL ≤ 2 ^ 6) (layout : Layout) (point : List E)
    (hpt : point.length = (layout.placement qkeccak).variableCount) (rest : List ClaimDesc)
    (B : InitialBasis) (hB : BasisOf stack μ layout point rest B)
    (hproj : ProjectSpec B.terms threads stack) (W : Array E) (hW : W.size = 2 ^ μ)
    (hR : B.Represents μ W) (target : E) :
    recursiveOf config μ threads nLanes chunkOf stack B target =
      levelsA μ config W (stackTableA μ stack) := by
  obtain ⟨lambdas, weights, hBeq, hlam, hne, hpts⟩ := hB
  have hlam' : lambdas.length = (rest.map (toPoint μ)).length := by simp [hlam]
  obtain ⟨hlv, hnT, -⟩ := initialBasis_shape stack μ (μ - 6) (rest.map (toPoint μ)) lambdas
    (ringOffset μ layout) weights (Nat.sub_le _ _) hlam'
  rw [← hBeq] at hlv hnT
  have hal : ∀ w ∈ weights, 2 ^ w.point.length ∣ ringOffset μ layout := by
    intro w hw
    rw [hpts w hw, hpt]
    exact blockOff_dvd _ _ _
  have hlift := lift_getD stack μ (μ - 6) (rest.map (toPoint μ)) lambdas (ringOffset μ layout) weights
    (Nat.sub_le _ _) hlam' hal
  rw [← hBeq] at hlift
  set lv := B.terms.laneVars with hlvdef
  set nT := B.terms.nTerms
  have hnTpos : 0 < nT := by
    rw [hnT]
    have : 0 < weights.length := List.length_pos_of_ne_nil hne
    unfold degreeE; omega
  have hsz : stack.size / 2 ^ lv = nL := by
    rw [hs, hlv, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have c : Induce.LaneCtx 6 lv nT B.terms.kernel stack nL (stackTableA μ stack) B.terms.lift :=
    { hT := hnTpos
      stackSize := by rw [hs, hlv]
      nLle := hnL
      liftSize := fun a ↦ by rw [(hlift a).1, hlv]
      lift := fun a x hx ↦ (hlift a).2 x (by rw [← hlv]; exact hx)
      p0 := fun x hx l hl ↦ stackTableA_lanes μ lv nL stack hlv h6 (by rw [hs, hlv]) x l hx hl }
  have hpow : 2 ^ μ = 2 ^ 6 * 2 ^ lv := by rw [← pow_add, hlv]; congr 1; omega
  have htab : B.table μ = W := by
    apply Induce.array_ext_getD _ _ (by simp [InitialBasis.table, hW])
    intro i hi
    have hi' : i < 2 ^ μ := by simpa [InitialBasis.table] using hi
    have hx : i / 2 ^ 6 < 2 ^ (μ - 6) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, Nat.sub_add_cancel h6]; exact hi'
    have := hR.2 (i % 2 ^ 6) (Nat.mod_lt _ (Nat.two_pow_pos _)) (i / 2 ^ 6) hx
    rw [Nat.div_add_mod'] at this
    simp only [InitialBasis.table, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi', dite_true,
      Option.getD_some]
    rw [← Array.getD_eq_getD_getElem?, ← this]
  have hst : (stackTableA μ stack).size = 2 ^ μ := by simp [stackTableA]
  have hinv : Induce.lanesInv 6 lv nT B.terms.kernel stack (stackTableA μ stack)
      (Induce.LaneRounds.new stack (2 ^ lv) nT B.a (B.terms.project threads stack),
        (B.table μ, stackTableA μ stack)) := by
    refine ⟨0, nL, Nat.zero_le _, ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp only [Induce.LaneRounds.new, Nat.sub_zero]
      have := (initialBasis_shape stack μ (μ - 6) (rest.map (toPoint μ)) lambdas
        (ringOffset μ layout) weights (Nat.sub_le _ _) hlam').2.2
      rw [← hBeq, ← hnT, show μ - (μ - 6) = 6 by omega] at this
      exact this
    · simp only [Induce.LaneRounds.new]; rw [hproj.1, hsz]
    · simpa using hnL
    · show (B.table μ).size = 2 ^ (6 - 0) * 2 ^ lv
      rw [Nat.sub_zero, ← hpow]; simp only [InitialBasis.table, Array.size_ofFn]
    · show (stackTableA μ stack).size = 2 ^ (6 - 0) * 2 ^ lv
      rw [hst, Nat.sub_zero, hpow]
    · intro x hx l hl
      simp only [Nat.sub_zero] at hl ⊢
      have hidx : x * 2 ^ 6 + l < 2 ^ μ := by
        rw [hpow, Nat.mul_comm (2 ^ 6)]; have := lt_stack lv 6 x l hx hl; rwa [pow_add] at this
      have hq : (x * 2 ^ 6 + l) / 2 ^ 6 = x := by omega
      have hr : (x * 2 ^ 6 + l) % 2 ^ 6 = l := by omega
      simp only [InitialBasis.table, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hidx, dite_true,
        Option.getD_some, hq, hr]
      rw [InitialBasis.weight, Induce.sumRange_eq]
      simp only [Induce.LaneRounds.new, Array.getD_eq_getD_getElem?]
      rfl
    · intro l hl t ht
      simp only [Nat.sub_zero] at hl ⊢
      show (B.terms.project threads stack).getD _ 0 = _
      by_cases hlL : l < nL
      · rw [hproj.2 l (by rw [hsz]; exact hlL) t ht, Induce.sumRange_eq]
        exact sum_congr rfl fun x hx ↦ by rw [c.p0 x (mem_range.mp hx) l hl, ite_eq_left hlL]
      · have hps : (B.terms.project threads stack).size = nL * nT := by rw [hproj.1, hsz]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by
          rw [hps]; have := Nat.mul_le_mul_right nT (Nat.le_of_not_lt hlL); omega)]
        exact (sum_eq_zero fun x hx ↦ by
          rw [c.p0 x (mem_range.mp hx) l hl, ite_eq_right hlL, zero_mul]).symm
    · intro x hx l hl hle
      simp only [Nat.sub_zero] at hl ⊢
      rw [c.p0 x hx l hl, ite_eq_right (by omega)]
    · intro x hx l hl
      simp only [Nat.sub_zero, pow_zero, Nat.mul_one] at hl ⊢
      simp [eqTable, Induce.LaneRounds.new]
  obtain ⟨q, rest', hcfg⟩ := ladder_head μ R config hlad
  unfold recursiveOf
  rw [Recursive.recursiveProver_eq config μ (Induce.lanesOf B.terms.lift) (fun st ↦ st.2)
    (Induce.lanesInv 6 lv nT B.terms.kernel stack (stackTableA μ stack)) lv
    (Induce.lanesSpec 6 lv nT B.terms.kernel stack nL (stackTableA μ stack) B.terms.lift c) _ hinv
    (by intro l hl; rw [hcfg] at hl; simp at hl; rw [← hl]; simp [Whir.initialFold, hlv]; omega)
    target nLanes chunkOf (by simp [InitialBasis.table]) hst
    (Recursive.fits_of_ladder μ R config hlad), htab]

/-- **The stacked opening is the specification's ring switch and opening**, its recursive prover
`recursive_prover_with_prepared_basis` (`recursiveOf`), given the projection's meaning on the
opening's bases. -/
theorem stackedOpening_eq (config : List Whir.Level) (μ R threads nLanes : Nat) (chunkOf : Nat → Nat)
    (hlad : Whir.ladder μ R = some config) (h6 : 6 ≤ μ) (stack : Array K) (nL : Nat)
    (hs : stack.size = nL * 2 ^ (μ - 6)) (hnL : nL ≤ 2 ^ 6) (layout : Layout)
    (point slices : List E) (sHat : Array E)
    (hpt : point.length = (layout.placement qkeccak).variableCount)
    (hpv : (layout.placement qkeccak).variableCount ≤ μ)
    (rest : List ClaimDesc) (hrest : ∀ d ∈ rest, Sliced μ d ∧ isRing d = false)
    (hproj : ∀ B, BasisOf stack μ layout point rest B → ProjectSpec B.terms threads stack) :
    openBatchMixedWhirStacked (recursiveOf config μ threads nLanes chunkOf stack) μ Whir.initialFold
        stack (rest.map (toPoint μ)) ⟨ringOffset μ layout, [⟨point, sHat⟩]⟩ =
      (ringFast point slices).bind fun r ↦ openingFast μ R stack (r.claim layout :: rest) :=
  openBatchMixedWhirStacked_eq _ μ R config hlad h6 stack layout point slices sHat hpt hpv rest hrest
    fun B tgt W hB hW hR ↦ recursiveOf_eq config μ R threads nLanes chunkOf hlad h6 stack nL hs hnL
      layout point hpt rest B hB (hproj B hB) W hW hR tgt

end ProverAsm.Model.Whir.StackOpen

end
