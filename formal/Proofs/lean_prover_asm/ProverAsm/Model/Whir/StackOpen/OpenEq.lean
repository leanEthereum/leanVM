module

public import ProverAsm.Model.Whir.StackOpen.SpecWeight

/-!
# The stacked opening is the specification's ring switch and opening

`openBatchMixedWhirStacked_eq`: the Rust's stacked opening, the ring claim and the column and
out-of-domain claims given as the specification hands them over, sends what the specification's
`ringFast` followed by `openingFast` sends, provided its recursive prover, given a basis that
stands for the WHIR-order weight table `W` (`InitialBasis.Represents`), sends what `levelsA` sends
from `W` and the stack table (the recursive prover's model and its equivalence, in
`ProverAsm.Model.Whir.Recursive`, discharge it). The ring switch's target is not sent; the
specification's prover does not track it either.
-/

@[expose] public section

namespace ProverAsm.Model.Whir.StackOpen

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-- **The basis stands for the weight table `W`** (in WHIR order, as `basisTableA`): lanes of
`2^(μ-6)` words, and at lane `l < 2^6` and offset `x` the terms' weight is `W`'s entry
`x·2^6 + l`. -/
def InitialBasis.Represents (B : InitialBasis) (μ : Nat) (W : Array E) : Prop :=
  B.terms.laneVars = μ - 6 ∧ ∀ l < 2 ^ 6, ∀ x < 2 ^ (μ - 6), B.weight l x = W.getD (x * 2 ^ 6 + l) 0

/-- **The opening's basis**: `initial_basis` on the claims `rest` at their blocks with some scales,
and ring weights at `q_keccak`'s block on its point `point`, at least one. -/
def BasisOf (stack : Array K) (μ : Nat) (layout : Layout) (point : List E) (rest : List ClaimDesc)
    (B : InitialBasis) : Prop :=
  ∃ lambdas weights, B = initialBasis stack μ (μ - 6) (rest.map (toPoint μ)) lambdas
      (ringOffset μ layout) weights ∧ lambdas.length = rest.length ∧ weights ≠ [] ∧
    ∀ w ∈ weights, w.point = point

/-! ## Scripts -/

theorem script_bind_assoc {α β γ : Type} (m : Script α) (f : α → Script β) (g : β → Script γ) :
    (m.bind f).bind g = m.bind fun a ↦ (f a).bind g := by
  induction m with
  | ret a => rfl
  | send x k ih => simp only [Script.bind, ih]
  | sample k ih => simp only [Script.bind, ih]
  | grind k ih => simp only [Script.bind, ih]
  | commit w k ih => simp only [Script.bind, ih]
  | query k ih => simp only [Script.bind, ih]

/-- Challenges drawn by `sampleN n` have length `n`. -/
theorem sampleN_bind_congr {β : Type} : ∀ (n : Nat) (f g : List E → Script β),
    (∀ xs, xs.length = n → f xs = g xs) → (Script.sampleN n).bind f = (Script.sampleN n).bind g
  | 0, f, g, h => h [] rfl
  | n + 1, f, g, h => by
    show ((Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)).bind f) =
      ((Script.sampleE.bind fun x ↦ (Script.sampleN n).bind fun xs ↦ .ret (x :: xs)).bind g)
    simp only [script_bind_assoc]
    show Script.sample _ = Script.sample _
    congr 1
    funext x
    simp only [Script.bind]
    exact sampleN_bind_congr n _ _ fun xs hxs ↦ h (x :: xs) (by simp [hxs])

theorem length_powersFrom (acc base : E) : ∀ n, (powersFrom acc base n).length = n
  | 0 => rfl
  | n + 1 => by simp [powersFrom, length_powersFrom _ base n]

/-! ## The ladder's first level -/

/-- **The ladder's first level folds `Whir.initialFold`** at the announced rate. -/
theorem ladder_head (μ R : Nat) (config : List Whir.Level) (h : Whir.ladder μ R = some config) :
    ∃ q rest, config = ⟨Whir.initialFold, R, q⟩ :: rest := by
  unfold Whir.ladder at h
  split_ifs at h with h1
  cases hq : (Whir.queryTable.getD (R - 1) []).getD (μ - Whir.minLogStack) [] with
  | nil => rw [hq] at h; simp [Whir.ladderShape] at h
  | cons q qs =>
    rw [hq] at h
    simp [Whir.ladderShape] at h
    exact ⟨q, _, h.2.symm⟩

/-! ## The opening -/

/-- **The stacked opening is the specification's ring switch and opening.** The ring claim at
`q_keccak`'s block with any slices `sHat`, the column and out-of-domain claims `rest` as point
claims at their blocks, lanes of `2^(μ - 6)` words (`Whir.initialFold`, the ladder's first fold);
`slices` are the ones `ringFast` receives. -/
theorem openBatchMixedWhirStacked_eq (recursive : InitialBasis → E → Script Unit) (μ R : Nat)
    (config : List Whir.Level) (hlad : Whir.ladder μ R = some config) (h6 : 6 ≤ μ)
    (stack : Array K) (layout : Layout) (point slices : List E) (sHat : Array E)
    (hpt : point.length = (layout.placement qkeccak).variableCount)
    (hpv : (layout.placement qkeccak).variableCount ≤ μ)
    (rest : List ClaimDesc) (hrest : ∀ d ∈ rest, Sliced μ d ∧ isRing d = false)
    (hrec : ∀ B tgt W, BasisOf stack μ layout point rest B → W.size = 2 ^ μ → B.Represents μ W →
      recursive B tgt = levelsA μ config W (stackTableA μ stack)) :
    openBatchMixedWhirStacked recursive μ Whir.initialFold stack (rest.map (toPoint μ))
        ⟨ringOffset μ layout, [⟨point, sHat⟩]⟩ =
      (ringFast point slices).bind fun r ↦ openingFast μ R stack (r.claim layout :: rest) := by
  show _ = ((Script.sampleN (2 * ringMapWidth)).bind fun ch ↦ Script.ret _).bind _
  rw [script_bind_assoc]
  unfold openBatchMixedWhirStacked
  apply sampleN_bind_congr
  intro ch hch
  show Script.sample _ = Script.sample _
  congr 1
  funext c
  simp only [Script.bind, RingOut.claim, List.length_cons, List.length_map, hlad]
  show recursive _ _ = levelsA μ config _ _
  apply hrec
  · have hpl : powers c (1 + rest.length) = 1 :: powersFrom (1 * c) c rest.length := by
      rw [Nat.add_comm, powers, powersFrom]
    refine ⟨_, _, rfl, by simp [hpl, length_powersFrom], by simp [hpl], fun w hw ↦ ?_⟩
    simp only [List.length_nil, Nat.zero_add, hpl, List.take_succ_cons, List.take_zero,
      List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, List.map_nil, List.mem_singleton] at hw
    rw [hw]
    rfl
  · unfold basisTableA; split <;> simp
  simp only [List.length_nil, Nat.zero_add, Whir.initialFold]
  rw [show 1 + rest.length = rest.length + 1 by omega]
  generalize hs : powers c (rest.length + 1) = scales
  have hlen : scales.length = rest.length + 1 := by rw [← hs, powers, length_powersFrom]
  obtain ⟨s0, ss, rfl⟩ : ∃ s0 ss, scales = s0 :: ss := by
    cases scales with
    | nil => simp at hlen
    | cons s0 ss => exact ⟨s0, ss, rfl⟩
  have hss : ss.length = rest.length := by simpa using hlen
  refine ⟨rfl, fun l hl x hx ↦ ?_⟩
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
    List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, proveFinishDeferred]
  exact initialBasis_eq_basisTableA stack μ h6 layout _ point ch hch
    ⟨hpt, hpv, by simp [hch, ringMapWidth], by simp [hch, ringMapWidth]⟩ rest hrest s0 ss hss l x hl hx

end ProverAsm.Model.Whir.StackOpen

end
