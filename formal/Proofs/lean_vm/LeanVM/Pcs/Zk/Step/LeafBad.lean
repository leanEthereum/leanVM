module

public import LeanVM.Pcs.Zk.Step.LeafHiding
public import LeanVM.Pcs.Zk.Step.EverBad
public import LeanVM.Pcs.Zk.Step.M1Le

/-!
# A leaf of a planted tree stops being hidden rarely

`leafBad_le_proved : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (leafBadError Q)`: in the run of the
honest table's strategy in the environment, after the choice of a distinguisher of at most `Q`
calls, the history turns bad for a leaf (`LeafBad`) with probability at most `leafBadError Q`.

The distinguisher is replaced by one whose point always hides the data, which turns the history
bad at least as often (`turnsLeafBadPlain_le_hiding`). Its histories answer each `announce` by a
point and open the matrix `0` at leaves only (`hiding_run_ok`), so one that turns bad has a
mismatch or an opening all of whose completions leave a leaf not hidden (`everBad_leafBad`). The
run is compared with the ideal opening (`run_le_ideal`), which leaves a leaf not hidden with
probability at most `goodError + leafError` (`idealOpening_leafOpen_le`).
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open Rpm.Free (Trace)
open scoped ENNReal

/-! ## The error terms -/

/-- The freshness term is within a quarter of the room of `leafBadError`, beside the calls. -/
theorem freshError_le_quarter (Q : Nat) : freshError Q ≤ ((Q : ℝ) + 2 ^ 80) / 2 ^ 191 := by
  unfold freshError
  have h : (20 : ℝ) / 2 ^ 128 = 20 * 2 ^ 63 / 2 ^ 191 := by norm_num
  rw [h, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [show (2 : ℝ) ^ 40 + 20 * 2 ^ 63 ≤ 2 ^ 80 by norm_num]

/-- The term of the proofs of work is within a quarter of the room of `leafBadError`. -/
theorem grindError_le_quarter : grindError ≤ 2 ^ 80 / 2 ^ 191 := by
  unfold grindError
  norm_num

/-- The term of the good challenges is within a quarter of the room of `leafBadError`. -/
theorem goodError_le_quarter : goodError ≤ 2 ^ 80 / 2 ^ 191 := by
  unfold goodError
  norm_num

/-- The leaves' term is within a quarter of the room of `leafBadError`. -/
theorem leafError_le_quarter : leafError ≤ 2 ^ 80 / 2 ^ 191 := by
  unfold leafError
  norm_num

/-- The terms of the bound are within `leafBadError Q`. -/
theorem leafTerms_le (Q : Nat) :
    goodError + leafError + freshError Q + grindError ≤ ((leafBadError Q : ℚ) : ℝ) := by
  have e : ((leafBadError Q : ℚ) : ℝ) =
      ((Q : ℝ) + 2 ^ 80) / 2 ^ 191 + 2 ^ 80 / 2 ^ 191 + 2 ^ 80 / 2 ^ 191 + 2 ^ 80 / 2 ^ 191 := by
    simp only [leafBadError]
    push_cast
    ring
  rw [e]
  linarith [freshError_le_quarter Q, grindError_le_quarter, goodError_le_quarter,
    leafError_le_quarter]

/-! ## The bound -/

/-- **The history of the run of a hiding choice that turns bad for a leaf** has a mismatch or an
opening all of whose completions leave a leaf not hidden, from each state. -/
theorem turnsLeafBadPlain_hiding_le (c : ZeroKnowledgeChoice × (RomSim × RomCache)) :
    Pr{let b ← turnsLeafBadPlain (hidingChoice c.1, c.2)}[b] ≤
      Pr{let b ← runHas realPick (fun choice τ g ↦
        Mismatch choice.data τ ∨ Opened (LeafOpen choice.n choice.logInvRate) τ ∨
          g.driver.failed = true) (hidingChoice c.1, c.2)}[b] := by
  rw [turnsLeafBadPlain_hiding]
  unfold runHas
  by_cases hvalid : ZkValid c.1.n c.1.logInvRate
  · simp only [hvalid, ↓reduceIte]
    refine prEvent_bind_mono _ _ _ fun masks ↦ ?_
    refine prEvent_mono_of_support _ _ _ fun y hy h ↦ ?_
    obtain ⟨hann, hrows⟩ := hiding_run_ok c.1 hvalid _ c.2 y hy
    rcases everBad_leafBad (follows_of_mem_support_runTrace _ _ _ y hy) hann hrows h with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · simp only [hvalid, ↓reduceIte]
    exact le_rfl

/-- **A leaf of a planted tree stops being hidden rarely** (`LeafBadPlainLe` at
`leafBadError`). -/
theorem leafBad_le_proved : LeafBadPlainLe fun Q ↦ ENNReal.ofReal (leafBadError Q) := by
  intro distinguisher Q hD
  have hideal := run_le_ideal (hidingDistinguisher_callsAtMost hD) LeafOpen
    (ENNReal.ofReal (goodError + leafError))
    fun n logInvRate hvalid choose hchoose queries hqueries ↦
      idealOpening_leafOpen_le hvalid choose hchoose queries hqueries
  rw [choiceRun_hiding, bind_assoc] at hideal
  simp only [pure_bind] at hideal
  refine ((prEvent_bind_mono _ _ _ fun c ↦
    (turnsLeafBadPlain_le_hiding c).trans (turnsLeafBadPlain_hiding_le c)).trans hideal).trans ?_
  have h0 : (0 : ℝ) ≤ goodError + leafError := by unfold goodError leafError; positivity
  have h1 : (0 : ℝ) ≤ freshError Q := by unfold freshError; positivity
  have h2 : (0 : ℝ) ≤ grindError := by unfold grindError; positivity
  rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (add_nonneg h0 h1) h2]
  exact ENNReal.ofReal_le_ofReal (leafTerms_le Q)

end LeanPcs.Zk

end
