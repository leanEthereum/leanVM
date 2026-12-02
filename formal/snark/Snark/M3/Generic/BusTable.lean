/-
  Snark.M3.Generic.BusTable

  The generic wire's bus phase followed by its table sumcheck, specified from the commitment's
  invalid state to the table seam on the wire.
-/

module

public import Snark.M3.Generic.TablePhase

/-!
# The bus phase and the table sumcheck

`busTableSpec` composes `busThenSpec` with `tablePhaseSpec` for `(wire W lay).bind (tablePhase W lay)`, from the commitment's invalid state (`Seam.commit` on the candidates) to the table seam on the wire (`TablePost`). It needs the boundary hook's specification (`HookSpec`) and the table phase's identities (`TableFid`) at every read of the right shape.
-/

namespace Snark.M3.Generic

open Common.Parameters Common.Transcript Iop Snark.Piop Snark.Gadgets Common.Grinding
open scoped NNReal ENNReal

@[expose] public section

/-- An entry error whose discount by a grind of `b` bits is within `εmax` is within it at
`b = 0`. -/
theorem grindEntry_le_of_discount {εmax : ℝ≥0∞} {b : ℕ} {X : ℝ≥0∞}
    (h : (2 : ℝ≥0∞)⁻¹ ^ b * X ≤ εmax) : (if b = 0 then X else 0) ≤ εmax := by
  split_ifs with hb
  · simpa [hb] using h
  · exact zero_le

variable {Lay : Type} (W : Wire Lay) (I : OracleInstance) (hI : Bus.Conditions I)
  (F : HookFid W I) (cands : List Ev → Option (Set (∀ i, TheOracle I i))) (input : I.Stmt)
  (lay : Lay) {εmax : ℝ≥0∞}

open Classical in
/-- **The bus phase, then the table sumcheck**: from the commitment's invalid state to the table
seam on the wire. The side conditions are the bus phase's (`busThenSpec`: the fingerprint
challenges' discounted error `hab`, the GKR's, the hook's specification) and the table phase's
(`tablePhaseSpec`: `ξ`'s discounted error `hxi`, the rounds' `he3`). -/
noncomputable def busTableSpec (claimOf : Snark.ColumnClaim I → W.V.Claim)
    (hw : 2 ^ W.slotBits = I.w) (hook : HookSpec W I hI F cands input lay εmax)
    (fid : ∀ w : BusWit W, w.point.length = I.μBus → w.values.length = 3 →
      F.Good lay w.alphas w.point w.hook → w.alphas.length = 2 ^ W.slotBits →
      TableFid W I hI F input lay claimOf w) (hd : I.d ≤ 2)
    {L₀ : ℕ} (hs : CandsStable cands) (hb : CandsBounded cands L₀) (hμ : I.μBus ≠ 0)
    (hdepth : (W.V.busLayout (W.frameworkLogRows lay) (W.push lay)).depth = I.μBus)
    (hlt : abError I L₀ < 1)
    (hab : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (2 ^ I.μBus) * (abError I L₀ + 0) ≤ εmax)
    (he4 : roundError L₀ 4 ≤ εmax)
    (hT : interpEntry L₀ 2 (lambdaError 3 L₀) ≤ εmax) (hlam : lambdaError 3 L₀ + 0 ≤ εmax)
    {T : ℝ≥0∞} (he3 : roundError L₀ 3 ≤ εmax) (hTf : T ≤ εmax)
    (hxi : (2 : ℝ≥0∞)⁻¹ ^ xiGrindBits W * (xiError I L₀ +
      sumcheckEntry (List.replicate ((W.tableLogHeights lay).foldl max 0) none) T) ≤ εmax) :
    Spec ((wire W lay).bind (tablePhase W lay)) (HistoryInvalidState cands (Seam.commit I) input)
      (TablePost W I cands input claimOf) εmax
      (if grindingBits (2 ^ I.μBus) = 0 then abError I L₀ + 0 else 0) T :=
  busThenSpec W I hI F cands input lay hw (grindEntry_le_of_discount hxi) hook
    (fun w h16 ↦ if hsh : w.point.length = I.μBus ∧ w.values.length = 3 ∧
        F.Good lay w.alphas w.point w.hook then
      tablePhaseSpec W I hI F cands input lay claimOf w (fid w hsh.1 hsh.2.1 hsh.2.2 h16) hd hs hb
        he3 hTf hxi
    else specOfFalse fun _ hp ↦ hsh ⟨hp.1, hp.2.1, hp.2.2.1⟩)
    hs hb hμ hdepth hlt hab he4 hT hlam

end
end Snark.M3.Generic
