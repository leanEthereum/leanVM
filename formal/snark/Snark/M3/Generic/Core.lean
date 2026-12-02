/-
  Snark.M3.Generic.Core

  The M3 core (the bus, the table sumcheck and the public phase) as a claim reduction, sound in
  every context from the instance's relation, given the instance's table fidelity and hook
  specification.
-/

module

public import Snark.M3.Generic.BusTable
public import Iop.Interface.ClaimReduction.Basic

/-!
# The M3 core's soundness

`core_sound`: the generic wire M3's core (`core W lay`) is sound in the context `True`, over any oracle `q : O` read into the instance's (`toO`), from the relation of the oracle read (`OracleInstance.Holds`) to any output relation `Out` the public phase reaches. The invalid state is read at the one candidate of each oracle (`candsAt`), fixed whatever the history, so no commitment is needed. The instance supplies, at the program level, what the generic specification cannot know:

* the boundary hook's specification at each oracle's candidate (`HookSpec`);
* the table phase's identities at every good read of the bus phase (`TableFid`);
* the public phase's specification from the table seam on the wire (`TablePost`) to `Out`;
* the proof-of-work bound and the continuation of its program (`grind64`, `ContinuationCovers`).

Deriving the identities from the wire's block and placement data (a data-level fidelity) is left to each instance (`formal/LIMITATIONS.md`).
-/

namespace Snark.M3.Generic

open Common.Parameters Common.Transcript Iop Snark.Piop Snark.Gadgets Common.Grinding
open scoped NNReal ENNReal

@[expose] public section

variable {Lay : Type} (W : Wire Lay) (I : OracleInstance) (hI : Bus.Conditions I)
  (F : HookFid W I) (input : I.Stmt) (lay : Lay) {O : Type} (toO : O → I.O)

/-- **The one candidate of an oracle** `q`, the instance's oracle read off it, whatever the
history. -/
def candsAt (q : O) : List Ev → Option (Set (∀ i, TheOracle I i)) :=
  fun _ ↦ some {fun _ ↦ toO q}

theorem candsAt_bounded (q : O) : CandsBounded (candsAt I toO q) 1 := fun _ C hC ↦ by
  obtain rfl := (Option.some.inj hC).symm
  exact ⟨Set.finite_singleton _, by rw [Set.ncard_singleton]⟩

/-- **The M3 core is sound in every context** from the relation of the oracle to the public
phase's output relation `Out`, given the hook's specification (`hook`), the table identities at
every good read (`fid`) and the public phase's specification (`pub`), at one candidate: the
fingerprint challenges' error `abError I 1` (unless ground) within the entry error `L`, every
later round within `εmax`, the public phase's continuation error `τ`. -/
theorem core_sound (claimOf : Snark.ColumnClaim I → W.V.Claim)
    {Out : List W.V.Claim → O → Prop} {εmax T τ : ℝ≥0∞}
    (hw : 2 ^ W.slotBits = I.w) (hd : I.d ≤ 2) (hμ : I.μBus ≠ 0)
    (hdepth : (W.V.busLayout (W.frameworkLogRows lay) (W.push lay)).depth = I.μBus)
    (hlt : abError I 1 < 1)
    (hab : (2 : ℝ≥0∞)⁻¹ ^ grindingBits (2 ^ I.μBus) * (abError I 1 + 0) ≤ εmax)
    (he4 : roundError 1 4 ≤ εmax)
    (hT : interpEntry 1 2 (lambdaError 3 1) ≤ εmax) (hlam : lambdaError 3 1 + 0 ≤ εmax)
    (he3 : roundError 1 3 ≤ εmax) (hTf : T ≤ εmax)
    (hxi : (2 : ℝ≥0∞)⁻¹ ^ xiGrindBits W * (xiError I 1 +
      sumcheckEntry (List.replicate ((W.tableLogHeights lay).foldl max 0) none) T) ≤ εmax)
    (hook : ∀ q, HookSpec W I hI F (candsAt I toO q) input lay εmax)
    (fid : ∀ w : BusWit W, w.point.length = I.μBus → w.values.length = 3 →
      F.Good lay w.alphas w.point w.hook → w.alphas.length = 2 ^ W.slotBits →
      TableFid W I hI F input lay claimOf w)
    (pub : ∀ q cl, Spec ((W.pub lay).bind fun pc ↦ .ret (cl ++ pc))
      (TablePost W I (candsAt I toO q) input claimOf cl) (fun y _ ↦ ¬ Out y q) εmax T τ)
    {L : ℝ≥0∞} (hL : (if grindingBits (2 ^ I.μBus) = 0 then abError I 1 + 0 else 0) ≤ L)
    (hg : ∀ x l b k, ((core W lay).prog x).after l = some (.grind b k) → b ≤ 64)
    (ht : (core W lay).ContinuationCovers L εmax τ) :
    (core W lay).Sound (fun _ ↦ True) (fun _ q ↦ I.Holds input (toO q)) Out L εmax τ :=
  ClaimReduction.sound_of_spec (fun _ q ↦
    (((busTableSpec W I hI F (candsAt I toO q) input lay claimOf hw (hook q) fid hd
      (candsStable_const _) (candsAt_bounded I toO q) hμ hdepth hlt hab he4 hT hlam he3 hTf
      hxi).bind fun cl ↦ pub q cl).mono
      (fun _ hp ↦ ⟨_, rfl, fun o ho ↦ by rw [Set.mem_singleton_iff.1 ho]; exact hp.2⟩)
      (fun _ _ h ↦ h) le_rfl hL le_rfl)) hg ht

end
end Snark.M3.Generic
