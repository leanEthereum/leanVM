/-
  Snark.M3.Generic.Stacked

  The stacked M3 as a linear Σ-IOP: the M3 core, the derived columns' reduction, its statement's
  reduction beside the claims left, and stacking; sound from the core's data and the two
  reductions' soundness.
-/

module

public import Snark.M3.Generic.Core
public import Snark.Piop.Stacking
public import Iop.Interface.ClaimReduction.Comp

/-!
# The stacked M3 as a linear Σ-IOP

The M3 core (`core W lay`) returns claims on the instance's columns, some of them on columns derived from the stack rather than committed. `stacked W lay derived close liftY lift : LinearSigmaIop Unit` is the core, then:

* `derived`, the derived columns' reduction: from the core's claims to a statement `X` of its own, beside the claims left on committed columns;
* `close`, carried beside the claims left (`ClaimReduction.frame`): from `X` to a statement `Y` the stack's claims read;
* stacking beside it (`Snark.Piop.stackBeside`): `Y`'s stack claims (`liftY`), then each claim left lifted (`lift`).

`stacked_sound`: in every context, from the stacks whose instance read (`toO`) holds to the stack claims. The core is sound from `core_sound`'s data to `derived`'s input relation `Mid`; `derived` from `Mid` to `close`'s input relation read off the stack (`π`) beside the lifted claims; `close` on its own oracle, pulled back to the stack along `π` (`Sound.comap`) and carried beside the claims (`Sound.frame`); `Y`'s true stack claims give `close`'s output relation. The pieces meet by `Sound.comp`: the entry error is the core's, every later round is within `εmax`, and the continuation error is `close`'s.
-/

namespace Snark.M3.Generic

open Common.Parameters Common.Transcript Iop Snark.Piop Snark.Gadgets Common.Grinding
open scoped NNReal ENNReal

@[expose] public section

variable {Lay : Type} (W : Wire Lay) (lay : Lay) {X Y C : Type}

/-- **The stacked M3**: the core, the derived columns' reduction, its statement's reduction beside
the claims left, and stacking. -/
def stacked (derived : ClaimReduction (List W.V.Claim) (X × List C)) (close : ClaimReduction X Y)
    (liftY : Y → List StackClaim) (lift : C → StackClaim) : LinearSigmaIop Unit :=
  (((core W lay).comp derived).comp (close.frame (List C))).comp (stackBeside liftY lift)

/-- **The stacked M3 returning the hook's extra**: `stacked`'s program, returning beside its stack
claims the extra the bus's hook returned (`coreExtra`), for a check after the opening. -/
def stackedExtra (derived : ClaimReduction (List W.V.Claim) (X × List C))
    (close : ClaimReduction X Y) (liftY : Y → List StackClaim) (lift : C → StackClaim) :
    ClaimReduction Unit (List StackClaim × W.Extra) where
  prog _ := ((coreExtra W lay).prog ()).bind fun r ↦
    (((derived.comp (close.frame (List C))).comp (stackBeside liftY lift)).prog r.1).bind
      fun cs ↦ .ret (cs, r.2)
  scalarOnly _ := ((coreExtra W lay).scalarOnly ()).bind fun r ↦
    (((derived.comp (close.frame (List C))).comp (stackBeside liftY lift)).scalarOnly r.1).bind
      fun _ ↦ .ret _

/-- The stacked M3 returning the extra, its claims kept, is the stacked M3. -/
theorem stackedExtra_fst (derived : ClaimReduction (List W.V.Claim) (X × List C))
    (close : ClaimReduction X Y) (liftY : Y → List StackClaim) (lift : C → StackClaim) :
    ((stackedExtra W lay derived close liftY lift).comp (ClaimReduction.pure Prod.fst)).prog () =
      (stacked W lay derived close liftY lift).prog () := by
  simp only [stackedExtra, stacked, ClaimReduction.comp, ClaimReduction.pure, ← coreExtra_fst,
    VerifierProgram.bind_assoc, VerifierProgram.ret_bind, VerifierProgram.bind_ret]

/-- **The stacked M3 is sound** in every context, from the stacks whose instance read holds to the
stack claims: `core_sound`'s data with the derived columns' reduction's input relation `Mid` as
the public phase's output, `derived` sound from `Mid` to `close`'s input relation read off the
stack beside the lifted claims, `close` sound on its own oracle, and `Y`'s true stack claims
giving `close`'s output relation. The entry error is the core's, every later round is within
`εmax`, and the continuation error is `close`'s. -/
theorem stacked_sound (I : OracleInstance) (hI : Bus.Conditions I) (F : HookFid W I)
    (input : I.Stmt) {μ : ℕ} (toO : Column μ → I.O) {O' : Type} (π : Column μ → O')
    {derived : ClaimReduction (List W.V.Claim) (X × List C)} {close : ClaimReduction X Y}
    {liftY : Y → List StackClaim} {lift : C → StackClaim}
    {Mid : ClaimRel (Column μ) (List W.V.Claim)} {In' : ClaimRel O' X} {Out' : ClaimRel O' Y}
    (claimOf : Snark.ColumnClaim I → W.V.Claim) {Ctx : List Ev → Prop}
    {εmax T L Ld Lc εd εc τ : ℝ≥0∞}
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
      (TablePost W I (candsAt I toO q) input claimOf cl) (fun y _ ↦ ¬ Mid y q) εmax T Ld)
    (hL : (if grindingBits (2 ^ I.μBus) = 0 then abError I 1 + 0 else 0) ≤ L)
    (hg : ∀ x l b k, ((core W lay).prog x).after l = some (.grind b k) → b ≤ 64)
    (ht : (core W lay).ContinuationCovers L εmax Ld)
    (hderived : derived.Sound (fun _ ↦ True) Mid
      (fun xc q ↦ In' xc.1 (π q) ∧ ∀ c ∈ xc.2, StackClaim.Holds μ (lift c) q) Ld εd Lc)
    (hclose : close.Sound (fun _ ↦ True) In' Out' Lc εc τ)
    (hY : ∀ y q, StackClaims μ (liftY y) q → Out' y (π q)) (hεd : εd ≤ εmax)
    (hεc : εc ≤ εmax) :
    (stacked W lay derived close liftY lift).Sound Ctx (fun _ q ↦ I.Holds input (toO q))
      (StackClaims μ) L εmax τ :=
  ((((core_sound W I hI F input lay toO claimOf hw hd hμ hdepth hlt hab he4 hT hlam he3 hTf hxi
      hook fid pub hL hg ht).comp (fun _ _ _ ↦ trivial) hderived).comp (fun _ _ _ ↦ trivial)
      ((hclose.comap π).frame fun (cs : List C) (q : Column μ) ↦
        ∀ c ∈ cs, StackClaim.Holds μ (lift c) q)).comp (fun _ _ _ ↦ trivial)
      (stackBeside_sound liftY lift (fun y q ↦ Out' y (π q))
        (fun c q ↦ StackClaim.Holds μ (lift c) q) hY (fun _ _ h ↦ h) τ)).mono
    (fun _ _ ↦ trivial) (fun _ _ h ↦ h) (fun _ _ h ↦ h) le_rfl
    (max_le (max_le (max_le le_rfl hεd) hεc) zero_le) le_rfl

end
end Snark.M3.Generic
