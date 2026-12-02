/-
  Zkvm.Piop.Reductions

  leanVM's front pieces as claim reductions: the M3 front's program, the Keccak reduction, and
  stacking at the verifier's layout, each with its soundness from the existing phase
  specifications.
-/

module

public import Zkvm.EndToEnd.Sound.FrontSpec
public import Snark.Piop.Stacking
public import Snark.Piop.Sumcheck
public import Zkvm.Piop.Wire
public import Snark.M3.Generic.Core

/-!
# leanVM's pieces as claim reductions

The verifier's program after the stack's commitment and its out-of-domain sample is `frontProg` (the bus, the table sumcheck, the public input, the Keccak reduction), then ring switching, then the stacked claims (`leanVmReduce`, `Zkvm/EndToEnd/Sound/Assemble.lean`). Its pieces other than ring switching, as claim reductions (`ClaimReduction`) on the one oracle, the committed stack `q`, each a program at any layout and public-input digest, sound at the verifier's layout of sizes `s`:

* The M3 front, the bus, the table sumcheck and the public input, is the generic M3 core (`Snark.M3.Generic.core`) at leanVM's wire (`leanVmW`): its program is `m3FrontProg` (`m3Front_prog`, from `busTable_eq`), every proof of work within `64` bits (`moves_m3FrontProg`). In leanVM's linear Σ-IOP it ends at the Keccak phase's input relation (`KeccakIn`).
* `keccakSub layout : ClaimReduction (List Verifier.ColumnClaim) (List Verifier.ColumnClaim × List E × List E)`: the Keccak phase (`keccakPhaseClaims`), the derived columns' reduction. `keccakSub_sound`: in every context, from `KeccakIn` to `KeccakOutR` (where the point and the slices have their lengths, the claims left hold of the stack and the slices are those of its `q_keccak`), entry error `keccakEntry`, every round within `εmsg`, no continuation error (ring switching starts with its proof of work). From `keccakPhaseSpec` at `{q}`.
* `stackColumns layout`: stacking at a layout (`Snark.Piop.stackBy` by `ColumnClaim.stackClaim`), sound from `ColumnClaimsHold` to `StackClaims` and complete. On the claims of the instance's columns that are not output lanes it is the generic stacking through the instance's layout (`stackColumns_prog_map`, from `stackPoint_eq_extend`), and the reading of its input relation is the column claims read off the stack (`stackColumns_holds_iff`, the reading of `onStack_holds_iff`).

The per-stack relations are the candidate-set seams read at one stack: `¬ KeccakIn cl q` is `KeccakPre` at `{q}`, and `KeccakOut` at `{q}` refutes `KeccakOutR`. `Zkvm/Piop/Compose.lean` composes them with ring switching as the generic stacked M3 (`Snark.M3.Generic.stacked`).
-/

namespace LeanVM.Protocol.EndToEnd.Sound

open Common

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile Iop
  Common.Parameters
open LeanVM.Protocol.Verifier Pcs.Verifier LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open _root_.Pcs Snark.Gadgets
open Pcs.Whir.Sound (G64 Moves discount_le)
open LeanVM.Protocol.EndToEnd.Complete (publicInputDigest)
open Iop.Prover (Script)
open scoped ENNReal

@[expose] public section

variable (prog : LeanIsaProgram) (input : PublicInput) (s : Sizes) (layout : Verifier.Layout)
  (pd : Digest256)

/-- The Keccak reduction's entry error is within `εmsg`. -/
theorem keccakEntry_le_εmsg : keccakEntry ≤ εmsg := le_εmsg (mul_errE_one 6) (by norm_num)

/-! ## The M3 front -/

/-- **The M3 front**: the bus, the table sumcheck and the public input, returning the claims of the
table phase with the public claims appended. -/
def m3FrontProg : VerifierProgram (List Verifier.ColumnClaim) :=
  ((verifyBusBalance computedBytecodeValue layout).bind (tablePhaseClaims layout)).bind fun cl ↦
    (Verifier.publicInputPhase layout pd).bind fun pc ↦ .ret (cl ++ pc)

/-- The M3 front's moves: no commitment, every proof of work within `64` bits. -/
theorem moves_m3FrontProg :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (m3FrontProg layout pd) :=
  Moves.bind (Moves.bind (moves_verifyBusBalance moves_computedBytecodeValue _)
      (fun _ _ ↦ moves_tablePhaseClaims _ _) fun _ _ h ↦ h.elim)
    (fun _ _ ↦ Moves.bind (moves_publicInputPhase _ _) (fun _ _ ↦ Moves.ret trivial)
      fun _ _ h ↦ h.elim) fun _ _ h ↦ h.elim

/-- **The generic core's program at leanVM's wire is the M3 front** (`busTable_eq`). -/
theorem m3Front_prog (x : Unit) :
    (Snark.M3.Generic.core (leanVmW pd) layout).prog x = m3FrontProg layout pd := by
  show Snark.M3.Generic.coreProg _ layout = _
  unfold Snark.M3.Generic.coreProg m3FrontProg
  rw [busTable_eq]

/-- **The Keccak phase's input relation** (`KeccakPre` read at one stack): at every point `pt` of
the table sumcheck at whose low `τ_KECCAK` coordinates the claims hold claims on every output
lane, the claims hold of the stack read by `WireHolds`, and the Keccak predicate holds at `pt`. -/
def KeccakIn (cl : List Verifier.ColumnClaim) (q : Column (μs prog s)) : Prop :=
  ∀ pt : Vector E (leanIsaInstance prog s).τmax, OutLanesAt s cl pt.toList →
    ClaimsHoldBy (WireHolds prog s) cl q ∧
      (leanIsaInstance prog s).auxAt pt.toList (toI prog s q)

/-! ## The Keccak reduction -/

/-- **The Keccak reduction, as a claim reduction**: the Keccak phase on the claims, returning the
claims left, and the point and slices of `q_keccak` for ring switching. -/
def keccakSub : ClaimReduction (List Verifier.ColumnClaim)
    (List Verifier.ColumnClaim × List E × List E) where
  prog cl := keccakPhaseClaims layout cl
  scalarOnly cl := (moves_keccakPhaseClaims _ cl).scalarOnly

/-- **The Keccak phase's output relation** (`KeccakOut` read at one stack): where the point has
`τ_KECCAK + 6` coordinates and there are 64 slices, the claims left hold of the stack, and the
point and the slices are those of its `q_keccak`. -/
def KeccakOutR (r : List Verifier.ColumnClaim × List E × List E) (q : Column (μs prog s)) :
    Prop :=
  r.2.1.length = s.τ 5 + 6 → r.2.2.length = 64 →
    ColumnClaimsHold (verifierLayout prog s) r.1 q ∧
      KeccakGkr.slicesTrue (s.τ 5) (qkOf (verifierLayout prog s) q) r.2.1 r.2.2

/-- **The Keccak reduction is sound** in every context, from the Keccak phase's input relation to
its output relation: entry error `keccakEntry` (its segment and lane challenges), every round
within `εmsg`, no continuation error. -/
theorem keccakSub_sound :
    (keccakSub (verifierLayout prog s)).Sound (fun _ ↦ True) (KeccakIn prog s) (KeccakOutR prog s)
      keccakEntry εmsg 0 :=
  ClaimReduction.sound_of_spec
    (fun cl q ↦ (keccakPhaseSpec prog s (fun _ ↦ {q}) (fun _ _ _ ↦ rfl) (L₀ := 1)
        (fun _ ↦ by simp) (T := 0) zero_le
        (by
          rw [KeccakGkr.grindingBits_product, mul_errE_one]
          exact discount_le 3 46 (by norm_num))
        (le_εmsg (mul_errE_one 3) (by norm_num)) cl).mono
      (fun _ hp ↦ by
        by_contra hn
        refine hp.2 fun pt hout ↦ ?_
        by_contra hA
        exact hn ⟨pt, hout, fun q' hq' ↦ by rw [Set.mem_singleton_iff.1 hq']; exact hA⟩)
      (fun _ _ ⟨⟨hpl, hsl⟩, hd⟩ hout ↦ hd q rfl (hout hpl hsl)) le_rfl le_rfl le_rfl)
    (fun cl _ _ _ h ↦ ((moves_keccakPhaseClaims _ cl).after h).1)
    (ClaimReduction.ContinuationCovers.of_le zero_le zero_le)

/-! ## Stacking at the verifier's layout -/

/-- **Stacking at a layout**: each column claim placed on the stack. -/
def stackColumns : LinearSigmaIop (List Verifier.ColumnClaim) :=
  Snark.Piop.stackBy (·.stackClaim layout)

/-- **Stacking at a layout is sound** in every context, from the column claims holding of the
stack to the stack claims: no error but the continuation error on its one round. -/
theorem stackColumns_sound (τ : ℝ≥0∞) :
    (stackColumns layout).Sound (fun _ ↦ True) (ColumnClaimsHold layout)
      (StackClaims layout.stackLog) τ 0 τ :=
  Snark.Piop.stackBy_sound (fun c : Verifier.ColumnClaim ↦ c.stackClaim layout)
    (fun c q ↦ StackClaim.Holds layout.stackLog (c.stackClaim layout) q) (fun _ _ h ↦ h) τ

/-- **Stacking at a layout is complete**, for any script. -/
theorem stackColumns_complete
    (P : List Verifier.ColumnClaim → Column layout.stackLog → Script Unit) :
    (stackColumns layout).Complete (ColumnClaimsHold layout) (StackClaims layout.stackLog) P :=
  Snark.Piop.stackBy_complete (fun c : Verifier.ColumnClaim ↦ c.stackClaim layout)
    (fun c q ↦ StackClaim.Holds layout.stackLog (c.stackClaim layout) q) (fun _ _ h ↦ h) P

/-- A claim of the instance on its column, as the verifier's claim on its global column. -/
def toVerifierClaim (c : Snark.ColumnClaim (leanIsaInstance prog s)) : Verifier.ColumnClaim :=
  ⟨refCol c.col, c.point.toList, c.value⟩

/-- A claim of the instance on its column, as a point claim of the generic stacking. -/
def toColClaim (c : Snark.ColumnClaim (leanIsaInstance prog s)) :
    Snark.Piop.ColClaim (leanIsaInstance prog s).ColumnId (leanIsaInstance prog s).κ :=
  .point c.col c.point c.value

/-- **The verifier places a claim where the instance's layout lifts it**, for a column that is
not an output lane. -/
theorem stackClaim_toVerifierClaim (c : Snark.ColumnClaim (leanIsaInstance prog s))
    (hc : ¬ IsOut c.col) :
    (toVerifierClaim prog s c).stackClaim (verifierLayout prog s) =
      (toColClaim prog s c).lift (leanIsaInstance prog s).layout :=
  Prod.ext (funext fun x ↦ congrArg (eqEval · x) (stackPoint_eq_extend prog s c.col hc c.point))
    rfl

/-- **Stacking at the verifier's layout is the generic stacking through the instance's layout** on
the claims of the instance's columns that are not output lanes. -/
theorem stackColumns_prog_map (cs : List (Snark.ColumnClaim (leanIsaInstance prog s)))
    (hc : ∀ c ∈ cs, ¬ IsOut c.col) :
    (stackColumns (verifierLayout prog s)).prog (cs.map (toVerifierClaim prog s)) =
      (Snark.Piop.stacking (leanIsaInstance prog s).layout).prog (cs.map (toColClaim prog s)) := by
  simp only [stackColumns, Snark.Piop.stacking, Snark.Piop.stackBy, ClaimReduction.pure,
    List.map_map]
  exact congrArg _ (List.map_congr_left fun c h ↦ stackClaim_toVerifierClaim prog s c (hc c h))

/-- **The reading of stacking's input relation**: on the claims of the instance's columns that
are not output lanes, the verifier's placed claims hold of a stack exactly when the column claims
hold of the columns read off it (the reading of `onStack_holds_iff`). -/
theorem stackColumns_holds_iff (cs : List (Snark.ColumnClaim (leanIsaInstance prog s)))
    (hc : ∀ c ∈ cs, ¬ IsOut c.col) (q : Column (leanIsaμ prog s)) :
    (∀ c ∈ cs, StackClaim.Holds (leanIsaμ prog s)
        ((toVerifierClaim prog s c).stackClaim (verifierLayout prog s)) q) ↔
      ∀ c ∈ cs, (toColClaim prog s c).Holds ((leanIsaInstance prog s).layout.read q) :=
  forall₂_congr fun c h ↦ by
    rw [stackClaim_toVerifierClaim prog s c (hc c h)]
    exact Snark.Piop.ColClaim.holds_lift_iff _ _ q

end

end LeanVM.Protocol.EndToEnd.Sound
