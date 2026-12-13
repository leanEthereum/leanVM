/-
  Zkvm.Piop.Reductions

  leanVM's front pieces as claim reductions: the M3 front's program, the public input and the
  Keccak phase, and stacking at the verifier's layout, each with its soundness from the existing phase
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

* The M3 front, the bus and the table sumcheck, is the generic M3 core (`Snark.M3.Generic.core`) at leanVM's wire (`leanVmW`, which has no public phase): its program is `m3FrontProg` (`m3Front_prog`, from `busTable_eq`), every proof of work within `64` bits (`moves_m3FrontProg`). In leanVM's linear Σ-IOP it ends at the public input and the Keccak phase's input relation (`PubKeccakIn`).
* `pubKeccak layout pd : ClaimReduction (List Verifier.ColumnClaim) (List Verifier.ColumnClaim × List E × List E)`: the public input, then the Keccak phase on the claims with the public claims appended (`keccakPhaseClaims`), the derived columns' reduction. The public challenge and the Keccak phase's first challenges are one group, so the two phases are one reduction. `pubKeccak_sound`: in every context, from `PubKeccakIn` to `KeccakOutR` (where the point and the slices have their lengths, the claims left hold of the stack and the slices are those of its `q_keccak`), entry error `pubEntry`, every round within `εmsg`, no continuation error (ring switching starts with its proof of work). From `pubPart` at `{q}`.
* `stackColumns layout`: stacking at a layout (`Snark.Piop.stackBy` by `ColumnClaim.stackClaim`), sound from `ColumnClaimsHold` to `StackClaims` and complete. On the claims of the instance's columns that are not derived columns it is the generic stacking through the instance's layout (`stackColumns_prog_map`, from `stackPoint_eq_extend`), and the reading of its input relation is the column claims read off the stack (`stackColumns_holds_iff`, the reading of `onStack_holds_iff`).

The per-stack relations are the candidate-set seams read at one stack: `¬ PubKeccakIn cl q` is `PubPre` at `{q}` with the virtual claims at the point, and `KeccakOut` at `{q}` refutes `KeccakOutR`. `Zkvm/Piop/Compose.lean` composes them with ring switching as the generic stacked M3 (`Snark.M3.Generic.stacked`).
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

/-- The public input and the Keccak phase's entry error is within `εmsg`. -/
theorem pubEntry_le_εmsg : pubEntry ≤ εmsg := le_εmsg pubEntry_eq (by norm_num)

/-! ## The M3 front -/

/-- **The M3 front**: the bus and the table sumcheck, returning the claims of the table phase. -/
def m3FrontProg : VerifierProgram (List Verifier.ColumnClaim) :=
  (verifyBusBalanceEv computedBytecodeValue layout).bind (tablePhaseClaims layout)

/-- The M3 front's moves: no commitment, every proof of work within `64` bits. -/
theorem moves_m3FrontProg :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) (m3FrontProg layout) :=
  Moves.bind (moves_verifyBusBalanceEv moves_computedBytecodeValue _)
    (fun _ _ ↦ moves_tablePhaseClaims _ _) fun _ _ h ↦ h.elim

/-- **The generic core's program at leanVM's wire is the M3 front** (`busTable_eq`). -/
theorem m3Front_prog (x : Unit) :
    (Snark.M3.Generic.core leanVmW layout).prog x = m3FrontProg layout := by
  rw [core_prog_eq]
  exact (busTable_eq _ _ layout).symm

/-- **The public input and the Keccak phase's input relation** (`PubPre` read at one stack): at
every point `pt` of the table sumcheck at whose low `τ_KECCAK` coordinates the claims hold claims
on every virtual column, the claims hold of the stack read by `WireHolds`, the public lines hold,
and the Keccak predicate holds at `pt`. -/
def PubKeccakIn (cl : List Verifier.ColumnClaim) (q : Column (μs prog s)) : Prop :=
  ∀ pt : Vector E (leanIsaInstance prog s).τmax, VirtAt s cl pt.toList →
    ClaimsHoldBy (WireHolds prog s) cl q ∧
      (leanIsaWith prog s (some (keccakRegion prog s))).PublicLinesHold input (toI prog s q) ∧
        (leanIsaWith prog s (some (keccakRegion prog s))).aux.atPoint pt.toList (toI prog s q)

/-! ## The public input and the Keccak phase -/

/-- **The public input, then the Keccak phase, as a claim reduction**: the public input's claims
appended to the claims, the Keccak phase on them, returning the claims left, and the point and
slices of `q_keccak` for ring switching. -/
def pubKeccak : ClaimReduction (List Verifier.ColumnClaim)
    (List Verifier.ColumnClaim × List E × List E) where
  prog cl := (Verifier.publicInputPhase layout pd).bind fun pc ↦ keccakPhaseClaims layout (cl ++ pc)
  scalarOnly cl := (moves_publicInputPhase layout pd).scalarOnly.bind fun pc ↦
    (moves_keccakPhaseClaims layout (cl ++ pc)).scalarOnly

/-- The public input and the Keccak phase's moves: no commitment, every proof of work within `64`
bits. -/
theorem moves_pubKeccak (cl : List Verifier.ColumnClaim) :
    Moves G64 False (fun _ ↦ True) (fun _ ↦ False) ((pubKeccak layout pd).prog cl) :=
  Moves.bind (moves_publicInputPhase _ _) (fun _ _ ↦ moves_keccakPhaseClaims _ _)
    fun _ _ h ↦ h.elim

/-- **The Keccak phase's output relation** (`KeccakOut` read at one stack): where the point has
`τ_KECCAK + 6` coordinates and there are 64 slices, the claims left hold of the stack, and the
point and the slices are those of its `q_keccak`. -/
def KeccakOutR (r : List Verifier.ColumnClaim × List E × List E) (q : Column (μs prog s)) :
    Prop :=
  r.2.1.length = s.τ 5 + 6 → r.2.2.length = 64 →
    ColumnClaimsHold (verifierLayout prog s) r.1 q ∧
      KeccakGkr.slicesTrue (s.τ 5) (qkOf (verifierLayout prog s) q) r.2.1 r.2.2

/-- **The public input and the Keccak phase are sound** in every context, from their input
relation to the Keccak phase's output relation: entry error `pubEntry` (the public challenge, the
batching challenges and the segment challenge, one group), every round within `εmsg`, no
continuation error. -/
theorem pubKeccak_sound :
    (pubKeccak (verifierLayout prog s) (publicInputDigest input)).Sound (fun _ ↦ True)
      (PubKeccakIn prog input s) (KeccakOutR prog s) pubEntry εmsg 0 :=
  ClaimReduction.sound_of_spec
    (fun cl q ↦ (Spec.exPre fun pt ↦ pubPart input (S := {q}) (Set.finite_singleton q)
        (Set.ncard_singleton q).le cl pt).mono
      (fun _ hp ↦ by
        by_contra hn
        refine hp.2 fun pt hv ↦ ?_
        by_contra hA
        exact hn ⟨pt, hv, fun q' hq' ↦ by rw [Set.mem_singleton_iff.1 hq']; exact hA⟩)
      (fun _ _ ⟨⟨hpl, hsl⟩, hd⟩ hout ↦ hd q rfl (hout hpl hsl)) le_rfl le_rfl le_rfl)
    (fun cl _ _ _ h ↦ ((moves_pubKeccak _ _ cl).after h).1)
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
not a derived column. -/
theorem stackClaim_toVerifierClaim (c : Snark.ColumnClaim (leanIsaInstance prog s))
    (hc : ¬ IsDerived c.col) :
    (toVerifierClaim prog s c).stackClaim (verifierLayout prog s) =
      (toColClaim prog s c).lift (leanIsaInstance prog s).layout :=
  Prod.ext (funext fun x ↦ congrArg (eqEval · x) (stackPoint_eq_extend prog s c.col hc c.point))
    rfl

/-- **Stacking at the verifier's layout is the generic stacking through the instance's layout** on
the claims of the instance's columns that are not derived columns. -/
theorem stackColumns_prog_map (cs : List (Snark.ColumnClaim (leanIsaInstance prog s)))
    (hc : ∀ c ∈ cs, ¬ IsDerived c.col) :
    (stackColumns (verifierLayout prog s)).prog (cs.map (toVerifierClaim prog s)) =
      (Snark.Piop.stacking (leanIsaInstance prog s).layout).prog (cs.map (toColClaim prog s)) := by
  simp only [stackColumns, Snark.Piop.stacking, Snark.Piop.stackBy, ClaimReduction.pure,
    List.map_map]
  exact congrArg _ (List.map_congr_left fun c h ↦ stackClaim_toVerifierClaim prog s c (hc c h))

/-- **The reading of stacking's input relation**: on the claims of the instance's columns that
are not derived columns, the verifier's placed claims hold of a stack exactly when the column claims
hold of the columns read off it (the reading of `onStack_holds_iff`). -/
theorem stackColumns_holds_iff (cs : List (Snark.ColumnClaim (leanIsaInstance prog s)))
    (hc : ∀ c ∈ cs, ¬ IsDerived c.col) (q : Column (leanIsaμ prog s)) :
    (∀ c ∈ cs, StackClaim.Holds (leanIsaμ prog s)
        ((toVerifierClaim prog s c).stackClaim (verifierLayout prog s)) q) ↔
      ∀ c ∈ cs, (toColClaim prog s c).Holds ((leanIsaInstance prog s).layout.read q) :=
  forall₂_congr fun c h ↦ by
    rw [stackClaim_toVerifierClaim prog s c (hc c h)]
    exact Snark.Piop.ColClaim.holds_lift_iff _ _ q

end

end LeanVM.Protocol.EndToEnd.Sound
