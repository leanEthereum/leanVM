module

public import LeanSphincs.Proof.CoverPotential.Game
public import LeanSphincs.Proof.CoverPotential.Basic
public import LeanSphincs.Proof.Own.Bound

@[expose] public section

/-! Payments at the adversary's own count. A level `y` is the number of paid hash queries still allowed: those of
the adversary and of the final verification. The signer's queries are not paid and keep the level. A payment
functional (`PayFn`) is the expected payments of the rest of a run, from an interpreter budget and a state;
`payAdv w` is that of the game of an adversary, the paid query on `x` met in the state `s` with `z + 1` units
left paying `w z s x`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
attribute [local instance] Classical.propDecidable

/-- The expected payments of the rest of a run, from an interpreter budget and a state. -/
abbrev PayFn := ℕ → State → ℝ≥0∞

/-- The payment of a paid query on an input, by the units left after it and the state before it. -/
abbrev PayRate := ℕ → State → HashInput → ℝ≥0∞

section Pay

variable {A : Type} (tg : Targeting HashInput HashOutput Coordinate)
  (initial : HiddenOutside.Cache HashInput HashOutput)
  (model : HiddenRows.Model HashInput HashOutput A Coordinate)

/-- After a private draw. -/
noncomputable def payDraw (draw : ℕ) (E : Fin (draw + 1) → PayFn) : PayFn := fun budget s =>
  ∑' v, Pr{let x ← (liftM (unifSpec.query draw) : ProbComp (Fin (draw + 1)))}[x = v] * E v budget s

/-- A paid query on `x`: `pay s` now, then the payments of the rest. -/
noncomputable def payQuery (pay : State → ℝ≥0∞) (x : HashInput) (E : HashOutput → PayFn) : PayFn :=
  fun budget s =>
    if 1 ≤ budget then pay s + ∑' r, Pr{let y ← ordinaryStep model x s.known s}[y = r] * E r.1 (budget - 1) r.2
    else 0

/-- A signing call: the signer pays nothing. -/
noncomputable def paySign (parameter : PublicParameter) (data : PublicData) (m : Message)
    (E : Option Signature → PayFn) : PayFn := fun budget s =>
  ∑' o, Pr{let x ← interp tg initial model (signCostSource parameter data m) budget s}[x = o] *
    o.1.1.elim 0 fun r => E r (budget - traceCost o.1.2.2.1) o.2

/-- A hash computation whose queries are all paid, from the level `y`, then the payments `E` of the rest at the
level left. -/
noncomputable def payHash (w : PayRate) {α : Type} (computation : OracleComp HashSpec α)
    (E : α → ℕ → PayFn) : ℕ → PayFn :=
  OracleComp.construct (C := fun _ => ℕ → PayFn) (fun a y => E a y)
    (fun x _ ih y => payQuery model (fun s => w (y - 1) s x) x fun v => ih v (y - 1)) computation

/-- The game of an adversary from the level `y`: its own queries and those of the verification are paid. -/
noncomputable def payAdv (w : PayRate) (parameter : PublicParameter) (data : PublicData) {α : Type}
    (finish : α → OracleComp HashSpec Bool) (M : OracleComp (OracleWorld + SigningSpec) α) : ℕ → PayFn :=
  OracleComp.construct (C := fun _ => ℕ → PayFn)
    (fun a y => payHash model w (finish a) (fun _ _ _ _ => 0) y)
    (fun input _ ih y => match input, ih with
      | .inl (.inl draw), ih => payDraw draw fun v => ih v y
      | .inl (.inr x), ih => payQuery model (fun s => w (y - 1) s x) x fun v => ih v (y - 1)
      | .inr m, ih => paySign tg initial model parameter data m fun r => ih r y) M

theorem payHash_pure (w : PayRate) {α : Type} (a : α) (E : α → ℕ → PayFn) (y : ℕ) :
    payHash model w (pure a : OracleComp HashSpec α) E y = E a y := rfl

theorem payHash_query_bind (w : PayRate) {α : Type} (x : HashInput) (next : HashOutput → OracleComp HashSpec α)
    (E : α → ℕ → PayFn) (y : ℕ) :
    payHash model w (liftM (HashSpec.query x) >>= next) E y =
      payQuery model (fun s => w (y - 1) s x) x fun v => payHash model w (next v) E (y - 1) := by
  unfold payHash
  rw [OracleComp.construct_query_bind]

variable (w : PayRate) (parameter : PublicParameter) (data : PublicData) {α : Type}
  (finish : α → OracleComp HashSpec Bool)

theorem payAdv_pure (a : α) (y : ℕ) :
    payAdv tg initial model w parameter data finish (pure a) y =
      payHash model w (finish a) (fun _ _ _ _ => 0) y := rfl

theorem payAdv_draw (draw : ℕ) (next : Fin (draw + 1) → OracleComp (OracleWorld + SigningSpec) α) (y : ℕ) :
    payAdv tg initial model w parameter data finish
        (liftM ((OracleWorld + SigningSpec).query (.inl (.inl draw))) >>= next) y =
      payDraw draw fun v => payAdv tg initial model w parameter data finish (next v) y := by
  unfold payAdv
  rw [OracleComp.construct_query_bind]

theorem payAdv_hash (x : HashInput) (next : HashOutput → OracleComp (OracleWorld + SigningSpec) α) (y : ℕ) :
    payAdv tg initial model w parameter data finish
        (liftM ((OracleWorld + SigningSpec).query (.inl (.inr x))) >>= next) y =
      payQuery model (fun s => w (y - 1) s x) x fun v =>
        payAdv tg initial model w parameter data finish (next v) (y - 1) := by
  unfold payAdv
  rw [OracleComp.construct_query_bind]

theorem payAdv_sign (m : Message) (next : Option Signature → OracleComp (OracleWorld + SigningSpec) α) (y : ℕ) :
    payAdv tg initial model w parameter data finish
        (liftM ((OracleWorld + SigningSpec).query (.inr m)) >>= next) y =
      paySign tg initial model parameter data m fun r =>
        payAdv tg initial model w parameter data finish (next r) y := by
  unfold payAdv
  rw [OracleComp.construct_query_bind]

end Pay

/-- The count of cached digests at the adversary's own count: at most `Qtot - y` for a message whose signature
was not requested, and at most `digestAttemptLimit` more for the others (the scan of the signer). -/
def CountInvOwn (parameter : PublicParameter) (data : PublicData) (Qtot : ℕ) (L : QueryLog SigningSpec)
    (s : State) (y : ℕ) : Prop :=
  ∀ m : Message, cachedCount parameter data m s + y ≤
    Qtot + if ∀ entry ∈ L, entry.1 ≠ m then 0 else digestAttemptLimit

end leanSphincs.Security.ForsPotential
