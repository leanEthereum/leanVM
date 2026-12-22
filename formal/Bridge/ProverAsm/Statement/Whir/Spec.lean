module

public import Bridge.ProverAsm.Statement.Whir.Layout
public import Spec.Prover.Whir
public import Bridge.ProverAsm.Statement.Whir.Follows

/-!
# What the opening's entry points compute, on the specification

The opening's run as the specification's honest prover beside the verifier's program
(`Spec/Prover/Run.lean`'s `runFrom`, over Keccak-f[1600]):

- `pointOf μ d`: the point claim the opening receives for a column or out-of-domain claim `d`, its
  point at its block of a stack of `2^μ` cells; `ringBlock μ layout`: `q_keccak`'s block, the
  ring claim's offset.
- `runBytes`: the bytes the specification's run writes, which the contracts state under `Accepts`
  beside the stack's tree `stackTree` (`Whir/Follows.lean`, with `openingProgram` and
  `openingScript`).
- `coordinateBasisE w`: the `w`-th `F_2`-coordinate basis element of `E`, `x^(w mod 64)` in limb
  `w / 64`, on which the ring switch tabulates its map.
-/

namespace ProverAsm.Statement.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

@[expose] public section

/-! ## The claims -/

/-- **The point claim of a column or out-of-domain claim** on a stack of `2^μ` cells: a column
claim's point at its placement's block, the out-of-domain claim's point on the whole stack; the
ring claim, which the opening receives apart, has none. -/
def pointOf (μ : Nat) : ClaimDesc → StackPoint
  | .column layout c =>
    ⟨blockOff μ (layout.placement c.column).variableCount (layout.placement c.column).index,
      c.point, c.value⟩
  | .ood z v => ⟨0, z, v⟩
  | .ring .. => ⟨0, [], 0⟩

/-- `q_keccak`'s block on a stack of `2^μ` cells: the ring claim's offset. -/
def ringBlock (μ : Nat) (layout : Verifier.Layout) : Nat :=
  blockOff μ (layout.placement qkeccak).variableCount (layout.placement qkeccak).index

/-- A column or out-of-domain claim on whole blocks of a stack of `2^μ` cells, as the opening
receives them: a column claim's point of its placement's variables, at most `μ`, on a layout of
`2^μ` cells; the out-of-domain claim's point of `μ` coordinates. -/
def Sliced (μ : Nat) : ClaimDesc → Prop
  | .column layout c =>
    c.point.length = (layout.placement c.column).variableCount ∧
      (layout.placement c.column).variableCount ≤ μ ∧ layout.stackLog = μ
  | .ood z _ => z.length = μ
  | .ring .. => False

/-! ## The run -/

/-- The bytes the specification's run of `S` beside `P` writes from the sponge `sp` and the trees
`cs`, over Keccak-f[1600], or `none` if a proof-of-work search finds no nonce. -/
def runBytes {α β : Type} (P : VerifierProgram α) (S : Script β) (sp : Sponge)
    (cs : List (Tree × Nat)) : Option Bytes :=
  Id.run (runFrom (m := Id) keccakF1600 P (some S) sp cs)

/-! ## The ring switch's map -/

/-- The `w`-th `F_2`-coordinate basis element of `E`, `w < 192`: `x^(w mod 64)` in limb `w / 64`. -/
def coordinateBasisE (w : Nat) : E :=
  E.ofLimbs (if w / 64 = 0 then K.ofBits (2 ^ (w % 64)) else 0)
    (if w / 64 = 1 then K.ofBits (2 ^ (w % 64)) else 0)
    (if w / 64 = 2 then K.ofBits (2 ^ (w % 64)) else 0)

/-- The map's `192` coordinate weights: `Φ` of each coordinate basis element, `Φ` of the
challenges `f` (the first eight) and `g` (the last eight). -/
def coordinateWeights (challenges : List E) : List E :=
  (List.range 192).map fun w ↦
    ringPhi (challenges.take ringMapWidth) (challenges.drop ringMapWidth) (coordinateBasisE w)

end

end ProverAsm.Statement.Whir
