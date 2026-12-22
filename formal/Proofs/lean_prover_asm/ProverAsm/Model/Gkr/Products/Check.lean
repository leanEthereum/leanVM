import ProverAsm.Model.Gkr.Products.Model
import Fast.FieldCopy
import Fast.Copy

/-!
# The products' prover on concrete trees

`proveProducts` against the specification's `gkrA` on the padded trees, with the vertical kernels
played by the scalar ones (`scalarV`), at depths `0` to `7` with runs of identity leaves; and the
kernels' parallel arms, which the prover reaches only on large levels, against the
specification's fold and round on their own. The checks run on the copies of the specification
and the model compiled with the fields' fast forms.
-/

fast_copy_modules_complete Spec.Prover.Mle Spec.Prover.Gkr ProverAsm.Model.Gkr

namespace ProverAsm.Model.Gkr.Check

open LeanVM.Parameters LeanVM.Prover

/-- A placeholder callee for the scalar kernels' own state type. -/
def noV : VerticalKernels := ⟨Unit, fun _ ↦ #[], fun _ _ _ ↦ 0, fun _ _ _ ↦ (0, fun _ ↦ #[]),
  fun _ _ ↦ #[]⟩

/-- The vertical kernels played by the scalar ones: groups hold rows, the leading multiple of
sixteen rows' products by `prod4`. -/
def scalarV : VerticalKernels where
  Grp := E
  productsInto c := Array.ofFn (n := 16 * (c.size / 64)) fun i ↦ prod4 c i.1
  message v ones eq := LayerState.roundMessageScalar (V := noV) 1 eq ⟨v, 0, #[], ones⟩
  fold inputs r eq :=
    let rows := fun t ↦ match (inputs t).1 with | .inl v => v | .inr g => g
    let res := fun t ↦ LayerState.foldAndMessageScalar (V := noV) r eq ⟨rows t, 0, #[], (inputs t).2⟩
    (fun t ↦ (res t).2, fun t ↦ (res t).1.values)
  toRows g _ := g

/-- A field element with all three limbs varying. -/
def elt (i : Nat) : E :=
  E.ofLimbs (K.ofBits (i * 0x9e3779b97f4a7c15 + 5)) (K.ofBits (i * 31 + 7)) (K.ofBits (i * i + 3))

/-- The script's sends with challenges `elt (1000 + i)`, and its result. -/
def play {α : Type} : Nat → Script α → Nat → Option (List E × α)
  | _ + 1, .ret a, _ => some ([], a)
  | n + 1, .send x k, i => (play n k i).map fun r ↦ (x :: r.1, r.2)
  | n + 1, .sample k, i => play n (k (elt (1000 + i))) (i + 1)
  | _, _, _ => none

/-- `n` leaves, those in a run of `ones` the identity. -/
def leafValues (seed n : Nat) (ones : List (Nat × Nat)) : Array E :=
  Array.ofFn (n := n) fun i ↦ if ones.any fun r ↦ r.1 ≤ i.1 ∧ i.1 < r.2 then 1 else elt (seed + i.1)

def mkLeaves (values : Array E) (ones : List (Nat × Nat)) : Leaves :=
  let fours := nextLevel scalarV values
  ⟨values, fours, nextLevel scalarV fours, ones⟩

/-- Padded to `2^mu` leaves with ones. -/
def pad (v : Array E) (mu : Nat) : Array E := v ++ Array.replicate (2 ^ mu - v.size) 1

/-- The model against `gkrA` on three trees: `n₀` leaves with identity runs `ones₀`, their
reversal, and `n₂` leaves with runs `ones₂`. -/
def check (threads n₀ n₂ : Nat) (ones₀ ones₂ : List (Nat × Nat)) : Bool :=
  let v₀ := leafValues 1 n₀ ones₀
  let v₂ := leafValues 500 n₂ ones₂
  let leaves : Fin 3 → Leaves := ![mkLeaves v₀ ones₀, mkLeaves v₀.reverse [], mkLeaves v₂ ones₂]
  let mu := log2Ceil n₀
  let spec := gkrA mu (treeLayers mu (pad v₀ mu)) (treeLayers mu (pad v₀.reverse mu))
    (treeLayers mu (pad v₂ mu))
  match play 100000 (proveProducts scalarV threads leaves) 0, play 100000 spec 0 with
  | some (m, p), some (s, g) =>
    m == s && p.point == g.2.1 && [p.values 0, p.values 1, p.values 2] == g.2.2
  | _, _ => false

#guard check 1 1 1 [] []
#guard check 1 2 1 [] []
#guard check 1 3 2 [(1, 2)] []
#guard check 1 4 4 [] [(0, 4)]
#guard check 1 7 5 [(2, 6)] [(1, 3)]
#guard check 1 16 9 [(4, 12)] [(0, 2), (8, 9)]
#guard check 1 29 17 [(0, 1), (5, 24)] [(16, 17)]
#guard check 2 64 64 [(0, 16), (20, 52)] [(1, 60)]
#guard check 1 100 37 [(32, 96)] [(3, 35)]

/-! ## The kernels' parallel arms -/

/-- `n` rows of four, the rows in a run of `ones` the identity. -/
def rowsWithOnes (n : Nat) (ones : List (Nat × Nat)) : Array E :=
  Array.ofFn (n := 4 * n) fun i ↦
    if ones.any fun r ↦ r.1 ≤ i.1 / 4 ∧ i.1 / 4 < r.2 then 1 else elt i.1

-- `next_level` from `PAR_THRESHOLD` rows (`2^13 + 6` values) against two levels of the
-- specification's tree.
#guard
  let v := Array.ofFn (n := 2 ^ 13 + 6) fun i ↦ elt i.1
  let spec := mulPairsA (mulPairsA (pad v 14))
  (nextLevel scalarV v).toList == (spec.extract 0 (2 ^ 11 + 2)).toList

-- `fold_scalar` on `2^12 + 1` stored rows of `2^13` logical (its windows), against `foldStride`.
#guard
  let v := rowsWithOnes (2 ^ 12 + 1) [(16, 700)]
  let st : LayerState noV := ⟨v, 2 ^ 13, #[], [(16, 700)]⟩
  let out := LayerState.foldScalar 3 (elt 77) st
  (fullT out.values (2 ^ 12)).toList == (foldStride 2 (elt 77) (fullT v (2 ^ 13))).toList

-- `round_message_scalar` over many windows, against the specification's tree round.
#guard
  let vars := (List.range 11).map fun i ↦ elt (300 + i)
  let ones := [(4, 9), (100, 1000)]
  let v := rowsWithOnes (2 ^ 11 + 3) ones
  let st : LayerState noV := ⟨v, 2 ^ 12, #[], ones⟩
  LayerState.roundMessageScalar 1 (SplitEq.new vars) st ==
    msg4 (treeRound (fullT v (2 ^ 12)) (elt 1 :: vars))

end ProverAsm.Model.Gkr.Check
