import ProverAsm.Model.Merkle.Open.Cut
import ProverAsm.Model.Merkle.Complete.Finish
import ProverAsm.Fast

/-!
# Openings on concrete trees

`CutTree::open` against the specification's `openingBytes`: cut trees whose kept nodes are
`buildTreeM`'s, at positions out of order with repeats, with zero-padded leaves (staged and direct)
and rows that are the leaf's last words; an uncut tree, a tree cut at its root, no position; a cut
tree of `2^12` leaves built by the builder; and a wrong group row, which changes the opening.
-/

namespace ProverAsm.Model.Merkle.Check.Open

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

/-- Row `q`: `rowW` words. -/
def rowK (rowW q : Nat) : List K := (List.range rowW).map fun w ↦ K.ofBits (q * 1000003 + w * 7 + 1)

/-- The committed word: each leaf the row behind `leafW - rowW` zero words. -/
def word (rowW leafW : Nat) : Word := fun q ↦ List.replicate (leafW - rowW) 0 ++ rowK rowW q

/-- The opening of `positions` in the tree of `2^h` leaves cut at `cut`, rows of `rowW` words,
leaves of `leafW`, the last `r` words given per position, with the group rows `bad` changes:
whether it is `openingBytes`. -/
def check (h cut rowW leafW r : Nat) (positions : List Nat) (bad : List (List UInt8) → List (List UInt8) := id) :
    Bool :=
  let T := Id.run (buildTreeM (m := Id) keccakF1600 h (word rowW leafW))
  let t : CutTree := ⟨2 ^ h, cut, fun j i ↦ (T.levels.getD j #[]).getD i default⟩
  let groupRows := (t.groupPositions positions).map fun q ↦ (rowK rowW q).flatMap K.toBytes
  let row := fun q ↦ (word rowW leafW q).drop ((word rowW leafW q).length - r)
  t.opening keccakF1600 positions rowW leafW (bad groupRows) row == T.openingBytes r positions

#guard check 6 2 2 4 2 [9, 1, 10, 3, 33, 9]
#guard check 6 2 1 40 1 [63, 0, 62, 1, 31]
#guard check 6 3 3 3 2 [17, 16, 40]
#guard check 6 0 2 2 2 [63, 0, 5, 5]
#guard check 4 4 2 2 1 [0, 15, 7]
#guard check 5 2 2 2 2 []
-- A wrong row of an opened group (leaf `8`, the sibling of position `9`) changes the opening.
#guard !check 6 2 2 4 2 [9, 1, 10, 3, 33, 9] fun rows ↦ rows.set 4 ((rows.getD 4 []).set 0 1)

/-- A permutation for the large tree, Keccak's first round only: the builder and the opening are
generic in the permutation, which the trees above run in full, and a tree of `2^12` leaves hashes
it `2^13` times over, twice. -/
def round1 (a : KeccakState) : KeccakState := Keccak.round a (keccakRC.getD 0 0)

/-- The tree of `2^12` one-word leaves built from blocks of `2^10` absorbed out of order, cut at
`CUT`, opened at `positions`: whether it is `openingBytes`, for the permutation `round1`. -/
def checkBuilt (positions : List Nat) : Bool :=
  let rows := fun k ↦ (List.range (2 ^ 10)).map fun i ↦ (rowK 1 (k * 2 ^ 10 + i)).flatMap K.toBytes
  let st := Builder.absorbAll round1 10 rows [3, 1, 0, 2] (Builder.new (2 ^ 12) 1 1 1 4)
  match st.finish with
  | none => false
  | some t =>
    let groupRows := (t.groupPositions positions).map fun q ↦ (rowK 1 q).flatMap K.toBytes
    t.cut == 4 && t.opening round1 positions 1 1 groupRows (rowK 1) ==
      (Id.run (buildTreeM (m := Id) round1 12 (word 1 1))).openingBytes 1 positions

#guard checkBuilt [4095, 7, 2048, 7, 15, 16]

end ProverAsm.Model.Merkle.Check.Open
