import ProverAsm.Model.Merkle.Builder
import Fast.FieldCopy

/-!
# The Merkle builder on concrete trees

Trees built from blocks absorbed out of order, finished, against `buildTreeM`: a small uncut tree
of direct leaves, one of staged leaves behind two zero blocks, and a cut tree of `2^12` leaves.
-/

namespace ProverAsm.Model.Merkle.Check

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

/-- Row `q` of a matrix: `row - data` zero words, then `data` words. -/
def rowK (rowW dataW q : Nat) : List K :=
  List.replicate (rowW - dataW) 0 ++ (List.range dataW).map fun w ↦ K.ofBits (q * 1000003 + w * 7 + 1)

/-- The committed word: each leaf the row zero-padded to `leaf` words. -/
def word (rowW dataW leafW : Nat) : Word := fun q ↦ List.replicate (leafW - rowW) 0 ++ rowK rowW dataW q

def rowBytes (rowW dataW q : Nat) : List UInt8 := (rowK rowW dataW q).flatMap K.toBytes

/-- The tree of `2^h` leaves from blocks of `2^b` leaves absorbed in the order `order`: whether it
finishes, its root is `buildTreeM`'s and its nodes from the cut up are. -/
def check (h b rowW dataW leafW : Nat) (order : List Nat) : Bool :=
  let st0 := Builder.new (2 ^ h) rowW dataW leafW 4
  let st := order.foldl (fun st blk ↦
    st.absorb keccakF1600 (blk * 2 ^ b) ((List.range (2 ^ b)).map fun i ↦ rowBytes rowW dataW (blk * 2 ^ b + i)))
    st0
  let spec := Id.run (buildTreeM (m := Id) keccakF1600 h (word rowW dataW leafW))
  match st.finish with
  | none => false
  | some t =>
    t.root == spec.root && (List.range (h + 1 - st.cut)).all fun d ↦
      (List.range (2 ^ (h - (st.cut + d)))).all fun i ↦
        t.node (st.cut + d) i == (spec.levels.getD (st.cut + d) #[]).getD i default

#guard check 4 2 2 2 2 [2, 0, 3, 1]
#guard check 4 3 3 2 40 [1, 0]
#guard check 12 10 1 1 1 [3, 1, 0, 2]
-- A missing block leaves the tree unfinished.
#guard (Builder.new 16 2 2 2 4 |>.absorb keccakF1600 0
  ((List.range 4).map fun i ↦ rowBytes 2 2 i)).finish.isNone

end ProverAsm.Model.Merkle.Check
