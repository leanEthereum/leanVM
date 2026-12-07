/-
  Rv64mc.Proof.Merkle.RootP

  For `MerklePath::root`'s proof: the digest after the path's first `j` levels (`climbTo`), the Model's fold over the
  first `j` siblings, from the leaf's hash (`climbTo_zero`) to the root (`climbTo_length`) a level at a time
  (`climbTo_succ`, `next_digest`), every digest 32 bytes (`length_keccakHashRust`, `length_climbTo`); the shift
  amount the loop computes (`shamt`); and tactics for the saved registers' slots after `hash_pair` and `hash_leaf`.

  ## Main definitions

  * `climbTo`

  ## Main results

  * `climbTo_zero`, `climbTo_succ`, `climbTo_length`, `length_keccakHashRust`, `length_climbTo`, `shamt`,
    `next_digest`
-/

import Rv64mc.Proof.Merkle.HashPairP
import Rv64mc.Tactic.Sym
import Rv64mc.Proof.Hash.KeccakHashT
import Rv64mc.Proof.Runtime.CopyT
import Rv64mc.Proof.Runtime.FinishGrow
import Rv64mc.Proof.Runtime.Alloc
import Rv64mc.Proof.Transcript.Common

namespace Rv64mc.Proof.Merkle.RootP

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Hash
open Rv64mc.Spec.Transcript (ArrayAt)

/-- The digest after the path's first `j` levels. -/
def climbTo (P : Model.MerklePathRust) (j : Nat) : List (BitVec 8) :=
  (P.siblings.zipIdx.take j).foldl (Model.rootStep P.leafIndex) (Model.hashLeafRust P.leaf)

theorem climbTo_zero (P : Model.MerklePathRust) : climbTo P 0 = Model.hashLeafRust P.leaf := by
  simp [climbTo]

theorem climbTo_succ (P : Model.MerklePathRust) {j : Nat} (hj : j < P.siblings.length) :
    climbTo P (j + 1) = Model.rootStep P.leafIndex (climbTo P j) (P.siblings[j], j) := by
  simp [climbTo, List.take_add_one, List.getElem?_zipIdx, List.getElem?_eq_getElem hj]

theorem climbTo_length (P : Model.MerklePathRust) : climbTo P P.siblings.length = P.root := by
  simp [climbTo, Model.MerklePathRust.root, List.take_of_length_le]

/-- A Keccak-256 digest has 32 bytes. -/
theorem length_keccakHashRust (d : List (BitVec 8)) : (Model.keccakHashRust d).length = 32 := by
  simp [Model.keccakHashRust, List.length_flatMap, Model.length_toLeBytes]

theorem length_climbTo (P : Model.MerklePathRust) (j : Nat) : (climbTo P j).length = 32 := by
  unfold climbTo
  generalize P.siblings.zipIdx.take j = l
  induction l using List.reverseRecOn with
  | nil => exact length_keccakHashRust _
  | append_singleton l a _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Model.rootStep]
    split <;> exact length_keccakHashRust _

/-- The shift amount `j & 63` the loop computes. -/
theorem shamt (j : Nat) : (BitVec.ofNat 64 j &&& 63#64).toNat = j % 64 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (63#64).toNat = 2 ^ 6 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide)]

/-- One level of the climb, the two digests named. -/
theorem next_digest {P : Model.MerklePathRust} {j : Nat} (hj : j < P.siblings.length) {cur sib : List (BitVec 8)}
    (hcur : cur = climbTo P j) (hsib : sib = P.siblings[j]) :
    climbTo P (j + 1) = if P.leafIndex >>> (BitVec.ofNat 64 j &&& 63#64).toNat &&& 1#64 = 0#64 then
      Model.hashPairRust cur sib else Model.hashPairRust sib cur := by
  subst hcur hsib
  rw [climbTo_succ P hj, Model.rootStep, shamt]

end Rv64mc.Proof.Merkle.RootP
