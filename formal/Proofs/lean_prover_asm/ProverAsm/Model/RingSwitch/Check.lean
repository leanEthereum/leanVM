import ProverAsm.Model.RingSwitch.Prove
import Fast.FieldCopy
import Fast.Copy

/-!
# The ring switch's model on concrete inputs

`apply_map` and `RingWeight::apply` of the coordinate weights against `ringPhi`, the transposition's
bits, and `prove_finish_deferred`'s target against `ringTarget`, on pseudo-random slices and
challenges, run on the copies compiled with the fields' fast forms.
-/

fast_copy_modules_complete Spec.Verifier.RingSwitch Spec.Prover.Whir ProverAsm.Model.RingSwitch

namespace ProverAsm.Model.RingSwitch.Check

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Prover

/-- A pseudo-random scalar. -/
def scalar (n : Nat) : E :=
  ⟨K.ofBits (n * 0x9e3779b97f4a7c15 + 1), K.ofBits (n * 0xc2b2ae3d27d4eb4f + 7),
    K.ofBits (n * 0x165667b19e3779f9 + 11)⟩

def challenges : List E := (List.range 16).map fun i ↦ scalar (i + 100)

def slices (seed : Nat) : List E := (List.range 64).map fun i ↦ scalar (i * 3 + seed)

def weights : Array E := buildCoordinateWeights challenges

def f : List E := challenges.take ringMapWidth
def g : List E := challenges.drop ringMapWidth

-- `apply_map` and `RingWeight::apply` are `Φ`.
#guard (List.range 4).all fun n ↦ applyMap (scalar n) challenges == ringPhi f g (scalar n)
#guard (List.range 4).all fun n ↦ RingWeight.apply weights (scalar n) == ringPhi f g (scalar n)
#guard RingWeight.apply (weights.map (scalar 9 * ·)) (scalar 5) == scalar 9 * ringPhi f g (scalar 5)
#guard RingWeight.apply weights 0 == 0

-- The transposition: bit `j` of word `w` is bit `w` of slice `j`.
#guard
  let s := (slices 1).toArray
  let t := transposeSHat s
  t.size == 192 && (List.range 192).all fun w ↦ (List.range 64).all fun j ↦
    (t.getD w 0).toBitVec.getLsbD j == bitE (s.getD j 0) ⟨w / 64 % 3, Nat.mod_lt _ (by decide)⟩ (w % 64)

-- The target, and the scan of a word.
#guard (List.range 2).all fun seed ↦
  sumcheckClaim (slices seed).toArray weights == ringTarget (slices seed) f g
#guard scanBits 64 0x8000_0000_0000_0005 == [0, 2, 63]

end ProverAsm.Model.RingSwitch.Check
