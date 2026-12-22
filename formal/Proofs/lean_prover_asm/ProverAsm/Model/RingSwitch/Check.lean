import ProverAsm.Model.RingSwitch.Prove
import ProverAsm.Model.RingSwitch.Fold
import Fast.FieldCopy
import Fast.Copy

/-!
# The ring switch's model on concrete inputs

`apply_map` and `RingWeight::apply` of the coordinate weights against `ringPhi`, the transposition's
bits, `prove_finish_deferred`'s target against `ringTarget`, and `add_chunk` against the ring
claim's values `(eqTable point).map (ringPhi f g)`, on pseudo-random slices and
challenges, run on the copies compiled with the fields' fast forms.
-/

fast_copy_modules_complete Spec.Prover.Mle Spec.Verifier.RingSwitch Spec.Prover.Whir ProverAsm.Model.RingSwitch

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

/-- `add_chunk` of the weights scaled by `scalar 9` on `n` entries from `start`, for a point of `μ`
coordinates, against `addClaim`'s ring values `Φ(eq(point, start + k))`. -/
def chunkCheck (μ start n : Nat) : Bool :=
  let point := (List.range μ).map fun i ↦ scalar (i + 200)
  let out := Array.ofFn (n := n) fun j ↦ scalar (j.val + 300)
  let r := addChunk (RingWeight.fold (weights.map (scalar 9 * ·)) point) start out
  let eq := eqTable point
  r.size == n && (List.range n).all fun k ↦
    r.getD k 0 == out.getD k 0 + scalar 9 * ringPhi f g (eq.getD (start + k) 0)

-- Runs across blocks of `eq_lo` (16 entries), and a run longer than `BLOCK` (`eq_lo` of 128).
#guard chunkCheck 6 13 40
#guard chunkCheck 14 50 70

end ProverAsm.Model.RingSwitch.Check
