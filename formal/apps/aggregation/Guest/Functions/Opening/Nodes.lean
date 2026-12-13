/-
  Guest.Functions.Opening.Nodes

  Words read off the memory and a frame, and a path's nodes level by level.
-/

module

public import Guest.Functions.Opening.Interface
import Guest.Functions.Merkle.Climb
public import Snark.Sponge.KeccakHash
import Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
# Words and nodes

What the opening's witness reads (`memRead`, `digestOfCells`, `gLog7`, `recPos`, `oqSibsOf`), and
a climb one level at a time (`climbNode_succ`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Common.KeccakHash Iop Snark.KeccakHash
open Common Common.Parameters

@[expose] public section

variable {rd : Reader}

/-! ## Reading words -/

/-- The memory's word at `p·g^off` (`0` where it has none). -/
def memRead (rd : Reader) (p : E) (off : ℕ) : E := (rd (p.limb 0 * Common.Parameters.addressOfIndex
    off)).getD 0

/-- The `n` words of the run at `p`. -/
def readN (rd : Reader) (p : E) (n : ℕ) : List E := (List.range n).map (memRead rd p)

/-- The digest of two cells. -/
def digestOfCells (a b : E) : Digest256 := digestFromHalves (a, b)

/-- The exponent `n < 128` of `x = g^n` (`0` for any other word). -/
def gLog7 (x : E) : ℕ := ((List.range 128).find? fun n ↦ decide (gen ^ n = x)).getD 0

/-- The position the record at `query` holds: the bit pattern of its first cell. -/
def recPos (rd : Reader) (query : E) : ℕ := kToNat ((memRead rd query 0).limb 0)

/-- The siblings below the cap, read off the hinted cells of the walk whose run's address is at
`A` (`walk_path`, inline): level `l`'s at `oqSib A l` and the next cell. -/
def oqSibsOf (pd A : ℕ) (σ : Val) : List Digest256 :=
  (List.range pd).map fun l ↦ digestOfCells (σ (.n (oqSib A l))) (σ (.n (oqSib A l + 1)))

/-- **The exponent of a small power of `g`.** -/
theorem gLog7_gen_pow {v : ℕ} (hv : v < 128) : gLog7 (gen ^ v) = v := by
  unfold gLog7
  have : (List.range 128).find? (fun n ↦ decide (gen ^ n = gen ^ v)) = some v := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp, v, by simpa using hv, by simp, fun j hj ↦ ?_⟩
    simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
    intro h
    have := gen_pow_inj (by omega) (by omega) h
    omega
  rw [this]; rfl

theorem memRead_of_load {p : E} {off : ℕ} {v : E} (h : LoadHolds rd p off v) :
    memRead rd p off = v := by
  unfold memRead; rw [h.2]; rfl

theorem digestOfCells_halves (d : Digest256) :
    digestOfCells (digestHalves d).1 (digestHalves d).2 = d := by
  unfold digestOfCells
  rw [Prod.mk.eta, digestOfScalars_digestScalars]

/-! ## A path's nodes -/

theorem climbNode_zero (leaf : Digest256) (q : ℕ) (sibs : List Digest256) :
    climbNode leaf q sibs 0 = leaf := by
  rw [climbNode, List.take_zero, climbD_nil]

/-- One level of a climb: the node hashed with its sibling on the side its position's bit names. -/
theorem climbNode_succ {leaf : Digest256} {q : ℕ} {sibs : List Digest256} {l : ℕ}
    (hl : l < sibs.length) :
    climbNode leaf q sibs (l + 1) =
      if q / 2 ^ l % 2 = 0 then hashPair (climbNode leaf q sibs l) (sibs.getD l default)
      else hashPair (sibs.getD l default) (climbNode leaf q sibs l) := by
  unfold climbNode
  rw [List.take_add_one, List.getElem?_eq_getElem hl, Option.toList_some, climbD_snoc,
    List.length_take, Nat.min_eq_left hl.le, List.getD_eq_getElem _ _ hl]

end
end LeanVM.Guest.Functions
