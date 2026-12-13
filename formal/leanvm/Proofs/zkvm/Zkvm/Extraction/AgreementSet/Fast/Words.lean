module

public import Zkvm.Extraction.AgreementSet.Fast.Preimage
public import Zkvm.Extraction.AgreementSet.Lite
public import Zkvm.Verifier.Load
public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The committed words, on the dictionary

`wordsGo` (`AgreementSet/Lite.lean`) with its preimages read from the dictionary's index (`preimageInD`,
`Preimage.lean`), the dictionary an argument, never captured:

* `leavesGo`: a root's leaves, left to right, onto an accumulator (no array is appended), equal
  to `subtreeLeavesWith` at `preimageInD d` (`leavesGo_eq`);
* `wordsGoD`: every root's word, `wordsGo`'s wherever the dictionary's leaves are the index's
  (`wordsGoD_eq`).
-/

namespace LeanVM.Extraction.AgreementSet.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol Pcs.Whir.Sound Snark.Extraction Common
  Common.Parameters
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AgreementSet LeanVM.Ram Common
  Cost.Ram

@[expose] public section

attribute [local instance] lexOrd

/-- `leafOfWith` at `preimageInD d`. -/
def leafOfD (d : Dict) (w : ℕ) (dg : Digest256) : List K :=
  match preimageInD d dg (8 * w) with
  | some x => bytesWords w x
  | none => List.replicate w 0

/-- The `2^h` leaves of `w` words under `dg`, then `acc`. -/
def leavesGo (d : Dict) (w : ℕ) :
    ℕ → Digest256 → List (List K) → List (List K)
  | 0, dg, acc => leafOfD d w dg :: acc
  | h + 1, dg, acc =>
    match preimageInD d dg 64 with
    | some x =>
      match splitNode x with
      | (l, r) => leavesGo d w h l (leavesGo d w h r acc)
    | none => List.replicate (2 ^ (h + 1)) (List.replicate w 0) ++ acc

theorem leavesGo_eq (d : Dict) (w : ℕ) : ∀ (h : ℕ) (dg : Digest256)
    (acc : List (List K)),
    leavesGo d w h dg acc = (subtreeLeavesWith (preimageInD d) w h dg).toList ++ acc
  | 0, dg, acc => by
    simp only [leavesGo, subtreeLeavesWith, leafOfD, leafOfWith, List.singleton_append]
    rfl
  | h + 1, dg, acc => by
    simp only [leavesGo, subtreeLeavesWith]
    cases preimageInD d dg 64 with
    | none => simp
    | some x => simp only [leavesGo_eq d w h, Array.toList_append, List.append_assoc]

/-- A root's leaves, `(root, height, width, row)`. -/
def leavesD (d : Dict) (x : Digest256 × ℕ × ℕ × ℕ) : Array (List K) :=
  (leavesGo d x.2.2.1 x.2.1 x.1 []).toArray

theorem leavesD_eq (d : Dict) (x : Digest256 × ℕ × ℕ × ℕ) :
    leavesD d x = subtreeLeavesWith (preimageInD d) x.2.2.1 x.2.1 x.1 := by
  rw [leavesD, leavesGo_eq, List.append_nil, Array.toArray_toList]

/-- Root `i`'s word, column by column (`wordArrOf`). -/
def wordArrD (d : Dict) (μ R i : ℕ) (x : Digest256 × ℕ × ℕ × ℕ) : AV :=
  laneRows (2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1)) i (leavesD d x) x.2.1 x.2.2.1

/-- **Every root's word from root `i` on** (`wordsGo`). -/
def wordsGoD (d : Dict) (μ R : ℕ) : ℕ → List (Digest256 × ℕ × ℕ × ℕ) → List AV
  | _, [] => []
  | i, x :: xs => wordArrD d μ R i x :: wordsGoD d μ R (i + 1) xs

theorem wordsGoD_eq {d : Dict} {I : SortedMap (List UInt64 × ℕ) Hits}
    (hI : ∀ x, leavesD d x = leavesAt I x) (μ R : ℕ) :
    ∀ (i : ℕ) (roots : List (Digest256 × ℕ × ℕ × ℕ)), wordsGoD d μ R i roots = wordsGo μ R I i roots
  | _, [] => rfl
  | i, x :: xs => by
    rw [wordsGoD, wordsGo, wordsGoD_eq hI μ R (i + 1) xs, wordArrD, wordArrOf, hI]

end

end LeanVM.Extraction.AgreementSet.Direct
