module

public import LeanVM.Protocol.Extraction.AS.Lite

open EthLib.Cryptography.Hash.Keccak (State keccakF Lanes4)

/-!
# The committed words, on the dictionary

`wordsGo` (`AS/Lite.lean`) with its preimages read from the store of the transcript's sponge
graph (`graphPreimage`, EthLib's `preimage256`), the dictionary an argument, never captured:

* `leavesGo`: a root's leaves, left to right, onto an accumulator (no array is appended), equal
  to `subtreeLeaves` at `graphPreimage d` (`leavesGo_eq`);
* **`wordsGoD`**: every root's word, `wordsGo`'s (`wordsGoD_eq`).
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Whir.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Ram Common

@[expose] public section

/-- `leafOf` at `graphPreimage d`. -/
def leafOfD (d : Dict) (w : ℕ) (dg : Lanes4) : List K :=
  match graphPreimage d dg (8 * w) with
  | some x => bytesWords w x
  | none => List.replicate w 0

/-- The `2^h` leaves of `w` words under `dg`, then `acc`. -/
def leavesGo (d : Dict) (w : ℕ) :
    ℕ → Lanes4 → List (List K) → List (List K)
  | 0, dg, acc => leafOfD d w dg :: acc
  | h + 1, dg, acc =>
    match graphPreimage d dg 64 with
    | some x =>
      match splitNode x with
      | (l, r) => leavesGo d w h l (leavesGo d w h r acc)
    | none => List.replicate (2 ^ (h + 1)) (List.replicate w 0) ++ acc

theorem leavesGo_eq (d : Dict) (w : ℕ) : ∀ (h : ℕ) (dg : Lanes4)
    (acc : List (List K)),
    leavesGo d w h dg acc = (subtreeLeaves (graphPreimage d) w h dg).toList ++ acc
  | 0, dg, acc => by
    simp only [leavesGo, subtreeLeaves, leafOfD, leafOf, List.singleton_append]
    rfl
  | h + 1, dg, acc => by
    simp only [leavesGo, subtreeLeaves]
    cases graphPreimage d dg 64 with
    | none => simp
    | some x => simp only [leavesGo_eq d w h, Array.toList_append, List.append_assoc]

/-- A root's leaves, `(root, height, width)`. -/
def leavesD (d : Dict) (x : Lanes4 × ℕ × ℕ) : Array (List K) :=
  (leavesGo d x.2.2 x.2.1 x.1 []).toArray

theorem leavesD_eq (d : Dict) (x : Lanes4 × ℕ × ℕ) : leavesD d x = leavesAt d x := by
  rw [leavesD, leavesGo_eq, List.append_nil, Array.toArray_toList]
  rfl

/-- Root `i`'s word, column by column (`wordArrOf`). -/
def wordArrD (d : Dict) (μ R i : ℕ) (x : Lanes4 × ℕ × ℕ) : AV :=
  laneRows (2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1)) i (leavesD d x) x.2.1 x.2.2

/-- **Every root's word from root `i` on** (`wordsGo`). -/
def wordsGoD (d : Dict) (μ R : ℕ) : ℕ → List (Lanes4 × ℕ × ℕ) → List AV
  | _, [] => []
  | i, x :: xs => wordArrD d μ R i x :: wordsGoD d μ R (i + 1) xs

theorem wordsGoD_eq (d : Dict) (μ R : ℕ) :
    ∀ (i : ℕ) (roots : List (Lanes4 × ℕ × ℕ)), wordsGoD d μ R i roots = wordsGo μ R d i roots
  | _, [] => rfl
  | i, x :: xs => by
    rw [wordsGoD, wordsGo, wordsGoD_eq d μ R (i + 1) xs, wordArrD, wordArrOf, leavesD_eq]

end

end LeanVM.Extraction.AS.Direct
