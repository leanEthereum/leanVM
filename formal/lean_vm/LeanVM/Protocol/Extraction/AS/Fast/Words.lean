module

public import LeanVM.Protocol.Extraction.AS.Fast.Nodes
public import LeanVM.Protocol.Extraction.AS.Lite

/-!
# The committed words, on the dictionary

`wordsGo` (`AS/Lite.lean`) with its preimages read from the dictionary's index (`preimageInN`,
`Nodes.lean`), the dictionary an argument, never captured:

* `leavesGo`: a root's leaves, left to right, onto an accumulator (no array is appended), equal
  to `subtreeLeavesWith` at `preimageInN d` (`leavesGo_eq`);
* `wordsGoD`: every root's word;
* **`wordsGoD_transcriptIndexN`**: on the index `transcriptIndexN` builds at the roots' longest
  lookup (`capOf`), from a dictionary whose tables `tagIn` to `tagNode` are empty, the words are
  `wordsGo`'s on `transcriptIndex`.
-/

namespace LeanVM.Extraction.AS.Direct

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Whir.Sound
open LeanVM.Extraction LeanVM.Extraction.Fast LeanVM.Extraction.AS LeanVM.Ram Common

@[expose] public section

attribute [local instance] lexOrd

/-- `leafOfWith` at `preimageInN d`. -/
def leafOfD (d : Dict) (w : ℕ) (dg : Digest256) : List K :=
  match preimageInN d dg (8 * w) with
  | some x => bytesWords w x
  | none => List.replicate w 0

/-- The `2^h` leaves of `w` words under `dg`, then `acc`. -/
def leavesGo (d : Dict) (w : ℕ) :
    ℕ → Digest256 → List (List K) → List (List K)
  | 0, dg, acc => leafOfD d w dg :: acc
  | h + 1, dg, acc =>
    match preimageInN d dg 64 with
    | some x =>
      match splitNode x with
      | (l, r) => leavesGo d w h l (leavesGo d w h r acc)
    | none => List.replicate (2 ^ (h + 1)) (List.replicate w 0) ++ acc

theorem leavesGo_eq (d : Dict) (w : ℕ) : ∀ (h : ℕ) (dg : Digest256)
    (acc : List (List K)),
    leavesGo d w h dg acc = (subtreeLeavesWith (preimageInN d) w h dg).toList ++ acc
  | 0, dg, acc => by
    simp only [leavesGo, subtreeLeavesWith, leafOfD, leafOfWith, List.singleton_append]
    rfl
  | h + 1, dg, acc => by
    simp only [leavesGo, subtreeLeavesWith]
    cases preimageInN d dg 64 with
    | none => simp
    | some x => simp only [leavesGo_eq d w h, Array.toList_append, List.append_assoc]

/-- A root's leaves, `(root, height, width)`. -/
def leavesD (d : Dict) (x : Digest256 × ℕ × ℕ) : Array (List K) :=
  (leavesGo d x.2.2 x.2.1 x.1 []).toArray

theorem leavesD_eq (d : Dict) (x : Digest256 × ℕ × ℕ) :
    leavesD d x = subtreeLeavesWith (preimageInN d) x.2.2 x.2.1 x.1 := by
  rw [leavesD, leavesGo_eq, List.append_nil, Array.toArray_toList]

/-- Root `i`'s word, column by column (`wordArrOf`). -/
def wordArrD (d : Dict) (μ R i : ℕ) (x : Digest256 × ℕ × ℕ) : AV :=
  laneRows (2 ^ ((lvC μ R i).1 + (lvC μ R i).2.1)) i (leavesD d x) x.2.1 x.2.2

/-- **Every root's word from root `i` on** (`wordsGo`). -/
def wordsGoD (d : Dict) (μ R : ℕ) : ℕ → List (Digest256 × ℕ × ℕ) → List AV
  | _, [] => []
  | i, x :: xs => wordArrD d μ R i x :: wordsGoD d μ R (i + 1) xs

theorem wordsGoD_eq {d : Dict} {I : SortedMap (List UInt64 × ℕ) Hits}
    (hI : ∀ x, leavesD d x = leavesAt I x) (μ R : ℕ) :
    ∀ (i : ℕ) (roots : List (Digest256 × ℕ × ℕ)), wordsGoD d μ R i roots = wordsGo μ R I i roots
  | _, [] => rfl
  | i, x :: xs => by
    rw [wordsGoD, wordsGo, wordsGoD_eq hI μ R (i + 1) xs, wordArrD, wordArrOf, hI]

/-- **The words on the dictionary's index are `wordsGo`'s on `transcriptIndex`.** -/
theorem wordsGoD_transcriptIndexN (qs : List (PermutationQuery KeccakState × KeccakState))
    {d : Dict} (hi : Fresh d tagIn) (ho : Fresh d tagOut) (hc : Fresh d tagCap)
    (hp : Fresh d tagPre) (hn : Fresh d tagNode) (μ R : ℕ) (roots : List (Digest256 × ℕ × ℕ)) :
    wordsGoD (transcriptIndexN qs (capOf roots) d) μ R 0 roots =
      wordsGo μ R (transcriptIndex qs (capOf roots)) 0 roots :=
  wordsGoD_eq (fun x ↦ by
    rw [leavesD_eq, leavesAt, leavesIn]
    exact subtreeLeavesWith_congr (fun _ ↦ preimageInN_transcriptIndexN qs _ hi ho hc hp hn _ _)
      (fun _ ↦ preimageInN_transcriptIndexN qs _ hi ho hc hp hn _ _) _ _) μ R 0 roots

end

end LeanVM.Extraction.AS.Direct
