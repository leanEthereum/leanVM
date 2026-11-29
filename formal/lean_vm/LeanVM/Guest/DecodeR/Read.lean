module

public import LeanVM.Guest.DecodeR.Decode
public import LeanVM.Guest.Sites.Check
import LeanVM.ToMathlib.List

/-!
# The readers' reads, the dictionary an argument

The readers of `decodeR2` (`DecodeR/Decode2.lean`) take the dictionary `d` as an argument and
never capture it in a closure (the RAM's compiler forbids it): every read through `d` is one of
these, applied in full, a list of them by recursion.

* `wordR d L a`: the memory's word at `a` (`rdR`), `0` where none; `wordsFromR d L a n`: the `n`
  words from `a` on, each address the last's times `g` (`wordsFrom`);
* `frR d j args rets`: the frame the entry map holds for function `j`'s call (`framesR`'s
  lookup); `fwR d L fo c`: the word in cell `c` of the frame `fo`, `0` with none; `fwList`, a list
  of cells' words. **`framesR_n`**: `framesR`'s value `v` is the word at the function's cell of
  `v` (`Sites.cellOf`);
* `gLogR d dl₀`: `B1.Main.gLog` off the table's logarithm (`gLogWith (dlR d dl₀)`), `gLogList`;
  `cursorLenR` (`cursorLenWith (dlR d dl₀)`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Located LeanVM.Guest.Fast
open LeanVM.Ram

@[expose] public section

variable {κ : ℕ}

/-! ## The memory -/

/-- The memory's word at `a`, `0` where none. -/
def wordR (d : Dict) (L : MemoryImage κ) (a : K) : E := (rdR d L a).getD 0

/-- The `n` words from `a` on, each address the last's times `g` (`wordsFrom`). -/
def wordsFromR (d : Dict) (L : MemoryImage κ) : K → ℕ → List E
  | _, 0 => []
  | a, n + 1 => wordR d L a :: wordsFromR d L (a * Parameters.g) n

theorem wordsFromR_eq (d : Dict) (L : MemoryImage κ) :
    ∀ a n, wordsFromR d L a n = wordsFrom (rdR d L) a n
  | _, 0 => rfl
  | _, n + 1 => congrArg (_ :: ·) (wordsFromR_eq d L _ n)

/-! ## Frames -/

/-- The frame the entry map holds for function `j`'s call on `args`, `rets`. -/
def frR (d : Dict) (j : ℕ) (args rets : List E) : Option K :=
  emGet d (callKey (canonIndex j) args rets)

/-- The word in cell `c` of the frame `fo`, `0` with no frame. -/
def fwR (d : Dict) (L : MemoryImage κ) (fo : Option K) (c : ℕ) : E :=
  match fo with
  | some fp => wordR d L (fp * addressOfIndex c)
  | none => 0

/-- **The frame map's value `v` is the word at the function's cell of `v`.** -/
theorem framesR_n (d : Dict) (L : MemoryImage κ) (j : ℕ) (args rets : List E) (v : ℕ) :
    framesR d L j args rets (.n v) =
      fwR d L (frR d j args rets) (Sites.cellOf (canonIndex j) v) := by
  unfold framesR frR
  cases emGet d (callKey (canonIndex j) args rets) <;> rfl

/-- The words of the frame `fo` at the cells `cs`. -/
def fwList (d : Dict) (L : MemoryImage κ) (fo : Option K) : List ℕ → List E
  | [] => []
  | c :: cs => fwR d L fo c :: fwList d L fo cs

theorem fwList_eq (d : Dict) (L : MemoryImage κ) (fo : Option K) :
    ∀ cs, fwList d L fo cs = cs.map (fwR d L fo)
  | [] => rfl
  | _ :: cs => congrArg (_ :: ·) (fwList_eq d L fo cs)

theorem fwList_map (d : Dict) (L : MemoryImage κ) (fo : Option K) {α : Type} (f : α → ℕ)
    (l : List α) : fwList d L fo (l.map f) = l.map fun a ↦ fwR d L fo (f a) := by
  rw [fwList_eq, List.map_map]
  rfl

theorem getD_toArray_map_range {α : Type} (f : ℕ → α) (x : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).toArray.getD i x = f i := by
  rw [List.getD_toArray]
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_map_range {α : Type} (f : ℕ → α) (x : α) {n i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i x = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ## Logarithms -/

theorem idxBelow_lt (w : ℕ) : ∀ (tab : List ℕ) (i m : ℕ), 0 < m → idxBelow w tab i m < i + m
  | [], _, _, hm => by simp only [idxBelow]; omega
  | _ :: _, _, 0, hm => absurd hm (by omega)
  | t :: ts, i, m + 1, _ => by
    simp only [idxBelow]
    split
    · omega
    · rcases m with _ | m
      · cases ts <;> simp only [idxBelow] <;> omega
      · have := idxBelow_lt w ts (i + 1) (m + 1) (by omega)
        omega

theorem logGTWith_lt (lanes : List ℕ) (x : E) {b : ℕ} (hb : 0 < b) : logGTWith lanes x b < b := by
  unfold logGTWith
  split
  · simpa using idxBelow_lt _ lanes 0 b hb
  · exact hb


/-- `B1.Main.gLog` off the table's logarithm: the exponent below `2^34`, `0` if none. -/
def gLogR (d : Dict) (dl₀ : K → Option ℕ) (x : E) : ℕ :=
  match dlR d dl₀ (x.limb 0) with
  | some n => if n < 2 ^ 34 then n else 0
  | none => 0

theorem gLogR_eq {d : Dict} {dl₀ : K → Option ℕ} (h : DiscreteLogSpec (dlR d dl₀)) (x : E) :
    gLogR d dl₀ x = B1.Main.gLog x := by
  rw [← gLogWith_eq h]
  rfl

/-- `gLogR` of each word. -/
def gLogList (d : Dict) (dl₀ : K → Option ℕ) : List E → List ℕ
  | [] => []
  | x :: xs => gLogR d dl₀ x :: gLogList d dl₀ xs

theorem gLogList_eq (d : Dict) (dl₀ : K → Option ℕ) :
    ∀ xs, gLogList d dl₀ xs = xs.map (gLogR d dl₀)
  | [] => rfl
  | _ :: xs => congrArg (_ :: ·) (gLogList_eq d dl₀ xs)

/-- `cursorLenWith` off the table's logarithm. -/
def cursorLenR (d : Dict) (dl₀ : K → Option ℕ) (p q : E) : ℕ :=
  let a := limbQuot p q
  ((dlR d dl₀ a).filter fun n ↦
    n ≤ 2 ^ 32 ∧ q = E.ofLimbs (p.limb 0 * a) (p.limb 1 * a)).getD 0

theorem cursorLenR_eq (d : Dict) (dl₀ : K → Option ℕ) (p q : E) :
    cursorLenR d dl₀ p q = cursorLenWith (dlR d dl₀) p q := rfl

end

end LeanVM.Guest.DecodeR
