module

public import LeanVM.Guest.DecodeR.Decode
public import LeanVM.Guest.Sites.Check
import LeanVM.ToMathlib.List
import LeanVM.Parameters.Generator

/-!
# The readers' reads, the dictionary an argument

The readers of `decodeSites` (`DecodeR/DecodeSites.lean`) take the dictionary `d` as an argument and
never capture it in a closure (the RAM's compiler forbids it): every read through `d` is one of
these, applied in full, a list of them by recursion.

* `wordsFromR d L a n`: the `n` words from `a` on (`wordR`, `DecodeR/Tables.lean`), each address
  the last's times `g` (`wordsFrom`);
* `frR d j args rets`: the frame the entry map holds for function `j`'s call (`framesR`'s
  lookup); `fwR d L fo c`: the word of the place code `c` in the frame `fo` (`placeWith`), `0`
  with none; `fwList`, a list of codes' words. **`framesR_n`**: `framesR`'s value `v` is the word
  of the function's place code of `v` (`Sites.cellOf`);
* `gLogR d dl₀`: `B1.Main.gLog` off the table's logarithm (`gLogWith (dlR d dl₀)`), `gLogList`;
  `cursorLenR` (`cursorLenWith (dlR d dl₀)`).
-/

namespace LeanVM.Guest.DecodeR

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest.Located LeanVM.Guest.Fast
open LeanVM.Ram

@[expose] public section

variable {κ : ℕ}

/-! ## The memory -/

/-- The `n` words from `a` on, each address the last's times `g` (`wordsFrom`). -/
def wordsFromR (d : Dict) (L : MemoryImage κ) : K → ℕ → List E
  | _, 0 => []
  | a, n + 1 => wordR d L a :: wordsFromR d L (a * Parameters.g) n

/-- They are `wordsFrom` of the reader of the dictionary's memory. -/
theorem wordsFromR_eq (d : Dict) (L : MemoryImage κ) :
    ∀ a n, wordsFromR d L a n = wordsFrom (rdR d L) a n
  | _, 0 => rfl
  | _, n + 1 => congrArg (_ :: ·) (wordsFromR_eq d L _ n)

/-! ## Frames -/

/-- The frame the entry map holds for function `j`'s call on `args`, `rets`. -/
def frR (d : Dict) (j : ℕ) (args rets : List E) : Option K :=
  emGet d (callKey (canonIndex j) args rets)

/-- The word of the place code `c` in the frame `fo` (`placeWith`): the cell `c` as its word, the
cell `c % 2^20` shifted by `g^(c / 2^20 - 1)` past `2^20`, `0` for the code `0` or with no
frame. -/
def fwR (d : Dict) (L : MemoryImage κ) (fo : Option K) (c : ℕ) : E :=
  match fo with
  | some fp =>
    if c = 0 then 0
    else if c < 2 ^ 20 then wordR d L (fp * addressOfIndex c)
    else wordR d L (fp * addressOfIndex (c % 2 ^ 20)) * ofK (addressOfIndex (c / 2 ^ 20 - 1))
  | none => 0

/-- With a frame, `fwR` is `placeWith` of the dictionary's read. -/
theorem fwR_some (d : Dict) (L : MemoryImage κ) (fp : K) (c : ℕ) :
    fwR d L (some fp) c = placeWith (rdR d L) fp c := rfl

/-- **The frame map's value `v` is the word of the function's place code of `v`.** -/
theorem framesR_n (d : Dict) (L : MemoryImage κ) (j : ℕ) (args rets : List E) (v : ℕ) :
    framesR d L j args rets (.n v) =
      fwR d L (frR d j args rets) (Sites.cellOf (canonIndex j) v) := by
  unfold framesR frR
  cases emGet d (callKey (canonIndex j) args rets) with
  | none => rfl
  | some fp =>
    -- through `placeWith`'s arguments: unfolding it would decide the code against `0` by evaluating
    -- the table of places
    rw [fwR_some]
    unfold Sites.cellOf
    congr 1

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

/-- **The exponent `k < b` with `x = g^k`, off the lane table** (`0` if none): one lookup where
`logGTWith` searches the lanes (`logGTR_eq`). -/
def logGTR (d : Dict) (x : E) (b : ℕ) : ℕ :=
  if IsInK x then
    match d.get (tagKey tagLanes (laneCode (x.limb 0))) with
    | 0 => 0
    | c + 1 => if c < b then c else 0
  else 0

theorem logGTR_lt (d : Dict) (x : E) {b : ℕ} (hb : 0 < b) : logGTR d x b < b := by
  unfold logGTR
  split
  · split
    · exact hb
    · split <;> omega
  · exact hb

open LeanVM.Guest.B1.Sig in
/-- **Off a lane table of the first `N ≥ b` powers, `b ≤ 256`, the lookup is the search.** -/
theorem logGTR_eq {d : Dict} {N : ℕ} (hd : PowsOK d tagLanes N) (hN : N ≤ 2 ^ 64 - 1) {b : ℕ}
    (hbN : b ≤ N) (hb : b ≤ 256) (x : E) : logGTR d x b = logGTWith gLanes x b := by
  classical
  rw [logGTWith_gLanes, ← logG_eq_logGT x hb]
  unfold logGTR
  by_cases h1 : IsInK x
  · simp only [h1, ↓reduceIte]
    have hx : ∀ k, x = ofK (addressOfIndex k) ↔ addressOfIndex k = x.limb 0 := fun k ↦ by
      rw [eq_ofK_iff]
      exact ⟨fun h ↦ (lane_inj h.2).symm, fun h ↦ ⟨h1, by rw [h]⟩⟩
    have hnone : (∀ k < b, addressOfIndex k ≠ x.limb 0) → logG x b = 0 := fun h ↦ by
      unfold logG
      rw [List.find?_eq_none.2 fun k hk ↦ by
        simpa only [decide_eq_true_eq, hx] using h k (List.mem_range.1 hk)]
      rfl
    rcases hg : d.get (tagKey tagLanes (laneCode (x.limb 0))) with _ | c
    · refine (hnone fun k hk h ↦ ?_).symm
      have := (hd _ k).2 ⟨by omega, h⟩
      rw [laneCode] at hg
      omega
    · obtain ⟨hcN, hc⟩ := (hd _ c).1 hg
      dsimp only
      split_ifs with hcb
      · exact (logG_eq hcb (by omega) ((hx c).2 hc)).symm
      · refine (hnone fun k hk h ↦ ?_).symm
        have := gpow_injOn (show k < 2 ^ 64 - 1 by omega) (show c < 2 ^ 64 - 1 by omega)
          (h.trans hc.symm)
        omega
  · simp only [h1, ↓reduceIte]
    symm
    unfold logG
    rw [List.find?_eq_none.2 fun k _ ↦ by
      simp only [decide_eq_true_eq, eq_ofK_iff]
      exact fun h ↦ h1 h.1]
    rfl

/-- `logGTR` of each word, by recursion: no closure holds the dictionary. -/
def logGTList (d : Dict) (b : ℕ) : List E → List ℕ
  | [] => []
  | x :: xs => logGTR d x b :: logGTList d b xs

/-- **The lane table holds the first `256` powers** (or more): every bound of the readers'
`logGTR`. -/
def Lanes256 (d : Dict) : Prop := ∃ N, PowsOK d tagLanes N ∧ N ≤ 2 ^ 64 - 1 ∧ 256 ≤ N

theorem Lanes256.logGTR_eq {d : Dict} (hl : Lanes256 d) {b : ℕ} (hb : b ≤ 256) (x : E) :
    logGTR d x b = logGTWith gLanes x b :=
  let ⟨_, hd, hN, h256⟩ := hl
  DecodeR.logGTR_eq hd hN (hb.trans h256) hb x

/-- `B1.Main.gLog` off the table's logarithm: the exponent below `2^34`, `0` if none. -/
def gLogR (d : Dict) (dl₀ : K → Option ℕ) (x : E) : ℕ :=
  match dlR d dl₀ (x.limb 0) with
  | some n => if n < 2 ^ 34 then n else 0
  | none => 0

theorem gLogR_eq {d : Dict} {dl₀ : K → Option ℕ} (h : DiscreteLogSpec (dlR d dl₀)) (x : E) :
    gLogR d dl₀ x = B1.Main.gLog x := by
  rw [← gLogWith_eq h]
  rfl

/-- **The exponent below `512` off the lane table**, `0` if the table has none below `512`: one
lookup, never the fallback logarithm. -/
def idxLogR (d : Dict) (x : E) : ℕ :=
  match d.get (tagKey tagLanes (laneCode (x.limb 0))) with
  | 0 => 0
  | c + 1 => if c < 512 then c else 0

/-- **The lane table holds the first `512` powers** (or more): the bound of the readers'
`idxLogR`. -/
def Lanes512 (d : Dict) : Prop := ∃ N, PowsOK d tagLanes N ∧ N ≤ 2 ^ 64 - 1 ∧ 512 ≤ N

theorem Lanes512.lanes256 {d : Dict} (hl : Lanes512 d) : Lanes256 d :=
  let ⟨N, hd, hN, h512⟩ := hl
  ⟨N, hd, hN, by omega⟩

/-- **Off a lane table of the first `512` powers, the lookup is `gLogR` where it is below `512`**,
else `0`. -/
theorem Lanes512.idxLogR_eq {d : Dict} (hl : Lanes512 d) {dl₀ : K → Option ℕ}
    (hdl : DiscreteLogSpec (dlR d dl₀)) (x : E) :
    idxLogR d x = if gLogR d dl₀ x < 512 then gLogR d dl₀ x else 0 := by
  obtain ⟨N, hd, -, h512⟩ := hl
  unfold idxLogR gLogR
  rcases hg : d.get (tagKey tagLanes (laneCode (x.limb 0))) with _ | c
  · rcases hn : dlR d dl₀ (x.limb 0) with _ | n
    · simp
    · have hs := (hdl _ n).1 hn
      have hnot : ¬n < 512 := fun hlt ↦ by
        have := (hd _ n).2 ⟨by omega, hs.1⟩
        rw [laneCode] at hg
        omega
      dsimp only
      split_ifs <;> omega
  · have hdlr : dlR d dl₀ (x.limb 0) = some c := by
      unfold dlR
      rw [hg]
    rw [hdlr]
    dsimp only
    split_ifs <;> omega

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
    n ≤ 2 ^ 32 ∧ q = E.ofLimbs (p.limb 0 * a) (p.limb 1 * a) (p.limb 2 * a)).getD 0

theorem cursorLenR_eq (d : Dict) (dl₀ : K → Option ℕ) (p q : E) :
    cursorLenR d dl₀ p q = cursorLenWith (dlR d dl₀) p q := rfl

end

end LeanVM.Guest.DecodeR
