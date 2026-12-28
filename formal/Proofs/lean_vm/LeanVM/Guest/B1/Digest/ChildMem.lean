/-
  LeanVM.Guest.B1.Digest.ChildMem

  A child's claim list on its caller's memory, and the entries its walks pop. Definitions and list lemmas.
-/

module

public import LeanVM.Guest.B1.Digest.ListShapes
public import LeanVM.Guest.B1.Digest.ClaimSpecs
public import LeanVM.Guest.Pops

/-!
# A child's claim list on the memory

`ChildMem rd eP L n o cells mk`: claim `j < n` of a child's list takes slot `o j < L` of the
caller's table at `g^eP` (`SLOT_CELLS` cells a slot): its cells are `cells`' claim `j`, and after them is
the mark `mk j` (`base · g^j` on the walk by hinted indices, `base` on the gap walk).

* `idxPops o s m`, `gapPops o s m`: the entries of claims `s ..< s + m` on either walk, their
  offsets `g^(SLOT_CELLS (o j))` (`child_claim_index`) or their gaps `g^(SLOT_CELLS (mGap o j))`
  (`child_claim_gap`);
* `ccPopsW n h ws`: a child's list's entries, none for the empty list, else the split, the hint
  `child_mono = h`, the walk's `ws`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- **A child's claims on the caller's memory**: claim `j < n` at slot `o j < L` of the table at `g^eP`, its
cells then the mark `mk j`. -/
def ChildMem (rd : Reader) (eP L n : ℕ) (o : ℕ → ℕ) (cells : List E) (mk : ℕ → E) : Prop :=
  ∀ j < n, o j < L ∧ LoadHolds rd (gen ^ eP) (slotCells * o j + claimCells) (mk j) ∧
    ∀ c < claimCells, LoadHolds rd (gen ^ eP) (slotCells * o j + c) (cells.getD (claimCells * j + c) 0)

/-- The slot after claim `j - 1`'s, `0` for the first: where the gap walk looks for claim `j`. -/
def mStart (o : ℕ → ℕ) (j : ℕ) : ℕ := if j = 0 then 0 else o (j - 1) + 1

/-- Claim `j`'s gap. -/
def mGap (o : ℕ → ℕ) (j : ℕ) : ℕ := o j - mStart o j

theorem mStart_succ (o : ℕ → ℕ) (j : ℕ) : mStart o (j + 1) = o j + 1 := by simp [mStart]

/-- **Claims `s ..< s + m`'s indices.** -/
noncomputable def idxPops (o : ℕ → ℕ) (s m : ℕ) : List Pop :=
  (List.range m).map fun i => ("child_claim_index", [gen ^ (slotCells * o (s + i))])

/-- **Claims `s ..< s + m`'s gaps.** -/
noncomputable def gapPops (o : ℕ → ℕ) (s m : ℕ) : List Pop :=
  (List.range m).map fun i => ("child_claim_gap", [gen ^ (slotCells * mGap o (s + i))])

theorem idxPops_append (o : ℕ → ℕ) (s A B : ℕ) : idxPops o s A ++ idxPops o (s + A) B = idxPops o s (A + B) := by
  simp only [idxPops, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.add_assoc]

theorem gapPops_append (o : ℕ → ℕ) (s A B : ℕ) : gapPops o s A ++ gapPops o (s + A) B = gapPops o s (A + B) := by
  simp only [gapPops, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, Nat.add_assoc]

/-- **A child's claim list's entries**: none for the empty list, else the split, the hint, the walk's `ws`. -/
noncomputable def ccPopsW (n : ℕ) (h : E) (ws : List Pop) : List Pop :=
  if n = 0 then [] else
    ("signers_split", [gen ^ bigsOf n, gen ^ groupsOf n, gen ^ (n % claimGroup)]) :: ("child_mono", [h]) :: ws

end
end LeanVM.Guest.B1.Digest
