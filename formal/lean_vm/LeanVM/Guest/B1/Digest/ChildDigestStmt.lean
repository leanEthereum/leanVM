/-
  LeanVM.Guest.B1.Digest.ChildDigestStmt

  What `main` asks of `child_claim_list_digest` on either walk: complete, placed, within `ccBM`, by a
  tree of honest shape popping the list's entries. Statements only.
-/

module

public import LeanVM.Guest.B1.Digest.ChildMem
public import LeanVM.Guest.B1.Digest.ListWords
public import LeanVM.Guest.B1.Main.MainGoalsClT
public import LeanVM.Guest.Budget.Bounded

/-!
# `child_claim_list_digest`'s completeness, stated

`ChildDigestAny fs cert`: on a memory holding a child's `n < 2^23` claims at slots `o j < L` of the
caller's table at `g^eP`, every claim canonical, their coverage slots at `g^rg` marked `base · g^j` (`ChildMem`), the
digest is complete on the walk by hinted indices, by a tree of honest shape (`ccHonest n false`)
popping the split, the hint `child_mono` and the claims' indices (`ccPopsW`, `idxPops`), within
`ccBM fs SB false n`, for the cells' digest. `ChildDigestMono fs cert`: the same on the gap
walk, the slots strictly increasing (`mStart`), every mark `base`, popping the gaps (`gapPops`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen)
open LeanVM.Guest.B1 (CompleteAtDTBR Returns)
open LeanVM.Guest.B1.Main (Layout MemL RegionL ccHonest ccHint)

@[expose] public section

/-- **`child_claim_list_digest` complete on the walk by hinted indices.** -/
def ChildDigestAny (fs : FnId → ℕ) (cert : FnId → V → ℕ) : Prop :=
  ∀ {κ : ℕ} {Lin : Layout} {eP rg L n : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E} {SB : FnId → ℕ},
    23 ≤ κ → n < 2 ^ 23 → cells.length = claimCells * n → CellsCanonical cells n →
    (∀ x ∈ cells, x.limb 2 = 0) → L < 2 ^ 23 →
    (∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun j => base * gen ^ j)) →
    (∀ j < n, RegionL Lin (rg + o j)) →
    (∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) →
    TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split») → ∀ d0 d1 : E,
    [d0, d1] = Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 (Value.Keccak.cellsBytes cells)) →
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_digest» Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => ccHonest n false t ∧ t.pops coreProgram rd = ccPopsW n (ccHint false) (idxPops o 0 n))
      (ccBM fs SB false n)

/-- **`child_claim_list_digest` complete on the gap walk.** -/
def ChildDigestMono (fs : FnId → ℕ) (cert : FnId → V → ℕ) : Prop :=
  ∀ {κ : ℕ} {Lin : Layout} {eP rg L n : ℕ} {base : E} {o : ℕ → ℕ} {cells : List E} {SB : FnId → ℕ},
    23 ≤ κ → n < 2 ^ 23 → cells.length = claimCells * n → CellsCanonical cells n →
    (∀ x ∈ cells, x.limb 2 = 0) → L < 2 ^ 23 →
    (∀ j < n, mStart o j ≤ o j) → mStart o n ≤ L →
    (∀ rd, MemL rd Lin → ChildMem rd rg eP L n o cells (fun _ => base)) →
    (∀ j < n, RegionL Lin (rg + o j)) →
    (∀ j < n, ∀ c < claimCells, RegionL Lin (eP + claimCells * o j + c)) →
    TotalLe coreProgram fs fn_idx% «list_split» (fun _ => SB fn_idx% «list_split») → ∀ d0 d1 : E,
    [d0, d1] = Protocol.KeccakHash.digestCells (Protocol.KeccakHash.keccak256 (Value.Keccak.cellsBytes cells)) →
    CompleteAtDTBR fs cert κ fn_idx% «child_claim_list_digest» Lin [gen ^ eP, gen ^ rg, base, gen ^ L, gen ^ n]
      (Returns [d0, d1])
      (fun rd t => ccHonest n true t ∧ t.pops coreProgram rd = ccPopsW n (ccHint true) (gapPops o 0 n))
      (ccBM fs SB true n)

end
end LeanVM.Guest.B1.Digest
