/-
  LeanVM.Guest.B1.VerifySub.GroupOrderData

  The groups `Hints` numbers the committed columns and each side's bus blocks by, against the guest's group starts (kernel evaluation).
-/

module

public import LeanVM.Guest.Hints
public import LeanVM.Guest.B1.Placement.Certify
public import LeanVM.Guest.B1.Tables.InterfaceP
public import LeanVM.Guest.ExpTables

namespace LeanVM.Guest.B1.VerifySub

open LeanVM.Protocol.Verifier LeanVM.Guest.B1.Tables

@[expose] public section

/-- The committed columns' groups (`COL_GROUP_START` ends with `N_COMMITTED_COLS`). -/
abbrev nColGroups : ℕ := colGroupStart.length - 1

/-- The committed columns' groups `colGroupOrder` numbers. -/
def colGroupsH : List ℕ :=
  Hints.runGroups 0 none ((committedCols nGlobalCols).map (Hints.colKey guestLogBytecode))

theorem cpC0_lt : ∀ j < nColGroups, cpC0 j < cpC0 (j + 1) := by decide +kernel

theorem colGroupsH_eq : ∀ j < nColGroups, ∀ x < nCommittedCols, cpC0 j ≤ x → x < cpC0 (j + 1) →
    colGroupsH.getD x 0 = j := by
  decide +kernel

/-- The framework's three block keys (`Hints.blockGroupOrder`): the state, the memory, the
bytecode. -/
def keysF : List ℕ :=
  [Hints.kappaKey 0 0, Hints.kappaKey 1 0, Hints.kappaKey 0 guestLogBytecode]

/-- A side's block keys, the framework's three first (push and pull): a table's blocks' key is its
kappa source. -/
def keysP : List ℕ := keysF ++ sideKappaSrc.drop keysF.length

/-- The push side's block groups (the pull side's as many). -/
abbrev nSideGroups : ℕ := sideGroupStart.getD 1 0

/-- The count side's first block group. -/
abbrev countGroup0 : ℕ := sideGroupStart.getD 2 0

/-- The count side's block groups. -/
abbrev nCountGroups : ℕ := nBlockGroups - countGroup0

/-- Block group `j`'s first block. -/
def bgs (j : ℕ) : ℕ := blockGroupStart.getD j 0

/-- A push or pull side's blocks. -/
abbrev nSideBlocks : ℕ := bgs nSideGroups

/-- The count side's blocks, from its first. -/
abbrev countBlock0 : ℕ := bgs countGroup0

/-- The count side's blocks. -/
abbrev nCountBlocks : ℕ := nBlocks - countBlock0

/-- The count side's block keys. -/
def keysC : List ℕ := blockKappaSrc.drop countBlock0

/-- The count side's group `j`'s first block, in the side. -/
def bgsC (j : ℕ) : ℕ := bgs (countGroup0 + j) - countBlock0

theorem bgs_lt : ∀ j < nSideGroups, bgs j < bgs (j + 1) := by decide +kernel

theorem bgsC_lt : ∀ j < nCountGroups, bgsC j < bgsC (j + 1) := by decide +kernel

theorem bgs_zero : bgs 0 = 0 := rfl
theorem bgsC_zero : bgsC 0 = 0 := by decide +kernel
theorem runHeads_keysP : (Hints.runHeads (Hints.runGroups 0 none keysP)).length = nSideGroups ∧
    (Hints.runHeads (Hints.runGroups nSideGroups none keysP)).length = nSideGroups := by decide +kernel

/-- **The push and pull sides' groups**: numbered from `0` and from `nSideGroups`. -/
theorem groupsP_eq : ∀ j < nSideGroups, ∀ x < nSideBlocks, bgs j ≤ x → x < bgs (j + 1) →
    (Hints.runGroups 0 none keysP).getD x 0 = 0 + j ∧
      (Hints.runGroups nSideGroups none keysP).getD x 0 = nSideGroups + j := by
  decide +kernel

/-- The push side's groups share their sizes' sources. -/
theorem srcP_eq : ∀ j < nSideGroups, ∀ x < nSideBlocks, bgs j ≤ x → x < bgs (j + 1) →
    blockKappaSrc.getD x 0 = blockKappaSrc.getD (bgs j) 0 ∧ blockKappaAdj x = blockKappaAdj (bgs j) := by
  decide +kernel

/-- **The count side's groups**, numbered from `countGroup0`. -/
theorem groupsC_eq : ∀ j < nCountGroups, ∀ x < nCountBlocks, bgsC j ≤ x → x < bgsC (j + 1) →
    (Hints.runGroups countGroup0 none keysC).getD x 0 = countGroup0 + j := by
  decide +kernel

/-- The count side's groups share their sizes' sources. -/
theorem srcC_eq : ∀ j < nCountGroups, ∀ x < nCountBlocks, bgsC j ≤ x → x < bgsC (j + 1) →
    blockKappaSrc.getD (countBlock0 + x) 0 = blockKappaSrc.getD (bgs (countGroup0 + j)) 0 ∧
      blockKappaAdj (countBlock0 + x) = blockKappaAdj (bgs (countGroup0 + j)) := by
  decide +kernel

end
end LeanVM.Guest.B1.VerifySub
