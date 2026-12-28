/-
  LeanVM.Guest.B1.Main.MergeHeld

  The merged leanPCS statement, by its mark, and the holders of `main`'s declared leanPCS
  statements: the raw statement, the merged one, or a child's entry; each merge input a child's entry.
-/

module

public import LeanVM.Guest.B1.Main.Holders
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main
import LeanVM.Guest.B1.Main.Decode
import LeanVM.Guest.B1.Main.Basic
import LeanVM.Facts.NodeRelation

/-!
# The merged statement and `LeanPcsStatementsHeld`

The merge, at most one (`MainFacts.mergeOne`), is the leanPCS region's direct writer after the raw
statement (`segsOf`): its slot is the one holding the mark `n_raw_x + n_raw_s + n_raw_p`
(`mergeSlot_eq`), so its call's words are `mergeArgs`, and that slot holds the merged statement of
the decoded hashes (`merged_toList`). So every declared leanPCS statement is the raw one, the merged
one or a child's entry (`lean_pcs_covered`).

Each merge input (`LeanPcs.MergeInputAt`) is a child's entry (`merge_input`): its offset `e` is at
most the region's last slot's, and the cell `e + CLAIM_CELLS` holds the mark `MARK · g^j`, `j` at
least the children's first mark. That cell lies in the window of some writer of the region
(`Writers.onto`, `Windows.dvd`). A claim cell of a window has a zero top limb and a mark not, so it
is the window's mark cell and `e` is the window's offset. Its mark is then the writer's, at least
the children's first, so the writer is no direct writer (`Segs.wmark_raw`): it is an entry of a
child's leanPCS list, whose statement is the slot's.
-/

namespace LeanVM.Guest.B1.Main

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Digest LeanVM.Node
open _root_.LeanPcs (ClaimHash statementOfHashes)

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {Kr : ℕ → KidRec}

/-- The merged statement's slot, in the regions' sizes. -/
theorem mergeSlot_region (MF : MainFacts C rd σ) :
    mergeSlot rd σ = slotOf rd σ (LXS σ + LSS σ) (LPS σ) (lg σ 2 + lg σ 5 + lg σ 8) := by
  obtain ⟨eX, eS, eP⟩ := slots_eq MF
  unfold mergeSlot
  rw [nRawX_eq, nRawS_eq, nRawP_eq, eX, eS, eP]

variable {wX : List E → LeanXmssClaim × LeanXmss.Signature}
  {wS : List E → LeanSphincsClaim × Sphincs.Signature} {wP : List E → List OpenedLeanPcsClaim}
  {wM : List E → List ClaimHash × List ClaimHash}
  {wD : List E → List E → LeanVM.Da.MatrixWitness} {wV : List E → Proof} {wA : List E → BatchingHints}

/-- With a merge, the decoded merged statement is that of the hashes `wM` names at its call's words. -/
theorem merged_some (h1 : lg σ 9 = 1) :
    (decWit σ rd wX wS wP wM wD wV wA).mergedLeanPcs =
      statementOfHashes ((wM (mergeArgs rd σ)).1 ++ (wM (mergeArgs rd σ)).2) := by
  have e : (decWit σ rd wX wS wP wM wD wV wA).leanPcsMerge = some (wM (mergeArgs rd σ)) := by
    show leanPcsMergeOf rd σ wM = _
    rw [leanPcsMergeOf, nMerge_eq, ite_eq_left h1]
  unfold NodeWitness.mergedLeanPcs
  rw [e]
  rfl

section Held

variable (MF : MainFacts C rd σ) (hK : ∀ c < lg σ 10, KidOk C rd σ c (Kr c)) {rx rs rp : ℕ → ℕ}
  (hW : MainWriters rd σ Kr rx rs rp)
include MF hK hW

/-- **The merge's offset is that of the slot holding its mark** (`mergeSlot`). -/
theorem mergeSlot_eq (hR : RawSlots rd σ wX wS wP wM rx rs rp) (h1 : lg σ 9 = 1) :
    slotLen * mergeSlot rd σ = rp (lg σ 8) := by
  have hq := raw_slotOf MF hK hW hR (r := 2) (j := lg σ 8) (by omega) (show lg σ 8 < lg σ 8 + lg σ 9 by omega)
  simp only [regionLo_eq, byRegion_eq, segsOf_rawLo] at hq
  rw [mergeSlot_region MF]
  exact hq

/-- **The merge's check**, at its slot and its call's words (`RawSlots.m`, from `CalleesWC.merge`). -/
theorem merge_out (hR : RawSlots rd σ wX wS wP wM rx rs rp) (h1 : lg σ 9 = 1) :
    LeanPcs.MergeOut rd (σ (.n (val% «main» "pc_table")) * gen ^ (slotLen * mergeSlot rd σ))
      (σ (.n (val% «main» "pc_table"))) (σ (.n (val% «main» "pc_last_g"))) (σ (.n (val% «main» "child_marks_g")))
      (wM (mergeArgs rd σ)).1 (wM (mergeArgs rd σ)).2 := by
  have h := hR.m 0 (by omega)
  rw [Nat.add_zero] at h
  rw [mergeArgs, mergeSlot_eq MF hK hW hR h1]
  exact h

omit MF hK hW in
/-- Without a merge, no merged statement. -/
theorem merged_none (h0 : lg σ 9 = 0) :
    (decWit σ rd wX wS wP wM wD wV wA).mergedLeanPcs = none := by
  have e : (decWit σ rd wX wS wP wM wD wV wA).leanPcsMerge = none := by
    show leanPcsMergeOf rd σ wM = _
    rw [leanPcsMergeOf, nMerge_eq, ite_eq_right (show ¬ lg σ 9 = 1 by omega)]
  unfold NodeWitness.mergedLeanPcs
  rw [e]
  rfl

/-- With a merge, the merged statement is the one in the slot holding its mark. -/
theorem merged_eq (hR : RawSlots rd σ wX wS wP wM rx rs rp) (h1 : lg σ 9 = 1) :
    (decWit σ rd wX wS wP wM wD wV wA).mergedLeanPcs =
      some (leanPcsAt rd (σ (.n (val% «main» "pc_table")))
        (slotOf rd σ (LXS σ + LSS σ) (LPS σ) (lg σ 2 + lg σ 5 + lg σ 8))) := by
  obtain ⟨⟨st, hst, hr⟩, -⟩ := merge_out MF hK hW hR h1
  rw [merged_some h1, hst, ← leanPcsAt_of_readsAt hr, mergeSlot_region MF]

/-- **The decoded merged statement is the one in the slot holding the merge's mark**, none without a merge. -/
theorem merged_toList (hR : RawSlots rd σ wX wS wP wM rx rs rp) :
    (decWit σ rd wX wS wP wM wD wV wA).mergedLeanPcs.toList =
      (List.range (lg σ 9)).map fun j => leanPcsAt rd (σ (.n (val% «main» "pc_table")))
        (slotOf rd σ (LXS σ + LSS σ) (LPS σ) (lg σ 2 + lg σ 5 + (lg σ 8 + j))) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp MF.mergeOne.2 with h0 | h1
  · rw [merged_none h0, h0, Option.toList_none, List.range_zero, List.map_nil]
  · rw [merged_eq MF hK hW hR h1, h1, Option.toList_some, List.range_one, List.map_cons, List.map_nil,
      Nat.add_zero]

/-- **The raw statement and the merged one are the readings of the leanPCS region's raw writers' slots**, each the
slot holding its mark. -/
theorem lean_pcs_raws (hR : RawSlots rd σ wX wS wP wM rx rs rp) :
    (LeanPcs.statement ((rawLeanPcsClaims rd σ wP).map (·.1))).toList ++
        (decWit σ rd wX wS wP wM wD wV wA).mergedLeanPcs.toList =
      ((List.range (lg σ 8 + lg σ 9)).map fun j =>
        slotOf rd σ (LXS σ + LSS σ) (LPS σ) (lg σ 2 + lg σ 5 + j)).map
          (leanPcsAt rd (σ (.n (val% «main» "pc_table")))) := by
  rw [lean_pcs_raw_statement MF hK hW hR, merged_toList MF hK hW hR, List.range_add, List.map_append,
    List.map_append, nRawP_eq]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · rw [List.map_map]
    exact List.map_congr_left fun j _ => by rw [Function.comp_apply, rawLeanPcsSlot_region MF]
  · rw [List.map_map, List.map_map]
    exact List.map_congr_left fun j _ => by rw [Function.comp_apply, Function.comp_apply]

/-- **Every declared leanPCS statement, with its multiplicity, is the raw statement, the merged one
or in a child's list.** -/
theorem lean_pcs_covered (hR : RawSlots rd σ wX wS wP wM rx rs rp) :
    (decStmt σ rd).claims.leanPcs.Subperm
      ((LeanPcs.statement ((rawLeanPcsClaims rd σ wP).map (·.1))).toList ++
        (decWit σ rd wX wS wP wM wD wV wA).mergedLeanPcs.toList ++
        ((decWit σ rd wX wS wP wM wD wV wA).children.map (·.statement.claims.leanPcs)).flatten) := by
  have eD : (decStmt σ rd).claims.leanPcs =
      (List.range (lg σ 6)).map (leanPcsAt rd (σ (.n (val% «main» "pc_table")))) := by
    unfold decStmt; simp only [gLog_lg]
  rw [eD]
  exact covered_of MF hW (π := fun s => s.claims.leanPcs) (r := 2) (by omega)
    (show lg σ 6 ≤ LPS σ from Nat.le_add_right _ _) (lean_pcs_raws MF hK hW hR)
    fun c hc => congrArg (fun s : NodeStatement => s.claims.leanPcs) (kidStmt_eq MF hK hW hc)

/-- **A merge input is a child's entry**: a statement `hs` whose slot of the leanPCS region the
merge read (`LeanPcs.MergeInputAt`), marked at least the children's first mark, is in a child's
leanPCS list. -/
theorem merge_input (hR : RawSlots rd σ wX wS wP wM rx rs rp) {hs : List ClaimHash}
    (h : LeanPcs.MergeInputAt rd (σ (.n (val% «main» "pc_table"))) (σ (.n (val% «main» "pc_last_g")))
      (σ (.n (val% «main» "child_marks_g"))) hs) :
    ∃ s ∈ ((decWit σ rd wX wS wP wM wD wV wA).children.map (·.statement.claims.leanPcs)).flatten,
      statementOfHashes hs = some s := by
  obtain ⟨st, e, l, c, j, hst, hel, hl, hcj, hj, hlast, hmarks, hmk, hrd⟩ := h
  refine ⟨st, ?_, hst⟩
  have hT := total_lt MF
  have b2 := (MF.counts 2 (by simp)).2
  have b5 := (MF.counts 5 (by simp)).2
  have b8 := (MF.counts 8 (by simp)).2
  have W := windows MF hK hR
  -- the children's first mark is the raw writers' count
  have hc : c = lg σ 2 + lg σ 5 + lg σ 8 + lg σ 9 := by
    have h9 := MF.mergeOne.2
    exact gen_pow_inj (by omega) (by omega) (hmarks.symm.trans MF.cmg)
  -- the input's offset is at most the region's last slot's
  have hl6 : l + slotCells = slotCells * LPS σ := by
    have h := MF.pcl
    rw [hlast, ← pow_add] at h
    exact gen_pow_inj (by simp only [slotCells]; omega) (by simp only [slotCells]; omega) h
  rw [loadHolds_mul_gen_pow] at hmk
  -- the slot `k` holding the cell `e + CLAIM_CELLS`, and its writer `m`
  have hkL : (e + claimCells) / slotCells < byRegion (LXS σ) (LSS σ) (LPS σ) 2 := by
    show _ < LPS σ
    simp only [slotCells, claimCells] at hl6 ⊢
    omega
  generalize hk : (e + claimCells) / slotCells = k at hkL
  obtain ⟨m, hm, hsm⟩ := hW.onto (regionLo (LXS σ) (LSS σ) 2 + k)
    (by have := regionLo_end (X := LXS σ) (Y := LSS σ) (Z := LPS σ) (r := 2) (by omega); omega)
  have hreg : (segsOf σ Kr).region m = 2 :=
    (hW.reg m hm).unique ⟨by omega, by omega⟩ (region_le _ _) (by omega)
  have hp : pOf σ Kr rx rs rp m / slotCells = k := by
    have h := hsm
    unfold slOf lineSlot at h
    rw [hreg] at h
    omega
  have hpm : pOf σ Kr rx rs rp m = slotCells * k := by
    rw [← hp]; exact (W.dvd hm).symm
  have hwin := W.win m hm
  rw [hreg] at hwin
  simp only [byRegion_eq] at hwin
  -- the cell is no claim cell of the window: it is its mark cell, so `e` is the window's offset
  have he : e = pOf σ Kr rx rs rp m := by
    by_contra hne
    have hlt : e + claimCells - pOf σ Kr rx rs rp m < claimCells := by
      simp only [slotCells, claimCells] at hne hpm hk ⊢; omega
    obtain ⟨w, hw, h0⟩ := hwin.tops _ hlt
    rw [show pOf σ Kr rx rs rp m + (e + claimCells - pOf σ Kr rx rs rp m) = e + claimCells by
      rw [hpm]; simp only [slotCells, claimCells] at hk ⊢; omega] at hw
    exact markE_top j (by rw [loadHolds_unique hmk hw]; exact h0)
  -- its mark is the writer's, at least the children's first: the writer is a child's entry
  have hwm : (segsOf σ Kr).wmark m = j := by
    have hk := hwin.mark
    rw [← he] at hk
    have := hW.wmark_lt hm
    exact markE_inj (by omega) (by omega) (loadHolds_unique hk hmk)
  rcases (segsOf σ Kr).raw_or_entry (by rw [hW.total]; exact hm) with
      ⟨r', hr', i, hi, rfl⟩ | ⟨c', hc', r', hr', i, hi, rfl⟩
  · -- a raw check's mark is its index, below the children's first
    have hlt := ((segsOf σ Kr).raw hr' hi).1
    rw [(segsOf σ Kr).wmark_raw hlt] at hwm
    rw [segsOf_raws] at hlt
    omega
  · -- an entry of child `c'`'s leanPCS list, its slot the input's
    have hr2 : r' = 2 := by rw [((segsOf σ Kr).entry hc' hr' hi).2] at hreg; exact hreg
    subst hr2
    have hslot : (Kr c').slot 2 i = k := by
      rw [← hp, pOf_kid hc' hr' hi]; rfl
    have he6 : e = slotLen * k := he.trans hpm
    rw [he6] at hrd
    have hst' := leanPcsAt_of_readsAt hrd
    refine List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨decKid rd σ wV c',
      List.mem_map.mpr ⟨c', List.mem_range.mpr (by rw [nKids_eq]; exact hc'), rfl⟩, rfl⟩, ?_⟩
    show st ∈ (decKid rd σ wV c').statement.claims.leanPcs
    rw [decKid_statement, kidStmt_eq MF hK hW hc']
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, by rw [hslot, hst']⟩

/-- **The merge is held**: the merged statement exists, and each of its two statements is a
child's entry. -/
theorem merge_held (hR : RawSlots rd σ wX wS wP wM rx rs rp) :
    ∀ merge ∈ (decWit σ rd wX wS wP wM wD wV wA).leanPcsMerge,
      (decWit σ rd wX wS wP wM wD wV wA).mergedLeanPcs.isSome ∧
      ∀ hashes ∈ [merge.1, merge.2],
        ∃ s ∈ ((decWit σ rd wX wS wP wM wD wV wA).children.map (·.statement.claims.leanPcs)).flatten,
          statementOfHashes hashes = some s := by
  intro merge hmem
  have e : (decWit σ rd wX wS wP wM wD wV wA).leanPcsMerge = leanPcsMergeOf rd σ wM := rfl
  rw [e, leanPcsMergeOf, nMerge_eq] at hmem
  by_cases h1 : lg σ 9 = 1
  · rw [ite_eq_left h1, Option.mem_def, Option.some.injEq] at hmem
    subst hmem
    obtain ⟨⟨st, hst, -⟩, h₁, h₂⟩ := merge_out MF hK hW hR h1
    refine ⟨by rw [merged_some h1, hst]; rfl, fun hashes hh => ?_⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hh
    rcases hh with rfl | rfl
    · exact merge_input MF hK hW hR h₁
    · exact merge_input MF hK hW hR h₂
  · rw [ite_eq_right h1] at hmem
    exact absurd hmem (by simp)

/-- **The decoded witness holds the decoded leanPCS statements** (`LeanPcsStatementsHeld`): every opening proof of the
raw statement's claims is accepted, the merge is held, and every declared statement is the raw one, the merged one or
in a child's list. -/
theorem lean_pcs_held (hR : RawSlots rd σ wX wS wP wM rx rs rp) :
    LeanPcsStatementsHeld (decStmt σ rd) (decWit σ rd wX wS wP wM wD wV wA) :=
  ⟨lean_pcs_raw_verify MF hK hW hR, merge_held MF hK hW hR, lean_pcs_covered MF hK hW hR⟩

end Held

end
end LeanVM.Guest.B1.Main
