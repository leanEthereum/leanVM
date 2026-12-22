/-
  LeanVM.Guest.B1.Pcs.PathReach

  `pcs_same` and `pcs_reach`: a path at the position of the one before, and a path hashed whole.
-/

module

public import LeanVM.Guest.B1.Pcs.PathCommon
import LeanVM.Guest.B1.Opening.WalkTie
import LeanVM.Guest.Value.Bits

/-!
# A path that hashes nothing, and one hashed whole

* **`ppSame_sound`**: `pcs_same`'s statements, from `PathPre`, give `PathAt` of the walked path of
  tie `2` with no sibling. Its loads through the windows pointer of the record before refuse the
  first path. The `w + 1` windows give the position of the path before, the fold cells its fold,
  and the leaf's cells its leaf's node.
* **`ppReach_sound`**: `pcs_reach`'s statements, from `PathPre` and the window walk along the
  siblings `sibs` (`WalkedIf`), give `PathAt` of the walked path of tie `c < 2` with those
  siblings. Under the first tie `xi = 1` gives the first path. Under the cap tie the load through
  the windows pointer of the record before gives a path before, whose cap leaf's index the range
  check puts strictly below. The flag's write and the cap leaf's cells, loaded into the values the
  top node's are loaded into, give `Walked.Reaches`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

@[expose] public section

variable {κ : ℕ} {L : MemoryImage κ} {C : CallRel} {rd : Reader} {σ : Val}

/-- **`pcs_same`**: the walked path of the guest's cells at the position of the path before. -/
theorem ppSame_sound (hrd : rd = L.read) {w cd : ℕ} (hw4 : w ≤ 4) (hcd8 : cd ≤ 8)
    (hB : BlockOkC C rd σ (ppSameT w)) {j : ℕ} {ws : List Walked} {folds : List E} {q : ℕ}
    {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws
      folds q row wins fold) (o : ℕ) :
    PathAt w cd rd (σ ppRec) (σ ppCap) (σ ppFlags) j ws folds fold (pathOf w 2 o q row []) := by
  unfold ppSameT at hB
  simp only [blockOkC_append] at hB
  obtain ⟨⟨⟨⟨h0, hwin⟩, hmid⟩, hleaf⟩, hrest⟩ := hB
  -- the two windows pointers
  have l0 : LoadHolds rd (σ ppRec) recWins (σ ppWins) :=
    h0.atom (a := .load ppWins ppRec recWins) (by simp)
  have l1 : LoadHolds rd (σ ppPrev) recWins (σ (.n ppF)) :=
    h0.atom (a := .load (.n ppF) ppPrev recWins) (by simp)
  have hW : WinsRun rd (σ ppWins) q w cd := by
    rw [loadHolds_unique l0 hpre.winsAt]
    exact hpre.winsRun
  have hwl : ∀ i ≤ w, LoadHolds rd (σ ppWins) i (σ (.n (ppF + 1 + 2 * i))) ∧
      LoadHolds rd (σ (.n ppF)) i (σ (.n (ppF + 2 + 2 * i))) ∧
      σ (.n (ppF + 1 + 2 * i)) = σ (.n (ppF + 2 + 2 * i)) := fun i hi ↦
    ⟨hwin.atom (a := .load (.n (ppF + 1 + 2 * i)) ppWins i)
        (mem_range_blocks (Nat.lt_succ_of_le hi) (by simp)),
      hwin.atom (a := .load (.n (ppF + 2 + 2 * i)) (.n ppF) i)
        (mem_range_blocks (Nat.lt_succ_of_le hi) (by simp)),
      eq_of_assertEq (hwin.atom (a := .assertEq (.n (ppF + 1 + 2 * i)) (.n (ppF + 2 + 2 * i)))
        (mem_range_blocks (Nat.lt_succ_of_le hi) (by simp)))⟩
  -- a path before, through the windows pointer of the record before
  obtain ⟨k, hk, hj, hbef, hprec⟩ :=
    hpre.before hrd l1 (hwl 0 (Nat.zero_le w)).2.1 (pathOf w 2 o q row [])
  have hW' := hprec.winsRun l1
  have hq' : ws[k].leafIndex < 2 ^ (qw * w + cd) := hpre.inTree _ (List.getElem_mem hk)
  -- its position
  have hpos : ws[k].leafIndex = q := by
    refine eq_of_pathWindows (w := w) (fun i hi ↦ ?_) ?_
    · obtain ⟨a, b, e⟩ := hwl i hi.le
      have h := (hW.window a hi).symm.trans (e.trans (hW'.window b hi))
      have h1 := pathWindow_lt_64 q i
      have h2 := pathWindow_lt_64 ws[k].leafIndex i
      exact (gen_pow_inj (by omega) (by omega) h).symm
    · obtain ⟨a, b, e⟩ := hwl w le_rfl
      have h := (hW.capIndex a hpre.pos).symm.trans (e.trans (hW'.capIndex b hq'))
      have h1 := capIndex_lt hpre.pos hcd8
      have h2 := capIndex_lt hq' hcd8
      exact (gen_pow_inj (by omega) (by omega) h).symm
  -- its fold
  have f0 : LoadHolds rd (σ ppRec) recFold (σ (.n (ppSameA w))) :=
    hmid.atom (a := .load (.n (ppSameA w)) ppRec recFold) (by simp)
  have f1 : LoadHolds rd (σ ppPrev) recFold (σ (.n (ppSameA w + 1))) :=
    hmid.atom (a := .load (.n (ppSameA w + 1)) ppPrev recFold) (by simp)
  have fe : σ (.n (ppSameA w)) = σ (.n (ppSameA w + 1)) :=
    eq_of_assertEq (hmid.atom (a := .assertEq (.n (ppSameA w)) (.n (ppSameA w + 1))) (by simp))
  have hfold : fold = folds.getD k 0 :=
    (loadHolds_unique hpre.foldAt f0).trans (fe.trans (hprec.fold_eq f1))
  -- its leaf's node
  have p0 : LoadHolds rd (σ ppPrev) recLeaf (σ (.n (ppSameA w + 2))) :=
    hmid.atom (a := .load (.n (ppSameA w + 2)) ppPrev recLeaf) (by simp)
  have hlf : ∀ i < 3, LoadHolds rd (σ ppLeaf) i (σ (.n (ppSameA w + 3 + 2 * i))) ∧
      LoadHolds rd (σ (.n (ppSameA w + 2))) i (σ (.n (ppSameA w + 4 + 2 * i))) ∧
      σ (.n (ppSameA w + 3 + 2 * i)) = σ (.n (ppSameA w + 4 + 2 * i)) := fun i hi ↦
    ⟨hleaf.atom (a := .load (.n (ppSameA w + 3 + 2 * i)) ppLeaf i)
        (mem_range_blocks hi (by simp)),
      hleaf.atom (a := .load (.n (ppSameA w + 4 + 2 * i)) (.n (ppSameA w + 2)) i)
        (mem_range_blocks hi (by simp)),
      eq_of_assertEq (hleaf.atom
        (a := .assertEq (.n (ppSameA w + 3 + 2 * i)) (.n (ppSameA w + 4 + 2 * i)))
        (mem_range_blocks hi (by simp)))⟩
  have hnode : ws[k].nodes.getD 0 default = leafDigest row := by
    obtain ⟨a0, b0, e0⟩ := hlf 0 (by decide)
    obtain ⟨a1, b1, e1⟩ := hlf 1 (by decide)
    obtain ⟨a2, b2, e2⟩ := hlf 2 (by decide)
    have h1 := hpre.node.cells a0 a1 a2
    rw [e0, e1, e2] at h1
    exact digestOdd_inj (((hprec.leafNode p0).cells b0 b1 b2).symm.trans h1)
  -- the record's rest
  have r0 : σ (.n (ppSameA w + 9)) = word (2 ^ (qw * w)) 0 :=
    hrest.atom (a := .const (.n (ppSameA w + 9)) (word (2 ^ (qw * w)) 0)) (by simp)
  have r1 : LoadHolds rd (σ ppRec) recRest (σ (.n (ppSameA w + 9))) :=
    hrest.atom (a := .load (.n (ppSameA w + 9)) ppRec recRest) (by simp)
  rw [r0, word_two_pow (by rw [qw_eq]; omega)] at r1
  have hnode0 : (pathOf w 2 o q row []).nodes.getD 0 default = leafDigest row :=
    pathOf_node (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨pathOf_ok hpre.pos rfl ⟨ws[k], hbef, hpos, hnode.trans hnode0.symm⟩,
    ⟨⟨[], wins, fold, σ ppLeaf, qw * w⟩,
      ⟨Nat.zero_le _, fun i hi ↦ absurd hi (Nat.not_lt_zero i), hpre.winsAt, hpre.foldAt,
        hpre.leafAt, r1⟩,
      rfl, rfl, hpre.winsRun, ?_, ?_, Nat.zero_le _, fun i hi ↦ absurd hi (Nat.not_lt_zero i),
      rfl⟩,
    fun _ ↦ ⟨k, hj, hfold⟩⟩
  · rw [hnode0]
    exact hpre.node
  · show 0 * qw < 0 + qw
    decide

/-- `pcs_reach`'s walk, and the windows it reads at the path's windows pointer. -/
theorem ppReach_walk {c w cd : ℕ} (hB : BlockOkC C rd σ (ppReachT c w)) {j : ℕ}
    {ws : List Walked} {folds : List E} {q : ℕ} {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws
      folds q row wins fold) :
    BlockOkC C rd σ (pcsWalkT ppLeaf ppWins ppRec w (ppReachK c)) ∧
      ∀ i < w, LoadHolds rd (σ ppWins) i (gen ^ pathWindow q i) := by
  unfold ppReachT at hB
  simp only [blockOkC_append] at hB
  obtain ⟨⟨⟨⟨⟨h0, -⟩, hWk⟩, -⟩, -⟩, -⟩ := hB
  have l0 : LoadHolds rd (σ ppRec) recWins (σ ppWins) :=
    h0.atom (a := .load ppWins ppRec recWins) (by simp)
  have hW : WinsRun rd (σ ppWins) q w cd := by
    rw [loadHolds_unique l0 hpre.winsAt]
    exact hpre.winsRun
  exact ⟨hWk, walk_wins hWk hW le_rfl⟩

/-- **`pcs_reach`**: the walked path of the guest's cells, hashed whole along `sibs` into its cap
leaf. -/
theorem ppReach_sound (hκ : κ ≤ 32) (hrd : rd = L.read) {c w cd : ℕ} (hc : c < 2) (hw4 : w ≤ 4)
    (hcd8 : cd ≤ 8) (hB : BlockOkC C rd σ (ppReachT c w)) {j : ℕ} {ws : List Walked}
    {folds : List E} {q : ℕ} {row : List K} {wins fold : E}
    (hpre : PathPre w cd rd (σ ppLeaf) (σ ppRec) (σ ppPrev) (σ ppLinks) (σ ppXi) (σ ppTabs) j ws
      folds q row wins fold) {sibs : List Digest320}
    (hwalk : WalkedIf rd w (leafDigest row) q (σ ppRec) (pwTop σ ppLeaf (ppReachK c) w) sibs)
    (o : ℕ) :
    PathAt w cd rd (σ ppRec) (σ ppCap) (σ ppFlags) j ws folds fold (pathOf w c o q row sibs) := by
  unfold ppReachT at hB
  simp only [blockOkC_append] at hB
  obtain ⟨⟨⟨⟨⟨h0, htie⟩, -⟩, hcap⟩, hnodeB⟩, hrest⟩ := hB
  obtain ⟨hlen, htop, hruns⟩ := hwalk
  have hh : (Tie.ofCode c).hashed (qw * w) = qw * w := by interval_cases c <;> rfl
  have hsl : sibs.length = (Tie.ofCode c).hashed (qw * w) := hlen.trans hh.symm
  -- the windows pointer and the cap leaf's index
  have l0 : LoadHolds rd (σ ppRec) recWins (σ ppWins) :=
    h0.atom (a := .load ppWins ppRec recWins) (by simp)
  have hW : WinsRun rd (σ ppWins) q w cd := by
    rw [loadHolds_unique l0 hpre.winsAt]
    exact hpre.winsRun
  have li : LoadHolds rd (σ ppWins) w (σ (.n ppF)) :=
    h0.atom (a := .load (.n ppF) ppWins w) (by simp)
  have hidx : σ (.n ppF) = gen ^ (q / 2 ^ (qw * w)) := hW.capIndex li hpre.pos
  have hi8 := capIndex_lt hpre.pos hcd8
  -- the cap leaf's flag
  have hE : σ (.n (ppReachE c w)) = σ ppFlags * σ (.n ppF) :=
    hcap.atom (a := .mul (.n (ppReachE c w)) ppFlags (.n ppF)) (by simp)
  have hf1 : σ (.n (ppReachE c w + 1)) = word 1 0 :=
    hcap.atom (a := .const (.n (ppReachE c w + 1)) (word 1 0)) (by simp)
  have hfl : LoadHolds rd (σ (.n (ppReachE c w))) 0 (σ (.n (ppReachE c w + 1))) :=
    hcap.atom (a := .load (.n (ppReachE c w + 1)) (.n (ppReachE c w)) 0) (by simp)
  rw [hE, hidx, hf1, word_one, loadHolds_mul_gen_pow] at hfl
  have hflag : capLeafFlag rd (σ ppFlags) (qw * w) (q / 2 ^ (qw * w)) := hfl
  -- the cap leaf's node
  have h2 : σ (.n (ppReachE c w + 2)) = σ (.n ppF) * σ (.n ppF) :=
    hcap.atom (a := .mul (.n (ppReachE c w + 2)) (.n ppF) (.n ppF)) (by simp)
  have h3 : σ (.n (ppReachE c w + 3)) = σ (.n (ppReachE c w + 2)) * σ (.n ppF) :=
    hcap.atom (a := .mul (.n (ppReachE c w + 3)) (.n (ppReachE c w + 2)) (.n ppF)) (by simp)
  have h4 : σ (.n (ppReachE c w + 4)) = σ ppCap * σ (.n (ppReachE c w + 3)) :=
    hcap.atom (a := .mul (.n (ppReachE c w + 4)) ppCap (.n (ppReachE c w + 3))) (by simp)
  have h4' : σ (.n (ppReachE c w + 4)) = σ ppCap * gen ^ (3 * (q / 2 ^ (qw * w))) := by
    rw [h4, h3, h2, hidx]
    ring
  have hcl : ∀ i < 3,
      LoadHolds rd (pwTop σ ppLeaf (ppReachK c) w) i (σ (.n (ppReachE c w + 5 + i))) ∧
      LoadHolds rd (σ ppCap) (3 * (q / 2 ^ (qw * w)) + i) (σ (.n (ppReachE c w + 5 + i))) :=
    fun i hi ↦ by
      have a := hnodeB.atom (a := .load (.n (ppReachE c w + 5 + i))
        (pwTopV ppLeaf (ppReachK c) w) (pwTopOff w + i)) (mem_range_blocks hi (by simp))
      have b : LoadHolds rd (σ (.n (ppReachE c w + 4))) i (σ (.n (ppReachE c w + 5 + i))) :=
        hnodeB.atom (a := .load (.n (ppReachE c w + 5 + i)) (.n (ppReachE c w + 4)) i)
          (mem_range_blocks hi (by simp))
      rw [h4', loadHolds_mul_gen_pow] at b
      exact ⟨pwTop_load a, b⟩
  have hcapN : capLeafAt rd (σ ppCap) (qw * w) (q / 2 ^ (qw * w)) =
      climbNode (leafDigest row) q sibs (qw * w) := by
    obtain ⟨a0, b0⟩ := hcl 0 (by decide)
    obtain ⟨a1, b1⟩ := hcl 1 (by decide)
    obtain ⟨a2, b2⟩ := hcl 2 (by decide)
    have b0' : LoadHolds rd (σ ppCap) (3 * (q / 2 ^ (qw * w))) (σ (.n (ppReachE c w + 5 + 0))) :=
      b0
    unfold capLeafAt
    rw [memRead_of_load b0', memRead_of_load b1, memRead_of_load b2]
    exact nodeOfCells_eq (htop.cells a0 a1 a2)
  have hreach : (pathOf w c o q row sibs).Reaches (capLeafAt rd (σ ppCap))
      (capLeafFlag rd (σ ppFlags)) (qw * w) :=
    ⟨hflag, by rw [pathOf_node (le_of_eq hh.symm) (le_of_eq hlen.symm)]; exact hcapN⟩
  -- the tie
  have htieOk : (pathOf w c o q row sibs).TieOk (capLeafAt rd (σ ppCap))
      (capLeafFlag rd (σ ppFlags)) (qw * w) (ws ++ [pathOf w c o q row sibs]) j
      (Tie.ofCode c) := by
    interval_cases c
    · -- the first path: `xi = 1`
      rw [ite_eq_left rfl] at htie
      have x1 : σ (.n (ppF + 1)) = word 1 0 :=
        htie.atom (a := .const (.n (ppF + 1)) (word 1 0)) (by simp)
      have xe := eq_of_assertEq (htie.atom (a := .assertEq ppXi (.n (ppF + 1))) (by simp))
      have h0j : gen ^ j = gen ^ 0 := by rw [pow_zero, ← hpre.hxi, xe, x1, word_one]
      exact ⟨gen_pow_inj hpre.lt (by decide) h0j, hreach⟩
    · -- a cap leaf past that of the path before
      rw [ite_eq_right (by decide)] at htie
      have l1 : LoadHolds rd (σ ppPrev) recWins (σ (.n (ppF + 1))) :=
        htie.atom (a := .load (.n (ppF + 1)) ppPrev recWins) (by simp)
      have c2 : σ (.n (ppF + 2)) = oqGInv :=
        htie.atom (a := .const (.n (ppF + 2)) oqGInv) (by simp)
      have m3 : σ (.n (ppF + 3)) = σ (.n ppF) * σ (.n (ppF + 2)) :=
        htie.atom (a := .mul (.n (ppF + 3)) (.n ppF) (.n (ppF + 2))) (by simp)
      have l4 : LoadHolds rd (σ (.n (ppF + 1))) w (σ (.n (ppF + 4))) :=
        htie.atom (a := .load (.n (ppF + 4)) (.n (ppF + 1)) w) (by simp)
      have hrc := htie.atom (a := .rangeCheck (.n (ppF + 4)) (.n (ppF + 5)) (.n (ppF + 6))
        (.n (ppF + 7)) (.n (ppF + 3))) (by simp)
      obtain ⟨k, hk, -, hbef, hprec⟩ := hpre.before hrd l1 l4 (pathOf w 1 o q row sibs)
      have hq' : ws[k].leafIndex < 2 ^ (qw * w + cd) := hpre.inTree _ (List.getElem_mem hk)
      have hv := (hprec.winsRun l1).capIndex l4 hq'
      obtain ⟨e, he, hxe⟩ := rangeCheck_lt hκ hrd (c := q / 2 ^ (qw * w)) (by omega) hrc
        (by rw [m3, c2, hidx, mul_assoc, oqGInv_mul_gen, mul_one])
      rw [hv] at hxe
      have h8 := capIndex_lt hq' hcd8
      have hlt := gen_pow_inj (by omega) (by omega) hxe
      exact ⟨⟨ws[k], hbef, show ws[k].leafIndex / 2 ^ (qw * w) < q / 2 ^ (qw * w) by omega⟩, hreach⟩
  -- the record
  choose run hrunL hrunR using hruns
  have r0 : σ (.n (ppReachE c w + 8)) = word 1 0 :=
    hrest.atom (a := .const (.n (ppReachE c w + 8)) (word 1 0)) (by simp)
  have r1 : LoadHolds rd (σ ppRec) recRest (σ (.n (ppReachE c w + 8))) :=
    hrest.atom (a := .load (.n (ppReachE c w + 8)) ppRec recRest) (by simp)
  rw [r0, word_one, ← pow_zero gen] at r1
  refine ⟨pathOf_ok hpre.pos hsl htieOk,
    ⟨⟨List.ofFn fun i : Fin w ↦ run i i.2, wins, fold, σ ppLeaf, 0⟩,
      ⟨by rw [List.length_ofFn]; exact hw4, fun i hi ↦ ?_, hpre.winsAt, hpre.foldAt, hpre.leafAt,
        r1⟩,
      rfl, ?_, hpre.winsRun, ?_, ?_, ?_, fun i hi ↦ ?_, ?_⟩,
    fun h ↦ ?_⟩
  · rw [List.getElem_ofFn]
    exact hrunL i _
  · show 0 = qw * w - (Tie.ofCode c).hashed (qw * w)
    rw [hh, Nat.sub_self]
  · rw [pathOf_node (Nat.zero_le _) (Nat.zero_le _), climbNode_zero']
    exact hpre.node
  · show (List.ofFn fun i : Fin w ↦ run i i.2).length * qw < (Tie.ofCode c).hashed (qw * w) + qw
    rw [List.length_ofFn, hh, qw_eq]
    omega
  · show (Tie.ofCode c).hashed (qw * w) ≤ (List.ofFn fun i : Fin w ↦ run i i.2).length * qw
    rw [List.length_ofFn, hh, Nat.mul_comm]
  · have hi' : i < w := by rwa [List.length_ofFn] at hi
    rw [List.getElem_ofFn, pathOf_node (by rw [hh]; exact Nat.mul_le_mul_left _ hi'.le)
      (by rw [hlen]; exact Nat.mul_le_mul_left _ hi'.le), pathOf_siblings hsl]
    exact hrunR i hi'
  · rw [pathOf_siblings hsl]
    exact hsl
  · have h' : Tie.ofCode c = .same := h
    interval_cases c <;> exact absurd h' (by decide)

end

end LeanVM.Guest.B1.Pcs
