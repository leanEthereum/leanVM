/-
  LeanVM.Guest.B1.Pcs.Shake

  `shake_window` and `shake_part`: the run a window's levels leave, from their template.
-/

module

public import LeanVM.Guest.B1.Pcs.ShakeBody
public import LeanVM.Guest.B1.Pcs.ShakeCells
public import LeanVM.Guest.B1.Pcs.Paths
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Guest.B1.Common.Vc
import LeanVM.Guest.CoreLemmas

/-!
# A window's levels (`shake_window`, `shake_part`)

`shakeSibs k levels σ` is the siblings a frame holds: each level's hinted cells read as a digest
(`sibOf`).

* `shLevel_sound`: a level whose node cells hold a node `d` hashes it with its sibling on the side
  its bit names: the sibling's cells are its digest's (`digestSib`), and the first three cells its
  `KECCAK` writes are the node above (`digestOdd`).
* `shakeLevelsA_sound`: the body's atoms, on a node `d` read through the parameter, leave a run of
  the frame's siblings from `d` behind the run's address (`RunIf`).
* `shakeNodeIn`, `shakeNodeAbove`: the path's nodes read off the frame, and `shakeNodeIn_eq`: they
  are `d` climbed along the frame's siblings.
* `shakeLevels_holds`: the body returns that address; `shakeLevels_call`: the same of a call under a
  call relation unfolding at a frame map, the siblings read off the callee's frame.
* **`shake_window_holds`, `shake_part_holds`**: every specialization's relation gives
  `MeaningShakeLevelsIf`.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanPcs

/-- A list literal of atoms. -/
local macro "sh_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {rd : Reader} {σ : Val}

/-- **The siblings a frame holds**: level `r`'s hinted cells read as a digest. -/
def shakeSibs (k levels : ℕ) (σ : Val) : List Digest320 :=
  (List.range levels).map fun r ↦
    sibOf (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2)))

@[simp] theorem length_shakeSibs (k levels : ℕ) (σ : Val) :
    (shakeSibs k levels σ).length = levels := by
  simp [shakeSibs]

theorem getElem_shakeSibs (k levels : ℕ) (σ : Val) {r : ℕ} (hr : r < (shakeSibs k levels σ).length) :
    (shakeSibs k levels σ)[r] =
      sibOf (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))) := by
  simp [shakeSibs]

/-! ## Atoms -/

theorem shPrepT_atoms (k r : ℕ) : AllAtoms (shPrepT k r) := by
  unfold shPrepT
  refine allAtoms_append (by sh_atoms) ?_
  split <;> sh_atoms

theorem shLevelT_atoms (k r : ℕ) : AllAtoms (shLevelT k r) := by
  unfold shLevelT
  refine allAtoms_append (allAtoms_append (shPrepT_atoms k r) ?_) (by sh_atoms)
  split
  · exact oqPadT_atoms _
  · exact allAtoms_nil

theorem shakeLevelsA_atoms (k levels : ℕ) : AllAtoms (shakeLevelsA k levels) := by
  unfold shakeLevelsA
  exact allAtoms_append (allAtoms_append (by sh_atoms)
    (allAtoms_map_flatten fun _ _ ↦ shLevelT_atoms _ _)) (by sh_atoms)

theorem mem_shLevelT_prep {k r : ℕ} {s : Stmt} (h : s ∈ shPrepT k r) : s ∈ shLevelT k r := by
  simp only [shLevelT, List.mem_append]; tauto

theorem mem_shLevelT_keccak (k r : ℕ) : Stmt.atom (shKeccak k r) ∈ shLevelT k r := by
  simp only [shLevelT, List.mem_append, List.mem_singleton]; tauto

theorem mem_shakeLevelsA_level {k levels r : ℕ} (hr : r < levels) {s : Stmt}
    (h : s ∈ shLevelT k r) : s ∈ shakeLevelsA k levels := by
  unfold shakeLevelsA
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨r, List.mem_range.mpr hr, rfl⟩, h⟩))

/-! ## A level -/

theorem length_pairOdd (l r : Digest320) : (pairOdd l r).length = 13 := rfl

theorem length_pairEven (l r : Digest320) : (pairEven l r).length = 13 := rfl

/-- **A level**: with the padding run's zeros and the node `d` in the cells entering it, the
hinted sibling's cells are its digest's, and the cells its `KECCAK` writes hold the node above in
the first three, the node hashed with the sibling on the side the level's bit names. -/
theorem shLevel_sound {k r : ℕ} (hA : ∀ a, Stmt.atom a ∈ shLevelT k r → a.Holds rd σ)
    (hz : ∀ i < 4, σ (.n (shPr k + 1 + i)) = 0) {d : Digest320}
    (hn : ∀ j < 3, σ (.n (shNode k r j)) = (digestOdd d).getD j 0) :
    digestSib (sibOf (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2)))) =
        [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))] ∧
      (∀ j < 3, σ (.n (shO k r + j)) =
        (digestOdd (if k / 2 ^ r % 2 = 0
          then nodeOf d (sibOf (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))))
          else nodeOf (sibOf (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))))
            d)).getD j 0) ∧
      ∀ j < 13, (σ (.n (shO k r + j))).limb 2 = 0 := by
  have hP : ∀ a, Stmt.atom a ∈ shPrepT k r → a.Holds rd σ := fun a ha ↦ hA a (mem_shLevelT_prep ha)
  have hik : IsInK (σ (.n (shC k r + 1))) :=
    (hP (.assertInK (.n (shC k r + 1)) (.n (shC k r + 1))) (by simp [shPrepT])).1
  have hK := hA _ (mem_shLevelT_keccak k r)
  simp only [shKeccak, Atom.Holds] at hK
  obtain ⟨-, -, hK⟩ := hK
  have z0 := hz 0 (by omega)
  have z1 := hz 1 (by omega)
  have z2 := hz 2 (by omega)
  have z3 := hz 3 (by omega)
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd] at z0 z1 z2 z3
  have hout : ∀ j < 13, ((shOuts k r).map σ).getD j 0 = σ (.n (shO k r + j)) := fun j hj ↦
    getD_map_range hj
  set s := sibOf (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))) with hs
  by_cases h : k / 2 ^ r % 2 = 0
  · -- the node on the left
    rw [ite_eq_left h] at hK ⊢
    have c3 : σ (.n (shC k r + 3)) = word 0 31 := hP (.const _ _) (by simp [shPrepT, h])
    have a4 : σ (.n (shC k r + 4)) = σ (.n (shC k r + 1)) + σ (.n (shC k r + 3)) :=
      hP (.add _ _ _) (by simp [shPrepT, h])
    have c5 : σ (.n (shC k r + 5)) = word 0 0 := hP (.const _ _) (by simp [shPrepT, h])
    have c6 : σ (.n (shC k r + 6)) = word 0 0 := hP (.const _ _) (by simp [shPrepT, h])
    have c7 : σ (.n (shC k r + 7)) = word 0 (2 ^ 63) := hP (.const _ _) (by simp [shPrepT, h])
    rw [c3, word_padHi] at a4
    rw [word_zero] at c5 c6
    rw [word_closeHi] at c7
    have hins0 : (shIns k r).map σ =
        [σ (.n (shNode k r 0)), σ (.n (shNode k r 1)), σ (.n (shNode k r 2)), σ (.n (shC k r)),
          σ (.n (shC k r + 2)), σ (.n (shC k r + 4)), σ (.n (shC k r + 5)), σ (.n (shC k r + 6)),
          σ (.n (shC k r + 7)), σ (.n (shPr k + 1)), σ (.n (shPr k + 2)), σ (.n (shPr k + 3)),
          σ (.n (shPr k + 4)), σ (.n (shPr k + 1)), σ (.n (shPr k + 2)), σ (.n (shPr k + 1)),
          σ (.n (shPr k + 2))] := by
      simp only [shIns, ite_eq_left h, oqZeroSlots, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
    have ht := ((keccakHolds_noVal (f := shFlagsL) rfl).mp hK).1
    have h0 : (σ (.n (shC k r))).limb 2 = 0 := by
      have := ht ⟨3, by omega⟩
      rw [cellsOf, hins0] at this
      exact this
    have h2 : (σ (.n (shC k r + 2))).limb 2 = 0 := by
      have := ht ⟨4, by omega⟩
      rw [cellsOf, hins0] at this
      exact this
    have hsib := digestSib_sibOf h0 hik h2
    rw [← hs] at hsib
    have hins : (shIns k r).map σ = pairOdd d s ++ [0, 0, 0, 0] := by
      rw [hins0, hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), a4, c5, c6, c7, z0, z1, z2,
        z3, pairOdd, hsib]
      rfl
    have hI : ∀ c : Fin 13, cells13 ((shIns k r).map σ) c = (pairOdd d s).getD c 0 := fun c ↦ by
      rw [hins, cells13, List.getD_append _ _ _ _ (by rw [length_pairOdd]; exact c.isLt)]
    obtain ⟨hd, htop⟩ := keccak_pairOdd hK rfl rfl rfl rfl rfl hI
    exact ⟨hsib, fun j hj ↦ by rw [← hout j (by omega)]; exact hd j hj,
      fun j hj ↦ by rw [← hout j hj]; exact htop j hj⟩
  · -- the node on the right
    rw [ite_eq_right h] at hK ⊢
    have c3 : σ (.n (shC k r + 3)) = σ (.n (shNode k r 2)) := hP (.copy _ _) (by simp [shPrepT, h])
    have c4 : σ (.n (shC k r + 4)) = word 31 0 := hP (.const _ _) (by simp [shPrepT, h])
    have c5 : σ (.n (shC k r + 5)) = word 0 0 := hP (.const _ _) (by simp [shPrepT, h])
    have c6 : σ (.n (shC k r + 6)) = word 0 0 := hP (.const _ _) (by simp [shPrepT, h])
    have a7 : σ (.n (shC k r + 7)) = σ (.n (shC k r + 1)) + σ (.n (shNode k r 0)) :=
      hP (.add _ _ _) (by simp [shPrepT, h])
    have c8 : σ (.n (shC k r + 8)) = word (2 ^ 63) 0 := hP (.const _ _) (by simp [shPrepT, h])
    rw [word_padLo] at c4
    rw [word_zero] at c5 c6
    rw [word_closeLo] at c8
    have hins0 : (shIns k r).map σ =
        [σ (.n (shC k r)), σ (.n (shC k r + 2)), σ (.n (shC k r + 7)), σ (.n (shNode k r 1)),
          σ (.n (shC k r + 3)), σ (.n (shC k r + 4)), σ (.n (shC k r + 5)), σ (.n (shC k r + 6)),
          σ (.n (shC k r + 8)), σ (.n (shPr k + 1)), σ (.n (shPr k + 2)), σ (.n (shPr k + 3)),
          σ (.n (shPr k + 4)), σ (.n (shPr k + 1)), σ (.n (shPr k + 2)), σ (.n (shPr k + 1)),
          σ (.n (shPr k + 2))] := by
      simp only [shIns, ite_eq_right h, oqZeroSlots, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append]
    have ht := ((keccakHolds_noVal (f := shFlagsR) rfl).mp hK).1
    have h0 : (σ (.n (shC k r))).limb 2 = 0 := by
      have := ht ⟨0, by omega⟩
      rw [cellsOf, hins0] at this
      exact this
    have h2 : (σ (.n (shC k r + 2))).limb 2 = 0 := by
      have := ht ⟨1, by omega⟩
      rw [cellsOf, hins0] at this
      exact this
    have hsib := digestSib_sibOf h0 hik h2
    rw [← hs] at hsib
    have hins : (shIns k r).map σ = pairEven s d ++ [0, 0, 0, 0] := by
      rw [hins0, a7, c3, hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), c4, c5, c6, c8, z0, z1,
        z2, z3, pairEven, hsib]
      rfl
    have hI : ∀ c : Fin 13, cells13 ((shIns k r).map σ) c = (pairEven s d).getD c 0 := fun c ↦ by
      rw [hins, cells13, List.getD_append _ _ _ _ (by rw [length_pairEven]; exact c.isLt)]
    obtain ⟨hd, htop⟩ := keccak_pairEven hK rfl rfl rfl rfl rfl hI
    exact ⟨hsib, fun j hj ↦ by rw [← hout j (by omega)]; exact hd j hj,
      fun j hj ↦ by rw [← hout j hj]; exact htop j hj⟩

/-! ## The run -/

/-- The run's cells `0` to `2` of block `r`: the node entering level `r`. -/
theorem shRunCell_node (k : ℕ) {levels r j : ℕ} (hr : r ≤ levels) (hj : j < 3) :
    shRunCell k levels (20 * r + j) = .n (shNode k r j) := by
  have e1 : (20 * r + j) / 20 = r := by omega
  have e2 : (20 * r + j) % 20 = j := by omega
  unfold shRunCell
  simp only [e1, e2]
  rcases Nat.lt_or_eq_of_le hr with h | rfl
  · rw [ite_eq_left h, ite_eq_left hj]
  · rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The run's cells from `PCS_SIB` of block `r`: level `r`'s hinted sibling. -/
theorem shRunCell_sib (k : ℕ) {levels r j : ℕ} (hr : r < levels) (hj : j < 3) :
    shRunCell k levels (20 * r + 13 + j) = .n (shC k r + j) := by
  have e1 : (20 * r + 13 + j) / 20 = r := by omega
  have e2 : (20 * r + 13 + j) % 20 = 13 + j := by omega
  unfold shRunCell
  simp only [e1, e2]
  rw [ite_eq_left hr, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inl (by omega)),
    Nat.add_sub_cancel_left]

theorem getElem_shRun (k levels : ℕ) {i : ℕ} (hi : i < (shRun k levels).length) :
    (shRun k levels)[i] = shRunCell k levels i := by
  simp [shRun]

theorem length_shRun (k levels : ℕ) : (shRun k levels).length = 133 := by
  simp [shRun]

/-- **The levels' cells**: on a node `d` read through the parameter, every level's hinted cells are
its sibling's (`digestSib`), and the cells entering a level hold the path's node there, `d` climbed
along the frame's siblings (`digestOdd`). -/
theorem shakeLevelsA_cells {k levels : ℕ} (h1 : 1 ≤ levels)
    (hA : ∀ a, Stmt.atom a ∈ shakeLevelsA k levels → a.Holds rd σ) {d : Digest320}
    (hd : NodeIf rd (σ (.n 0)) d) :
    (∀ r (hr : r < (shakeSibs k levels σ).length), digestSib (shakeSibs k levels σ)[r] =
        [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))]) ∧
      ∀ r ≤ levels, ∀ j < 3, σ (.n (shNode k r j)) =
        (digestOdd (climbNode d k (shakeSibs k levels σ) r)).getD j 0 := by
  have hL : ∀ r < levels, ∀ a, Stmt.atom a ∈ shLevelT k r → a.Holds rd σ := fun r hr a ha ↦
    hA a (mem_shakeLevelsA_level hr ha)
  -- the padding run, which level `0` emits
  have hz := (oqPad_values (rd := rd) (σ := σ) (pr := shPr k) fun a ha ↦ hL 0 (by omega) a (by
    rw [shLevelT, ite_eq_left rfl]
    exact List.mem_append_left _ (List.mem_append_right _ ha))).2
  -- the node's cells
  have hld : ∀ j < 3, σ (.n (1 + j)) = (digestOdd d).getD j 0 := fun j hj ↦ by
    have hl : LoadHolds rd (σ (.n 0)) j (σ (.n (1 + j))) := by
      interval_cases j
      · exact hA (.load (.n 1) (.n 0) 0) (by simp [shakeLevelsA])
      · exact hA (.load (.n 2) (.n 0) 1) (by simp [shakeLevelsA])
      · exact hA (.load (.n 3) (.n 0) 2) (by simp [shakeLevelsA])
    have hlen : j < (digestOdd d).length := by simpa [digestOdd] using hj
    rw [hd.load hl hlen]
    exact (List.getD_eq_getElem _ _ hlen).symm
  -- every level's node and sibling
  have hsib : ∀ r (hr : r < (shakeSibs k levels σ).length),
      digestSib (shakeSibs k levels σ)[r] =
        [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))] ∧
      ∀ j < 3, σ (.n (shNode k (r + 1) j)) =
        (digestOdd (climbNode d k (shakeSibs k levels σ) (r + 1))).getD j 0 := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hr' : 0 < levels := by simpa using hr
      obtain ⟨e1, e2, -⟩ := shLevel_sound (hL 0 hr') hz (d := d) fun j hj ↦ by
        rw [shNode, ite_eq_left rfl]; exact hld j hj
      rw [getElem_shakeSibs]
      refine ⟨e1, fun j hj ↦ ?_⟩
      rw [climbNode_succ d k hr, climbNode_zero, getElem_shakeSibs, shNode,
        ite_eq_right (Nat.succ_ne_zero 0), Nat.add_sub_cancel]
      exact e2 j hj
    | succ r ih =>
      intro hr
      have hr' : r + 1 < levels := by simpa using hr
      obtain ⟨e1, e2, -⟩ := shLevel_sound (hL (r + 1) hr') hz
        (d := climbNode d k (shakeSibs k levels σ) (r + 1)) (ih (by omega)).2
      rw [getElem_shakeSibs]
      refine ⟨e1, fun j hj ↦ ?_⟩
      rw [climbNode_succ d k hr, getElem_shakeSibs, shNode, ite_eq_right (Nat.succ_ne_zero _),
        Nat.add_sub_cancel]
      exact e2 j hj
  refine ⟨fun r hr ↦ (hsib r hr).1, fun r hr j hj ↦ ?_⟩
  rcases r with _ | r
  · rw [climbNode_zero, shNode, ite_eq_left rfl]; exact hld j hj
  · exact (hsib r (by simpa using hr)).2 j hj

/-- **The body's atoms**: on a node `d` read through the parameter, the run's address reads a run of
the frame's siblings from `d`. -/
theorem shakeLevelsA_sound {k levels : ℕ} (h1 : 1 ≤ levels) (h6 : levels ≤ 6)
    (hA : ∀ a, Stmt.atom a ∈ shakeLevelsA k levels → a.Holds rd σ) {d : Digest320}
    (hd : NodeIf rd (σ (.n 0)) d) :
    RunIf rd (σ (.n (shA k levels))) d k (shakeSibs k levels σ) := by
  obtain ⟨hsib, hnode⟩ := shakeLevelsA_cells h1 hA hd
  -- the run behind its address
  have hF := hA (.frameAddr (.n (shA k levels)) (shRun k levels)) (by simp [shakeLevelsA])
  simp only [Atom.Holds] at hF
  obtain ⟨hFK, hF⟩ := hF
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [length_shakeSibs] at hr
    refine (readsIf_mul_gen_pow rd _ _ _).mpr ⟨hFK, fun j hj v hv ↦ ?_⟩
    have hj3 : j < 3 := by simpa [digestOdd] using hj
    have hi : 20 * r + j < (shRun k levels).length := by rw [length_shRun]; omega
    rw [hF (20 * r + j) hi v hv, getElem_shRun, shRunCell_node k hr hj3, hnode r hr j hj3]
    exact List.getD_eq_getElem _ _ hj
  · have hr' : r < levels := by simpa using hr
    refine (readsIf_mul_gen_pow rd _ _ _).mpr ⟨hFK, fun j hj v hv ↦ ?_⟩
    have hj3 : j < 3 := by simpa [digestSib] using hj
    have hi : 20 * r + 13 + j < (shRun k levels).length := by rw [length_shRun]; omega
    rw [hF (20 * r + 13 + j) hi v hv, getElem_shRun, shRunCell_sib k hr' hj3,
      ← List.getD_eq_getElem _ 0 hj, hsib r hr]
    interval_cases j <;> rfl

/-! ## The nodes in the frame -/

/-- **The node entering level `r`, read off a frame**: the cells loaded through the parameter at
level `0`, else the first three cells the `KECCAK` of the level before wrote. -/
def shakeNodeIn (k r : ℕ) (σ : Val) : Digest320 :=
  nodeOfCells (σ (.n (shNode k r 0))) (σ (.n (shNode k r 1))) (σ (.n (shNode k r 2)))

/-- **The node above level `r`, read off a frame**: the first three cells its `KECCAK` wrote. -/
def shakeNodeAbove (k r : ℕ) (σ : Val) : Digest320 := shakeNodeIn k (r + 1) σ

/-- **The frame's nodes are the path's**: on a node `d` read through the parameter, the node
entering level `r` is `d` climbed `r` levels along the frame's siblings. -/
theorem shakeNodeIn_eq {k levels : ℕ} (h1 : 1 ≤ levels)
    (hA : ∀ a, Stmt.atom a ∈ shakeLevelsA k levels → a.Holds rd σ) {d : Digest320}
    (hd : NodeIf rd (σ (.n 0)) d) {r : ℕ} (hr : r ≤ levels) :
    shakeNodeIn k r σ = climbNode d k (shakeSibs k levels σ) r := by
  obtain ⟨-, hn⟩ := shakeLevelsA_cells h1 hA hd
  rw [shakeNodeIn, hn r hr 0 (by omega), hn r hr 1 (by omega), hn r hr 2 (by omega)]
  exact nodeOfCells_digestOdd _

/-! ## The functions -/

/-- **The body of `shake_window` and `shake_part`** at `levels` levels of order bits `k`: it
returns a pointer that reads, for the node `d` read through its parameter, a run of the frame's
siblings from `d`. -/
theorem shakeLevels_holds {C : CallRel} {k levels : ℕ} (h1 : 1 ≤ levels) (h6 : levels ≤ 6)
    {rets : List E}
    (h : Stmt.HoldsList C rd σ (shakeLevelsT k levels) False (fun rs ↦ rs = rets)) :
    ∃ run : E, rets = [run] ∧ ∀ d : Digest320, NodeIf rd (σ (.n 0)) d →
      RunIf rd run d k (shakeSibs k levels σ) := by
  unfold shakeLevelsT at h
  rw [holdsList_append, holdsList_atoms (shakeLevelsA_atoms k levels)] at h
  obtain ⟨hA, hT⟩ := h
  simp only [Stmt.HoldsList, Stmt.Holds, List.map_cons, List.map_nil] at hT
  have hc : σ (.n (shRet k levels)) = σ (.n (shA k levels)) :=
    hA (.copy _ _) (by simp [shakeLevelsA])
  refine ⟨_, hT.symm, fun d hd ↦ ?_⟩
  rw [hc]
  exact shakeLevelsA_sound h1 h6 hA hd

/-- **The body's nodes**: for the node `d` read through its parameter, the frame's node entering
level `r` is `d` climbed `r` levels along the frame's siblings. -/
theorem shakeNodes_holds {C : CallRel} {k levels : ℕ} (h1 : 1 ≤ levels) {rets : List E}
    (h : Stmt.HoldsList C rd σ (shakeLevelsT k levels) False (fun rs ↦ rs = rets))
    {d : Digest320} (hd : NodeIf rd (σ (.n 0)) d) {r : ℕ} (hr : r ≤ levels) :
    shakeNodeIn k r σ = climbNode d k (shakeSibs k levels σ) r := by
  unfold shakeLevelsT at h
  rw [holdsList_append, holdsList_atoms (shakeLevelsA_atoms k levels)] at h
  exact shakeNodeIn_eq h1 h.1 hd hr

/-- **A call of a function whose body is the template**, under a call relation unfolding at `V`:
the returned pointer reads a run of the siblings in the callee's frame. -/
theorem shakeLevels_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {f : FnId} {fn : Fn} {k levels : ℕ} (h1 : 1 ≤ levels) (h6 : levels ≤ 6)
    (hf : P.find? f = some fn) (hp : fn.params = shakeParams) (hb : fn.body = shakeLevelsT k levels)
    {args rets : List E} (h : C f args rets) :
    ∃ node run : E, args = [node] ∧ rets = [run] ∧ ∀ d : Digest320, NodeIf rd node d →
      RunIf rd run d k (shakeSibs k levels (V f args rets)) := by
  obtain ⟨fn', hf', hpar, hbody⟩ := hU _ _ _ h
  rw [hf] at hf'
  cases hf'
  rw [hb] at hbody
  rw [hp] at hpar
  obtain ⟨run, hr, hrun⟩ := shakeLevels_holds h1 h6 hbody
  exact ⟨_, run, hpar.symm, hr, hrun⟩

/-- **The nodes of a call of a function whose body is the template**, under a call relation
unfolding at `V`: for the node `d` read through its argument, the callee's frame's node entering
level `r` is `d` climbed `r` levels along the frame's siblings. -/
theorem shakeNodes_call {P : Program} {C : CallRel} {V : FrameMap} (hU : UnfoldsVP P rd C V)
    {f : FnId} {fn : Fn} {k levels : ℕ} (h1 : 1 ≤ levels)
    (hf : P.find? f = some fn) (hp : fn.params = shakeParams) (hb : fn.body = shakeLevelsT k levels)
    {args rets : List E} (h : C f args rets) :
    ∃ node : E, args = [node] ∧ ∀ d : Digest320, NodeIf rd node d → ∀ r ≤ levels,
      shakeNodeIn k r (V f args rets) = climbNode d k (shakeSibs k levels (V f args rets)) r := by
  obtain ⟨fn', hf', hpar, hbody⟩ := hU _ _ _ h
  rw [hf] at hf'
  cases hf'
  rw [hb] at hbody
  rw [hp] at hpar
  exact ⟨_, hpar.symm, fun d hd r hr ↦ shakeNodes_holds h1 hbody hd hr⟩

/-- A function whose body is the template has the levels' meaning. -/
theorem shakeLevels_meaning {f : FnId} {fn : Fn} {k levels : ℕ} (h1 : 1 ≤ levels)
    (h6 : levels ≤ 6) (hf : coreProgram.find? f = some fn) (hp : fn.params = shakeParams)
    (hb : fn.body = shakeLevelsT k levels) (rd : Reader) (args rets : List E)
    (h : coreProgram.Rel rd f args rets) : MeaningShakeLevelsIf levels k rd args rets := by
  obtain ⟨σ, hpar, hbody⟩ := (rel_iff_sem hf args rets).mp h
  rw [hp] at hpar
  rw [hb] at hbody
  obtain ⟨run, rfl, hrun⟩ := shakeLevels_holds h1 h6 hbody
  subst hpar
  exact ⟨run, rfl, fun d hd ↦ ⟨shakeSibs k levels σ, length_shakeSibs k levels σ, hrun d hd⟩⟩

theorem partLevels_pos (a : ℕ) : 1 ≤ partLevels a := by
  unfold partLevels
  split_ifs <;> omega

theorem partLevels_le (a : ℕ) : partLevels a ≤ 6 := by
  unfold partLevels
  split_ifs <;> omega

/-- **`shake_window`'s relation is the levels' meaning**, every specialization: six levels of
order bits `k`. -/
theorem shake_window_holds {k : ℕ} (hk : k < 64) (rd : Reader) (args rets : List E)
    (h : coreProgram.Rel rd (shakeWindowNames.getD k 0) args rets) :
    MeaningShakeLevelsIf qw k rd args rets :=
  have ⟨_, hf, hp, hb⟩ := shake_window_fn hk
  shakeLevels_meaning (by decide) (by decide) hf hp hb rd args rets h

/-- **`shake_part`'s relation is the levels' meaning**, every specialization: the part `a`'s
levels and order bits. -/
theorem shake_part_holds {a : ℕ} (ha : a < 62) (rd : Reader) (args rets : List E)
    (h : coreProgram.Rel rd (shakePartNames.getD a 0) args rets) :
    MeaningShakeLevelsIf (partLevels a) (partBits a) rd args rets :=
  have ⟨_, hf, hp, hb⟩ := shake_part_fn ha
  shakeLevels_meaning (partLevels_pos a) (partLevels_le a) hf hp hb rd args rets h

/-- **A call of `shake_window__L{k}`**, under a call relation unfolding at `V`: the returned pointer
reads a run of the six siblings in the callee's frame. -/
theorem shake_window_call {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V) {k : ℕ}
    (hk : k < 64) {args rets : List E} (h : C (shakeWindowNames.getD k 0) args rets) :
    ∃ node run : E, args = [node] ∧ rets = [run] ∧ ∀ d : Digest320, NodeIf rd node d →
      RunIf rd run d k (shakeSibs k 6 (V (shakeWindowNames.getD k 0) args rets)) :=
  have ⟨_, hf, hp, hb⟩ := shake_window_fn hk
  shakeLevels_call hU (by decide) (by decide) hf hp hb h

/-- **A call of `shake_part__L{a}`**, under a call relation unfolding at `V`: the returned pointer
reads a run of the part's siblings in the callee's frame. -/
theorem shake_part_call {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V) {a : ℕ}
    (ha : a < 62) {args rets : List E} (h : C (shakePartNames.getD a 0) args rets) :
    ∃ node run : E, args = [node] ∧ rets = [run] ∧ ∀ d : Digest320, NodeIf rd node d →
      RunIf rd run d (partBits a)
        (shakeSibs (partBits a) (partLevels a) (V (shakePartNames.getD a 0) args rets)) :=
  have ⟨_, hf, hp, hb⟩ := shake_part_fn ha
  shakeLevels_call hU (partLevels_pos a) (partLevels_le a) hf hp hb h

/-- **The nodes of a call of `shake_window__L{k}`**: for the node `d` read through its argument, the
callee's frame's node entering level `r ≤ 6` is `d` climbed `r` levels along its siblings. -/
theorem shake_window_nodes {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V) {k : ℕ}
    (hk : k < 64) {args rets : List E} (h : C (shakeWindowNames.getD k 0) args rets) :
    ∃ node : E, args = [node] ∧ ∀ d : Digest320, NodeIf rd node d → ∀ r ≤ 6,
      shakeNodeIn k r (V (shakeWindowNames.getD k 0) args rets) =
        climbNode d k (shakeSibs k 6 (V (shakeWindowNames.getD k 0) args rets)) r :=
  have ⟨_, hf, hp, hb⟩ := shake_window_fn hk
  shakeNodes_call hU (by decide) hf hp hb h

/-- **The nodes of a call of `shake_part__L{a}`**: for the node `d` read through its argument, the
callee's frame's node entering level `r` of the part is `d` climbed `r` levels along its
siblings. -/
theorem shake_part_nodes {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V) {a : ℕ}
    (ha : a < 62) {args rets : List E} (h : C (shakePartNames.getD a 0) args rets) :
    ∃ node : E, args = [node] ∧ ∀ d : Digest320, NodeIf rd node d → ∀ r ≤ partLevels a,
      shakeNodeIn (partBits a) r (V (shakePartNames.getD a 0) args rets) =
        climbNode d (partBits a)
          (shakeSibs (partBits a) (partLevels a) (V (shakePartNames.getD a 0) args rets)) r :=
  have ⟨_, hf, hp, hb⟩ := shake_part_fn ha
  shakeNodes_call hU (partLevels_pos a) hf hp hb h

end
end LeanVM.Guest.B1.Pcs
