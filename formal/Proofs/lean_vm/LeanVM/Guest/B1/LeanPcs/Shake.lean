/-
  LeanVM.Guest.B1.LeanPcs.Shake

  `shake_window` and `shake_part`: the run a window's levels leave, from their template.
-/

module

public import LeanVM.Guest.B1.LeanPcs.ShakeBody
public import LeanVM.Guest.B1.LeanPcs.ShakeCells
public import LeanVM.Guest.B1.Main.FramesP
public import LeanVM.Guest.B1.Common.Atoms
import LeanVM.Guest.B1.Opening.QueriesLeaf
import LeanVM.Core.Lemmas

/-!
# A window's levels (`shake_window`, `shake_part`)

A level hashes the node entering it with its hinted sibling, on the side its bit names
(`shLevel_sound`). So the body returns the address of a run of the frame's siblings
(`ShakeFrame.lean`'s `frameSibs`) from the node `d` read through its parameter
(`shakeLevels_holds`, `shakeLevels_call`), and the nodes read off the frame (`shakeNodeIn`) are `d`
climbed along those siblings (`shakeNodeIn_eq`).
-/

namespace LeanVM.Guest.B1.LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest
open LeanVM.Guest.B1 LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open _root_.LeanPcs

/-- A list literal of atoms. -/
local macro "sh_atoms" : tactic => `(tactic| (repeat' apply allAtoms_cons) <;> exact allAtoms_nil)

@[expose] public section

variable {rd : Reader} {σ : Val}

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

/-- **A level**: with the padding run's zeros and the node `d` in the cells entering it, the
hinted sibling's cells are its digest's, and the cells its `KECCAK` writes hold the node above in
the first three, the node hashed with the sibling on the side the level's bit names. -/
theorem shLevel_sound {k r : ℕ} (hA : ∀ a, Stmt.atom a ∈ shLevelT k r → a.Holds rd σ)
    (hz : ∀ i < 4, σ (.n (shPr k + 1 + i)) = 0) {d : Digest320}
    (hn : ∀ j < 3, σ (.n (shNode k r j)) = (digestCells1 d).getD j 0) :
    digestSib (sibOfCells (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2)))) =
        [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))] ∧
      (∀ j < 3, σ (.n (shO k r + j)) =
        (digestCells1 (if k / 2 ^ r % 2 = 0
          then nodeOf d
            (sibOfCells (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))))
          else nodeOf (sibOfCells (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))))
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
  set s := sibOfCells (σ (.n (shC k r))) (σ (.n (shC k r + 1))) (σ (.n (shC k r + 2))) with hs
  by_cases h : k / 2 ^ r % 2 = 0
  · -- the node on the left
    rw [ite_eq_left h] at hK ⊢
    have c3 : σ (.n (shC k r + 3)) = word 0 31 := hP (.const _ _) (by simp [shPrepT, h])
    have a4 : σ (.n (shC k r + 4)) = σ (.n (shC k r + 1)) + σ (.n (shC k r + 3)) :=
      hP (.add _ _ _) (by simp [shPrepT, h])
    have c5 : σ (.n (shC k r + 5)) = word 0 (2 ^ 63) := hP (.const _ _) (by simp [shPrepT, h])
    rw [c3, word_padHi] at a4
    rw [word_closeHi] at c5
    simp only [shIns, ite_eq_left h, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hK
    obtain ⟨⟨-, -, -, h0, h2, -⟩, -⟩ := (keccakHolds_1 (f := shFlagsL) rfl).mp hK
    have hsib := digestSib_sibOfCells h0 hik h2
    rw [← hs] at hsib
    have hins : [σ (.n (shNode k r 0)), σ (.n (shNode k r 1)), σ (.n (shNode k r 2)), σ (.n (shC k r)),
        σ (.n (shC k r + 2)), σ (.n (shC k r + 4)), σ (.n (shPr k + 1)), σ (.n (shPr k + 1)),
        σ (.n (shC k r + 5)), σ (.n (shPr k + 1)), σ (.n (shPr k + 2)), σ (.n (shPr k + 3)),
        σ (.n (shPr k + 4))] = pairCells1 d s := by
      rw [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), a4, c5, z0, z1, z2, z3, pairCells1, hsib]
      rfl
    rw [hins] at hK
    obtain ⟨hd, htop⟩ := keccak_pair (odd := true) hK rfl rfl (stateOfCells_pairCells1 _ _)
    exact ⟨hsib, fun j hj ↦ by rw [← hout j (by omega)]; exact hd j hj,
      fun j hj ↦ by rw [← hout j hj]; exact htop j hj⟩
  · -- the node on the right
    rw [ite_eq_right h] at hK ⊢
    have c3 : σ (.n (shC k r + 3)) = word 0 1 := hP (.const _ _) (by simp [shPrepT, h])
    have m4 : σ (.n (shC k r + 4)) = σ (.n (shNode k r 0)) * σ (.n (shC k r + 3)) :=
      hP (.mul _ _ _) (by simp [shPrepT, h])
    have a5 : σ (.n (shC k r + 5)) = σ (.n (shC k r + 1)) + σ (.n (shC k r + 4)) :=
      hP (.add _ _ _) (by simp [shPrepT, h])
    have c6 : σ (.n (shC k r + 6)) = word 31 0 := hP (.const _ _) (by simp [shPrepT, h])
    have c7 : σ (.n (shC k r + 7)) = word (2 ^ 63) 0 := hP (.const _ _) (by simp [shPrepT, h])
    rw [m4, c3, hn 0 (by omega), digestCells1_mul_y] at a5
    rw [word_padLo] at c6
    rw [word_closeLo] at c7
    simp only [shIns, ite_eq_right h, List.map_cons, List.map_nil, List.cons_append, List.nil_append] at hK
    obtain ⟨⟨h0, h2, -⟩, -⟩ := (keccakHolds_0 (f := shFlagsR) rfl).mp hK
    have hsib := digestSib_sibOfCells h0 hik h2
    rw [← hs] at hsib
    have hins : [σ (.n (shC k r)), σ (.n (shC k r + 2)), σ (.n (shC k r + 5)), σ (.n (shNode k r 1)),
        σ (.n (shNode k r 2)), σ (.n (shC k r + 6)), σ (.n (shPr k + 1)), σ (.n (shPr k + 1)),
        σ (.n (shC k r + 7)), σ (.n (shPr k + 1)), σ (.n (shPr k + 2)), σ (.n (shPr k + 3)),
        σ (.n (shPr k + 4))] = pairCells0 s d := by
      rw [a5, hn 1 (by omega), hn 2 (by omega), c6, c7, z0, z1, z2, z3, pairCells0, hsib]
      rfl
    rw [hins] at hK
    obtain ⟨hd, htop⟩ := keccak_pair (odd := false) hK rfl rfl (stateOfCells_pairCells0 fun _ ↦ rfl)
    exact ⟨hsib, fun j hj ↦ by rw [← hout j (by omega)]; exact hd j hj,
      fun j hj ↦ by rw [← hout j hj]; exact htop j hj⟩

/-! ## The run -/

/-- The run's cells `0` to `2` of block `r`: the node entering level `r`. -/
theorem shRunCell_node (k : ℕ) {levels r j : ℕ} (hr : r ≤ levels) (hj : j < 3) :
    shRunCell k levels (16 * r + j) = .n (shNode k r j) := by
  have e1 : (16 * r + j) / 16 = r := by omega
  have e2 : (16 * r + j) % 16 = j := by omega
  unfold shRunCell
  simp only [e1, e2]
  rcases Nat.lt_or_eq_of_le hr with h | rfl
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The run's cells from `LEAN_PCS_SIB` of block `r`: level `r`'s hinted sibling. -/
theorem shRunCell_sib (k : ℕ) {levels r j : ℕ} (hr : r < levels) (hj : j < 3) :
    shRunCell k levels (16 * r + 13 + j) = .n (shC k r + j) := by
  have e1 : (16 * r + 13 + j) / 16 = r := by omega
  have e2 : (16 * r + 13 + j) % 16 = 13 + j := by omega
  unfold shRunCell
  simp only [e1, e2]
  rw [ite_eq_left hr, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem getElem_shRun (k levels : ℕ) {i : ℕ} (hi : i < (shRun k levels).length) :
    (shRun k levels)[i] = shRunCell k levels i := by
  simp [shRun]

theorem length_shRun (k levels : ℕ) : (shRun k levels).length = 109 := by
  simp [shRun]

/-- **The levels' cells**: on a node `d` read through the parameter, every level's hinted cells are
its sibling's (`digestSib`), and the cells entering a level hold the path's node there, `d` climbed
along the frame's siblings (`digestCells1`). -/
theorem shakeLevelsA_cells {k levels : ℕ} (h1 : 1 ≤ levels)
    (hA : ∀ a, Stmt.atom a ∈ shakeLevelsA k levels → a.Holds rd σ) {d : Digest320}
    (hd : NodeIf rd (σ (.n 0)) d) :
    (∀ r (hr : r < (frameSibs k levels σ).length), digestSib (frameSibs k levels σ)[r] =
        [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))]) ∧
      ∀ r ≤ levels, ∀ j < 3, σ (.n (shNode k r j)) =
        (digestCells1 (climbNode d k (frameSibs k levels σ) r)).getD j 0 := by
  have hL : ∀ r < levels, ∀ a, Stmt.atom a ∈ shLevelT k r → a.Holds rd σ := fun r hr a ha ↦
    hA a (mem_shakeLevelsA_level hr ha)
  -- the padding run, which level `0` emits
  have hz := (oqPad_values (rd := rd) (σ := σ) (pr := shPr k) fun a ha ↦ hL 0 (by omega) a (by
    rw [shLevelT, ite_eq_left rfl]
    exact List.mem_append_left _ (List.mem_append_right _ ha))).2
  -- the node's cells
  have hld : ∀ j < 3, σ (.n (1 + j)) = (digestCells1 d).getD j 0 := fun j hj ↦ by
    have hl : LoadHolds rd (σ (.n 0)) j (σ (.n (1 + j))) := by
      interval_cases j
      · exact hA (.load (.n 1) (.n 0) 0) (by simp [shakeLevelsA])
      · exact hA (.load (.n 2) (.n 0) 1) (by simp [shakeLevelsA])
      · exact hA (.load (.n 3) (.n 0) 2) (by simp [shakeLevelsA])
    have hlen : j < (digestCells1 d).length := by simpa [digestCells1] using hj
    rw [hd.load hl hlen]
    exact (List.getD_eq_getElem _ _ hlen).symm
  -- every level's node and sibling
  have hsib : ∀ r (hr : r < (frameSibs k levels σ).length),
      digestSib (frameSibs k levels σ)[r] =
        [σ (.n (shC k r)), σ (.n (shC k r + 1)), σ (.n (shC k r + 2))] ∧
      ∀ j < 3, σ (.n (shNode k (r + 1) j)) =
        (digestCells1 (climbNode d k (frameSibs k levels σ) (r + 1))).getD j 0 := by
    intro r
    induction r with
    | zero =>
      intro hr
      have hr' : 0 < levels := by simpa using hr
      obtain ⟨e1, e2, -⟩ := shLevel_sound (hL 0 hr') hz (d := d) fun j hj ↦ by
        rw [shNode, ite_eq_left rfl]; exact hld j hj
      rw [getElem_frameSibs]
      refine ⟨e1, fun j hj ↦ ?_⟩
      rw [climbNode_succ d k hr, climbNode_zero, getElem_frameSibs, shNode,
        ite_eq_right (Nat.succ_ne_zero 0), Nat.add_sub_cancel]
      exact e2 j hj
    | succ r ih =>
      intro hr
      have hr' : r + 1 < levels := by simpa using hr
      obtain ⟨e1, e2, -⟩ := shLevel_sound (hL (r + 1) hr') hz
        (d := climbNode d k (frameSibs k levels σ) (r + 1)) (ih (by omega)).2
      rw [getElem_frameSibs]
      refine ⟨e1, fun j hj ↦ ?_⟩
      rw [climbNode_succ d k hr, getElem_frameSibs, shNode, ite_eq_right (Nat.succ_ne_zero _),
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
    RunIf rd (σ (.n (shA k levels))) d k (frameSibs k levels σ) := by
  obtain ⟨hsib, hnode⟩ := shakeLevelsA_cells h1 hA hd
  -- the run behind its address
  have hF := hA (.frameAddr (.n (shA k levels)) (shRun k levels)) (by simp [shakeLevelsA])
  simp only [Atom.Holds] at hF
  obtain ⟨hFK, hF⟩ := hF
  refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [length_frameSibs] at hr
    refine (readsIf_mul_gen_pow rd _ _ _).mpr ⟨hFK, fun j hj v hv ↦ ?_⟩
    have hj3 : j < 3 := by simpa [digestCells1] using hj
    have hi : 16 * r + j < (shRun k levels).length := by rw [length_shRun]; omega
    rw [hF (16 * r + j) hi v hv, getElem_shRun, shRunCell_node k hr hj3, hnode r hr j hj3]
    exact List.getD_eq_getElem _ _ hj
  · have hr' : r < levels := by simpa using hr
    refine (readsIf_mul_gen_pow rd _ _ _).mpr ⟨hFK, fun j hj v hv ↦ ?_⟩
    have hj3 : j < 3 := by simpa [digestSib] using hj
    have hi : 16 * r + 13 + j < (shRun k levels).length := by rw [length_shRun]; omega
    rw [hF (16 * r + 13 + j) hi v hv, getElem_shRun, shRunCell_sib k hr' hj3,
      ← List.getD_eq_getElem _ 0 hj, hsib r hr]
    interval_cases j <;> rfl

/-! ## The nodes in the frame -/

/-- **The frame's nodes are the path's**: on a node `d` read through the parameter, the node
entering level `r` is `d` climbed `r` levels along the frame's siblings. -/
theorem shakeNodeIn_eq {k levels : ℕ} (h1 : 1 ≤ levels)
    (hA : ∀ a, Stmt.atom a ∈ shakeLevelsA k levels → a.Holds rd σ) {d : Digest320}
    (hd : NodeIf rd (σ (.n 0)) d) {r : ℕ} (hr : r ≤ levels) :
    shakeNodeIn k r σ = climbNode d k (frameSibs k levels σ) r := by
  obtain ⟨-, hn⟩ := shakeLevelsA_cells h1 hA hd
  rw [shakeNodeIn, hn r hr 0 (by omega), hn r hr 1 (by omega), hn r hr 2 (by omega)]
  exact nodeOfCells_digestCells1 _

/-! ## The functions -/

/-- **The body of `shake_window` and `shake_part`** at `levels` levels of order bits `k`: it
returns a pointer that reads, for the node `d` read through its parameter, a run of the frame's
siblings from `d`. -/
theorem shakeLevels_holds {C : CallRel} {k levels : ℕ} (h1 : 1 ≤ levels) (h6 : levels ≤ 6)
    {rets : List E}
    (h : Stmt.HoldsList C rd σ (shakeLevelsT k levels) False (fun rs ↦ rs = rets)) :
    ∃ run : E, rets = [run] ∧ ∀ d : Digest320, NodeIf rd (σ (.n 0)) d →
      RunIf rd run d k (frameSibs k levels σ) := by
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
    shakeNodeIn k r σ = climbNode d k (frameSibs k levels σ) r := by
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
      RunIf rd run d k (frameSibs k levels (V f args rets)) := by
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
      shakeNodeIn k r (V f args rets) = climbNode d k (frameSibs k levels (V f args rets)) r := by
  obtain ⟨fn', hf', hpar, hbody⟩ := hU _ _ _ h
  rw [hf] at hf'
  cases hf'
  rw [hb] at hbody
  rw [hp] at hpar
  exact ⟨_, hpar.symm, fun d hd r hr ↦ shakeNodes_holds h1 hbody hd hr⟩

theorem partLevels_pos (a : ℕ) : 1 ≤ partLevels a := by
  unfold partLevels
  split_ifs <;> omega

/-- **A call of `shake_part__L{a}`**, under a call relation unfolding at `V`: the returned pointer
reads a run of the part's siblings in the callee's frame. -/
theorem shake_part_call {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V) {a : ℕ}
    (ha : a < 62) {args rets : List E} (h : C (shakePartNames.getD a 0) args rets) :
    ∃ node run : E, args = [node] ∧ rets = [run] ∧ ∀ d : Digest320, NodeIf rd node d →
      RunIf rd run d (partBits a)
        (frameSibs (partBits a) (partLevels a) (V (shakePartNames.getD a 0) args rets)) :=
  have ⟨_, hf, hp, hb⟩ := shake_part_fn ha
  shakeLevels_call hU (partLevels_pos a) (partLevels_le a) hf hp hb h

/-- **The nodes of a call of `shake_window__L{k}`**: for the node `d` read through its argument, the
callee's frame's node entering level `r ≤ 6` is `d` climbed `r` levels along its siblings. -/
theorem shake_window_nodes {C : CallRel} {V : FrameMap} (hU : UnfoldsVP coreProgram rd C V) {k : ℕ}
    (hk : k < 64) {args rets : List E} (h : C (shakeWindowNames.getD k 0) args rets) :
    ∃ node : E, args = [node] ∧ ∀ d : Digest320, NodeIf rd node d → ∀ r ≤ 6,
      shakeNodeIn k r (V (shakeWindowNames.getD k 0) args rets) =
        climbNode d k (frameSibs k 6 (V (shakeWindowNames.getD k 0) args rets)) r :=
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
          (frameSibs (partBits a) (partLevels a) (V (shakePartNames.getD a 0) args rets)) r :=
  have ⟨_, hf, hp, hb⟩ := shake_part_fn ha
  shakeNodes_call hU (partLevels_pos a) hf hp hb h

end
end LeanVM.Guest.B1.LeanPcs
