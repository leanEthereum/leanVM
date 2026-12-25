/-
  LeanVM.Guest.B1.Pcs.LevelNode

  `pcs_level`'s node at a valuation: its body before its `ret`, its six calls, and its shape, its
  pops and its exactness from its callees'.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelAt
public import LeanVM.Guest.B1.Pcs.Level
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Pcs.FoldRoundsAtGrindChk
public import LeanVM.Guest.B1.Pcs.PlacedNode
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_level__L»

/-!
# `pcs_level`'s node

`completeAt_flatGRBK` gives `pcs_level`'s tree as the node at its honest valuation, every callee's
tree of one predicate. Here that node is read: its callees are the six of `levelShp`, in call
order, so a predicate that names each callee's function gives the node's shape, its pops and its
exactness (`placedT_flat`).

* `levelPre`: the body before its `ret`; `levelBody_pre`, `levelPre_flat`, `levelPre_calls`: it
  is flat and sets up six frames.
* `levelPre_allocs`, `levelPre_addrs`, `levelPre_runs`: its two `HeapBuf`s and its three frame
  runs; `levelBody_pins`: its computed hints but the inline grind's window hints are pinned.
* `foldArms_eq`, `levelArms_apart`, `levelKidNames_nodup`: the dispatches' arms are
  the shape's, and the functions a level calls are distinct across its six calls.
* `levelKidNames`, `levelKidShps`, `levelKidPops`: the callees' functions, shapes and pops;
  `LevelKidT`: a tree named as callee `j` is placed at callee `j`'s shape and pops.
* **`levelNode_placedT`**: a valid node at a valuation whose dispatches are in range, at the
  level's three selectors, its path's events exact and its callees' trees of `LevelKidT`, is placed
  at `levelShp n i`, popping the level's Merkle hints.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1 LeanVM.Guest.Memory
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public section

/-! ## The body before its `ret` -/

/-- `pcs_level`'s tail before its `ret`. -/
def levelTailPre (tree : FnId) (t : ℕ) : List Stmt := (levelTail tree t).dropLast

/-- **`pcs_level`'s body before its `ret`.** -/
def levelPre (folds : ℕ) (tree : FnId) : List Stmt :=
  levelHead folds ⧺ levelMid ⧺ levelTailPre tree 175

theorem levelTail_pre (tree : FnId) (t : ℕ) :
    levelTail tree t = levelTailPre tree t ⧺ [.ret []] := rfl

theorem levelBody_pre (folds : ℕ) (tree : FnId) :
    levelBody folds tree = levelPre folds tree ⧺ [.ret []] := by
  rw [levelBody, levelPre, levelTail_pre, List.append_assoc, List.append_assoc, List.append_assoc]

-- An `rfl` over the template at any `folds` and `tree`: its length passes the default depth.
set_option maxRecDepth 100000 in
theorem levelPre_flat (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).all LeanVM.Core.Stmt.flat = true := rfl

-- An `rfl` over the template at any `folds` and `tree`: its length passes the default depth.
set_option maxRecDepth 100000 in
theorem levelPre_flatND (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).all Digest.flatND = true := rfl

-- An `rfl` over the template at any `folds` and `tree`: its length passes the default depth.
set_option maxRecDepth 100000 in
theorem levelPre_noLoadIte (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).all noLoadIte = true := rfl

/-- The body pops nothing itself: its skeleton is its six frames. -/
theorem levelPre_pops (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).filterMap Digest.popSD = List.replicate 6 none := rfl

/-- The six frames' functions: the three dispatches' arms by their selectors' exponents. -/
theorem levelPre_calls (folds : ℕ) (tree : FnId) (σ : Val) :
    (flatCalls (levelPre folds tree) σ).map (·.f) =
      [foldArms.getD (logG (σ (.n (valf% «pcs_level» "grind_g")))) 0,
        oodArms.getD (logG (σ (.n (valf% «pcs_level» "musel")))) 0,
        positionsArms.getD (logG (σ (.n (valf% «pcs_level» "pair")))) 0, fn_idx% «is_zero», tree,
        fn_idx% «pcs_power»] :=
  rfl

/-- Every frame is entered. -/
theorem levelPre_taken (folds : ℕ) (tree : FnId) (σ : Val) :
    (flatCalls (levelPre folds tree) σ).map (·.taken) = List.replicate 6 true := rfl

/-- The body's two `HeapBuf`s: the out-of-domain point's and the query records'. -/
theorem levelPre_allocs (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).filterMap Main.Stmt.allocSz =
      [(.n (valf% «pcs_level» "ood"), .inl (pcsMuMin + pcsMus)),
        (.n (valf% «pcs_level» "queries"), .inl (4 * guest_const% LIG_POS_CAP))] := rfl

/-- The body's three frame pointers: to the runs of the next root's permutation, the query
grind's and `λ`'s. -/
theorem levelPre_addrs (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).filterMap Main.Stmt.addrS =
      [(.n (valf% «pcs_level» "sz.ptr"), .n (valf% «pcs_level» "sz[0]")),
        (.n (valf% «pcs_level» "sq.ptr"), .n (valf% «pcs_level» "sq[0]")),
        (.n (valf% «pcs_level» "sl.ptr"), .n (valf% «pcs_level» "sl[0]"))] := rfl

-- An `rfl` over the template at any `folds` and `tree`: its length passes the default depth.
set_option maxRecDepth 100000 in
/-- The body's frame runs, thirteen cells each. -/
theorem levelPre_runs (folds : ℕ) (tree : FnId) (σ : Val) :
    runs ((levelPre folds tree).flatMap (flEvs σ)) =
      [(.n (valf% «pcs_level» "sz[0]"), 13), (.n (valf% «pcs_level» "sq[0]"), 13),
        (.n (valf% «pcs_level» "sl[0]"), 13)] := rfl

/-- **The body's computed hints but the inline grind's window hints are pinned**, at both
specializations, one kernel check. -/
theorem levelBody_pins : levelTable.all (fun e ↦
    Stmt.blockPinOk (fun a ↦ isComputed a && !isWin a) pinsAll [] (levelBody e.2.1 e.2.2.2)) =
      true := by
  decide +kernel

/-! ## The callees -/

/-- **The callees' functions** at level `i` of `2^n` words, in call order. -/
def levelKidNames (n i : ℕ) : List FnId :=
  [foldArms.getD (levelFoldGrind n i) 0, oodArms.getD (levelVars n i - pcsMuMin) 0,
    positionsArms.getD (levelPair n i) 0, fn_idx% «is_zero», treeFn i, fn_idx% «pcs_power»]

/-- **The callees' shapes**: `levelShp`'s. -/
def levelKidShps (n i : ℕ) : List Shp :=
  [armShp pcsFoldArms (levelFoldGrind n i) [(5, levelFold i)],
    armShp pcsSqueezeArms (levelVars n i - pcsMuMin) [],
    armShp pcsPositionsArms (levelPair n i) [(4, levelSqueezes n i)],
    .leaf fn_idx% «is_zero» [],
    treeShp n i,
    .leaf fn_idx% «pcs_power» []]

/-- **The callees' pops**: the tree's alone, the level's Merkle hints. -/
def levelKidPops (H : LevelHonest) (i : ℕ) : List (List Pop) :=
  [[], [], [], [], Prover.pcsLevelHints (decide (i = 0)) H.openings, []]

/-- **The callees' predicate**: a tree named as callee `j` is placed at callee `j`'s shape and
pops. -/
def LevelKidT (H : LevelHonest) (n i : ℕ) (rd : Reader) (t : Tree) : Prop :=
  KidT (levelKidNames n i) (levelKidShps n i) (levelKidPops H i) rd t

/-- The fold rounds' dispatch's arms are the shape's. -/
theorem foldArms_eq : pcsFoldArms = foldArms := by decide +kernel

/-- The functions a level calls outside its dispatches. -/
def levelLeafFns : List FnId :=
  [fn_idx% «is_zero», fn_idx% «pcs_tree__L1_L6», fn_idx% «pcs_tree__L0_L5», fn_idx% «pcs_power»]

/-- **The functions a level can call are distinct across its six calls**: the three dispatches'
arms, `is_zero`, the two trees and `pcs_power`, one kernel check. -/
theorem levelArms_apart :
    ((foldArms.all fun a ↦ !(oodArms.contains a) && !(positionsArms.contains a) &&
        !(levelLeafFns.contains a)) &&
      (oodArms.all fun a ↦ !(positionsArms.contains a) && !(levelLeafFns.contains a)) &&
      (positionsArms.all fun a ↦ !(levelLeafFns.contains a)) &&
      decide levelLeafFns.Nodup) = true := by
  decide +kernel

private theorem not_mem_of_contains {l : List FnId} {a : FnId} (h : (!(l.contains a)) = true) :
    a ∉ l := fun hm ↦ by
  rw [List.contains_iff_mem.mpr hm] at h
  exact absurd h (by decide)

/-- **A level's six callees are distinct functions**, their selectors in range. -/
theorem levelKidNames_nodup {n i : ℕ} (hg : levelFoldGrind n i < foldArms.length)
    (hm : levelVars n i - pcsMuMin < oodArms.length) (hp : levelPair n i < positionsArms.length) :
    (levelKidNames n i).Nodup := by
  have h := levelArms_apart
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hf, ho⟩, hpl⟩, -⟩ := h
  have Af : foldArms.getD (levelFoldGrind n i) 0 ∈ foldArms := by
    rw [List.getD_eq_getElem _ _ hg]; exact List.getElem_mem _
  have Bo : oodArms.getD (levelVars n i - pcsMuMin) 0 ∈ oodArms := by
    rw [List.getD_eq_getElem _ _ hm]; exact List.getElem_mem _
  have Cp : positionsArms.getD (levelPair n i) 0 ∈ positionsArms := by
    rw [List.getD_eq_getElem _ _ hp]; exact List.getElem_mem _
  have hA := List.all_eq_true.mp hf _ Af
  have hB := List.all_eq_true.mp ho _ Bo
  have hC := List.all_eq_true.mp hpl _ Cp
  rw [Bool.and_eq_true, Bool.and_eq_true] at hA
  rw [Bool.and_eq_true] at hB
  obtain ⟨⟨hAo, hAp⟩, hAl⟩ := hA
  obtain ⟨hBp, hBl⟩ := hB
  have hsub : ∀ a ∈ [fn_idx% «is_zero», treeFn i, fn_idx% «pcs_power»], a ∈ levelLeafFns := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · simp [levelLeafFns]
    · unfold treeFn levelLeafFns
      split_ifs <;> simp
    · simp [levelLeafFns]
  have h3 : [fn_idx% «is_zero», treeFn i, fn_idx% «pcs_power»].Nodup := by
    unfold treeFn
    split_ifs <;> decide
  refine List.nodup_cons.mpr ⟨fun h ↦ ?_, List.nodup_cons.mpr ⟨fun h ↦ ?_,
    List.nodup_cons.mpr ⟨fun h ↦ ?_, h3⟩⟩⟩
  · rcases List.mem_cons.mp h with e | h
    · exact not_mem_of_contains hAo (e ▸ Bo)
    · rcases List.mem_cons.mp h with e | h
      · exact not_mem_of_contains hAp (e ▸ Cp)
      · exact not_mem_of_contains hAl (hsub _ h)
  · rcases List.mem_cons.mp h with e | h
    · exact not_mem_of_contains hBp (e ▸ Cp)
    · exact not_mem_of_contains hBl (hsub _ h)
  · exact not_mem_of_contains hC (hsub _ h)

/-! ## The node -/

/-- **`pcs_level`'s node is placed at its shape**, at level `i` of `2^n` words: a valid node at a
valuation whose dispatches are in range, at the level's three selectors, its path's events exact
and its callees' trees of `LevelKidT`, has the shape `levelShp n i`, pops the level's Merkle hints
and is exact at every node. -/
theorem levelNode_placedT {n i : ℕ} (H : LevelHonest) (hnd : (levelKidNames n i).Nodup)
    {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node (levelFn i) σ bufs ks).Valid coreProgram rd args rets)
    (hdo : ∀ s ∈ levelPre (levelFold i) (treeFn i), DispOk σ s)
    (hex : ∀ e ∈ (levelPre (levelFold i) (treeFn i)).flatMap (flEvs σ), e.Exact rd σ)
    (hgrind : logG (σ (.n (valf% «pcs_level» "grind_g"))) = levelFoldGrind n i)
    (hmu : logG (σ (.n (valf% «pcs_level» "musel"))) = levelVars n i - pcsMuMin)
    (hpair : logG (σ (.n (valf% «pcs_level» "pair"))) = levelPair n i)
    (hK : KidsT (flatCalls (levelPre (levelFold i) (treeFn i)) σ)
      (List.replicate 6 (LevelKidT H n i rd)) ks) :
    PlacedT (levelShp n i) (Prover.pcsLevelHints (decide (i = 0)) H.openings) rd
      (Memory.Tree.node (levelFn i) σ bufs ks) := by
  obtain ⟨fn, hfind, -, hbody⟩ := levelFn_is i
  have hb : fn.body = levelPre (levelFold i) (treeFn i) ⧺ [.ret []] := by
    rw [hbody, levelBody_pre]
  have hflat := levelPre_flat (levelFold i) (treeFn i)
  have hpops : Main.spliceS rd σ ((levelPre (levelFold i) (treeFn i)).filterMap Digest.popSD)
      (levelKidPops H i) = Prover.pcsLevelHints (decide (i = 0)) H.openings := by
    rw [levelPre_pops, Digest.spliceS_nones]
    simp only [levelKidPops, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.nil_append]
  rw [← hpops]
  show PlacedT (.node (levelFn i) _ (levelKidShps n i)) _ _ _
  exact placedT_flat hfind hb hflat (levelPre_flatND _ _) hv hdo
    (exactAt_flat hfind hb hflat hdo hex) (kidsSame_of_nodup hnd _ _)
    (by rw [levelPre_calls, hgrind, hmu, hpair]; rfl) rfl hK
    (forall₂_taken (levelPre_taken _ _ σ)) _

end
end LeanVM.Guest.B1.Pcs
