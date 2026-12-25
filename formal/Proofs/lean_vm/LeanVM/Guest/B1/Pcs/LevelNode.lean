/-
  LeanVM.Guest.B1.Pcs.LevelNode

  `pcs_level`'s node at a valuation: its body before its `ret`, its six calls, and its shape, its
  pops and its exactness from its callees'.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelAt
public import LeanVM.Guest.B1.KeccakGkr.FlatGRBE
public import LeanVM.Guest.B1.Pcs.Level
public import LeanVM.Guest.B1.Digest.PlacedPops
public import LeanVM.Guest.B1.Pcs.FoldRoundsAtGrindChk

/-!
# `pcs_level`'s node

`completeAt_flatGRBK` gives `pcs_level`'s tree as the node at its honest valuation, every callee's
tree of one predicate. Here that node is read: its callees are the six of `levelShp`, in call
order, so a predicate that names each callee's function gives the node's shape, its pops and its
exactness.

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
      [foldArms.getD (logG (σ (.n 7))) 0, oodArms.getD (logG (σ (.n 9))) 0,
        positionsArms.getD (logG (σ (.n 10))) 0, fn_idx% «is_zero», tree, fn_idx% «pcs_power»] :=
  rfl

/-- Every frame is entered. -/
theorem levelPre_taken (folds : ℕ) (tree : FnId) (σ : Val) :
    (flatCalls (levelPre folds tree) σ).map (·.taken) = List.replicate 6 true := rfl

/-- The body's two `HeapBuf`s: the out-of-domain point's and the query records'. -/
theorem levelPre_allocs (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).filterMap Main.Stmt.allocSz =
      [(.n 13, .inl (pcsMuMin + pcsMus)), (.n 14, .inl (4 * guest_const% LIG_POS_CAP))] := rfl

/-- The body's three frame pointers: to the runs of the next root's permutation, the query
grind's and `λ`'s. -/
theorem levelPre_addrs (folds : ℕ) (tree : FnId) :
    (levelPre folds tree).filterMap Main.Stmt.addrS =
      [(.n 77, .n 61), (.n 171, .n 102), (.n 214, .n 180)] := rfl

-- An `rfl` over the template at any `folds` and `tree`: its length passes the default depth.
set_option maxRecDepth 100000 in
/-- The body's frame runs, thirteen cells each. -/
theorem levelPre_runs (folds : ℕ) (tree : FnId) (σ : Val) :
    runs ((levelPre folds tree).flatMap (flEvs σ)) = [(.n 61, 13), (.n 102, 13), (.n 180, 13)] :=
  rfl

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
  ∃ j < 6, t.name = (levelKidNames n i).getD j 0 ∧
    PlacedT ((levelKidShps n i).getD j (.skip 0)) ((levelKidPops H i).getD j []) rd t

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

theorem LevelKidT.exact {H : LevelHonest} {n i : ℕ} {rd : Reader} {t : Tree}
    (h : LevelKidT H n i rd t) : exT rd t :=
  let ⟨_, _, _, hp⟩ := h
  hp.2

/-- Callee `j`'s tree, by its name. -/
theorem LevelKidT.at {H : LevelHonest} {n i : ℕ} (hnd : (levelKidNames n i).Nodup) {rd : Reader}
    {t : Tree} (h : LevelKidT H n i rd t) {j : ℕ} (hj : j < 6)
    (hn : t.name = (levelKidNames n i).getD j 0) :
    PlacedT ((levelKidShps n i).getD j (.skip 0)) ((levelKidPops H i).getD j []) rd t := by
  obtain ⟨j', hj', hn', hp⟩ := h
  have hl : (levelKidNames n i).length = 6 := rfl
  have e : j' = j := by
    rw [hn, List.getD_eq_getElem _ _ (by rw [hl]; exact hj),
      List.getD_eq_getElem _ _ (by rw [hl]; exact hj')] at hn'
    exact ((List.Nodup.getElem_inj_iff hnd).mp hn').symm
  rw [← e]
  exact hp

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
    (h7 : logG (σ (.n 7)) = levelFoldGrind n i) (h9 : logG (σ (.n 9)) = levelVars n i - pcsMuMin)
    (h10 : logG (σ (.n 10)) = levelPair n i)
    (hK : KidsT (flatCalls (levelPre (levelFold i) (treeFn i)) σ)
      (List.replicate 6 (LevelKidT H n i rd)) ks) :
    PlacedT (levelShp n i) (Prover.pcsLevelHints (decide (i = 0)) H.openings) rd
      (Memory.Tree.node (levelFn i) σ bufs ks) := by
  obtain ⟨fn, hfind, -, hbody⟩ := levelFn_is i
  have hbody' : fn.body = levelPre (levelFold i) (treeFn i) ⧺ [.ret []] := by
    rw [hbody, levelBody_pre]
  have hflat := levelPre_flat (levelFold i) (treeFn i)
  have hw : walk σ fn.body = .ret ((levelPre (levelFold i) (treeFn i)).flatMap (flEvs σ)) [] :=
    hbody' ▸ walk_flat σ [] _ hflat hdo
  have hcalls : calls ((levelPre (levelFold i) (treeFn i)).flatMap (flEvs σ)) =
      flatCalls (levelPre (levelFold i) (treeFn i)) σ := (flat_parts σ _ hflat).2.2.2.1
  -- the callees' trees, valid at their calls
  have hkv : Tree.KidsValid coreProgram rd σ (flatCalls (levelPre (levelFold i) (treeFn i)) σ)
      ks := by
    obtain ⟨fn', hf', -, es, vs, hw', -, -, hkv⟩ := id hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1, hcalls] at hkv
    exact hkv
  have hnames := levelPre_calls (levelFold i) (treeFn i) σ
  have htaken := levelPre_taken (levelFold i) (treeFn i) σ
  rw [h7, h9, h10] at hnames
  -- the six calls and the six trees
  generalize flatCalls (levelPre (levelFold i) (treeFn i)) σ = cs at hK hkv hnames htaken hcalls
  match cs, hnames, htaken with
  | [c0, c1, c2, c3, c4, c5], hnames, htaken =>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true,
      List.replicate] at hnames htaken
  obtain ⟨n0, n1, n2, n3, n4, n5⟩ := hnames
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := htaken
  match ks, hkv, hK with
  | [k0, k1, k2, k3, k4, k5], hkv, hK =>
  obtain ⟨m0, -, m1, -, m2, -, m3, -, m4, -, m5, -, -⟩ := hkv
  obtain ⟨q0, q1, q2, q3, q4, q5, -⟩ := hK
  have p0 := (q0 t0).at hnd (j := 0) (by omega) (m0.trans n0)
  have p1 := (q1 t1).at hnd (j := 1) (by omega) (m1.trans n1)
  have p2 := (q2 t2).at hnd (j := 2) (by omega) (m2.trans n2)
  have p3 := (q3 t3).at hnd (j := 3) (by omega) (m3.trans n3)
  have p4 := (q4 t4).at hnd (j := 4) (by omega) (m4.trans n4)
  have p5 := (q5 t5).at hnd (j := 5) (by omega) (m5.trans n5)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the shape
    show FlatShape coreProgram (levelFn i) (Shp.HoldsL coreProgram (levelKidShps n i)) _
    refine ⟨σ, bufs, _, rfl, fun fn' es' vs' hf' hw' ↦ ?_⟩
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1, hcalls]
    simp only [levelKidShps, Shp.HoldsL]
    exact ⟨by simp, fun _ ↦ p0.1.1, fun _ ↦ p1.1.1, fun _ ↦ p2.1.1, fun _ ↦ p3.1.1,
      fun _ ↦ p4.1.1, fun _ ↦ p5.1.1, trivial⟩
  · -- the pops
    rw [Tree.pops_node hfind hw,
      Digest.splice_flatND _ (levelPre_flatND (levelFold i) (treeFn i)), levelPre_pops,
      Digest.spliceS_nones]
    simp only [Tree.popsKids, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    have e : Prover.pcsLevelHints (decide (i = 0)) H.openings =
        [] ++ ([] ++ ([] ++ ([] ++ (Prover.pcsLevelHints (decide (i = 0)) H.openings ++ [])))) := by
      simp
    rw [e]
    exact p0.1.2.append (p1.1.2.append (p2.1.2.append (p3.1.2.append (p4.1.2.append p5.1.2))))
  · -- exact at every node
    refine every_node_of_exact (Ts := List.replicate 6 (LevelKidT H n i rd)) hfind hw hex hv
      (by rw [hcalls]; simp) (fun T hT t hTt ↦ ?_) ?_
    · rw [List.eq_of_mem_replicate hT] at hTt
      exact hTt.exact
    · rw [hcalls]
      exact ⟨fun _ ↦ q0 t0, fun _ ↦ q1 t1, fun _ ↦ q2 t2, fun _ ↦ q3 t3, fun _ ↦ q4 t4,
        fun _ ↦ q5 t5, trivial⟩

end
end LeanVM.Guest.B1.Pcs
