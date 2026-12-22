/-
  LeanVM.Guest.B1.Pcs.FinalNode

  `pcs_final`'s node at a valuation: its eight calls, and its shape, its pops and its exactness
  from its callees'.
-/

module

public import LeanVM.Guest.B1.Pcs.LevelNode
public import LeanVM.Guest.B1.Pcs.Final

/-!
# `pcs_final`'s node

`completeAt_flatGRBK` gives `pcs_final`'s tree as the node at its honest valuation, every callee's
tree of one predicate. Here that node is read: its callees are the eight of `finalShp`, in call
order, so a predicate that names each callee's function gives the node's shape, its pops and its
exactness.

* `finalFlat_cflat`, `finalFlat_flatND`, `finalFlat_noLoadIte`, `finalFlat_pops`,
  `finalFlat_calls`, `finalFlat_taken`: the body before its `ret` is flat, pops nothing itself and
  sets up eight frames.
* `finalKidNames`, `finalKidShps`, `finalKidPops`: the callees' functions, shapes and pops;
  `FinalKidT`: a tree named as callee `j` is placed at callee `j`'s shape and pops.
* **`finalNode_placedT`**: a valid node at a valuation whose dispatches are in range, at the
  level's three selectors, its path's events exact and its callees' trees of `FinalKidT`, is placed
  at `finalShp n (levelCount n - 1)`, popping the level's Merkle hints.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public section

/-! ## The body before its `ret` -/

set_option maxRecDepth 100000 in
theorem finalFlat_cflat : finalFlat.all LeanVM.Guest.Core.Stmt.flat = true := rfl

set_option maxRecDepth 100000 in
theorem finalFlat_flatND : finalFlat.all Digest.flatND = true := rfl

set_option maxRecDepth 100000 in
theorem finalFlat_noLoadIte : finalFlat.all noLoadIte = true := rfl

/-- The body pops nothing itself: its skeleton is its eight frames. -/
theorem finalFlat_pops : finalFlat.filterMap Digest.popSD = List.replicate 8 none := rfl

/-- The eight frames' functions: the dispatches' arms by their selectors' exponents. -/
theorem finalFlat_calls (σ : Val) :
    (flatCalls finalFlat σ).map (·.f) =
      [foldArms.getD (logG (σ (.n 8))) 0, messageArms.getD (logG (σ (.n 4))) 0,
        positionsArms.getD (logG (σ (.n 10))) 0,
        (scaledTable.map (·.2)).getD (logG (σ (.n 4))) 0, fn_idx% «pcs_tree__L0_L5»,
        (finalFoldsTable.map (·.2.1)).getD (logG (σ (.n 4))) 0,
        (closingTable.map (·.2)).getD (logG (σ (.n 4))) 0,
        (foldFinalMsgNames.map (·.1)).getD (logG (σ (.n 4))) 0] :=
  rfl

/-- Every frame is entered. -/
theorem finalFlat_taken (σ : Val) :
    (flatCalls finalFlat σ).map (·.taken) = List.replicate 8 true := rfl

/-! ## The callees -/

/-- **The callees' functions** at the final level of `2^n` words, in call order. -/
def finalKidNames (n : ℕ) : List FnId :=
  [foldArms.getD (levelFoldGrind n (levelCount n - 1)) 0,
    messageArms.getD (residualVars n - 1) 0,
    positionsArms.getD (levelPair n (levelCount n - 1)) 0,
    (scaledTable.map (·.2)).getD (residualVars n - 1) 0, fn_idx% «pcs_tree__L0_L5»,
    (finalFoldsTable.map (·.2.1)).getD (residualVars n - 1) 0,
    (closingTable.map (·.2)).getD (residualVars n - 1) 0,
    (foldFinalMsgNames.map (·.1)).getD (residualVars n - 1) 0]

/-- **The callees' shapes**: `finalShp`'s. -/
def finalKidShps (n : ℕ) : List Shp :=
  [armShp pcsFoldArms (levelFoldGrind n (levelCount n - 1)) [(5, levelFold (levelCount n - 1))],
    armShp pcsMessageArms (residualVars n - 1) [],
    armShp pcsPositionsArms (levelPair n (levelCount n - 1))
      [(4, levelSqueezes n (levelCount n - 1))],
    armShp pcsScaledArms (residualVars n - 1) [],
    treeShp n (levelCount n - 1),
    armShp pcsFinalFoldsArms (residualVars n - 1) [(2, levelQueries n (levelCount n - 1))],
    armShp pcsClosingArms (residualVars n - 1) [],
    armShp pcsFoldMsgArms (residualVars n - 1) []]

/-- **The callees' pops**: the tree's alone, the level's Merkle hints. -/
def finalKidPops (n : ℕ) (openings : List LeanPcs.Opening) : List (List Pop) :=
  [[], [], [], [], Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) openings, [], [], []]

/-- **The callees' predicate**: a tree named as callee `j` is placed at callee `j`'s shape and
pops. -/
def FinalKidT (openings : List LeanPcs.Opening) (n : ℕ) (rd : Reader) (t : Tree) : Prop :=
  ∃ j < 8, t.name = (finalKidNames n).getD j 0 ∧
    PlacedT ((finalKidShps n).getD j (.skip 0)) ((finalKidPops n openings).getD j []) rd t

theorem FinalKidT.exact {openings : List LeanPcs.Opening} {n : ℕ} {rd : Reader} {t : Tree}
    (h : FinalKidT openings n rd t) : exT rd t :=
  let ⟨_, _, _, hp⟩ := h
  hp.2

/-- Callee `j`'s tree, by its name. -/
theorem FinalKidT.at {openings : List LeanPcs.Opening} {n : ℕ} (hnd : (finalKidNames n).Nodup)
    {rd : Reader} {t : Tree} (h : FinalKidT openings n rd t) {j : ℕ} (hj : j < 8)
    (hn : t.name = (finalKidNames n).getD j 0) :
    PlacedT ((finalKidShps n).getD j (.skip 0)) ((finalKidPops n openings).getD j []) rd t := by
  obtain ⟨j', hj', hn', hp⟩ := h
  have hl : (finalKidNames n).length = 8 := rfl
  have e : j' = j := by
    rw [hn, List.getD_eq_getElem _ _ (by rw [hl]; exact hj),
      List.getD_eq_getElem _ _ (by rw [hl]; exact hj')] at hn'
    exact ((List.Nodup.getElem_inj_iff hnd).mp hn').symm
  rw [← e]
  exact hp

/-! ## The node -/

/-- **`pcs_final`'s node is placed at its shape**, at the final level of `2^n` words: a valid node
at a valuation whose dispatches are in range, at the level's three selectors, its path's events
exact and its callees' trees of `FinalKidT`, has the shape `finalShp n (levelCount n - 1)`, pops
the level's Merkle hints and is exact at every node. -/
theorem finalNode_placedT {n : ℕ} (openings : List LeanPcs.Opening)
    (hnd : (finalKidNames n).Nodup)
    {rd : Reader} {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «pcs_final» σ bufs ks).Valid coreProgram rd args rets)
    (hdo : ∀ s ∈ finalFlat, DispOk σ s)
    (hex : ∀ e ∈ finalFlat.flatMap (flEvs σ), e.Exact rd σ)
    (h8 : logG (σ (.n 8)) = levelFoldGrind n (levelCount n - 1))
    (h4 : logG (σ (.n 4)) = residualVars n - 1)
    (h10 : logG (σ (.n 10)) = levelPair n (levelCount n - 1))
    (hK : KidsT (flatCalls finalFlat σ) (List.replicate 8 (FinalKidT openings n rd)) ks) :
    PlacedT (finalShp n (levelCount n - 1))
      (Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) openings) rd
      (Memory.Tree.node fn_idx% «pcs_final» σ bufs ks) := by
  obtain ⟨fn, hfind, -, hbody⟩ := pcs_final_body
  have hbody' : fn.body = finalFlat ⧺ [.ret [.n 116, .n 117]] := hbody
  have hflat := finalFlat_cflat
  have hw : walk σ fn.body = .ret (finalFlat.flatMap (flEvs σ)) [.n 116, .n 117] :=
    hbody' ▸ walk_flat σ [.n 116, .n 117] _ hflat hdo
  have hcalls : calls (finalFlat.flatMap (flEvs σ)) = flatCalls finalFlat σ :=
    (flat_parts σ _ hflat).2.2.2.1
  -- the callees' trees, valid at their calls
  have hkv : Tree.KidsValid coreProgram rd σ (flatCalls finalFlat σ) ks := by
    obtain ⟨fn', hf', -, es, vs, hw', -, -, hkv⟩ := id hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1, hcalls] at hkv
    exact hkv
  have hnames := finalFlat_calls σ
  have htaken := finalFlat_taken σ
  rw [h8, h4, h10] at hnames
  -- the eight calls and the eight trees
  generalize flatCalls finalFlat σ = cs at hK hkv hnames htaken hcalls
  match cs, hnames, htaken with
  | [c0, c1, c2, c3, c4, c5, c6, c7], hnames, htaken =>
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true,
      List.replicate] at hnames htaken
  obtain ⟨n0, n1, n2, n3, n4, n5, n6, n7⟩ := hnames
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7⟩ := htaken
  match ks, hkv, hK with
  | [k0, k1, k2, k3, k4, k5, k6, k7], hkv, hK =>
  obtain ⟨m0, -, m1, -, m2, -, m3, -, m4, -, m5, -, m6, -, m7, -, -⟩ := hkv
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, -⟩ := hK
  have p0 := (q0 t0).at hnd (j := 0) (by omega) (m0.trans n0)
  have p1 := (q1 t1).at hnd (j := 1) (by omega) (m1.trans n1)
  have p2 := (q2 t2).at hnd (j := 2) (by omega) (m2.trans n2)
  have p3 := (q3 t3).at hnd (j := 3) (by omega) (m3.trans n3)
  have p4 := (q4 t4).at hnd (j := 4) (by omega) (m4.trans n4)
  have p5 := (q5 t5).at hnd (j := 5) (by omega) (m5.trans n5)
  have p6 := (q6 t6).at hnd (j := 6) (by omega) (m6.trans n6)
  have p7 := (q7 t7).at hnd (j := 7) (by omega) (m7.trans n7)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the shape
    show FlatShape coreProgram fn_idx% «pcs_final» (Shp.HoldsL coreProgram (finalKidShps n)) _
    refine ⟨σ, bufs, _, rfl, fun fn' es' vs' hf' hw' ↦ ?_⟩
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1, hcalls]
    simp only [finalKidShps, Shp.HoldsL]
    exact ⟨by simp, fun _ ↦ p0.1.1, fun _ ↦ p1.1.1, fun _ ↦ p2.1.1, fun _ ↦ p3.1.1,
      fun _ ↦ p4.1.1, fun _ ↦ p5.1.1, fun _ ↦ p6.1.1, fun _ ↦ p7.1.1, trivial⟩
  · -- the pops
    rw [Tree.pops_node hfind hw, Digest.splice_flatND _ finalFlat_flatND, finalFlat_pops,
      Digest.spliceS_nones]
    simp only [Tree.popsKids, List.range, List.range.loop, List.map_cons, List.map_nil,
      List.getD_cons_zero, List.getD_cons_succ, List.flatten_cons, List.flatten_nil,
      List.append_nil]
    have e : Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) openings =
        [] ++ ([] ++ ([] ++ ([] ++ (Prover.pcsLevelHints (decide (levelCount n - 1 = 0)) openings ++
          ([] ++ ([] ++ [])))))) := by
      simp
    rw [e]
    exact p0.1.2.append (p1.1.2.append (p2.1.2.append (p3.1.2.append (p4.1.2.append
      (p5.1.2.append (p6.1.2.append p7.1.2))))))
  · -- exact at every node
    refine every_node_of_exact (Ts := List.replicate 8 (FinalKidT openings n rd)) hfind hw hex hv
      (by rw [hcalls]; simp) (fun T hT t hTt ↦ ?_) ?_
    · rw [List.eq_of_mem_replicate hT] at hTt
      exact hTt.exact
    · rw [hcalls]
      exact ⟨fun _ ↦ q0 t0, fun _ ↦ q1 t1, fun _ ↦ q2 t2, fun _ ↦ q3 t3, fun _ ↦ q4 t4,
        fun _ ↦ q5 t5, fun _ ↦ q6 t6, fun _ ↦ q7 t7, trivial⟩

end
end LeanVM.Guest.B1.Pcs
