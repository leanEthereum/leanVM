/-
  LeanVM.Guest.B1.Pcs.OpenNode

  `pcs_open`'s node at a valuation: its body before its `ret`, its ten calls, and its shape, its
  pops and its exactness from its callees'.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenBody
public import LeanVM.Guest.B1.Pcs.PlacedNode
public import LeanVM.Guest.B1.Common.Layout
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_open»
import LeanVM.KernelRfl

/-!
# `pcs_open`'s node

A completeness lemma for a flat function gives `pcs_open`'s tree as the node at its honest
valuation, every callee's tree of one predicate. Here that node is read: its callees are the ten
of `openShp`, in call order, so a predicate that names each callee's function gives the node's
shape, its pops and its exactness (`placedT_flat`).

* `openPre`: the body before its `ret`; `openBody_pre`, `openPre_flat`, `openPre_flatND`,
  `openPre_noLoadIte`: it is flat.
* `openCalls`, `openPre_calls`: the ten frames it sets up; `openPre_pops`: its one hint entry,
  after the first frame; `openPre_allocs`, `openPre_sizes`, `openPre_addrs`, `openPre_runs`,
  `openPre_loads`: its seven `HeapBuf`s and their sizes, its frame pointer, its frame run and its
  loads; `openPre_dispOk`: its two dispatches find their callees at a size's selector;
  `open_pinned`: it has no computed hint.
* `openKidNames`, `openKidShps`, `openKidPops`: the callees' functions, shapes and pops;
  `OpenKidT`: a tree named as callee `j` is placed at callee `j`'s shape and pops. The four
  `eq_prefix_chain` share a name, a shape and their pops, and the other six names are distinct
  (`openNames_nodup`), so calls of one function have one shape and one list of pops
  (`openKids_same`).
* `pcsMerkleHints_split`: an opening's Merkle hints are level `0`'s, the middle levels' and the
  final level's.
* **`openNode_placedT`**: a valid node at a valuation whose dispatches are in range, at the
  size's selector, its callees' trees of `OpenKidT`, is placed at `openShp n`, popping the
  scalars' entry and the levels' Merkle hints.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir (FnIs osParams)
open LeanPcs

@[expose] public section

/-! ## The body before its `ret` -/

/-- **`pcs_open`'s body before its `ret`.** -/
def openPre : List Stmt := openBody.dropLast

theorem openBody_pre : openBody = openPre ⧺ [.ret []] := by kernel_rfl

theorem openPre_flat : openPre.all LeanVM.Core.Stmt.flat = true := by decide +kernel

theorem openPre_flatND : openPre.all Digest.flatND = true := by decide +kernel

theorem openPre_noLoadIte : openPre.all noLoadIte = true := by decide +kernel

/-- **`pcs_open` has no computed hint.** -/
theorem open_pinned : Stmt.blockNextOk isComputed pinsInverse openBody = true := by decide +kernel

/-- **The ten frames `pcs_open` sets up**, at the arm `i` of its two dispatches: the shape record,
level `0`, the loop over the levels after it, entered unless its condition `levels_cond` is zero,
the final level, the closing point's `1 +`, the loop over the glued weights, entered unless its
condition `glued_cond` is zero, and the four eq chains. -/
noncomputable def openCalls (i : ℕ) (σ : Val) : List Call :=
  [⟨shapeFns.getD i 0, [.n (val% «pcs_open» "shape")], [.n (val% «pcs_open» "shaped")], true⟩,
    ⟨fn_idx% «pcs_level__L1_L6»,
      [.n (val% «pcs_open» "chain"), .n (val% «pcs_open» "levels"), .n (val% «pcs_open» "pt"),
        .n (val% «pcs_open» "tabs")], [], true⟩,
    ⟨fn_idx% «pcs_open_loop0»,
      [.n (val% «pcs_open» "xl"), .n (val% «pcs_open» "final[0]"), .n (val% «pcs_open» "chain"),
        .n (val% «pcs_open» "levels@2"),
        .n (val% «pcs_open» "pt"), .n (val% «pcs_open» "tabs")], [], decide (σ
          (.n (val% «pcs_open» "levels_cond")) ≠ 0)⟩,
    ⟨fn_idx% «pcs_final», [.n (val% «pcs_open» "final_rec"), .n (val% «pcs_open» "final_shape"),
      .n (val% «pcs_open» "final_pt"), .n (val% «pcs_open» "tabs"),
      .n (val% «pcs_open» "claim~20")],
      [.n (val% «pcs_open» "claim"), .n (val% «pcs_open» "yr_at_tail")], true⟩,
    ⟨plusOneArms.getD i 0, [.n (val% «pcs_open» "pt1"), .n (val% «pcs_open» "pt")],
      [.n (val% «pcs_open» "plussed")], true⟩,
    ⟨fn_idx% «pcs_open_loop1»,
      [.n (val% «pcs_open» "xl@2"), .n (val% «pcs_open» "final[0]"), .n (val% «pcs_open» "chain"),
        .n (val% «pcs_open» "levels@3"),
        .n (val% «pcs_open» "pt"), .n (val% «pcs_open» "pt1"), .n (val% «pcs_open» "acc")], [],
      decide (σ (.n (val% «pcs_open» "glued_cond")) ≠ 0)⟩,
    ⟨fn_idx% «eq_prefix_chain», [.n (val% «pcs_open» "eqc"), .n (val% «pcs_open» "one"),
      .n (val% «pcs_open» "point"), .n (val% «pcs_open» "pt1_tail"), .n (val% «pcs_open» "rest")],
      [],
      true⟩,
    ⟨fn_idx% «eq_prefix_chain», [.n (val% «pcs_open» "eq1"), .n (val% «pcs_open» "eqc_rest"),
      .n (val% «pcs_open» "point_rest"), .n (val% «pcs_open» "pt1"), .n (val% «pcs_open» "fold0")],
      [], true⟩,
    ⟨fn_idx% «eq_prefix_chain», [.n (val% «pcs_open» "eq2"), .n (val% «pcs_open» "eps"),
      .n (val% «pcs_open» "oodp"), .n (val% «pcs_open» "pt1_tail@2"), .n (val% «pcs_open» "rest")],
      [],
      true⟩,
    ⟨fn_idx% «eq_prefix_chain», [.n (val% «pcs_open» "eq3"), .n (val% «pcs_open» "eq2_rest"),
      .n (val% «pcs_open» "oodp_rest"), .n (val% «pcs_open» "pt1"), .n (val% «pcs_open» "fold0@2")],
      [], true⟩]

/-- The body's frames: the two dispatches' arms by the exponent of the size's selector. -/
theorem openPre_calls (σ : Val) : flatCalls openPre σ = openCalls (logG (σ
  (.n (val% «pcs_open» "nsel")))) σ := rfl

/-- **The body's skeleton**: the shape record's frame, the scalars' entry, then nine frames. -/
theorem openPre_pops : openPre.filterMap Digest.popSD =
    [none, some ("pcs_stream", .heap (.n (val% «pcs_open» "stream")) 0 pcsStreamCap), none, none,
      none, none, none, none, none, none, none] := rfl

/-- The body's seven `HeapBuf`s: the shape record, the scalars, the closing point twice, the
levels' records, the running claims and the four eq chains. -/
theorem openPre_allocs : openPre.filterMap Main.Stmt.allocSz =
    [(.n (val% «pcs_open» "shape"), .inl (pcsHead + pcsLs * pcsMaxLevels)),
      (.n (val% «pcs_open» "stream"), .inl pcsStreamCap),
      (.n (val% «pcs_open» "pt"), .inl pcsMaxVars), (.n (val% «pcs_open» "pt1"), .inl pcsMaxVars),
      (.n (val% «pcs_open» "chain"), .inl (pcsLv * (pcsMaxLevels + 1))),
      (.n (val% «pcs_open» "acc"), .inl (2 * pcsMaxLevels)), (.n (val% «pcs_open» "eqc"), .inl (4 *
        (pcsMaxVars + 1)))] := rfl

/-- The buffers' sizes, at any valuation. -/
theorem openPre_sizes (σ : Val) :
    (openPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) =
      [pcsHead + pcsLs * pcsMaxLevels, pcsStreamCap, pcsMaxVars, pcsMaxVars,
        pcsLv * (pcsMaxLevels + 1), 2 * pcsMaxLevels, 4 * (pcsMaxVars + 1)] := by
  rw [openPre_allocs]
  rfl

/-- The body's frame pointer: to the run of the first squeeze's permutation. -/
theorem openPre_addrs : openPre.filterMap Main.Stmt.addrS = [(.n (val% «pcs_open» "se.ptr"),
  .n (val% «pcs_open» "se"))] := rfl

/-- The body's loads, the stores among them, in order. -/
theorem openPre_loads : openPre.filterMap Stmt.loadS =
    [(.n (val% «pcs_open» "crec"), 7), (.n (val% «pcs_open» "crec"), 8),
      (.n (val% «pcs_open» "crec"), 9), (.n (val% «pcs_open» "chain"), lvFs),
      (.n (val% «pcs_open» "chain"), lvCursor), (.n (val% «pcs_open» "crec"), 6),
      (.n (val% «pcs_open» "crec"), 5),
      (.n (val% «pcs_open» "chain"), lvClaim), (.n (val% «pcs_open» "crec"), 0),
        (.n (val% «pcs_open» "crec"), 1), (.n (val% «pcs_open» "crec"), 2),
        (.n (val% «pcs_open» "chain"), lvRootLo), (.n (val% «pcs_open» "crec"), 3),
        (.n (val% «pcs_open» "crec"), 4),
      (.n (val% «pcs_open» "chain"), lvRootHi), (.n (val% «pcs_open» "shape"), shMid),
        (.n (val% «pcs_open» "shape"), shYr), (.n (val% «pcs_open» "acc"), 0),
        (.n (val% «pcs_open» "acc"), 1), (.n (val% «pcs_open» "shape"), shRest),
      (.n (val% «pcs_open» "eqc_rest.ptr"), 0), (.n (val% «pcs_open» "eq2_rest.ptr"), 2 *
        (pcsMaxVars + 1)), (.n (val% «pcs_open» "total"), 0),
      (.n (val% «pcs_open» "eqc"), pcsMaxVars + 1 + pcsFold0), (.n (val% «pcs_open» "eqc"), 3 *
        (pcsMaxVars + 1) + pcsFold0),
      (.n (val% «pcs_open» "total"), 1)] := rfl

/-- A statement that is not a branch. -/
def notIte : Stmt → Bool
  | .ite .. => false
  | _ => true

/-- A `frameAddr` statement's run: its first value and its length. -/
def runSt : Stmt → Option (V × ℕ)
  | .atom a => Ev.run? (.atom a)
  | _ => none

/-- The frame runs of a flat body without a branch are its `frameAddr` statements'. -/
theorem runs_notIte (σ : Val) : ∀ l : List Stmt, l.all notIte = true →
    runs (l.flatMap (flEvs σ)) = l.filterMap runSt
  | [], _ => rfl
  | s :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := runs_notIte σ l h.2
    rw [runs] at ih ⊢
    rw [List.flatMap_cons, List.filterMap_append, ih, List.filterMap_cons]
    have e : (flEvs σ s).filterMap Ev.run? = (runSt s).toList := by
      match s, h.1 with
      | .atom a, _ =>
        show ([Ev.atom a] : List Ev).filterMap Ev.run? = _
        cases e : Ev.run? (.atom a) <;> simp [runSt, e]
      | .call .., _ => rfl
      | .callIf c f a, _ =>
        show ([Ev.inK c, if σ c = 0 then .skip f a else .call f a []] : List Ev).filterMap
          Ev.run? = []
        split <;> rfl
      | .dispatch .., _ => rfl
      | .match_ .., _ => rfl
      | .ret _, _ => rfl
    rw [e]
    cases runSt s <;> rfl

/-- The body's one frame run: the thirteen cells of the first squeeze's permutation. -/
theorem openPre_runs (σ : Val) : runs (openPre.flatMap (flEvs σ)) = [(.n (val% «pcs_open» "se"),
  13)] := by
  rw [runs_notIte σ openPre rfl]
  rfl

/-- The body dispatches on the value `0` alone, over `PCS_N_SIZES` arms at least. -/
theorem openPre_disp : openPre.all (dispIn [(.n (val% «pcs_open» "nsel"), pcsNSizes)]) = true := by
  decide +kernel

/-- **The body's two dispatches find their callees** at a size's selector. -/
theorem openPre_dispOk {σ : Val} {i : ℕ} (hi : i < pcsNSizes) (h0 : σ (.n (val% «pcs_open» "nsel"))
  = gen ^ i) :
    ∀ s ∈ openPre, DispOk σ s := by
  refine dispOk_of_dispIn (fun p hp ↦ ?_) openPre_disp
  rw [List.mem_singleton.mp hp]
  have e17 : pcsNSizes = 17 := rfl
  exact ⟨i, hi, by omega, h0⟩

/-! ## The callees -/

/-- **The callees' functions** of an opening of `2^n` words, in call order. -/
def openKidNames (n : ℕ) : List FnId :=
  [shapeFns.getD (n - pcsMinVars) 0, fn_idx% «pcs_level__L1_L6», fn_idx% «pcs_open_loop0»,
    fn_idx% «pcs_final», plusOneArms.getD (n - pcsMinVars) 0, fn_idx% «pcs_open_loop1»,
    fn_idx% «eq_prefix_chain», fn_idx% «eq_prefix_chain», fn_idx% «eq_prefix_chain»,
    fn_idx% «eq_prefix_chain»]

/-- **The callees' shapes**: `openShp`'s. -/
def openKidShps (n : ℕ) : List Shp :=
  [armShp pcsShapeArms (n - pcsMinVars) [], levelShp n 0, levelsShp n (levelCount n - 2) 1,
    finalShp n (levelCount n - 1), armShp pcsPlusOneArms (n - pcsMinVars) [],
    gluedsShp n (levelCount n - 1) 0, .leaf fn_idx% «eq_prefix_chain» [],
    .leaf fn_idx% «eq_prefix_chain» [], .leaf fn_idx% «eq_prefix_chain» [],
    .leaf fn_idx% «eq_prefix_chain» []]

theorem openShp_eq (n : ℕ) : openShp n = .node fn_idx% «pcs_open» openHeap (openKidShps n) := rfl

/-- **The callees' pops**: level `0`'s Merkle hints, the levels' after it before the final one,
and the final level's. `ops`: the levels' openings in order, the final level's last. -/
def openKidPops (ops : List (List LeanPcs.Opening)) : List (List Pop) :=
  [[], Prover.pcsLevelHints (ops.headD []), Prover.pcsMerkleHints ops.tail.dropLast,
    Prover.pcsLevelHints (ops.getLastD []), [], [], [], [], [], []]

/-- **The callees' predicate**: a tree named as callee `j` is placed at callee `j`'s shape and
pops. -/
def OpenKidT (n : ℕ) (ops : List (List LeanPcs.Opening)) (rd : Reader) (t : Tree) : Prop :=
  KidT (openKidNames n) (openKidShps n) (openKidPops ops) rd t

/-- The callee of a call, up to the four eq chains, which are one. -/
def openKidCls (j : ℕ) : ℕ := [0, 1, 2, 3, 4, 5, 6, 6, 6, 6].getD j 0

/-- **The functions an opening calls are distinct across its calls**, the four eq chains one, at
every size: one kernel check over the arms. -/
theorem openNames_nodup : ((List.range pcsNSizes).all fun i ↦
    decide ([shapeFns.getD i 0, fn_idx% «pcs_level__L1_L6», fn_idx% «pcs_open_loop0»,
      fn_idx% «pcs_final», plusOneArms.getD i 0, fn_idx% «pcs_open_loop1»,
      fn_idx% «eq_prefix_chain»].Nodup)) = true := by
  decide +kernel

/-- **Two calls of one function have one shape and one list of pops.** -/
theorem openKids_same {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    (ops : List (List LeanPcs.Opening)) :
    KidsSame (openKidNames n) (openKidShps n) (openKidPops ops) := by
  intro j hj j' hj' h
  have hj : j < 10 := hj
  have hj' : j' < 10 := hj'
  have hi : n - pcsMinVars < pcsNSizes := by
    have e1 : pcsNSizes = 17 := rfl
    have e2 : pcsMinVars = 16 := rfl
    omega
  have hnd := of_decide_eq_true
    (List.all_eq_true.mp openNames_nodup (n - pcsMinVars) (List.mem_range.mpr hi))
  -- a call's function, shape and pops are its class's
  have hN : ∀ k < 10, (openKidNames n).getD k 0 =
      ((openKidNames n).take 7).getD (openKidCls k) 0 := fun k hk ↦ by
    interval_cases k <;> rfl
  have hS : ∀ k < 10, (openKidShps n).getD k (.skip 0) =
      (openKidShps n).getD (openKidCls k) (.skip 0) := fun k hk ↦ by
    interval_cases k <;> rfl
  have hP : ∀ k < 10, (openKidPops ops).getD k [] =
      (openKidPops ops).getD (openKidCls k) [] := fun k hk ↦ by
    interval_cases k <;> rfl
  have hc : ∀ k < 10, openKidCls k < 7 := fun k hk ↦ by
    interval_cases k <;> decide
  have hl : ((openKidNames n).take 7).length = 7 := rfl
  have e : openKidCls j = openKidCls j' := by
    rw [hN j hj, hN j' hj', List.getD_eq_getElem _ _ (by rw [hl]; exact hc j hj),
      List.getD_eq_getElem _ _ (by rw [hl]; exact hc j' hj')] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  exact ⟨by rw [hS j hj, hS j' hj', e], by rw [hP j hj, hP j' hj', e]⟩

/-! ## The Merkle hints, by level -/

/-- The levels after the first: the levels before the last, then the last. -/
theorem pcsMerkleHints_last : ∀ (rest : List (List LeanPcs.Opening)) (d : List LeanPcs.Opening),
    rest ≠ [] → Prover.pcsMerkleHints rest =
      Prover.pcsMerkleHints rest.dropLast ++ Prover.pcsLevelHints (rest.getLastD d)
  | [], _, h => absurd rfl h
  | [x], _, _ => by
    show Prover.pcsMerkleHints [x] = Prover.pcsMerkleHints [] ++ _
    rw [Prover.pcsMerkleHints, Prover.pcsMerkleHints, List.append_nil, List.nil_append]
    rfl
  | x :: y :: r, d, _ => by
    have ih := pcsMerkleHints_last (y :: r) x (List.cons_ne_nil _ _)
    show Prover.pcsMerkleHints (x :: y :: r) =
      Prover.pcsMerkleHints (x :: (y :: r).dropLast) ++
        Prover.pcsLevelHints ((y :: r).getLastD x)
    rw [Prover.pcsMerkleHints, ih, Prover.pcsMerkleHints, List.append_assoc]

/-- **An opening's Merkle hints are level `0`'s, the levels' after it before the final one, and
the final level's**, at two levels or more. -/
theorem pcsMerkleHints_split {ops : List (List LeanPcs.Opening)} (h : 2 ≤ ops.length) :
    Prover.pcsMerkleHints ops = Prover.pcsLevelHints (ops.headD []) ++
      (Prover.pcsMerkleHints ops.tail.dropLast ++
        Prover.pcsLevelHints (ops.getLastD [])) := by
  match ops, h with
  | a :: b :: r, _ =>
    rw [Prover.pcsMerkleHints, pcsMerkleHints_last (b :: r) a (List.cons_ne_nil _ _)]
    rfl

/-- The loop over the levels after the first pops nothing at two levels. -/
theorem openKidPops_two {ops : List (List LeanPcs.Opening)} (h : ops.length = 2) :
    Prover.pcsMerkleHints ops.tail.dropLast = [] := by
  match ops, h with
  | [a, b], _ => rfl

/-! ## The node -/

/-- **`pcs_open`'s node is placed at its shape**, on an opening of `2^n` words whose levels'
openings are `ops`, the final level's last: a valid node at a valuation whose dispatches are in
range, at the size's selector, whose scalars' buffer holds `ws`, whose loop over the levels after
the first is entered unless there are two levels, and whose callees' trees are of `OpenKidT`, has
the shape `openShp n`, pops the scalars' entry then the levels' Merkle hints, and is exact at
every node. -/
theorem openNode_placedT {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32)
    {ops : List (List LeanPcs.Opening)} (hops : 2 ≤ ops.length) {ws : List E} {rd : Reader}
    {σ : Val} {bufs : List ℕ} {ks : List Tree} {args rets : List E}
    (hv : (Memory.Tree.node fn_idx% «pcs_open» σ bufs ks).Valid coreProgram rd args rets)
    (hdo : ∀ s ∈ openPre, DispOk σ s) (h0 : logG (σ (.n (val% «pcs_open» "nsel"))) = n - pcsMinVars)
    (hws : Dest.words rd σ (.heap (.n (val% «pcs_open» "stream")) 0 pcsStreamCap) = ws)
    (hskip : σ (.n (val% «pcs_open» "levels_cond")) = 0 → ops.length = 2)
    (hK : KidsT (flatCalls openPre σ) (List.replicate 10 (OpenKidT n ops rd)) ks) :
    PlacedT (openShp n) (("pcs_stream", ws) :: Prover.pcsMerkleHints ops) rd
      (Memory.Tree.node fn_idx% «pcs_open» σ bufs ks) := by
  obtain ⟨fn, hfind, -, hbody⟩ := open_body
  have hpops : Main.spliceS rd σ (openPre.filterMap Digest.popSD) (openKidPops ops) =
      ("pcs_stream", ws) :: Prover.pcsMerkleHints ops := by
    rw [openPre_pops, pcsMerkleHints_split hops]
    simp only [Main.spliceS, openKidPops, List.headD_cons, List.tail_cons, List.nil_append,
      List.append_nil, hws]
  rw [← hpops, openShp_eq]
  refine placedT_flat hfind (hbody.trans openBody_pre) openPre_flat openPre_flatND hv hdo
    (exactAt_of_body hfind (by rw [hbody]; exact open_pinned) hv rd) (openKids_same h16 h32 ops)
    (by rw [openPre_calls, h0]; rfl) rfl hK ?_ openHeap
  -- a call not entered pops nothing: the loop over the levels after the first at two levels
  rw [openPre_calls]
  have nt : ∀ p : List Pop, true = false → p = [] := fun _ h ↦ absurd h (by decide)
  exact .cons (nt _) (.cons (nt _) (.cons (fun h ↦ openKidPops_two (hskip (by simpa using h)))
    (.cons (nt _) (.cons (nt _) (.cons (fun _ ↦ rfl) (.cons (nt _) (.cons (nt _) (.cons (nt _)
      (.cons (nt _) .nil)))))))))

end
end LeanVM.Guest.B1.Pcs
