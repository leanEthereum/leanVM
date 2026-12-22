/-
  LeanVM.Guest.B1.Pcs.OpenNode

  `pcs_open`'s node at a valuation: its body before its `ret`, its ten calls, and its shape, its
  pops and its exactness from its callees'.
-/

module

public import LeanVM.Guest.B1.Pcs.OpeningPlaced

/-!
# `pcs_open`'s node

A completeness lemma for a flat function gives `pcs_open`'s tree as the node at its honest
valuation, every callee's tree of one predicate. Here that node is read: its callees are the ten
of `openShp`, in call order, so a predicate that names each callee's function gives the node's
shape, its pops and its exactness.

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
  (`openNames_nodup`), so a callee's tree is read by its name (`OpenKidT.at`).
* `pcsMerkleHints_split`: an opening's Merkle hints are level `0`'s, the middle levels' and the
  final level's.
* **`openNode_placedT`**: a valid node at a valuation whose dispatches are in range, at the
  size's selector, its callees' trees of `OpenKidT`, is placed at `openShp n`, popping the
  scalars' entry and the levels' Merkle hints.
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

/-- **`pcs_open`'s body before its `ret`.** -/
def openPre : List Stmt := openBody.dropLast

set_option maxRecDepth 100000 in
theorem openBody_pre : openBody = openPre ⧺ [.ret []] := rfl

set_option maxRecDepth 100000 in
theorem openPre_flat : openPre.all LeanVM.Guest.Core.Stmt.flat = true := rfl

set_option maxRecDepth 100000 in
theorem openPre_flatND : openPre.all Digest.flatND = true := rfl

set_option maxRecDepth 100000 in
theorem openPre_noLoadIte : openPre.all noLoadIte = true := rfl

/-- **`pcs_open` has no computed hint.** -/
theorem open_pinned : Stmt.blockNextOk isComputed pinsInverse openBody = true := by decide +kernel

/-- **The ten frames `pcs_open` sets up**, at the arm `i` of its two dispatches: the shape record,
level `0`, the loop over the levels after it, entered unless its condition (the value `83`) is
zero, the final level, the closing point's `1 +`, the loop over the glued weights, entered unless
its condition (the value `111`) is zero, and the four eq chains. -/
noncomputable def openCalls (i : ℕ) (σ : Val) : List Call :=
  [⟨shapeFns.getD i 0, [.n 5], [.n 16], true⟩,
    ⟨fn_idx% «pcs_level__L1_L6», [.n 9, .n 81, .n 7, .n 4], [], true⟩,
    ⟨fn_idx% «pcs_open_loop0», [.n 84, .n 75, .n 9, .n 86, .n 7, .n 4], [],
      decide (σ (.n 83) ≠ 0)⟩,
    ⟨fn_idx% «pcs_final», [.n 91, .n 98, .n 104, .n 4, .n 105], [.n 106, .n 107], true⟩,
    ⟨plusOneArms.getD i 0, [.n 8, .n 7], [.n 108], true⟩,
    ⟨fn_idx% «pcs_open_loop1», [.n 112, .n 75, .n 9, .n 114, .n 7, .n 8, .n 10], [],
      decide (σ (.n 111) ≠ 0)⟩,
    ⟨fn_idx% «eq_prefix_chain», [.n 11, .n 118, .n 2, .n 120, .n 117], [], true⟩,
    ⟨fn_idx% «eq_prefix_chain», [.n 122, .n 124, .n 125, .n 8, .n 126], [], true⟩,
    ⟨fn_idx% «eq_prefix_chain», [.n 128, .n 53, .n 3, .n 130, .n 117], [], true⟩,
    ⟨fn_idx% «eq_prefix_chain», [.n 132, .n 134, .n 135, .n 8, .n 136], [], true⟩]

set_option maxRecDepth 100000 in
/-- The body's frames: the two dispatches' arms by the exponent of the size's selector. -/
theorem openPre_calls (σ : Val) : flatCalls openPre σ = openCalls (logG (σ (.n 0))) σ := rfl

set_option maxRecDepth 100000 in
/-- **The body's skeleton**: the shape record's frame, the scalars' entry, then nine frames. -/
theorem openPre_pops : openPre.filterMap Digest.popSD =
    [none, some ("pcs_stream", .heap (.n 6) 0 pcsStreamCap), none, none, none, none, none, none,
      none, none, none] := rfl

set_option maxRecDepth 100000 in
/-- The body's seven `HeapBuf`s: the shape record, the scalars, the closing point twice, the
levels' records, the running claims and the four eq chains. -/
theorem openPre_allocs : openPre.filterMap Main.Stmt.allocSz =
    [(.n 5, .inl (pcsHead + pcsLs * pcsMaxLevels)), (.n 6, .inl pcsStreamCap),
      (.n 7, .inl pcsMaxVars), (.n 8, .inl pcsMaxVars), (.n 9, .inl (pcsLv * (pcsMaxLevels + 1))),
      (.n 10, .inl (2 * pcsMaxLevels)), (.n 11, .inl (4 * (pcsMaxVars + 1)))] := rfl

/-- The buffers' sizes, at any valuation. -/
theorem openPre_sizes (σ : Val) :
    (openPre.filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ s)) =
      [pcsHead + pcsLs * pcsMaxLevels, pcsStreamCap, pcsMaxVars, pcsMaxVars,
        pcsLv * (pcsMaxLevels + 1), 2 * pcsMaxLevels, 4 * (pcsMaxVars + 1)] := by
  rw [openPre_allocs]
  rfl

set_option maxRecDepth 100000 in
/-- The body's frame pointer: to the run of the first squeeze's permutation. -/
theorem openPre_addrs : openPre.filterMap Main.Stmt.addrS = [(.n 54, .n 38)] := rfl

set_option maxRecDepth 100000 in
/-- The body's loads, the stores among them, in order. -/
theorem openPre_loads : openPre.filterMap Stmt.loadS =
    [(.n 1, 7), (.n 1, 8), (.n 1, 9), (.n 9, lvFs), (.n 9, lvCursor), (.n 1, 6), (.n 1, 5),
      (.n 9, lvClaim), (.n 1, 0), (.n 1, 1), (.n 1, 2), (.n 9, lvRootLo), (.n 1, 3), (.n 1, 4),
      (.n 9, lvRootHi), (.n 5, shMid), (.n 5, shYr), (.n 10, 0), (.n 10, 1), (.n 5, shRest),
      (.n 123, 0), (.n 133, 2 * (pcsMaxVars + 1)), (.n 116, 0),
      (.n 11, pcsMaxVars + 1 + pcsFold0), (.n 11, 3 * (pcsMaxVars + 1) + pcsFold0),
      (.n 116, 1)] := rfl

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

set_option maxRecDepth 100000 in
/-- The body's one frame run: the thirteen cells of the first squeeze's permutation. -/
theorem openPre_runs (σ : Val) : runs (openPre.flatMap (flEvs σ)) = [(.n 38, 13)] := by
  rw [runs_notIte σ openPre rfl]
  rfl

/-- A dispatch on the value `0` over `PCS_N_SIZES` arms, or another statement. -/
def sizeDispatch : Stmt → Bool
  | .dispatch x fs _ _ => decide (x = .n 0) && decide (fs.length = pcsNSizes)
  | _ => true

set_option maxRecDepth 100000 in
theorem openPre_sizeDispatch : openPre.all sizeDispatch = true := by decide +kernel

/-- **The body's two dispatches find their callees** at a size's selector. -/
theorem openPre_dispOk {σ : Val} {i : ℕ} (hi : i < pcsNSizes) (h0 : σ (.n 0) = gen ^ i) :
    ∀ s ∈ openPre, DispOk σ s := by
  refine dispOk_of_dispatches fun y fs a r hm ↦ ?_
  have h := List.all_eq_true.mp openPre_sizeDispatch _ hm
  simp only [sizeDispatch, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨rfl, hl⟩ := h
  have e17 : pcsNSizes = 17 := rfl
  exact ⟨i, by omega, by omega, by rw [h0, gen_pow_eq_ofK]⟩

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
  [[], Prover.pcsLevelHints true (ops.headD []), Prover.pcsMerkleHints false ops.tail.dropLast,
    Prover.pcsLevelHints false (ops.getLastD []), [], [], [], [], [], []]

/-- **The callees' predicate**: a tree named as callee `j` is placed at callee `j`'s shape and
pops. -/
def OpenKidT (n : ℕ) (ops : List (List LeanPcs.Opening)) (rd : Reader) (t : Tree) : Prop :=
  ∃ j < 10, t.name = (openKidNames n).getD j 0 ∧
    PlacedT ((openKidShps n).getD j (.skip 0)) ((openKidPops ops).getD j []) rd t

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
theorem openKids_same {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {j j' : ℕ} (hj : j < 10)
    (hj' : j' < 10) (h : (openKidNames n).getD j 0 = (openKidNames n).getD j' 0) :
    (openKidShps n).getD j (.skip 0) = (openKidShps n).getD j' (.skip 0) ∧
      ∀ ops, (openKidPops ops).getD j [] = (openKidPops ops).getD j' [] := by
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
  have hP : ∀ ops, ∀ k < 10, (openKidPops ops).getD k [] =
      (openKidPops ops).getD (openKidCls k) [] := fun ops k hk ↦ by
    interval_cases k <;> rfl
  have hc : ∀ k < 10, openKidCls k < 7 := fun k hk ↦ by
    interval_cases k <;> decide
  have hl : ((openKidNames n).take 7).length = 7 := rfl
  have e : openKidCls j = openKidCls j' := by
    rw [hN j hj, hN j' hj', List.getD_eq_getElem _ _ (by rw [hl]; exact hc j hj),
      List.getD_eq_getElem _ _ (by rw [hl]; exact hc j' hj')] at h
    exact (List.Nodup.getElem_inj_iff hnd).mp h
  exact ⟨by rw [hS j hj, hS j' hj', e], fun ops ↦ by rw [hP ops j hj, hP ops j' hj', e]⟩

/-- Callee `j`'s tree, by its name. -/
theorem OpenKidT.at {n : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) {ops : List (List LeanPcs.Opening)}
    {rd : Reader} {t : Tree} (h : OpenKidT n ops rd t) {j : ℕ} (hj : j < 10)
    (hn : t.name = (openKidNames n).getD j 0) :
    PlacedT ((openKidShps n).getD j (.skip 0)) ((openKidPops ops).getD j []) rd t := by
  obtain ⟨j', hj', hn', hp⟩ := h
  obtain ⟨es, ep⟩ := openKids_same h16 h32 hj' hj (hn'.symm.trans hn)
  rw [← es, ← ep ops]
  exact hp

/-! ## The Merkle hints, by level -/

theorem pcsMerkleHints_append (a b : List (List LeanPcs.Opening)) :
    Prover.pcsMerkleHints false (a ++ b) =
      Prover.pcsMerkleHints false a ++ Prover.pcsMerkleHints false b := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, Prover.pcsMerkleHints, Prover.pcsMerkleHints, ih, List.append_assoc]

/-- The levels after the first: the levels before the last, then the last. -/
theorem pcsMerkleHints_last : ∀ (rest : List (List LeanPcs.Opening)) (d : List LeanPcs.Opening),
    rest ≠ [] → Prover.pcsMerkleHints false rest =
      Prover.pcsMerkleHints false rest.dropLast ++ Prover.pcsLevelHints false (rest.getLastD d)
  | [], _, h => absurd rfl h
  | [x], _, _ => by
    show Prover.pcsMerkleHints false [x] = Prover.pcsMerkleHints false [] ++ _
    rw [Prover.pcsMerkleHints, Prover.pcsMerkleHints, List.append_nil, List.nil_append]
    rfl
  | x :: y :: r, d, _ => by
    have ih := pcsMerkleHints_last (y :: r) x (List.cons_ne_nil _ _)
    show Prover.pcsMerkleHints false (x :: y :: r) =
      Prover.pcsMerkleHints false (x :: (y :: r).dropLast) ++
        Prover.pcsLevelHints false ((y :: r).getLastD x)
    rw [Prover.pcsMerkleHints, ih, Prover.pcsMerkleHints, List.append_assoc]

/-- **An opening's Merkle hints are level `0`'s, the levels' after it before the final one, and
the final level's**, at two levels or more. -/
theorem pcsMerkleHints_split {ops : List (List LeanPcs.Opening)} (h : 2 ≤ ops.length) :
    Prover.pcsMerkleHints true ops = Prover.pcsLevelHints true (ops.headD []) ++
      (Prover.pcsMerkleHints false ops.tail.dropLast ++
        Prover.pcsLevelHints false (ops.getLastD [])) := by
  match ops, h with
  | a :: b :: r, _ =>
    rw [Prover.pcsMerkleHints, pcsMerkleHints_last (b :: r) a (List.cons_ne_nil _ _)]
    rfl

/-- The loop over the levels after the first pops nothing at two levels. -/
theorem openKidPops_two {ops : List (List LeanPcs.Opening)} (h : ops.length = 2) :
    Prover.pcsMerkleHints false ops.tail.dropLast = [] := by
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
    (hdo : ∀ s ∈ openPre, DispOk σ s) (h0 : logG (σ (.n 0)) = n - pcsMinVars)
    (hws : Dest.words rd σ (.heap (.n 6) 0 pcsStreamCap) = ws)
    (hskip : σ (.n 83) = 0 → ops.length = 2)
    (hK : KidsT (flatCalls openPre σ) (List.replicate 10 (OpenKidT n ops rd)) ks) :
    PlacedT (openShp n) (("pcs_stream", ws) :: Prover.pcsMerkleHints true ops) rd
      (Memory.Tree.node fn_idx% «pcs_open» σ bufs ks) := by
  obtain ⟨fn, hfind, -, hbody⟩ := open_body
  have hbody' : fn.body = openPre ⧺ [.ret []] := by rw [hbody, openBody_pre]
  have hw : walk σ fn.body = .ret (openPre.flatMap (flEvs σ)) [] :=
    hbody' ▸ walk_flat σ [] _ openPre_flat hdo
  have hcalls : calls (openPre.flatMap (flEvs σ)) = openCalls (n - pcsMinVars) σ :=
    ((flat_parts σ _ openPre_flat).2.2.2.1.trans (openPre_calls σ)).trans
      (congrArg (openCalls · σ) h0)
  -- the callees' trees, valid at their calls
  have hkv : Tree.KidsValid coreProgram rd σ (openCalls (n - pcsMinVars) σ) ks := by
    obtain ⟨fn', hf', -, es, vs, hw', -, -, hkv⟩ := id hv
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1, hcalls] at hkv
    exact hkv
  rw [openPre_calls, h0] at hK
  -- a callee: its shape if entered, its entries, its exactness
  have key : ∀ (f : FnId) (as rs : List V) (tk : Bool) (k : Tree) (j : ℕ), j < 10 →
      k.name = f → f = (openKidNames n).getD j 0 →
      (if tk then k.Valid coreProgram rd (as.map σ) (rs.map σ)
        else (∃ g σ', k = .phantom g σ') ∧ Phantom coreProgram k (as.map σ)) →
      (tk = true → OpenKidT n ops rd k) → (tk = false → (openKidPops ops).getD j [] = []) →
      (tk = true → ((openKidShps n).getD j (.skip 0)).Holds coreProgram k) ∧
        SameStreams (k.pops coreProgram rd) ((openKidPops ops).getD j []) ∧
        k.Every (ExactAt coreProgram rd) := by
    intro f as rs tk k j hj hname hf hvk hT hp
    by_cases ht : tk = true
    · have hP := (hT ht).at h16 h32 hj (hname.trans hf)
      exact ⟨fun _ ↦ hP.1.1, hP.1.2, hP.2⟩
    · rw [ite_eq_right ht] at hvk
      obtain ⟨⟨g, σ', rfl⟩, -⟩ := hvk
      rw [hp (by simpa using ht)]
      exact ⟨fun h ↦ absurd h ht, SameStreams.refl _, Tree.every_phantom⟩
  -- the ten calls and the ten trees
  have hl : ks.length = 10 := kidsValid_length hkv
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, rfl⟩ :
      ∃ k0 k1 k2 k3 k4 k5 k6 k7 k8 k9, ks = [k0, k1, k2, k3, k4, k5, k6, k7, k8, k9] := by
    match ks, hl with
    | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9], _ =>
      exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, rfl⟩
  obtain ⟨m0, v0, m1, v1, m2, v2, m3, v3, m4, v4, m5, v5, m6, v6, m7, v7, m8, v8, m9, v9, -⟩ :=
    hkv
  obtain ⟨q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, -⟩ := hK
  obtain ⟨s0, p0, e0⟩ := key _ _ _ _ k0 0 (by omega) m0 rfl v0 q0
    (fun h ↦ absurd (show true = false from h) (by decide))
  obtain ⟨s1, p1, e1⟩ := key _ _ _ _ k1 1 (by omega) m1 rfl v1 q1
    (fun h ↦ absurd (show true = false from h) (by decide))
  obtain ⟨s2, p2, e2⟩ := key _ _ _ _ k2 2 (by omega) m2 rfl v2 q2
    (fun h ↦ openKidPops_two (hskip (by simpa using h)))
  obtain ⟨s3, p3, e3⟩ := key _ _ _ _ k3 3 (by omega) m3 rfl v3 q3
    (fun h ↦ absurd (show true = false from h) (by decide))
  obtain ⟨s4, p4, e4⟩ := key _ _ _ _ k4 4 (by omega) m4 rfl v4 q4
    (fun h ↦ absurd (show true = false from h) (by decide))
  obtain ⟨s5, p5, e5⟩ := key _ _ _ _ k5 5 (by omega) m5 rfl v5 q5 (fun _ ↦ rfl)
  obtain ⟨s6, p6, e6⟩ := key _ _ _ _ k6 6 (by omega) m6 rfl v6 q6
    (fun h ↦ absurd (show true = false from h) (by decide))
  obtain ⟨s7, p7, e7⟩ := key _ _ _ _ k7 7 (by omega) m7 rfl v7 q7
    (fun h ↦ absurd (show true = false from h) (by decide))
  obtain ⟨s8, p8, e8⟩ := key _ _ _ _ k8 8 (by omega) m8 rfl v8 q8
    (fun h ↦ absurd (show true = false from h) (by decide))
  obtain ⟨s9, p9, e9⟩ := key _ _ _ _ k9 9 (by omega) m9 rfl v9 q9
    (fun h ↦ absurd (show true = false from h) (by decide))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- the shape
    rw [openShp_eq, Shp.Holds]
    refine ⟨σ, bufs, _, rfl, fun fn' es' vs' hf' hw' ↦ ?_⟩
    rw [hfind, Option.some.injEq] at hf'
    subst hf'
    rw [hw, Out.ret.injEq] at hw'
    rw [← hw'.1, hcalls]
    simp only [openKidShps, Shp.HoldsL]
    exact ⟨Nat.le_refl 10, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, trivial⟩
  · -- the pops
    rw [Tree.pops_node hfind hw, Digest.splice_flatND _ openPre_flatND, openPre_pops]
    simp only [Main.spliceS, Tree.popsKids, List.headD_cons, List.tail_cons]
    rw [hws]
    have e : (("pcs_stream", ws) :: Prover.pcsMerkleHints true ops : List Pop) =
        [] ++ ([("pcs_stream", ws)] ++ (Prover.pcsLevelHints true (ops.headD []) ++
          (Prover.pcsMerkleHints false ops.tail.dropLast ++
            (Prover.pcsLevelHints false (ops.getLastD []) ++
              ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ ([] ++ [])))))))))) := by
      rw [pcsMerkleHints_split hops]
      simp
    rw [e]
    exact p0.append ((SameStreams.refl [("pcs_stream", ws)]).append (p1.append (p2.append
      (p3.append (p4.append (p5.append (p6.append (p7.append (p8.append (p9.append
        (SameStreams.refl [])))))))))))
  · -- exact at every node
    refine Tree.every_node.mpr ⟨exactAt_of_body hfind (by rw [hbody]; exact open_pinned) hv rd, ?_⟩
    simp only [Tree.EveryKids]
    exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, trivial⟩

end
end LeanVM.Guest.B1.Pcs
