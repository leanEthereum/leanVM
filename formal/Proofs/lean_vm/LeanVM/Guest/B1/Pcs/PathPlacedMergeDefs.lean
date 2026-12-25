/-
  LeanVM.Guest.B1.Pcs.PathPlacedMergeDefs

  `pcs_path`, placed, at a tie that parts below the cap: the statements, the calls and the loads.
-/

module

public import LeanVM.Guest.B1.Pcs.PathPlacedWalk
public import LeanVM.Guest.B1.Pcs.PathMergeRel
public import LeanVM.Guest.B1.Pcs.PathMerge
public import LeanVM.Guest.B1.VerifySub.DeployedRuns
import LeanVM.Guest.B1.Bits.Tables
import LeanVM.Guest.Memory.GuestWf
import LeanVM.Guest.ValRef

/-!
# `pcs_path`, placed: a path that parts below the cap, the parts

At a tie `3 + d` the path is hashed up to the level where it parts from the path before: a
`shake_window` call for each whole window below that level, a `shake_part` call when the level is
inside a window, then `pcs_same_digest` on the path's node there and its owner's sibling.

* `SameDigestPlacedHyp`: `pcs_same_digest`'s placed lemma, as the merge takes it;
* `mergePre`, `mergePre_eq` and `mergePre_*`: the body before its return, around its walk, its
  part and its call, and what the placed framework asks of its statements;
* `partKid`, `sameKid`, `mergeKid`, `mergeKid_dem`: the calls, complete;
* `mergeCall`, `mergePre_calls`, `mergePre_disp`: the frames the body sets up at its honest
  values;
* `mergeTie`, `mergeM`, `mergeLoads_held`: what the guest's checks give of the tie, the honest
  call, and its loads held on a memory that holds the layout, the demand and the runs;
* `loads_in_region`: loads held on every memory that holds a layout read the layout's region;
* `flatten_merge_pops`: the callees' pops in a row.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Guest.B1
open LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Guest.B1.Main (MemL RegionL spliceS)
open LeanVM.Guest.B1.VerifySub (ptr)
open LeanVM.Guest.B1.Digest (popSD flatND splice_flatND)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## `pcs_same_digest`, as a callee -/

/-- **`pcs_same_digest`'s placed lemma**: on a node's cells and its even cells the call is
complete within its frame, reads no layout, returns nothing, pops nothing and is exact. -/
def SameDigestPlacedHyp (cert : FnId → V → ℕ) : Prop :=
  ∀ d : Digest320, CompleteAtFBT LeanVM.Guest.Deployed.fs cert 16
    fn_idx% «pcs_same_digest» (fun _ ↦ []) (digestOdd d ++ digestEven d)
    (fun _ rets Lout ↦ rets = [] ∧ Lout = []) (PopsExact [])
    (LeanVM.Guest.Deployed.fs fn_idx% «pcs_same_digest»)

/-- **The predicate of the merge's callees' trees**: every node exact, and `pcs_same_digest`'s
pops nothing. -/
def MergeT : Reader → Tree → Prop := fun rd t ↦
  t.Every (ExactAt coreProgram rd) ∧
    (t.name = fn_idx% «pcs_same_digest» → t.pops coreProgram rd = [])

theorem eq_nil_of_sameStreams {a : List Pop} (h : SameStreams a []) : a = [] := by
  rcases a with _ | ⟨p, a⟩
  · rfl
  · have := h p.1
    simp at this

theorem shake_names_ne_same : (shakeWindowNames ++ shakePartNames).all
    (fun f ↦ f != fn_idx% «pcs_same_digest») = true := by decide

theorem shakeWindow_ne_same {k : ℕ} (hk : k < 64) :
    shakeWindowNames.getD k 0 ≠ fn_idx% «pcs_same_digest» := by
  have hl : k < shakeWindowNames.length := hk
  have h := List.all_eq_true.mp shake_names_ne_same (shakeWindowNames.getD k 0)
    (List.mem_append_left _ (by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl))
  simpa using h

theorem shakePart_ne_same {a : ℕ} (ha : a < 62) :
    shakePartNames.getD a 0 ≠ fn_idx% «pcs_same_digest» := by
  have hl : a < shakePartNames.length := ha
  have h := List.all_eq_true.mp shake_names_ne_same (shakePartNames.getD a 0)
    (List.mem_append_right _ (by rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem hl))
  simpa using h

/-! ## The statements -/

/-- The windows pointers and `pcs_parted` against the path before. -/
def mHead (d w : ℕ) : List Stmt :=
  [.atom (.load ppWins ppRec recWins), .atom (.load (.n ppF) ppPrev recWins)] ⧺
  ppPartedT (.n ppF) (ppI w d) (ppAbove d) (ppB d) (ppF + 1)

/-- The owner's hint. -/
def mHint (d : ℕ) : Stmt := .atom (.hint (.witness "pcs_owners" (.stack [.n (ppOwner d)])))

/-- The owner's checks after its hint. -/
def mOwner (d w : ℕ) : List Stmt :=
  [.atom (.const (.n (ppOwner d + 1)) oqGInv),
    .atom (.mul (.n (ppOwner d + 2)) ppXi (.n (ppOwner d + 1))),
    .atom (.rangeCheck (.n (ppOwner d)) (.n (ppOwner d + 3)) (.n (ppOwner d + 4))
      (.n (ppOwner d + 5)) (.n (ppOwner d + 2))),
    .atom (.const (.n (ppOwner d + 6)) (word 2 0)),
    .atom (.mul (.n (ppOwner d + 7)) (.n (ppOwner d)) (.n (ppOwner d + 6))),
    .atom (.mul (.n (ppOwner d + 8)) (.n (ppOwner d + 7)) (.n (ppOwner d + 7))),
    .atom (.mul (.n (ppOwner d + 9)) (.n (ppOwner d + 8)) (.n (ppOwner d + 8))),
    .atom (.mul (.n (ppOwner d + 10)) (.n (ppOwner d + 9)) (.n (ppOwner d + 9))),
    .atom (.mul (.n (ppOrec d)) ppLinks (.n (ppOwner d + 10))),
    .atom (.const (.n (ppOwner d + 12)) (word (2 ^ d) 0)),
    .atom (.const (.n (ppOwner d + 13)) (word 2 0)),
    .atom (.mul (.n (ppOwner d + 14)) (.n (ppOwner d + 12)) (.n (ppOwner d + 13))),
    .atom (.const (.n (ppOwner d + 15)) oqGInv),
    .atom (.mul (.n (ppOwner d + 16)) (.n (ppOwner d + 14)) (.n (ppOwner d + 15))),
    .atom (.load (.n (ppOwner d + 17)) (.n (ppOrec d)) recRest),
    .atom (.rangeCheck (.n (ppOwner d + 17)) (.n (ppOwner d + 18)) (.n (ppOwner d + 19))
      (.n (ppOwner d + 20)) (.n (ppOwner d + 16))),
    .atom (.load (.n (ppOwner d + 21)) (.n (ppOrec d)) recWins)] ⧺
  ppPartedT (.n (ppOwner d + 21)) (ppI w d) (ppAbove d) (ppB d) (ppOwner d + 22)

/-- The loads between the part and `pcs_same_digest`'s call. -/
def mMid (d w : ℕ) : List Stmt :=
  [.atom (.load (.n (ppMergeY d w)) (.n (ppOrec d)) (ppI w d))] ⧺
  ((List.range 3).map fun j ↦ Stmt.atom
    (.load (.n (ppMergeY d w + 1 + j)) (ppNodeV d w) (ppNodeOff d w + j))) ⧺
  [.atom (.load (.n (ppMergeY d w + 4)) (.n (ppMergeY d w)) (pcsBlk * ppB d + pcsSib)),
    .atom (.load (.n (ppMergeY d w + 5)) (.n (ppMergeY d w)) (pcsBlk * ppB d + pcsSib + 2)),
    .atom (.load (.n (ppMergeY d w + 6)) (.n (ppMergeY d w)) (pcsBlk * ppB d + pcsSib + 1))]

/-- `pcs_same_digest`'s call. -/
def mCall (d w : ℕ) : Stmt :=
  .call fn_idx% «pcs_same_digest»
    [.n (ppMergeY d w + 1), .n (ppMergeY d w + 2), .n (ppMergeY d w + 3), .n (ppMergeY d w + 4),
      .n (ppMergeY d w + 5), .n (ppMergeY d w + 6)] []

/-- The record's rest and the returned constant. -/
def mEnd (d w : ℕ) : List Stmt :=
  [.atom (.const (.n (ppMergeY d w + 7)) (word (2 ^ (d + 1)) 0)),
    .atom (.load (.n (ppMergeY d w + 7)) ppRec recRest),
    .atom (.const (.n (ppMergeY d w + 8)) (word 0 0))]

/-- **`pcs_path`'s statements before its return, at a tie `3 + d`**: around the owner's hint, the
walk, the part and `pcs_same_digest`'s call. -/
def mergePre (d w : ℕ) : List Stmt :=
  mHead d w ⧺ (([mHint d] : List Stmt) ⧺ (mOwner d w ⧺
    (pcsWalkT ppLeaf ppWins ppRec (ppI w d) (ppMergeK d) ⧺ (ppPartT d w ⧺ (mMid d w ⧺
      (([mCall d w] : List Stmt) ⧺ mEnd d w))))))

theorem mergePre_eq (d w : ℕ) :
    pcsPathA (3 + d) w ⧺ [.atom (.const (.n (ppRet (3 + d) w)) (word 0 0))] = mergePre d w := by
  rw [pcsPathA_merge, ppRet_merge]
  unfold ppMergeT ppOwnerT mergePre mHead mHint mOwner mMid mCall mEnd
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- The part's statements before its dispatch. -/
def ppPartQ (d w : ℕ) : List Stmt :=
  (if ppB d + 1 = qw then ([.atom (.load (.n (ppMergeX d w)) ppWins (ppI w d)),
      .atom (.const (.n (ppMergeX d w + 1)) oqGInv),
      .atom (.mul (.n (ppMergeX d w + 2)) (.n (ppMergeX d w)) (.n (ppMergeX d w + 1))),
      .atom (.const (.n (ppMergeX d w + 3)) oqGInv),
      .atom (.mul (.n (ppMergeX d w + 4)) (.n (ppMergeX d w + 2)) (.n (ppMergeX d w + 3)))] :
        List Stmt)
    else
      [.atom (.mul (.n (ppMergeX d w)) (.n (ppUpper d)) (.n (ppUpper d)))] ⧺
      ((List.range (ppB d)).map fun t ↦ Stmt.atom
        (.mul (.n (ppMergeX d w + 1 + t)) (.n (ppMergeX d w + t)) (.n (ppMergeX d w + t)))) ⧺
      [.atom (.load (.n (ppMergeX d w + ppB d + 1)) ppWins (ppI w d)),
        .atom (.mul (.n (ppMergeX d w + ppB d + 1)) (.n (ppMergeX d w + ppB d + 2))
          (.n (ppMergeX d w + ppB d))),
        .atom (.const (.n (ppMergeX d w + ppB d + 3)) oqGInv),
        .atom (.mul (.n (ppMergeX d w + ppB d + 4)) (.n (ppMergeX d w + ppB d + 2))
          (.n (ppMergeX d w + ppB d + 3))),
        .atom (.const (.n (ppMergeX d w + ppB d + 5)) oqGInv),
        .atom (.mul (.n (ppMergeX d w + ppB d + 6)) (.n (ppMergeX d w + ppB d + 4))
          (.n (ppMergeX d w + ppB d + 5)))]) ⧺
  [.atom (.const (.n (ppPartV (ppB d) (ppMergeX d w) + 1)) (word (2 ^ (pcsPartArms - 1)) 0)),
    .atom (.rangeCheck (.n (ppPartV (ppB d) (ppMergeX d w)))
      (.n (ppPartV (ppB d) (ppMergeX d w) + 2)) (.n (ppPartV (ppB d) (ppMergeX d w) + 3))
      (.n (ppPartV (ppB d) (ppMergeX d w) + 4)) (.n (ppPartV (ppB d) (ppMergeX d w) + 1)))] ⧺
  (if ppI w d = 0 then [] else
    [.atom (.const (.n (ppPartV (ppB d) (ppMergeX d w) + 5)) pcsTopW),
      .atom (.mul (.n (ppPartV (ppB d) (ppMergeX d w) + 6))
        (.n (pwRun (ppMergeK d) (ppI w d - 1))) (.n (ppPartV (ppB d) (ppMergeX d w) + 5)))])

/-- The value the part's call starts from. -/
def ppPartArg (d w : ℕ) : V :=
  if ppI w d = 0 then ppLeaf else .n (ppPartV (ppB d) (ppMergeX d w) + 6)

/-- The part's dispatch and the load of its run in the record. -/
def ppPartD (d w : ℕ) : List Stmt :=
  [.dispatch (.n (ppPartV (ppB d) (ppMergeX d w))) shakePartNames [ppPartArg d w]
      [.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))],
    .atom (.load (.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))) ppRec (ppI w d))]

section MergeStatic

variable (d w : ℕ)

theorem ppPartT_nil (hb : ppB d = 0) : ppPartT d w = [] := by
  unfold ppPartT
  rw [ite_eq_left hb]

theorem ppPartT_eq (hb : ppB d ≠ 0) : ppPartT d w = ppPartQ d w ⧺ ppPartD d w := by
  unfold ppPartT ppPartQ ppPartD ppPartArg
  rw [ite_eq_right hb]

theorem ppPartedT_quiet (owins : V) (i above b n : ℕ) :
    (ppPartedT owins i above b n).all quietB = true := by
  simp [ppPartedT, quietB]

theorem ppPartQ_quiet : (ppPartQ d w).all quietB = true := by
  unfold ppPartQ
  split_ifs <;> simp [quietB]

theorem mHead_quiet : (mHead d w).all quietB = true := by
  unfold mHead
  simp only [List.all_append, ppPartedT_quiet, Bool.and_true]
  rfl

theorem mOwner_quiet : (mOwner d w).all quietB = true := by
  unfold mOwner
  simp only [List.all_append, ppPartedT_quiet, Bool.and_true]
  rfl

theorem mMid_quiet : (mMid d w).all quietB = true := rfl

theorem mEnd_quiet : (mEnd d w).all quietB = true := rfl

/-- What the body filters to, by a filter that keeps no quiet statement: the owner's hint, the
walk, the part and the call. -/
theorem mergePre_filterMap {β : Type} (g : Stmt → Option β)
    (hq : ∀ l : List Stmt, l.all quietB = true → l.filterMap g = []) :
    (mergePre d w).filterMap g = [mHint d].filterMap g ++
      ((pcsWalkT ppLeaf ppWins ppRec (ppI w d) (ppMergeK d)).filterMap g ++
        ((ppPartT d w).filterMap g ++ [mCall d w].filterMap g)) := by
  unfold mergePre
  simp only [List.filterMap_append, hq _ (mHead_quiet d w), hq _ (mOwner_quiet d w),
    hq _ (mMid_quiet d w), hq _ (mEnd_quiet d w), List.nil_append, List.append_nil]

/-- What the part filters to: what its dispatch and its load do. -/
theorem ppPartT_filterMap {β : Type} (g : Stmt → Option β)
    (hq : ∀ l : List Stmt, l.all quietB = true → l.filterMap g = []) :
    (ppPartT d w).filterMap g = if ppB d = 0 then [] else (ppPartD d w).filterMap g := by
  by_cases hb : ppB d = 0
  · rw [ite_eq_left hb, ppPartT_nil d w hb]
    rfl
  · rw [ite_eq_right hb, ppPartT_eq d w hb, List.filterMap_append, hq _ (ppPartQ_quiet d w),
      List.nil_append]

theorem ppPartT_st : (ppPartT d w).all pathStB = true := by
  by_cases hb : ppB d = 0
  · rw [ppPartT_nil d w hb]
    rfl
  · rw [ppPartT_eq d w hb, List.all_append, quiet_st (ppPartQ_quiet d w)]
    rfl

theorem mergePre_st : (mergePre d w).all pathStB = true := by
  have h1 : ([mHint d] : List Stmt).all pathStB = true := rfl
  have h2 : ([mCall d w] : List Stmt).all pathStB = true := rfl
  unfold mergePre
  simp only [List.all_append, quiet_st (mHead_quiet d w), h1, quiet_st (mOwner_quiet d w),
    pcsWalkT_st, ppPartT_st, quiet_st (mMid_quiet d w), h2, quiet_st (mEnd_quiet d w),
    Bool.and_self]

/-- The body's skeleton: the owner's entry, a frame a window, the part's and
`pcs_same_digest`'s. -/
theorem mergePre_popSD : (mergePre d w).filterMap popSD =
    some ("pcs_owners", Dest.stack [.n (ppOwner d)]) :: (List.replicate (ppI w d) none ++
      ((if ppB d = 0 then [] else [none]) ++ [none])) := by
  rw [mergePre_filterMap d w popSD fun _ h ↦ quiet_popSD h,
    ppPartT_filterMap d w popSD fun _ h ↦ quiet_popSD h, pcsWalkT_popSD]
  rfl

/-- The body's dispatches: the walk's and the part's. -/
theorem mergePre_dispOf : (mergePre d w).filterMap dispOf =
    (pcsWalkT ppLeaf ppWins ppRec (ppI w d) (ppMergeK d)).filterMap dispOf ++
      (if ppB d = 0 then [] else
        [(.n (ppPartV (ppB d) (ppMergeX d w)), shakePartNames, [ppPartArg d w],
          [.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))])]) := by
  rw [mergePre_filterMap d w dispOf fun _ h ↦ quiet_dispOf h,
    ppPartT_filterMap d w dispOf fun _ h ↦ quiet_dispOf h]
  by_cases hb : ppB d = 0
  · rw [ite_eq_left hb, ite_eq_left hb]
    rfl
  · rw [ite_eq_right hb, ite_eq_right hb]
    rfl

/-- The body's frames under a valuation: the walk's, the part's and `pcs_same_digest`'s. -/
theorem mergePre_callSF (σ : Val) : (mergePre d w).filterMap (Stmt.callSF σ) =
    (pcsWalkT ppLeaf ppWins ppRec (ppI w d) (ppMergeK d)).filterMap (Stmt.callSF σ) ++
      ((if ppB d = 0 then [] else
        [(none, shakePartNames.getD (logG (σ (.n (ppPartV (ppB d) (ppMergeX d w))))) 0,
          [ppPartArg d w], [.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))])]) ++
        [(none, fn_idx% «pcs_same_digest»,
          [.n (ppMergeY d w + 1), .n (ppMergeY d w + 2), .n (ppMergeY d w + 3),
            .n (ppMergeY d w + 4), .n (ppMergeY d w + 5), .n (ppMergeY d w + 6)], [])]) := by
  rw [mergePre_filterMap d w (Stmt.callSF σ) fun _ h ↦ quiet_callSF h σ,
    ppPartT_filterMap d w (Stmt.callSF σ) fun _ h ↦ quiet_callSF h σ]
  by_cases hb : ppB d = 0
  · rw [ite_eq_left hb, ite_eq_left hb]
    rfl
  · rw [ite_eq_right hb, ite_eq_right hb]
    rfl

end MergeStatic

/-! ## The calls -/

/-- Where the part's run lies, its call's frame at `fp`. -/
def partRunE (cert : FnId → V → ℕ) (a fp : ℕ) : ℕ :=
  fp + cert (shakePartNames.getD a 0) (.n 1)

/-- The words of the part's run, above `n` whole windows, on the arm `a`. -/
def partRunW (p : Walked) (n a : ℕ) : List E :=
  shakeRunW (partBits a) (partLevels a) (p.nodes.getD (qw * n) default) (p.siblings.drop (qw * n))

/-- **The part's call**, above `n` whole windows: the arm `a` of `shake_part`, on the node above
the windows, which it reads; it returns the pointer to its run and the run's words. -/
def partKid (cert : FnId → V → ℕ) (p : Walked) (leafE n a : ℕ) : KidO :=
  ⟨shakePartNames.getD a 0, true,
    fun ps ↦ [ptr (winNodeE cert p.leafIndex leafE n (ps.getD (n - 1) 0))],
    fun ps _ _ ↦ [(winNodeE cert p.leafIndex leafE n (ps.dropLast.getD (n - 1) 0),
      digestOdd (p.nodes.getD (qw * n) default))],
    fun ps rets Lout Ldem ↦ (rets = [ptr (partRunE cert a (ps.getLastD 0))] ∧
      Lout = [(partRunE cert a (ps.getLastD 0), partRunW p n a)]) ∧ Ldem = []⟩

/-- **`pcs_same_digest`'s call** on the node's cells: it reads nothing and returns nothing. -/
def sameKid (node : Digest320) : KidO :=
  ⟨fn_idx% «pcs_same_digest», true, fun _ ↦ digestOdd node ++ digestEven node, fun _ _ _ ↦ [],
    fun _ rets Lout Ldem ↦ (rets = [] ∧ Lout = []) ∧ Ldem = []⟩

/-- **The merge's calls**: the `n` whole windows', the part's up to call `nr`, then
`pcs_same_digest`'s. -/
def mergeKid (cert : FnId → V → ℕ) (p : Walked) (leafE n nr a : ℕ) (node : Digest320)
    (v : ℕ) : KidO :=
  if v < n then winKid cert p leafE v else if v < nr then partKid cert p leafE n a else sameKid node

/-- The words of the merge's calls' frames. -/
def mergeB (q n nr a v : ℕ) : ℕ :=
  if v < n then LeanVM.Guest.Deployed.fs (shakeWindowNames.getD (pathWindow q v) 0)
  else if v < nr then LeanVM.Guest.Deployed.fs (shakePartNames.getD a 0)
  else LeanVM.Guest.Deployed.fs fn_idx% «pcs_same_digest»

/-- The words of the frames of the merge's calls. -/
def mergeWords (q n nr a : ℕ) : ℕ := ((List.range (nr + 1)).map (mergeB q n nr a)).sum

theorem mergeKid_taken (p : Walked) (leafE n nr a : ℕ) (node : Digest320) (v : ℕ) :
    (mergeKid cert p leafE n nr a node v).taken = true := by
  unfold mergeKid
  split_ifs <;> rfl

/-- **The merge's calls are complete**, each within its frame, by a tree of `MergeT`. -/
theorem mergeKid_dem (hR : B1.VerifySub.DeployedRuns cert) (hsame : SameDigestPlacedHyp cert)
    (p : Walked) (leafE : ℕ)
    {n nr a : ℕ} (node : Digest320)
    (hwin : ∀ v < n, ((p.siblings.drop (qw * v)).take qw).length = qw)
    (hpart : n < nr → a < 62 ∧ (p.siblings.drop (qw * n)).length = partLevels a) (v : ℕ)
    (ps : List ℕ) (os : List (List E × Main.Layout)) (ds : List Main.Layout) :
    CompleteAtDem LeanVM.Guest.Deployed.fs cert 16 (mergeKid cert p leafE n nr a node v).f
      (fun fp ↦ (mergeKid cert p leafE n nr a node v).Lin (ps ++ [fp]) os ds)
      ((mergeKid cert p leafE n nr a node v).args ps)
      (fun fp ↦ (mergeKid cert p leafE n nr a node v).Out (ps ++ [fp])) MergeT
      (mergeB p.leafIndex n nr a v) := by
  unfold mergeKid mergeB
  by_cases h1 : v < n
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact CompleteAtDem.monoN (winKid_dem hR p leafE (hwin v h1) ps os ds) le_rfl
      fun rd t rets hn _ hT ↦
        ⟨hT, fun hc ↦ absurd (hn.symm.trans hc) (shakeWindow_ne_same (pathWindow_lt _ v))⟩
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : v < nr
    · rw [ite_eq_left h2, ite_eq_left h2]
      have hn : n < nr := by omega
      obtain ⟨ha, hlen⟩ := hpart hn
      have h := CompleteAtDem.ofFBT (shake_part_placedF hR ha (p.nodes.getD (qw * n) default) hlen
        (winNodeE cert p.leafIndex leafE n (ps.getD (n - 1) 0))
        [(winNodeE cert p.leafIndex leafE n (ps.getD (n - 1) 0),
          digestOdd (p.nodes.getD (qw * n) default))] (List.mem_singleton_self _))
      show CompleteAtDem _ _ _ (shakePartNames.getD a 0)
        (fun fp ↦ [(winNodeE cert p.leafIndex leafE n ((ps ++ [fp]).dropLast.getD (n - 1) 0),
          digestOdd (p.nodes.getD (qw * n) default))])
        [ptr (winNodeE cert p.leafIndex leafE n (ps.getD (n - 1) 0))]
        (fun fp rets Lout Ldem ↦ (rets = [ptr (partRunE cert a ((ps ++ [fp]).getLastD 0))] ∧
          Lout = [(partRunE cert a ((ps ++ [fp]).getLastD 0), partRunW p n a)]) ∧ Ldem = []) _ _
      simp only [dropLast_snoc, getLastD_snoc]
      exact CompleteAtDem.monoN h le_rfl fun rd t rets hn' _ hT ↦
        ⟨hT.2, fun hc ↦ absurd (hn'.symm.trans hc) (shakePart_ne_same ha)⟩
    · rw [ite_eq_right h2, ite_eq_right h2]
      exact CompleteAtDem.monoN (CompleteAtDem.ofFBT (hsame node)) le_rfl
        fun rd t rets _ _ hT ↦ ⟨hT.2, fun _ ↦ eq_nil_of_sameStreams hT.1⟩

/-- The part's results: the pointer to its run, the run's words, no demand. -/
theorem partKid_out {p : Walked} {leafE n a : ℕ} {pre : List ℕ} {fp : ℕ} {r : List E}
    {Lo Ld : Main.Layout} (h : (partKid cert p leafE n a).Out (pre ++ [fp]) r Lo Ld) :
    r = [ptr (partRunE cert a fp)] ∧ Lo = [(partRunE cert a fp, partRunW p n a)] ∧ Ld = [] := by
  have h' : (r = [ptr (partRunE cert a ((pre ++ [fp]).getLastD 0))] ∧
      Lo = [(partRunE cert a ((pre ++ [fp]).getLastD 0), partRunW p n a)]) ∧ Ld = [] := h
  rw [getLastD_snoc] at h'
  exact ⟨h'.1.1, h'.1.2, h'.2⟩

/-- The words the part's call reads, the calls placed at `fps`: the node above the windows. -/
theorem partKid_lin (p : Walked) (leafE n a : ℕ) (fps : List ℕ) (x : ℕ)
    (po : List (List E × Main.Layout)) (pd : List Main.Layout) :
    (partKid cert p leafE n a).Lin (fps.take n ++ [x]) po pd =
      [(winNodeE cert p.leafIndex leafE n (fps.getD (n - 1) 0),
        digestOdd (p.nodes.getD (qw * n) default))] := by
  show [(winNodeE cert p.leafIndex leafE n ((fps.take n ++ [x]).dropLast.getD (n - 1) 0), _)] = _
  rw [dropLast_snoc, winNodeE_take]

/-- The part's argument, the calls placed at `fps`. -/
theorem partKid_args (p : Walked) (leafE n a : ℕ) (fps : List ℕ) :
    (partKid cert p leafE n a).args (fps.take n) =
      [ptr (winNodeE cert p.leafIndex leafE n (fps.getD (n - 1) 0))] := by
  show [ptr (winNodeE cert p.leafIndex leafE n ((fps.take n).getD (n - 1) 0))] = _
  rw [winNodeE_take]

/-! ## The frames at the honest values -/

/-- The frame the part's dispatch sets up. -/
def partCall (d w a : ℕ) : Call :=
  ⟨shakePartNames.getD a 0, [ppPartArg d w], [.n (ppRunV (ppI w d) (ppB d) (ppMergeX d w))], true⟩

/-- `pcs_same_digest`'s frame. -/
def sameCall (d w : ℕ) : Call :=
  ⟨fn_idx% «pcs_same_digest»,
    [.n (ppMergeY d w + 1), .n (ppMergeY d w + 2), .n (ppMergeY d w + 3), .n (ppMergeY d w + 4),
      .n (ppMergeY d w + 5), .n (ppMergeY d w + 6)], [], true⟩

/-- **The frames the body sets up at its honest values**, by their index. -/
def mergeCall (d w q a nr v : ℕ) : Call :=
  if v < ppI w d then winCall ppLeaf (ppMergeK d) q v
  else if v < nr then partCall d w a else sameCall d w

theorem map_range'_succ {α : Type} (C : ℕ → α) (n : ℕ) :
    (List.range' 0 (n + 1)).map C = (List.range' 0 n).map C ++ [C n] := by
  rw [← List.range_eq_range', ← List.range_eq_range', List.range_succ, List.map_append]
  rfl

/-- **The body's frames at its honest values.** -/
theorem mergePre_calls {rd : Reader} {σ : Val} {M : MergeV} (hA : PpMergeAt rd σ M) {a nr : ℕ}
    (ha : a = partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d))) (ha64 : a < 2 ^ 64 - 1)
    (hnr : nr = if ppB M.d = 0 then ppI M.w M.d else ppI M.w M.d + 1) :
    flatCalls (mergePre M.d M.w) σ =
      (List.range' 0 (nr + 1)).map (mergeCall M.d M.w M.q a nr) := by
  have hW : ((pcsWalkT ppLeaf ppWins ppRec (ppI M.w M.d) (ppMergeK M.d)).filterMap
      (Stmt.callSF σ)).map (Main.mkCall σ) =
      (List.range' 0 (ppI M.w M.d)).map (mergeCall M.d M.w M.q a nr) := by
    have h := pcsWalkT_calls hA.walk ppLeaf ppWins ppRec
    rw [flatCalls] at h
    rw [h]
    exact List.map_congr_left fun v hv ↦ by
      have hv' : v < ppI M.w M.d := by
        have := (List.mem_range'_1.mp hv).2
        omega
      rw [mergeCall, ite_eq_left hv']
  rw [flatCalls, mergePre_callSF, List.map_append, List.map_append, hW]
  by_cases hb : ppB M.d = 0
  · rw [ite_eq_left hb] at hnr
    rw [ite_eq_left hb, hnr, map_range'_succ]
    have e : mergeCall M.d M.w M.q a (ppI M.w M.d) (ppI M.w M.d) = sameCall M.d M.w := by
      rw [mergeCall, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    rw [e]
    rfl
  · rw [ite_eq_right hb] at hnr
    rw [ite_eq_right hb, hnr, map_range'_succ, map_range'_succ]
    have e1 : mergeCall M.d M.w M.q a (ppI M.w M.d + 1) (ppI M.w M.d) = partCall M.d M.w a := by
      rw [mergeCall, ite_eq_right (lt_irrefl _), ite_eq_left (Nat.lt_succ_self _)]
    have e2 : mergeCall M.d M.w M.q a (ppI M.w M.d + 1) (ppI M.w M.d + 1) =
        sameCall M.d M.w := by
      rw [mergeCall, ite_eq_right (show ¬ ppI M.w M.d + 1 < ppI M.w M.d by omega),
        ite_eq_right (lt_irrefl _)]
    have e3 : Main.mkCall σ (none,
        shakePartNames.getD (logG (σ (.n (ppPartV (ppB M.d) (ppMergeX M.d M.w))))) 0,
        [ppPartArg M.d M.w], [.n (ppRunV (ppI M.w M.d) (ppB M.d) (ppMergeX M.d M.w))]) =
        partCall M.d M.w a := by
      rw [hA.sel_eq hb, ← ha, logG_gen_pow ha64]
      rfl
    rw [e1, e2, List.map_cons, List.map_nil, e3, List.append_assoc]
    rfl

/-- **The body's dispatches pick an arm**, at its honest values. -/
theorem mergePre_disp {rd : Reader} {σ : Val} {M : MergeV} (hA : PpMergeAt rd σ M)
    (hpart : ppB M.d ≠ 0 →
      partArmOf (ppB M.d) (pathWindow M.q (ppI M.w M.d)) < pcsPartArms) :
    ∀ s ∈ mergePre M.d M.w, DispOk σ s := by
  refine dispOk_of fun y hy ↦ ?_
  rw [mergePre_dispOf] at hy
  rcases List.mem_append.mp hy with h | h
  · exact pcsWalkT_disp hA.walk _ _ _ y h
  · by_cases hb : ppB M.d = 0
    · rw [ite_eq_left hb] at h
      exact absurd h List.not_mem_nil
    · rw [ite_eq_right hb] at h
      obtain rfl := List.mem_singleton.mp h
      have ha := hpart hb
      exact ⟨_, ha, lt_of_lt_of_le ha (by decide), by rw [← gen_pow_eq_ofK]; exact hA.sel_eq hb⟩

/-! ## The tie and the honest call -/

variable {X : Lvl} {A : Adr} {P : Pos} {L : Main.Layout}

/-- **What the guest's checks give of a path that parts `d` levels below the cap's leaves**: the
level is in the tree; a path is before it, from which it parts there; and its owner is an earlier
path that hashes the level, parts from it there and has its node there as sibling. -/
theorem mergeTie {capf : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop}
    (hwalk : WalkOk treeHash capf flag (qw * X.w) (qw * X.w + X.cd) X.ws) {j : ℕ}
    (hj : j < X.ws.length) {d : ℕ} (htie : (X.path j).tie = .level d) :
    d < qw * X.w ∧ 1 ≤ j ∧
      PartsAt (qw * X.w - 1 - d) (X.path (j - 1)).leafIndex (X.path j).leafIndex ∧
      (X.path j).owner < j ∧ qw * X.w - 1 - d < X.hashed (X.path j).owner ∧
      PartsAt (qw * X.w - 1 - d) (X.path (X.path j).owner).leafIndex (X.path j).leafIndex ∧
      (X.path (X.path j).owner).siblings.getD (qw * X.w - 1 - d) default =
        (X.path j).nodes.getD (qw * X.w - 1 - d) default := by
  have hT := (hwalk j (X.path j) (X.path_get hj)).tie
  rw [htie] at hT
  obtain ⟨hd, pp, po, hbef, hpartsP, hoj, hpo, hhashO, hpartsO, hsibO⟩ := hT
  rcases j with _ | k
  · cases (show (none : Option Walked) = some pp from hbef)
  · have hbef' : X.ws[k]? = some pp := hbef
    have e1 : X.path k = pp := by
      show X.ws.getD k default = pp
      rw [List.getD_eq_getElem?_getD, hbef']
      rfl
    have e2 : X.path (X.path (k + 1)).owner = po := by
      show X.ws.getD (X.path (k + 1)).owner default = po
      rw [List.getD_eq_getElem?_getD, hpo]
      rfl
    subst e1 e2
    rw [Nat.add_sub_cancel]
    exact ⟨hd, Nat.succ_pos k, hpartsP, hoj, hhashO, hpartsO, hsibO⟩

/-- **The honest call of `pcs_path` at a tie `3 + d`**, path `j` after path `jp`, its runs at the
addresses `r`, the
split tables behind `tabs`. -/
def mergeM (X : Lvl) (A : Adr) (P : Pos) (j jp d : ℕ) (tabs : E) (r : ℕ → ℕ) : MergeV where
  d := d
  w := X.w
  cd := X.cd
  j := j
  o := (X.path j).owner
  rest := qw * X.w - X.hashed (X.path j).owner
  q := (X.path j).leafIndex
  qp := (X.path jp).leafIndex
  qo := (X.path (X.path j).owner).leafIndex
  leaf := ptr (P.leafE j)
  rc := ptr (A.recE j)
  prev := ptr (A.linksE + pcsRec * j)
  links := ptr A.linksE
  tabs := tabs
  cap := ptr A.capE
  flags := ptr A.flagsE
  wins := ptr (A.winsE j)
  pwins := ptr (A.winsE jp)
  owins := ptr (A.winsE (X.path j).owner)
  orun := ptr (P.runE (X.path j).owner (ppI X.w d))
  node := (X.path j).nodes.getD (qw * ppI X.w d + ppB d) default
  run := fun v ↦ ptr (r v)
  prun := ptr (r (ppI X.w d))

/-- The exponent tables' words hold the split tables. -/
theorem splitTabs_of_tabs {rd : Reader} {sqE : ℕ} (h : ReadsAt rd (ptr sqE) expTabAllWords) :
    SplitTabs rd (ptr sqE * gen ^ winTabAt) := by
  refine splitTabs_of_expSplitTab ((expTabAll_iff rd _).2 fun o ho ↦ ?_).2.2
  have := h o (by rw [length_expTabAllWords]; exact ho)
  simpa [expTabAllWords] using this

/-- A position's windows are held where their words lie in a layout the memory holds. -/
theorem winsHeld_of {e w cd q : ℕ} (h : SubRun L e (winsWords w cd q)) {rd : Reader}
    (hm : MemL rd L) : WinsHeld rd (ptr e) q w cd := fun i hi ↦ by
  have h1 := (h.loadAt hm (k := i) (by rw [length_winsWords]; omega) (e := e) (off := i) rfl).1
  rw [getElem_winsWords] at h1
  exact h1

theorem runsOfHashed_merge {n b : ℕ} (hb : b < qw) :
    runsOfHashed (qw * n + b) = if b = 0 then n else n + 1 := by
  unfold runsOfHashed
  rw [qw_eq] at hb ⊢
  split_ifs <;> omega

theorem lt_runsOfHashed {n b h : ℕ} (hl : qw * n + b < h) : n < runsOfHashed h := by
  unfold runsOfHashed
  rw [qw_eq] at hl ⊢
  omega

/-- The run a path keeps of the window where it stops, `b` levels in: the part's. -/
theorem runW_part (X : Lvl) {j n b : ℕ} (hh : X.hashed j = qw * n + b) (hb : b < qw) :
    X.runW j n = shakeRunW (pathWindow (X.path j).leafIndex n % 2 ^ b) b
      ((X.path j).nodes.getD (qw * n) default) ((X.path j).siblings.drop (qw * n)) := by
  have hno : ¬ qw * (n + 1) ≤ qw * n + b := by
    rw [Nat.mul_succ]
    omega
  rw [Lvl.runW, pathRunW, hh, ite_eq_right hno, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/-- **A sibling of a level a path hashes lies in the run of the level's window.** -/
theorem pathRun_sib {rd : Reader} {h q : ℕ} {nodes sibs : List Digest320} (hlen : sibs.length = h)
    {i b : ℕ} (hb : b < qw) (hl : qw * i + b < h) {run : E}
    (hrun : ReadsAt rd run (pathRunW h q nodes sibs i)) :
    ReadsAt rd (run * gen ^ (pcsBlk * b + pcsSib))
      (digestSib (sibs.getD (qw * i + b) default)) := by
  have hgl : qw * i + b < sibs.length := by
    rw [hlen]
    exact hl
  rw [List.getD_eq_getElem _ _ hgl]
  unfold pathRunW at hrun
  by_cases hw : qw * (i + 1) ≤ h
  · rw [ite_eq_left hw] at hrun
    have hl' : ((sibs.drop (qw * i)).take qw).length = qw :=
      length_windowSibs (by
        rw [hlen]
        rw [Nat.mul_succ] at hw
        exact hw)
    have hlt : b < ((sibs.drop (qw * i)).take qw).length := by
      rw [hl']
      exact hb
    have h1 := (runAt_shakeRunW hl' (by decide) hrun).2 b hlt
    have e : ((sibs.drop (qw * i)).take qw)[b]'hlt = sibs[qw * i + b] := by simp
    rw [e] at h1
    exact h1
  · rw [ite_eq_right hw] at hrun
    have hlt : b < (sibs.drop (qw * i)).length := by
      rw [List.length_drop]
      omega
    have hl' : (sibs.drop (qw * i)).length = h % qw := by
      rw [List.length_drop, hlen]
      obtain ⟨r, rfl⟩ : ∃ r, h = qw * i + r := ⟨h - qw * i, by omega⟩
      rw [Nat.mul_succ] at hw
      have hr : r < qw := by omega
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      omega
    have h6 : h % qw ≤ 6 :=
      le_of_lt (lt_of_lt_of_le (Nat.mod_lt h (by decide)) (by decide))
    have h1 := (runAt_shakeRunW hl' h6 hrun).2 b hlt
    have e : (sibs.drop (qw * i))[b]'hlt = sibs[qw * i + b] := by simp
    rw [e] at h1
    exact h1

/-- **The honest call's loads are held** on a memory that holds a layout holding what the path
reads, the record's run pointers `r` and the runs behind them. -/
theorem mergeLoads_held {capf : ℕ → ℕ → Digest320} {flag : ℕ → ℕ → Prop}
    (hwalk : WalkOk treeHash capf flag (qw * X.w) (qw * X.w + X.cd) X.ws) {j jp : ℕ}
    (hjp : j = jp + 1) (hj : j < X.ws.length) {d : ℕ} (htie : (X.path j).tie = .level d)
    (hL : PathIn L X A P j) {tabs : E} (htabs : tabs = ptr A.sqE * gen ^ winTabAt) {rd : Reader}
    (hm : MemL rd L) {r : ℕ → ℕ}
    (hDem : MemL rd [(A.recE j, (List.range (X.runs j)).map fun v ↦ ptr (r v))])
    (hR : ∀ v < X.runs j, ReadsAt rd (ptr (r v)) (X.runW j v)) :
    LoadsHeld rd (ppMergeLoads (mergeM X A P j jp d tabs r)) := by
  subst hjp
  obtain ⟨hd, -, hpartsP, hoj, hhashO, hpartsO, hsibO⟩ := mergeTie hwalk hj htie
  rw [Nat.add_sub_cancel] at hpartsP
  have hok := hwalk (jp + 1) (X.path (jp + 1)) (X.path_get hj)
  have hjpl : jp < X.ws.length := by omega
  have hol : (X.path (jp + 1)).owner < X.ws.length := by omega
  have hokP := hwalk jp (X.path jp) (X.path_get hjpl)
  have hokO := hwalk _ (X.path (X.path (jp + 1)).owner) (X.path_get hol)
  obtain ⟨hlev, -, hbq, -⟩ := tieLevel' hd
  obtain ⟨-, -, e3, -⟩ := rec_layout
  have hTl : ∀ B : Pos, ∀ m, (X.recTail A B m).length = 4 := fun _ _ ↦ rfl
  have hh : X.hashed (jp + 1) = qw * ppI X.w d + ppB d := by
    rw [Lvl.hashed, htie]
    exact hlev.symm
  have hh' : (X.path (jp + 1)).tie.hashed (qw * X.w) = qw * ppI X.w d + ppB d := hh
  have hslen : (X.path (jp + 1)).siblings.length = qw * ppI X.w d + ppB d :=
    hok.siblings.trans hh'
  have hlO : qw * ppI X.w d + ppB d < X.hashed (X.path (jp + 1)).owner := by
    rw [hlev]
    exact hhashO
  have hruns : X.runs (jp + 1) = if ppB d = 0 then ppI X.w d else ppI X.w d + 1 := by
    rw [Lvl.runs, hh]
    exact runsOfHashed_merge hbq
  have hnO : ppI X.w d < X.runs (X.path (jp + 1)).owner := lt_runsOfHashed hlO
  have tj := hL.tail (jp + 1) le_rfl
  have tp := hL.tail jp (Nat.le_succ jp)
  have tO := hL.tail (X.path (jp + 1)).owner (Nat.le_of_lt hoj)
  -- the record's run pointers
  have hptr : ∀ v < X.runs (jp + 1), LoadHolds rd (ptr (A.recE (jp + 1))) v (ptr (r v)) :=
    fun v hv ↦ by
      have hdm : SubRun [(A.recE (jp + 1), (List.range (X.runs (jp + 1))).map fun v ↦ ptr (r v))]
          (A.recE (jp + 1)) ((List.range (X.runs (jp + 1))).map fun v ↦ ptr (r v)) :=
        SubRun.of_mem (List.mem_singleton_self _)
      have hlen : v < ((List.range (X.runs (jp + 1))).map fun v ↦ ptr (r v)).length := by
        simpa using hv
      have h1 := (hdm.loadAt hDem (k := v) hlen (e := A.recE (jp + 1)) (off := v) rfl).1
      have e : ((List.range (X.runs (jp + 1))).map fun v ↦ ptr (r v))[v] = ptr (r v) := by simp
      rw [e] at h1
      exact h1
  -- the walked windows' runs and the node above them
  have hrunsW : ∀ v < ppI X.w d, ReadsAt rd (ptr (r v))
      (shakeRunW (pathWindow (X.path (jp + 1)).leafIndex v) qw
        ((X.path (jp + 1)).nodes.getD (qw * v) default)
        (((X.path (jp + 1)).siblings.drop (qw * v)).take qw)) := fun v hv ↦ by
    have h1 := hR v (by rw [hruns]; split_ifs <;> omega)
    rw [runW_win X (by
      have h2 : qw * (v + 1) ≤ qw * ppI X.w d := Nat.mul_le_mul_left qw hv
      omega)] at h1
    exact h1
  have hleafN : NodeAt rd (ptr (P.leafE (jp + 1))) ((X.path (jp + 1)).nodes.getD 0 default) :=
    (hL.leaf (jp + 1) le_rfl).reads hm
  obtain ⟨htop, -⟩ := ownWalk hok (n := ppI X.w d) (by omega) hleafN
    (run := fun v ↦ ptr (r v)) hrunsW
  -- the part's run
  have hprunW : ppB d ≠ 0 → ReadsAt rd (ptr (r (ppI X.w d)))
      (shakeRunW (pathWindow (X.path (jp + 1)).leafIndex (ppI X.w d) % 2 ^ ppB d) (ppB d)
        ((X.path (jp + 1)).nodes.getD (qw * ppI X.w d) default)
        ((X.path (jp + 1)).siblings.drop (qw * ppI X.w d))) := fun hb ↦ by
    have h1 := hR (ppI X.w d) (by rw [hruns, ite_eq_right hb]; omega)
    rw [runW_part X hh hbq] at h1
    exact h1
  -- the path's node at the parting level, behind its pointer
  have hnode : ∀ t < 3, LoadHolds rd
      (if ppB d = 0 then (if ppI X.w d = 0 then ptr (P.leafE (jp + 1))
        else ptr (r (ppI X.w d - 1))) else ptr (r (ppI X.w d)))
      (ppNodeOff d X.w + t)
      ((digestOdd ((X.path (jp + 1)).nodes.getD (qw * ppI X.w d + ppB d) default)).getD t 0) :=
    fun t ht ↦ by
      unfold ppNodeOff
      by_cases hb : ppB d = 0
      · have hN := htop (ppI X.w d) le_rfl
        rw [ite_eq_left hb, ite_eq_left hb, hb, Nat.add_zero]
        unfold pwTopOff
        by_cases hi0 : ppI X.w d = 0
        · rw [ite_eq_left hi0] at hN
          rw [ite_eq_left hi0, ite_eq_left hi0, Nat.zero_add]
          exact hN.load ht
        · rw [ite_eq_right hi0] at hN
          rw [ite_eq_right hi0, ite_eq_right hi0]
          exact hN.load_add ht
      · rw [ite_eq_right hb, ite_eq_right hb]
        exact (partRun_node hok hbq hslen (hprunW hb)).load_add ht
  -- the owner's record, its run of the parting window and its sibling there
  have hrestO : LoadHolds rd (pathRecPtr (ptr A.linksE) (X.path (jp + 1)).owner) recRest
      (gen ^ (qw * X.w - X.hashed (X.path (jp + 1)).owner)) := by
    have h1 := (tO.loadAt hm (k := 3) (by rw [hTl]; omega)
      (e := A.linksE + pcsRec * ((X.path (jp + 1)).owner + 1)) (off := recRest)
      (by rw [Adr.recE]; omega)).1
    rw [VerifySub.ptr_add] at h1
    exact h1
  have howinsL : LoadHolds rd (pathRecPtr (ptr A.linksE) (X.path (jp + 1)).owner) recWins
      (ptr (A.winsE (X.path (jp + 1)).owner)) := by
    have h1 := (tO.loadAt hm (k := 0) (by rw [hTl]; omega)
      (e := A.linksE + pcsRec * ((X.path (jp + 1)).owner + 1)) (off := recWins) rfl).1
    rw [VerifySub.ptr_add] at h1
    exact h1
  have horun : LoadHolds rd (pathRecPtr (ptr A.linksE) (X.path (jp + 1)).owner) (ppI X.w d)
      (ptr (P.runE (X.path (jp + 1)).owner (ppI X.w d))) := by
    have h1 := ((hL.ptrs _ hoj (ppI X.w d) hnO).loadAt hm (k := 0) (by simp)
      (e := A.linksE + pcsRec * ((X.path (jp + 1)).owner + 1)) (off := ppI X.w d) rfl).1
    rw [VerifySub.ptr_add] at h1
    exact h1
  have hsib : ReadsAt rd
      (ptr (P.runE (X.path (jp + 1)).owner (ppI X.w d)) * gen ^ (pcsBlk * ppB d + pcsSib))
      (digestSib ((X.path (jp + 1)).nodes.getD (qw * ppI X.w d + ppB d) default)) := by
    have h1 := pathRun_sib hokO.siblings hbq hlO ((hL.runs _ hoj (ppI X.w d) hnO).reads hm)
    rw [hlev, hsibO, ← hlev] at h1
    exact h1
  have hrestL : LoadHolds rd (ptr (A.recE (jp + 1))) recRest (gen ^ (d + 1)) := by
    have h1 := (tj.loadAt hm (k := 3) (by rw [hTl]; omega) (e := A.recE (jp + 1))
      (off := recRest) (by omega)).1
    have e : (X.recTail A P (jp + 1))[3]'(by rw [hTl]; omega) = gen ^ (d + 1) := by
      show gen ^ (qw * X.w - X.hashed (jp + 1)) = _
      rw [hh, hlev]
      exact congrArg (gen ^ ·) (by omega)
    rw [e] at h1
    exact h1
  have hT : SplitTabs rd tabs := by
    rw [htabs]
    exact splitTabs_of_tabs ((SubRun.of_mem hL.tabs).reads hm)
  exact ppMergeLoads_held (M := mergeM X A P (jp + 1) jp d tabs r) hd hok.lt hokP.lt hokO.lt
    hpartsP hpartsO hT
    (tj.loadAt hm (k := 0) (by rw [hTl]; omega) (e := A.recE (jp + 1)) (off := recWins) rfl).1
    (winsHeld_of (hL.wins (jp + 1) le_rfl) hm)
    (tp.loadAt hm (k := 0) (by rw [hTl]; omega) (e := A.linksE + pcsRec * (jp + 1))
      (off := recWins) rfl).1
    (winsHeld_of (hL.wins jp (Nat.le_succ jp)) hm) hrestO howinsL
    (winsHeld_of (hL.wins _ (Nat.le_of_lt hoj)) hm)
    (fun v (hv : v < ppI X.w d) ↦ hptr v (by rw [hruns]; split_ifs <;> omega))
    (fun (hb : ppB d ≠ 0) ↦ hptr (ppI X.w d) (by rw [hruns, ite_eq_right hb]; omega)) horun hnode
    hsib
    hrestL

/-! ## Loads and regions -/

/-- **Loads held on every memory that holds a layout read the layout's region.** -/
theorem loads_in_region {Lall : Main.Layout} {loads : Loads}
    (h : ∀ rd : Reader, MemL rd Lall → LoadsHeld rd loads) {rd : Reader} (hm : MemL rd Lall) :
    ∀ x ∈ loads, ∃ i, x.1.limb 0 * addressOfIndex x.2.1 = addressOfIndex i ∧ RegionL Lall i := by
  classical
  intro x hx
  obtain ⟨rd0, hrd0⟩ : ∃ rd0 : Reader, rd0 = fun a ↦
      if ∃ i, a = addressOfIndex i ∧ RegionL Lall i then rd a else none := ⟨_, rfl⟩
  have hm0 : MemL rd0 Lall := fun q hq k hk ↦ by
    have h1 := hm q hq k hk
    have hc : ∃ i, (ofK (addressOfIndex q.1)).limb 0 * addressOfIndex k = addressOfIndex i ∧
        RegionL Lall i :=
      ⟨q.1 + k, Main.addr_ofK q.1 k, q, hq, Nat.le_add_right _ _, by omega⟩
    refine ⟨h1.1, ?_⟩
    rw [hrd0]
    exact (ite_eq_left hc).trans h1.2
  have h2 := (h rd0 hm0 x hx).2
  by_contra hne
  have h3 : rd0 (x.1.limb 0 * addressOfIndex x.2.1) = none := by
    rw [hrd0]
    exact ite_eq_right hne
  rw [h3] at h2
  cases h2

/-! ## The pops -/

/-- **The merge's callees' pops, in a row, are the path's siblings'**: the whole windows', the
part's, and none of `pcs_same_digest`. -/
theorem flatten_merge_pops {PKf : ℕ → List Pop} {sibs : List Digest320} {n b nr : ℕ}
    (hlen : sibs.length = qw * n + b) (hnr : nr = if b = 0 then n else n + 1)
    (hw : ∀ v < n, PKf v = shakePops ((sibs.drop (qw * v)).take qw))
    (hp : b ≠ 0 → PKf n = shakePops (sibs.drop (qw * n))) (hs : PKf nr = []) :
    ((List.range (nr + 1)).map PKf).flatten = shakePops sibs := by
  have e0 : ((List.range n).map PKf).flatten = shakePops (sibs.take (qw * n)) := by
    rw [← shakePops_windows]
    exact congrArg List.flatten (List.map_congr_left fun v hv ↦ hw v (List.mem_range.mp hv))
  rw [List.range_succ, List.map_append, List.flatten_append]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, hs]
  by_cases hb : b = 0
  · rw [ite_eq_left hb] at hnr
    rw [hnr, e0, List.take_of_length_le (by rw [hlen]; omega)]
  · rw [ite_eq_right hb] at hnr
    rw [hnr, List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rw [e0, hp hb]
    unfold shakePops
    rw [← List.map_append, List.take_append_drop]

end
end LeanVM.Guest.B1.Pcs
