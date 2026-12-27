/-
  LeanVM.Guest.CoreMode.Fam.LeanPcsLevelTree

  The entry set of `lean_pcs_tree` (`leanPcsTreeSem`) on a path of a level's body or of `lean_pcs_final`'s, from
  the windows' cells `level_positions` leaves behind the queries' pointers.
-/

module

public meta import LeanVM.Guest.CoreRef
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.CoreMode.Core
public import LeanVM.Guest.CoreMode.Fam.LeanPcsRecDefs
public import LeanVM.Guest.CoreMode.Fam.LeanPcsWindowsRuns
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_open.Line
public import LeanVM.Guest.CoreMode.Fn.lean_pcs_shape.Site
public import LeanVM.Guest.CoreMode.Fam.FamDefs
public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.B1.LeanPcs.LevelBody
public import LeanVM.Guest.B1.LeanPcs.Final
public import LeanVM.Guest.B1.LeanPcs.Shape
import LeanVM.Guest.CoreMode.Fam.LeanPcsLevelSem
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.Fn.lean_pcs_path.Sem
import LeanVM.Guest.B1.LeanPcs.LevelParts
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Core.Value.Bits

/-!
# `lean_pcs_level` and `lean_pcs_final`: what `lean_pcs_tree` reads is written before its call

`lean_pcs_tree` at `wsel = g^(w - 1)` and `n_g = g^n` needs the cells `0 .. w` behind the windows pointer
of each of the level's `n` queries (`leanPcsTreeSem`, `QWin`). A level and the final level call it after
`level_positions`' arm of the level's pair, which decodes `192 / depth` positions a squeeze and
leaves, behind each one's pointer, its `(depth - cap) / QW` windows and its cap leaf's index.

* `treeScan`: what the kernel reads off a body: the tree's call and its arguments, the positions'
  dispatch before it, the loads of the pair, the queries' count, the windows' and the squeezes', and
  the squeezes' count passed on.
* `tree_pre`: on a returning path of such a body, at a level's shape, the tree's entry set is in the
  windows' cells of the positions' arm of the level's pair. The pair's depths are the level's and
  its windows fill them (`B1.LeanPcs.levelTables`), so the arm leaves each cell the tree's `w` asks.
-/

namespace LeanVM.Guest.CoreMode.Own.lean_pcs_level

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.B1.LeanPcs LeanVM.Guest.EndExec LeanPcs
open LeanVM.Guest.CoreMode.Own.lean_pcs_open
    (vsB isCall isDisp before vsB_sound isCall_sound isDisp_sound mem_of_any)
open LeanVM.Guest.CoreMode.Own.opening_queries (prefix_of_mem)
open LeanVM.Guest.CoreMode.Own.lean_pcs_path (dispatch_idx_walk)
open LeanVM.Core.Value (gen_pow_eq_ofK)
open LeanVM.Protocol.Verifier (gen)

@[expose] public section

/-- The values of a body that calls the tree, as `treeScan` reads them: the shape, the point's
buffer and the tables; the pair, the queries' count and the windows' selector; the queries' buffer,
the cap's selector, the squeezes' count and the stored one; the positions' first word, their sponge
and the pointer they return; the tree's root. -/
structure TreeVals where
  ls : ℕ
  pt : ℕ
  tabs : ℕ
  pair : ℕ
  nq : ℕ
  wsel : ℕ
  queries : ℕ
  capsel : ℕ
  sqzG : ℕ
  stored : ℕ
  word0 : ℕ
  fs : ℕ
  pos : ℕ
  root : List ℕ

/-- The tree's arguments. -/
def TreeVals.args (v : TreeVals) : List ℕ := [v.queries, v.pt, v.tabs, v.nq, v.capsel, v.wsel]

/-- **What the kernel reads off a body that calls the tree `tree`**, at the values `v`: its call,
on the queries, the point, the tables, the queries' count, the cap's selector and the windows'
selector, the statements before it free of `ret` and of another call of the tree, and its only one;
before it the positions' dispatch on the pair, over the queries and the squeezes' count; the loads
from the shape of the pair, the queries' count, the windows' selector and the squeezes less two;
and the squeezes' count, the stored one times `g^2`. -/
noncomputable def treeScan (body : List Stmt) (tree : FnId) (v : TreeVals) : Bool :=
  body.any (lean_pcs_open.isCall tree v.args v.root) &&
  (before (lean_pcs_open.isCall tree v.args v.root) body).all Memory.Stmt.noRet &&
  Res.sitesB (fun f _ _ ↦ f != tree) (before (lean_pcs_open.isCall tree v.args v.root) body) &&
  Res.sitesB (fun f args _ ↦ f != tree || vsB args v.args) body &&
  (before (lean_pcs_open.isCall tree v.args v.root) body).any
    (isDisp v.pair positionsArms [v.word0, v.fs, v.queries, v.tabs, v.sqzG] [v.pos]) &&
  loadIs (Res.topAtoms body) (.n v.pair) (.n v.ls) lsPair &&
  loadIs (Res.topAtoms body) (.n v.nq) (.n v.ls) lsQ &&
  loadIs (Res.topAtoms body) (.n v.wsel) (.n v.ls) lsW &&
  loadIs (Res.topAtoms body) (.n v.stored) (.n v.ls) lsSqz &&
  prodIs (Res.topAtoms body) (.n v.sqzG) (.n v.stored) (.n v.stored) 0 2

/-- `lean_pcs_level`'s values. -/
def levelTreeVals : TreeVals where
  ls := LevelV.ls
  pt := LevelV.pt
  tabs := LevelV.tabs
  pair := LevelV.pair
  nq := LevelV.nq
  wsel := LevelV.wsel
  queries := LevelV.queries
  capsel := LevelV.capsel
  sqzG := LevelV.sqzG
  stored := LevelV.stored
  word0 := LevelV.word0
  fs := LevelV.q2
  pos := LevelV.p3
  root := [LevelV.r0, LevelV.r1, LevelV.r2]

/-- `lean_pcs_final`'s values. -/
def finalTreeVals : TreeVals where
  ls := FinalV.ls
  pt := FinalV.pt
  tabs := FinalV.tabs
  pair := FinalV.pair
  nq := FinalV.nq
  wsel := FinalV.wsel
  queries := FinalV.queries
  capsel := FinalV.capsel
  sqzG := FinalV.sqzG
  stored := FinalV.stored
  word0 := FinalV.word0
  fs := FinalV.p2
  pos := FinalV.p3
  root := [FinalV.r0, FinalV.r1, FinalV.r2]

end

public section

variable {σ : Val}

/-! ## The path before the tree's call -/

/-- **A returning path at a call**: the statements before the first one `p` accepts, each free of
`ret`, fall through, then come the call's event and the rest's. -/
theorem walk_before_call {p : Stmt → Bool} {g : FnId} {args rets : List V}
    (hp : ∀ s, p s = true → s = .call g args rets) :
    ∀ {body : List Stmt} {es : List Ev} {vs : List V}, body.any p = true →
      (before p body).all Memory.Stmt.noRet = true → walk σ body = .ret es vs →
      ∃ esP esR, walk σ (before p body) = .fall esP ∧ es = esP ++ (Ev.call g args rets :: esR)
  | [], _, _, h, _, _ => by simp at h
  | s :: ss, es, vs, hany, hnr, hw => by
    cases hs : p s with
    | true =>
      obtain rfl := hp s hs
      have hb : before p (.call g args rets :: ss) = [] := by simp [before, hs]
      obtain ⟨es1, es2, h1, -, rfl⟩ := Res.walk_cons_noRet (s := .call g args rets) rfl hw
      rw [walk1_straight σ _ rfl, Out.fall.injEq] at h1
      subst h1
      exact ⟨[], es2, by rw [hb]; rfl, rfl⟩
    | false =>
      have hb : before p (s :: ss) = s :: before p ss := by simp [before, hs]
      rw [hb, List.all_cons, Bool.and_eq_true] at hnr
      rw [List.any_cons, hs, Bool.false_or] at hany
      obtain ⟨es1, es2, h1, h2, rfl⟩ := Res.walk_cons_noRet hnr.1 hw
      obtain ⟨esP, esR, hP, rfl⟩ := walk_before_call hp hany hnr.2 h2
      refine ⟨es1 ++ esP, esR, ?_, by rw [List.append_assoc]⟩
      rw [hb, walk, h1, hP]
      rfl

/-- **The tree's entry set on a path of a body that calls it** (`treeScan`), at the shape of level
`l` of `2^n` words: each of its cells is in the windows' cells of the positions' arm of a pair `p`,
called before the tree, with the windows of the pair's depths. `G` is what a caller takes the arm's
cells to. -/
theorem tree_pre {rd : Reader} {body : List Stmt} {tree : FnId} {v : TreeVals}
    (hscan : treeScan body tree v = true) {pre es : List Ev}
    {args rets vs : List V}
    (hw : walk σ body = .ret (pre ++ Ev.call tree args rets :: es) vs)
    (hh : ∀ e ∈ pre ++ Ev.call tree args rets :: es, e.Holds rd σ)
    {n l : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hl : l < levelCount n)
    (hsh : LevelShapeAt rd (σ (.n v.ls)) n l)
    {G : K → Prop}
    (hpos : ∀ p < leanPcsPairs, ∀ dargs drets,
      Ev.call (specId levelPositionsS [pairDepth p, pairCap p]) dargs drets ∈ pre → ∀ y,
      windowsPost (192 / pairDepth p) ((pairDepth p - pairCap p) / qw) rd
          ((dargs ++ drets).map σ) y → G y)
    {y : K} (hy : leanPcsTreeSem.pre rd (args.map σ) y) : G y := by
  unfold treeScan at hscan
  simp only [Bool.and_eq_true] at hscan
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hany, hnr⟩, hsP⟩, hsA⟩, hdp⟩, l10⟩, l11⟩, l12⟩, lst⟩, psq⟩ := hscan
  have hat := atoms_hold hw hh
  -- the call's arguments, and the events before it
  have hsite :=
      Res.calls_sites hsA hw _ (mem_calls_of_call (List.mem_append_right pre List.mem_cons_self))
  simp only [bne_self_eq_false, Bool.false_or] at hsite
  obtain rfl := vsB_sound hsite
  obtain ⟨esP, esR, hP, hes⟩ := walk_before_call (fun _ ↦ isCall_sound) hany hnr hw
  have hnot : Ev.call tree (v.args.map V.n) rets ∉ esP := fun he ↦ by
    have h := Res.walk_sites _ hsP _ (by rw [hP]; exact mem_calls_of_call he)
    simp at h
  obtain ⟨hpre, -⟩ := prefix_of_mem hes hnot
  -- the positions' arm
  obtain ⟨a, ha, hx, hev⟩ := dispatch_idx_walk hP (mem_of_any (fun _ ↦ isDisp_sound) hdp)
  have ha' : a < leanPcsPairs := by simpa [positionsArms] using ha
  have hfa : positionsArms[a] = specId levelPositionsS [pairDepth a, pairCap a] := by
    simp [positionsArms]
  have hev' := call_congr hfa (hpre _ hev)
  -- the level's numbers
  have hrow := levelTables h16 h32 hl
  have hQlt := hrow.queries_lt
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hPC := hrow.pairCap_eq
  have hW1 := hrow.windows_pos
  have hW4 := hrow.windows_le
  have hWD := hrow.depth_eq
  have hQ9 : levelQueries n l < 2 ^ 9 := hQlt
  have hW4' : levelWindows n l ≤ 4 := hW4
  obtain ⟨sQ, -, -, sSqz, -, sPair, sW, -, -⟩ := hsh
  have e10 : σ (.n v.pair) = gen ^ levelPair n l := loadHolds_unique (loadIs_sound l10 hat) sPair
  have e11 : σ (.n v.nq) = gen ^ levelQueries n l := loadHolds_unique (loadIs_sound l11 hat) sQ
  have e12 : σ (.n v.wsel) = gen ^ (levelWindows n l - 1) :=
    loadHolds_unique (loadIs_sound l12 hat) sW
  have est : σ (.n v.stored) = gen ^ (levelSqueezes n l - 2) :=
    loadHolds_unique (loadIs_sound lst hat) sSqz
  have hSq2 := levelSqueezes_two h16 h32 hl
  have esq : σ (.n v.sqzG) = gen ^ levelSqueezes n l := by
    rw [prodIs_sound psq hat, est, pow_zero, mul_one, ← pow_add, Nat.sub_add_cancel hSq2]
  have hap : a = levelPair n l := exp_inj (lt_trans ha' (by decide)) (lt_trans hPlt (by decide))
    ((gen_pow_eq_ofK a).trans (hx.symm.trans e10))
  have hdP : pairDepth a = levelDepth n l := by rw [hap]; exact hPD
  have hcP : pairCap a = levelCapDepth n l := by rw [hap]; exact hPC
  have hwin : (pairDepth a - pairCap a) / qw = levelWindows n l := by
    rw [hdP, hcP, ← hWD, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by decide)]
  have hP1 : 1 ≤ 192 / levelDepth n l := by rw [← hdP]; exact pairDepth_pos ha'
  have hle : levelQueries n l ≤ 192 / levelDepth n l * levelSqueezes n l := by
    have h3 := Nat.lt_mul_div_succ (levelQueries n l + 192 / levelDepth n l - 1)
      (show 0 < 192 / levelDepth n l from hP1)
    rw [Nat.mul_add_one] at h3
    unfold levelSqueezes
    generalize 192 / levelDepth n l = P at h3 hP1 ⊢
    generalize P * ((levelQueries n l + P - 1) / P) = X at h3 ⊢
    omega
  -- the tree's counts are the level's
  obtain ⟨w, nq, hw1, hw4, hnq32, h5, h3, hq⟩ := hy
  have h5' : σ (.n v.wsel) = gen ^ (w - 1) := h5
  have h3' : σ (.n v.nq) = gen ^ nq := h3
  have hq' : QWin w rd (σ (.n v.queries)) nq y := hq
  obtain rfl : nq = levelQueries n l := exp_inj hnq32 (by omega) (h3'.symm.trans e11)
  have hw' : w - 1 = levelWindows n l - 1 := exp_inj (by omega) (by omega) (h5'.symm.trans e12)
  obtain rfl : w = levelWindows n l := by omega
  refine hpos a ha' _ _ hev' _ ⟨levelSqueezes n l, ?_, esq, ?_⟩
  · have h1 : levelSqueezes n l ≤ levelQueries n l + 192 / levelDepth n l - 1 := Nat.div_le_self _ _
    have h2 : 192 / levelDepth n l ≤ 192 := Nat.div_le_self _ _
    omega
  · rw [hwin, hdP]
    obtain ⟨j, hj, hrest⟩ := hq'
    exact ⟨j, lt_of_lt_of_le hj hle, hrest⟩

/-- **What the kernel reads off both levels' bodies** (`treeScan`). -/
theorem level_scans :
    levelTable.all (fun e ↦ treeScan (levelBody e.2.1 e.2.2.2) e.2.2.2 levelTreeVals) = true := by
  decide +kernel

/-- **What the kernel reads off `lean_pcs_final`'s body** (`treeScan`). -/
theorem final_scan : treeScan finalBody fn_idx% «lean_pcs_tree__L0_L5» finalTreeVals = true := by
  decide +kernel

end

end LeanVM.Guest.CoreMode.Own.lean_pcs_level
