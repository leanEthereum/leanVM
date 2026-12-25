/-
  LeanVM.Guest.CoreMode.Fam.PcsLevelSem

  The return set of `pcs_level` (`levelPost`), from its callees' on a returning path.
-/

module

public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
public import LeanVM.Guest.B1.Pcs.LevelBody
public import LeanVM.Core.Memory.Eval
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.Fn.pcs_path.Sem
import LeanVM.Guest.B1.Pcs.LevelParts
import LeanVM.Guest.B1.Pcs.Shape
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Core.Value.Bits
import LeanVM.Core.StmtsAppend
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«pcs_level__L»

/-!
# `pcs_level`: the cells it leaves written

A level's body (`B1.Pcs.levelBody`) is a flat block of atoms, calls and dispatches, then a return.
Every cell of its return set is written by a callee, so the theorem takes, for each callee, that a
call event of it among the path's events gives the callee's set at the call's words in a set `G`,
and concludes `G`. A caller instantiates `G` with what `SemF.ret` asks, each hypothesis by the
callee's static run or by its semantic contract.

* `level_ret`: `levelPost folds` of `levelBody folds tree`, at a valuation whose path's events hold,
  on a level's shape (`LevelShapeAt`) before the final one. The positions are `level_positions`' at
  the pair's arm, as many as the squeezes give (`sqCount`); the folds are the tree's; the
  out-of-domain point is `squeeze_point_from`'s at the `musel` arm; the challenges are the fold
  rounds'.
* `levelRows_ok`: the kernel's check that the bodies are such blocks.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_level

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
    LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Guest.B1.Pcs
open LeanVM.Guest.B1.Whir (osParams sqCount queryGrind)
open LeanVM.Guest.CoreMode.Own.opening_queries (walk_flatC_ret atom_mem_walk callS_mem_walk)
open LeanVM.Guest.CoreMode.Own.pcs_path (dispatch_idx_walk)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs

@[expose] public section

/-- A level's values the return set names, in each specialisation: its parameters, the words it
loads from its shape and its record, `g^folds`, and the squeezes' count `vSqzG`. -/
abbrev vLv : V := .n (valf% «pcs_level» "lv")
abbrev vLs : V := .n (valf% «pcs_level» "ls")
abbrev vPt : V := .n (valf% «pcs_level» "pt")
abbrev vTabs : V := .n (valf% «pcs_level» "tabs")
abbrev vStored : V := .n (valf% «pcs_level» "stored")
abbrev vMusel : V := .n (valf% «pcs_level» "musel")
abbrev vPair : V := .n (valf% «pcs_level» "pair")
abbrev vNg : V := .n (valf% «pcs_level» "n_g")
abbrev vOod : V := .n (valf% «pcs_level» "ood")
abbrev vQueries : V := .n (valf% «pcs_level» "queries")
abbrev vFoldsG : V := .n (valf% «pcs_level» "folds_g")
abbrev vSqzG0 : V := .n (valf% «pcs_level» "fs0@3~2")
abbrev vSqzG : V := .n (valf% «pcs_level» "fs0@3~3")

/-- A statement of a flat block with calls: an atom, a call, a dispatch, or a `match` of atom arms.
-/
def flatCb : Stmt → Bool
  | .atom _ => true
  | .call _ _ _ => true
  | .dispatch _ _ _ _ => true
  | .match_ _ arms => arms.all fun a ↦ a.all fun s ↦ match s with
    | .atom _ => true
    | _ => false
  | _ => false

/-- A block ends with `ret []`. -/
def endsRet (ss : List Stmt) : Bool :=
  match ss.getLast? with
  | some (.ret []) => true
  | _ => false

/-- A row of `levelTable`: its body is a flat block with calls then `ret []`, of fewer than `64`
fold rounds. -/
def levelRowOk (e : ℕ × ℕ × FnId × FnId) : Bool :=
  (levelBody e.2.1 e.2.2.2).dropLast.all flatCb && endsRet
      (levelBody e.2.1 e.2.2.2) && Nat.blt e.2.1 64

end

public section

variable {σ : Val}

/-! ## Flat blocks -/

theorem flatC_of_all {ss : List Stmt} (h : ss.all flatCb = true) : FlatC ss := fun s hs ↦ by
  have hb := List.all_eq_true.mp h s hs
  cases s with
  | atom a => exact .inl ⟨a, rfl⟩
  | match_ x arms =>
    refine .inr (.inl ⟨x, arms, rfl, fun arm ha t ht ↦ ?_⟩)
    have ht' := List.all_eq_true.mp (List.all_eq_true.mp hb arm ha) t ht
    cases t <;> first | exact ⟨_, rfl⟩ | cases ht'
  | call f a r => exact .inr (.inr (.inl ⟨f, a, r, rfl⟩))
  | dispatch x fs a r => exact .inr (.inr (.inr ⟨x, fs, a, r, rfl⟩))
  | ite c z nz => cases hb
  | callIf c f a => cases hb
  | ret vs => cases hb

theorem of_endsRet {ss : List Stmt} (h : endsRet ss = true) : ss = ss.dropLast ++ [.ret []] := by
  unfold endsRet at h
  split at h
  · rename_i heq
    exact (List.dropLast_append_getLast? _ (Option.mem_def.mpr heq)).symm
  · cases h

/-- **Both levels' bodies are flat blocks with calls, then `ret []`.** -/
theorem levelRows_ok : levelTable.all levelRowOk = true := by decide +kernel

/-- **A path returning after a flat block**: it falls through the block, and returns the block's
return. -/
theorem ret_split {A : List Stmt} (hF : FlatC A) {rv vs : List V} {es : List Ev}
    (h : walk σ (A ++ [.ret rv]) = .ret es vs) : walk σ A = .fall es ∧ vs = rv := by
  obtain ⟨esA, esB, h1, h2, rfl⟩ := walk_flatC_ret hF h
  simp only [walk, walk1, Out.seq, Out.ret.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  rw [List.append_nil]
  exact ⟨h1, rfl⟩

/-- A call event of a callee is one of an equal callee. -/
theorem call_congr {es : List Ev} {f g : FnId} {args rets : List V} (h : f = g)
    (he : Ev.call f args rets ∈ es) : Ev.call g args rets ∈ es := h ▸ he

/-- A parameter's word among the parameters' and the returned words. -/
theorem getD_params (σ : Val) (n : ℕ) (rest : List E) (k : ℕ) (hk : k < n) :
    ((osParams n).map σ ++ rest).getD k 0 = σ (.n k) := by
  have hl : k < ((osParams n).map σ).length := by simp [osParams, hk]
  have hl' : k < ((osParams n).map σ ++ rest).length := by rw [List.length_append]; omega
  rw [List.getD_eq_getElem _ 0 hl', List.getElem_append_left hl]
  simp [osParams]

/-! ## The sets, by their cells -/

theorem foldRoundsPost_intro {rd : Reader} {ws : List E} {r j : ℕ} (hr : r < 2 ^ 32)
    (h5 : ws.getD 5 0 = gen ^ r) (hj : j < r) :
    foldRoundsPost rd ws ((ws.getD 3 0).limb 0 * addressOfIndex j) :=
  Exists.intro r ⟨hr, h5, Exists.intro j ⟨hj, rfl⟩⟩

theorem pointPost_intro {slot n : ℕ} {rd : Reader} {ws : List E} {j : ℕ} (hj : j < n) :
    pointPost slot n rd ws ((ws.getD slot 0).limb 0 * addressOfIndex j) :=
  Exists.intro j ⟨hj, rfl⟩

theorem positionsPost_intro {per : ℕ} {rd : Reader} {ws : List E} {s j : ℕ} (hs : s < 2 ^ 32)
    (h4 : ws.getD 4 0 = gen ^ s) (hj : j < per * s) :
    positionsPost per rd ws ((ws.getD 2 0).limb 0 * addressOfIndex j) :=
  Exists.intro s ⟨hs, h4, Exists.intro j ⟨hj, rfl⟩⟩

/-- A level's return set without its challenges is its return set with any number of them. -/
theorem levelPost_zero {rd : Reader} {ws : List E} {y : K} (folds : ℕ) (h : levelPost 0 rd ws y) :
    levelPost folds rd ws y := by
  rw [levelPost] at h ⊢
  rcases h with h | ⟨j, hj, -⟩
  · exact .inl h
  · exact absurd hj (Nat.not_lt_zero j)

/-! ## A level before the final one -/

theorem mem_head {folds : ℕ} {tree : FnId} {s : Stmt} (h : s ∈ levelHead folds) :
    s ∈ levelBody folds tree := by
  simp only [levelBody, List.mem_append]
  tauto

theorem mem_mid {folds : ℕ} {tree : FnId} {s : Stmt} (h : s ∈ levelMid) :
    s ∈ levelBody folds tree := by
  simp only [levelBody, List.mem_append]
  tauto

theorem mem_tail {folds : ℕ} {tree : FnId} {s : Stmt} (h : s ∈ levelTail tree 185) :
    s ∈ levelBody folds tree := by
  simp only [levelBody, List.mem_append]
  tauto

/-- **A level's return set**, on a returning path of `levelBody folds tree` whose events hold, at a
level's shape before the final one: where a call event of a fold arm gives `foldRoundsPost` in `G`,
one of the out-of-domain point's arm `m` gives `pointPost 2 (m + PCS_LEVEL_MU_MIN)`, one of the positions'
arm `p` gives `positionsPost (192 / pairDepth p)`, and one of the tree gives the folds of as many
queries as its fourth word says. `A` is the body but its return. -/
theorem level_ret {rd : Reader} {G : K → Prop} {folds : ℕ} {tree : FnId} {A : List Stmt}
    (hsplit : levelBody folds tree = A ++ [.ret []]) (hF : FlatC A) (hf64 : folds < 64)
    {es : List Ev} {vs : List V} (hw : walk σ (levelBody folds tree) = .ret es vs)
    (hholds : ∀ e ∈ es, e.Holds rd σ)
    {n l : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hl : l + 1 < levelCount n)
    (hsh : LevelShapeAt rd (σ vLs) n l)
    (hfold : ∀ f ∈ foldArms, ∀ args rets, Ev.call f args rets ∈ es → ∀ y,
      foldRoundsPost rd ((args ++ rets).map σ) y → G y)
    (hood : ∀ m < pcsMus, ∀ args rets, Ev.call (spfName (m + pcsMuMin)) args rets ∈ es → ∀ y,
      pointPost 2 (m + pcsMuMin) rd ((args ++ rets).map σ) y → G y)
    (hpos : ∀ p < pcsPairs, ∀ args rets,
      Ev.call (specId levelPositionsS [pairDepth p, pairCap p]) args rets ∈ es → ∀ y,
      positionsPost (192 / pairDepth p) rd ((args ++ rets).map σ) y → G y)
    (htree : ∀ args rets, Ev.call tree args rets ∈ es → ∀ y,
      (∃ m < 2 ^ 32, ((args ++ rets).map σ).getD 3 0 = gen ^ m ∧
          Folds (((args ++ rets).map σ).getD 0 0) m y) →
        G y)
    {y : K} (hy : levelPost folds rd ((osParams 4).map σ ++ vs.map σ) y) : G y := by
  have hw' := hw
  rw [hsplit] at hw'
  obtain ⟨hA, rfl⟩ := ret_split hF hw'
  have mem : ∀ {s : Stmt}, s ∈ levelBody folds tree → s ≠ .ret [] → s ∈ A := fun {s} hs hne ↦ by
    rw [hsplit] at hs
    rcases List.mem_append.mp hs with h | h
    · exact h
    · exact absurd (List.mem_singleton.mp h) hne
  have hat : ∀ a : Atom, Stmt.atom a ∈ levelBody folds tree → a.Holds rd σ := fun a ha ↦
    hholds _ (atom_mem_walk hA (mem ha nofun))
  -- the body's atoms
  have lStored : LoadHolds rd (σ vLs) lsSqz (σ vStored) :=
    hat (.load vStored vLs lsSqz) (mem_head (by simp [levelHead]))
  have lMusel : LoadHolds rd (σ vLs) lsMusel (σ vMusel) :=
    hat (.load vMusel vLs lsMusel) (mem_head (by simp [levelHead]))
  have lPair : LoadHolds rd (σ vLs) lsPair (σ vPair) :=
    hat (.load vPair vLs lsPair) (mem_head (by simp [levelHead]))
  have lNg : LoadHolds rd (σ vLs) lsQ (σ vNg) :=
    hat (.load vNg vLs lsQ) (mem_head (by simp [levelHead]))
  have cFoldsG : σ vFoldsG = word (2 ^ folds) 0 :=
    hat (.const vFoldsG (word (2 ^ folds) 0)) (mem_head (by simp [levelHead]))
  have cSqzG0 : σ vSqzG0 = word 4 0 := hat (.const vSqzG0 (word 4 0)) (mem_mid (by simp [levelMid]))
  have mSqzG : σ vSqzG = σ vStored * σ vSqzG0 :=
    hat (.mul vSqzG vStored vSqzG0) (mem_mid (by simp [levelMid]))
  have stQueries : LoadHolds rd (σ vLv) lvQueries (σ vQueries) :=
    hat (.load vQueries vLv lvQueries) (mem_tail (by simp [levelTail]))
  have stOod : LoadHolds rd (σ vLv) lvOod (σ vOod) :=
    hat (.load vOod vLv lvOod) (mem_tail (by simp [levelTail]))
  -- the level's numbers
  have hin : l < levelCount n := by omega
  have hrow := levelTables h16 h32 hin
  have hQlt := hrow.queries_lt
  have hPlt := hrow.pair_lt
  have hPD := hrow.pairDepth_eq
  have hmu := hrow.vars_bounds
  obtain ⟨hmuMin, hmuMax⟩ := hmu hl
  have hQ9 : levelQueries n l < 2 ^ 9 := hQlt
  obtain ⟨sQ, -, -, sSqz, -, sPair, -, -, sMuAll⟩ := hsh
  obtain ⟨sMusel, sMu⟩ := sMuAll hl
  have eStored : σ vStored = gen ^ (levelSqueezes n l - 2) := loadHolds_unique lStored sSqz
  have hSq2 := levelSqueezes_two h16 h32 hin
  have eSq : σ vSqzG = gen ^ levelSqueezes n l := by
    rw [mSqzG, cSqzG0, eStored, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide), ← pow_add,
      Nat.sub_add_cancel hSq2]
  have eMusel : σ vMusel = gen ^ (levelVars n l - pcsMuMin) := loadHolds_unique lMusel sMusel
  have ePair : σ vPair = gen ^ levelPair n l := loadHolds_unique lPair sPair
  have eFoldsG : σ vFoldsG = gen ^ folds := by rw [cFoldsG, word_two_pow hf64]
  rw [levelPost, getD_params σ 4 _ 0 (by decide), getD_params σ 4 _ 1 (by decide),
    getD_params σ 4 _ 2 (by decide)] at hy
  rcases hy with ⟨q, ood, nq, mu, hq, hod, hnq, hmu', hnq32, hmu32, hc⟩ | ⟨j, hj, rfl⟩
  · -- the record's cells
    obtain rfl := loadHolds_unique hq stQueries
    obtain rfl := loadHolds_unique hod stOod
    have eNg : σ vNg = gen ^ nq := loadHolds_unique lNg hnq
    have hnqQ : nq = levelQueries n l :=
      exp_inj hnq32 (by omega) (eNg.symm.trans (loadHolds_unique lNg sQ))
    have hmuE : mu = levelVars n l :=
      exp_inj hmu32 (by unfold pcsMuMin pcsMus at hmuMax; omega) (loadHolds_unique hmu' sMu)
    rcases hc with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · -- a position: `level_positions`', at the pair's arm
      obtain ⟨a, ha, hx, hev⟩ := dispatch_idx_walk hA (mem (mem_mid
        (show Stmt.dispatch vPair positionsArms
            [.n (valf% «pcs_level» "word0"), .n (valf% «pcs_level» "sq.ptr"), vQueries, vTabs,
              vSqzG]
            [.n (valf% «pcs_level» "fs0@3")] ∈ levelMid by
          simp [levelMid])) nofun)
      have ha' : a < pcsPairs := by simpa [positionsArms] using ha
      have hfa : positionsArms[a] = specId levelPositionsS [pairDepth a, pairCap a] := by
        simp [positionsArms]
      have hev' := call_congr hfa hev
      have hap : a = levelPair n l := exp_inj (lt_trans ha' (by decide)) (lt_trans hPlt (by decide))
        ((gen_pow_eq_ofK a).trans (hx.symm.trans ePair))
      have hdP : pairDepth (levelPair n l) = levelDepth n l := hPD
      have hP1 : 1 ≤ 192 / levelDepth n l := by rw [← hdP]; exact pairDepth_pos hPlt
      have hSqe : levelSqueezes n l = sqCount (192 / levelDepth n l) (levelQueries n l) := rfl
      refine hpos a ha' _ _ hev' _ ?_
      rw [hap, hdP]
      refine positionsPost_intro (s := levelSqueezes n l) ?_ eSq ?_
      · have h1 : levelSqueezes n l ≤ levelQueries n l + 192 / levelDepth n l - 1 :=
          Nat.div_le_self _ _
        have h2 : 192 / levelDepth n l ≤ 192 := Nat.div_le_self _ _
        omega
      · have h3 := Nat.lt_mul_div_succ (levelQueries n l + 192 / levelDepth n l - 1)
          (show 0 < 192 / levelDepth n l from hP1)
        rw [Nat.mul_add_one] at h3
        rw [hSqe, sqCount]
        generalize 192 / levelDepth n l = P at h3 hP1 ⊢
        generalize P * ((levelQueries n l + P - 1) / P) = X at h3 ⊢
        omega
    · -- a fold: the tree's
      exact htree _ _ (callS_mem_walk hA (mem (mem_tail
        (show Stmt.call tree
            [vQueries, vPt, vTabs, vNg, .n (valf% «pcs_level» "r0~3"),
              .n (valf% «pcs_level» "wsel")]
            [.n (valf% «pcs_level» "r0"), .n (valf% «pcs_level» "r1"),
              .n (valf% «pcs_level» "r2")] ∈
            levelTail tree 185 by simp [levelTail])) nofun)) _
        ⟨nq, hnq32, eNg, Exists.intro j ⟨hj, rfl⟩⟩
    · -- a word of the out-of-domain point: `squeeze_point_from`'s, at the `musel` arm
      obtain ⟨a, ha, hx, hev⟩ := dispatch_idx_walk hA (mem (mem_mid
        (show Stmt.dispatch vMusel oodArms
            [.n (valf% «pcs_level» "sz.ptr"), .n (valf% «pcs_level» "z_first"), vOod]
            [.n (valf% «pcs_level» "zp")] ∈
            levelMid by simp [levelMid])) nofun)
      have ha' : a < pcsMus := by simpa [oodArms] using ha
      have hfa : oodArms[a] = spfName (a + pcsMuMin) := by simp [oodArms]
      have hev' := call_congr hfa hev
      have hav : a = levelVars n l - pcsMuMin :=
        exp_inj (by unfold pcsMus at ha'; omega) (by unfold pcsMuMin pcsMus at hmuMax; omega)
          ((gen_pow_eq_ofK a).trans (hx.symm.trans eMusel))
      refine hood a ha' _ _ hev' _ (pointPost_intro ?_)
      omega
  · -- a challenge of the level: the fold rounds'
    obtain ⟨a, ha, -, hev⟩ := dispatch_idx_walk hA (mem (mem_mid
      (show Stmt.dispatch (.n (valf% «pcs_level» "grind_g")) foldArms
          [.n (valf% «pcs_level» "fs0@1"), .n (valf% «pcs_level» "cursor@1"),
            .n (valf% «pcs_level» "claim@1"), vPt, vTabs, vFoldsG]
          [.n (valf% «pcs_level» "fs0@2"), .n (valf% «pcs_level» "cursor@2"),
            .n (valf% «pcs_level» "claim@2")] ∈ levelMid by
        simp [levelMid])) nofun)
    exact hfold _ (List.getElem_mem ha) _ _ hev _ (foldRoundsPost_intro (by omega) eFoldsG hj)

end

end LeanVM.Guest.CoreMode.Own.pcs_level
