/-
  LeanVM.Guest.CoreMode.Fam.PcsLevelSem

  The return sets of `pcs_level` and `pcs_final` (`levelPost`, `finalPost`), from their callees' on
  a returning path.
-/

module

public import LeanVM.Guest.CoreMode.Fam.PcsGluedDefs
public import LeanVM.Guest.B1.Pcs.LevelBody
public import LeanVM.Guest.B1.Pcs.Final
public import LeanVM.Guest.Memory.Eval
public import LeanVM.Guest.B1.Opening.QueriesFlatC
import LeanVM.Guest.CoreMode.Fn.opening_queries.SemWalk
import LeanVM.Guest.CoreMode.Fn.pcs_path.Sem
import LeanVM.Guest.B1.Pcs.LevelParts
import LeanVM.Guest.B1.Pcs.Shape
import LeanVM.Guest.B1.Common.Basic
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.StmtsAppend

/-!
# `pcs_level` and `pcs_final`: the cells they leave written

A level's body (`B1.Pcs.levelBody`) and the final level's (`B1.Pcs.finalBody`) are flat blocks of
atoms, calls and dispatches, then a return. Every cell of their return sets is written by a callee,
so each theorem takes, for each callee, that a call event of it among the path's events gives the
callee's set at the call's words in a set `G`, and concludes `G`. A caller instantiates `G` with
what `SemF.ret` asks, each hypothesis by the callee's static run or by its semantic contract.

* `level_ret`: `levelPost folds` of `levelBody folds tree`, at a valuation whose path's events hold,
  on a level's shape (`LevelShapeAt`) before the final one. The positions are `level_positions`' at
  the pair's arm, as many as the squeezes give (`sqCount`); the folds are the tree's; the
  out-of-domain point is `squeeze_point_from`'s at the `musel` arm; the challenges are the fold
  rounds'.
* `final_ret`: `finalPost` of `finalBody`: the fold rounds' challenges, then the closing's at the
  `yrsel` arm.
* `levelRows_ok`, `finalFlat_flatC`: the kernel's checks that the bodies are such blocks.
-/

namespace LeanVM.Guest.CoreMode.Own.pcs_level

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
    LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Guest.B1.Pcs
open LeanVM.Guest.B1.Whir (osParams sqCount queryGrind)
open LeanVM.Guest.CoreMode.Own.opening_queries (walk_flatC_ret atom_mem_walk)
open LeanVM.Guest.CoreMode.Own.pcs_path (dispatch_idx_walk)
open LeanVM.Protocol.Verifier (gen)
open LeanPcs

@[expose] public section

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

/-- **`pcs_final`'s block is flat with calls.** -/
theorem finalFlat_flatC : finalFlat.all flatCb = true := by decide +kernel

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

/-- **A top-level call of a block that falls through is an event.** -/
theorem callS_mem_walk {g : FnId} {args rets : List V} :
    ∀ {ss : List Stmt} {es : List Ev}, walk σ ss = .fall es →
    Stmt.call g args rets ∈ ss → Ev.call g args rets ∈ es
  | [], _, _, h => by simp at h
  | s :: ss, es, h, ha => by
    obtain ⟨e1, e2, h1, h2, rfl⟩ := Out.seq_eq_fall h
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [walk1, Out.fall.injEq] at h1
      exact List.mem_append_left _ (by rw [← h1]; exact List.mem_singleton_self _)
    · exact List.mem_append_right _ (callS_mem_walk h2 ha)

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

/-! ## The final level -/

/-- **`pcs_final`'s return set**, on a returning path of its body whose events hold: the fold
rounds' challenges at `pt`, then the closing's, `yr + 1` at the arm `yrsel = g^yr`, where a call
event of a fold arm gives `foldRoundsPost` in `G` and one of the closing's arm `k` gives
`pointPost 3 (k + 1)`. -/
theorem final_ret {rd : Reader} {G : K → Prop} {es : List Ev} {vs : List V}
    (hw : walk σ finalBody = .ret es vs) (hholds : ∀ e ∈ es, e.Holds rd σ)
    (hfold : ∀ f ∈ foldArms, ∀ args rets, Ev.call f args rets ∈ es → ∀ y,
      foldRoundsPost rd ((args ++ rets).map σ) y → G y)
    (hclos : ∀ k (hk : k < closingTable.length), ∀ args rets,
        Ev.call closingTable[k].2 args rets ∈ es → ∀ y,
      pointPost 3 (k + 1) rd ((args ++ rets).map σ) y → G y)
    {y : K} (hy : finalPost rd ((osParams 5).map σ ++ vs.map σ) y) : G y := by
  rw [finalBody] at hw
  obtain ⟨hA, rfl⟩ := ret_split (flatC_of_all finalFlat_flatC) hw
  have hat : ∀ a : Atom, Stmt.atom a ∈ finalFlat → a.Holds rd σ :=
      fun a ha ↦ hholds _ (atom_mem_walk hA ha)
  have c36 : σ (.n 36) = word (2 ^ pcsFold) 0 :=
    hat (.const (.n 36) (word (2 ^ pcsFold) 0)) (by simp [finalFlat, finalMessage])
  have c109 : σ (.n 109) = word (2 ^ pcsFold) 0 :=
    hat (.const (.n 109) (word (2 ^ pcsFold) 0)) (by simp [finalFlat, finalClosing])
  have m110 : σ (.n 110) = σ (.n 2) * σ (.n 109) :=
    hat (.mul (.n 110) (.n 2) (.n 109)) (by simp [finalFlat, finalClosing])
  have hf64 : pcsFold < 64 := by decide
  rw [word_two_pow hf64] at c36 c109
  rw [finalPost, getD_params σ 5 _ 4 (by decide), getD_params σ 5 _ 2 (by decide)] at hy
  obtain ⟨yr, hyr, h4, j, hj, rfl⟩ := hy
  rcases Nat.lt_or_ge j pcsFold with hjf | hjf
  · -- a level's challenge: the fold rounds'
    obtain ⟨a, ha, -, hev⟩ := dispatch_idx_walk hA
      (show Stmt.dispatch (.n 8) foldArms [.n 5, .n 6, .n 7, .n 2, .n 3, .n 36]
          [.n 37, .n 38, .n 39] ∈ finalFlat by
        simp [finalFlat, finalMessage])
    exact hfold _ (List.getElem_mem ha) _ _ hev _ (foldRoundsPost_intro (by omega) c36 hjf)
  · -- a closing challenge: the closing's, at the arm of `yrsel`
    obtain ⟨a, ha, hx, hev⟩ := dispatch_idx_walk hA
      (show Stmt.dispatch (.n 4) (closingTable.map (·.2)) [.n 95, .n 43, .n 39, .n 110]
          [.n 111, .n 112] ∈
          finalFlat by simp [finalFlat, finalClosing])
    have ha' : a < closingTable.length := by simpa using ha
    have hfa : (closingTable.map (·.2))[a] = closingTable[a].2 := List.getElem_map ..
    have hev' := call_congr hfa hev
    have h5 : closingTable.length = 5 := rfl
    have hya : yr = a := exp_inj hyr (by omega) (h4.symm.trans (hx.trans (gen_pow_eq_ofK a).symm))
    rw [hya] at hj
    have hyE : (σ (.n 2)).limb 0 * addressOfIndex j = (σ (.n 110)).limb 0 *
        addressOfIndex (j - pcsFold) := by
      rw [m110, c109, limb_mul_gen_pow, Nat.add_sub_cancel' hjf]
    rw [hyE]
    exact hclos a ha' _ _ hev' _ (pointPost_intro (by omega))

/-! ## A level before the final one -/

theorem mem_head {folds : ℕ} {tree : FnId} {s : Stmt} (h : s ∈ levelHead folds) :
    s ∈ levelBody folds tree := by
  simp only [levelBody, List.mem_append]
  tauto

theorem mem_mid {folds : ℕ} {tree : FnId} {s : Stmt} (h : s ∈ levelMid) :
    s ∈ levelBody folds tree := by
  simp only [levelBody, List.mem_append]
  tauto

theorem mem_tail {folds : ℕ} {tree : FnId} {s : Stmt} (h : s ∈ levelTail tree 175) :
    s ∈ levelBody folds tree := by
  simp only [levelBody, List.mem_append]
  tauto

/-- **A level's return set**, on a returning path of `levelBody folds tree` whose events hold, at a
level's shape before the final one: where a call event of a fold arm gives `foldRoundsPost` in `G`,
one of the out-of-domain point's arm `m` gives `pointPost 2 (m + PCS_MU_MIN)`, one of the positions'
arm `p` gives `positionsPost (192 / pairDepth p)`, and one of the tree gives the folds of as many
queries as its fourth word says. `A` is the body but its return. -/
theorem level_ret {rd : Reader} {G : K → Prop} {folds : ℕ} {tree : FnId} {A : List Stmt}
    (hsplit : levelBody folds tree = A ++ [.ret []]) (hF : FlatC A) (hf64 : folds < 64)
    {es : List Ev} {vs : List V} (hw : walk σ (levelBody folds tree) = .ret es vs)
    (hholds : ∀ e ∈ es, e.Holds rd σ)
    {n l : ℕ} (h16 : 16 ≤ n) (h32 : n ≤ 32) (hl : l + 1 < levelCount n)
    (hsh : LevelShapeAt rd (σ (.n 1)) n l)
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
  have l8 : LoadHolds rd (σ (.n 1)) lsSqz (σ (.n 8)) :=
    hat (.load (.n 8) (.n 1) lsSqz) (mem_head (by simp [levelHead]))
  have l9 : LoadHolds rd (σ (.n 1)) lsMusel (σ (.n 9)) :=
    hat (.load (.n 9) (.n 1) lsMusel) (mem_head (by simp [levelHead]))
  have l10 : LoadHolds rd (σ (.n 1)) lsPair (σ (.n 10)) :=
    hat (.load (.n 10) (.n 1) lsPair) (mem_head (by simp [levelHead]))
  have l11 : LoadHolds rd (σ (.n 1)) lsQ (σ (.n 11)) :=
    hat (.load (.n 11) (.n 1) lsQ) (mem_head (by simp [levelHead]))
  have c35 : σ (.n 35) = word (2 ^ folds) 0 :=
    hat (.const (.n 35) (word (2 ^ folds) 0)) (mem_head (by simp [levelHead]))
  have c172 : σ (.n 172) = word 4 0 :=
      hat (.const (.n 172) (word 4 0)) (mem_mid (by simp [levelMid]))
  have m173 : σ (.n 173) = σ (.n 8) * σ (.n 172) :=
    hat (.mul (.n 173) (.n 8) (.n 172)) (mem_mid (by simp [levelMid]))
  have s14 : LoadHolds rd (σ (.n 0)) lvQueries (σ (.n 14)) :=
    hat (.load (.n 14) (.n 0) lvQueries) (mem_tail (by simp [levelTail]))
  have s13 : LoadHolds rd (σ (.n 0)) lvOod (σ (.n 13)) :=
    hat (.load (.n 13) (.n 0) lvOod) (mem_tail (by simp [levelTail]))
  -- the level's numbers
  have hin : l < levelCount n := by omega
  obtain ⟨-, hQlt, -, -, hPlt, hPD, -, -, -, -, -, -, -, -, -, -, hmu⟩ := levelTables h16 h32 hin
  obtain ⟨hmuMin, hmuMax⟩ := hmu hl
  have hQ9 : levelQueries n l < 2 ^ 9 := hQlt
  obtain ⟨sQ, -, -, sSqz, -, sPair, -, -, sMuAll⟩ := hsh
  obtain ⟨sMusel, sMu⟩ := sMuAll hl
  have e8 : σ (.n 8) = gen ^ (levelSqueezes n l - 2) := loadHolds_unique l8 sSqz
  have hSq2 := levelSqueezes_two h16 h32 hin
  have eSq : σ (.n 173) = gen ^ levelSqueezes n l := by
    rw [m173, c172, e8, show (4 : ℕ) = 2 ^ 2 from rfl, word_two_pow (by decide), ← pow_add,
      Nat.sub_add_cancel hSq2]
  have e9 : σ (.n 9) = gen ^ (levelVars n l - pcsMuMin) := loadHolds_unique l9 sMusel
  have e10 : σ (.n 10) = gen ^ levelPair n l := loadHolds_unique l10 sPair
  have e35 : σ (.n 35) = gen ^ folds := by rw [c35, word_two_pow hf64]
  rw [levelPost, getD_params σ 4 _ 0 (by decide), getD_params σ 4 _ 1 (by decide),
    getD_params σ 4 _ 2 (by decide)] at hy
  rcases hy with ⟨q, ood, nq, mu, hq, hod, hnq, hmu', hnq32, hmu32, hc⟩ | ⟨j, hj, rfl⟩
  · -- the record's cells
    obtain rfl := loadHolds_unique hq s14
    obtain rfl := loadHolds_unique hod s13
    have e11 : σ (.n 11) = gen ^ nq := loadHolds_unique l11 hnq
    have hnqQ : nq = levelQueries n l :=
      exp_inj hnq32 (by omega) (e11.symm.trans (loadHolds_unique l11 sQ))
    have hmuE : mu = levelVars n l :=
      exp_inj hmu32 (by unfold pcsMuMin pcsMus at hmuMax; omega) (loadHolds_unique hmu' sMu)
    rcases hc with (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) | ⟨j, hj, rfl⟩
    · -- a position: `level_positions`', at the pair's arm
      obtain ⟨a, ha, hx, hev⟩ := dispatch_idx_walk hA (mem (mem_mid
        (show Stmt.dispatch (.n 10) positionsArms [.n 121, .n 171, .n 14, .n 3, .n 173]
            [.n 174] ∈ levelMid by
          simp [levelMid])) nofun)
      have ha' : a < pcsPairs := by simpa [positionsArms] using ha
      have hfa : positionsArms[a] = specId levelPositionsS [pairDepth a, pairCap a] := by
        simp [positionsArms]
      have hev' := call_congr hfa hev
      have hap : a = levelPair n l := exp_inj (lt_trans ha' (by decide)) (lt_trans hPlt (by decide))
        ((gen_pow_eq_ofK a).trans (hx.symm.trans e10))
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
        (show Stmt.call tree [.n 14, .n 2, .n 3, .n 11, .n 200, .n 12] [.n 201, .n 202, .n 203] ∈
            levelTail tree 175 by simp [levelTail])) nofun)) _
        ⟨nq, hnq32, e11, Exists.intro j ⟨hj, rfl⟩⟩
    · -- a word of the out-of-domain point: `squeeze_point_from`'s, at the `musel` arm
      obtain ⟨a, ha, hx, hev⟩ := dispatch_idx_walk hA (mem (mem_mid
        (show Stmt.dispatch (.n 9) oodArms [.n 77, .n 76, .n 13] [.n 78] ∈
            levelMid by simp [levelMid])) nofun)
      have ha' : a < pcsMus := by simpa [oodArms] using ha
      have hfa : oodArms[a] = spfName (a + pcsMuMin) := by simp [oodArms]
      have hev' := call_congr hfa hev
      have hav : a = levelVars n l - pcsMuMin :=
        exp_inj (by unfold pcsMus at ha'; omega) (by unfold pcsMuMin pcsMus at hmuMax; omega)
          ((gen_pow_eq_ofK a).trans (hx.symm.trans e9))
      refine hood a ha' _ _ hev' _ (pointPost_intro ?_)
      omega
  · -- a challenge of the level: the fold rounds'
    obtain ⟨a, ha, -, hev⟩ := dispatch_idx_walk hA (mem (mem_mid
      (show Stmt.dispatch (.n 7) foldArms [.n 4, .n 5, .n 6, .n 2, .n 3, .n 35]
          [.n 36, .n 37, .n 38] ∈ levelMid by
        simp [levelMid])) nofun)
    exact hfold _ (List.getElem_mem ha) _ _ hev _ (foldRoundsPost_intro (by omega) e35 hj)

end

end LeanVM.Guest.CoreMode.Own.pcs_level
