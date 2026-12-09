/-
  LeanVM.Guest.B1.Whir.OsKSpecArmE

  `open_stacked`'s token values no site names, the template's named calls at its token values, and the sites the
  calls' tokens name.
-/

module

public import LeanVM.Guest.B1.Whir.OsSpOf
public import LeanVM.Guest.B1.Whir.OsKSpec
public import LeanVM.Guest.B1.Whir.CHonNamed
public import LeanVM.Guest.B1.Whir.CHonAlloc
public import LeanVM.Guest.B1.Place.ArmKids
public import LeanVM.Guest.B1.Common.TokCoverPlain
import LeanVM.Guest.CoreIds

/-!
# `open_stacked`'s token values

The values carrying a token that no site names (`osENat`): each level's `opening_message`'s returned token
(`osOmRetN`), the final level's `level_positions`' (`osPosSt`), each closing round's (`osTlRetN`); with their states
(`osE`) they extend the sites' decoration (`osSpOf_spec`). `osTokOk_of`: at every size and rate they and the sites'
values are distinct, the final level is the last, every level folds, the calls before a level's positions name
`opening_message` and `squeeze_point_from` on the level's columns, and the head's and the finish's callees are
plain (`osPlainNames`), one kernel evaluation each (`osTok_check`, `osPlainNames_check`).

The template's calls at their token values: a level's `opening_message` takes the token after its rounds and returns
`osOmRetN` (`osPreA_calls_mid`, `osPreA_calls_fin`), `squeeze_point_from` takes it and returns the commitment's
token (`osCommitQ`); the positions take the commitment's output (`osPosSt_tok_mid`) or, at the final level, the
message's (`osPosSt_tok_fin`), and return `λ`'s token (`osLamSite_tok`); closing round `j` takes the levels' last
token (`osLvsEnd_tok`) or round `j - 1`'s (`osTl_get`). The sites: the rounds' last (`msgIn_site`), the commitment's
(`commit_site`), `λ`'s (`lam_site`). `os_cover_leaf`: the honest named callees load no token.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Guest.EndExec

@[expose] public section

/-! ## The token values no site names -/

/-- Level `l`'s state after its rounds. -/
def osRndEnd (c : OsCfg) (l : ℕ) : OsSt :=
  (osRounds c (osLvA c l).foldsOff (osLvA c l).folds (osRates c l (osLvSt c l)).2).2

/-- Level `l`'s `opening_message`'s returned token, its third return. -/
def osOmRetN (c : OsCfg) (l : ℕ) : ℕ :=
  if l = c.yrLevel then (osCurS (osRndEnd c l)).2.2.k + 2
  else (osCurS { osRndEnd c l with k := (osRndEnd c l).k + 2 }).2.2.k + 2

/-- Round `i`'s state of the closing rounds from `j` at `s`. -/
def tlSt (tch : ℕ) : ℕ → OsSt → ℕ → OsSt
  | _, s, 0 => s
  | j, s, i + 1 => tlSt tch (j + 1) (osTailRound tch j s).2 i

/-- Closing round `j`'s state. -/
def osTlSt (c : OsCfg) (j : ℕ) : OsSt :=
  tlSt ((osLvsEnd c).k + 1) 0 { osLvsEnd c with k := (osLvsEnd c).k + 2 } j

/-- Closing round `j`'s returned token. -/
def osTlRetN (c : OsCfg) (j : ℕ) : ℕ := (osCurS (osTlSt c j)).2.2.k

/-- **The token values no site names**: each level's `opening_message`'s returned token, the final level's
positions', each closing round's. -/
def osENat (c : OsCfg) : List ℕ :=
  (List.range c.levels.length).map (osOmRetN c) ++
    (osPosSt c c.yrLevel).k :: (List.range c.yrLog).map (osTlRetN c)

/-- **Their states**: the state level `l`'s message leaves, the final level's `λ` state, the state after closing
round `j`. -/
def osE (c : OsCfg) (A0 : KeccakState) (sp : ℕ → OsLvSp) (msg : ℕ → List E × E) (tw : List (E × E)) :
    List (V × KeccakState) :=
  (List.range c.levels.length).map (fun l => (.n (osOmRetN c l), osMsgOutA c A0 sp (msg l) l)) ++
    (.n (osPosSt c c.yrLevel).k, (sp c.yrLevel).Q) ::
      (List.range c.yrLog).map fun j => (.n (osTlRetN c j), osTailStA c sp tw (j + 1))

theorem osE_fst (c : OsCfg) (A0 : KeccakState) (sp : ℕ → OsLvSp) (msg : ℕ → List E × E) (tw : List (E × E)) :
    (osE c A0 sp msg tw).map Prod.fst = (osENat c).map V.n := by
  simp only [osE, osENat, List.map_append, List.map_cons, List.map_map, Function.comp_def]

/-! ## The static facts -/

/-- A name of `opening_message`'s kind. -/
def isMsgKind (f : FnId) : Bool :=
  match osKindOf f with
  | some (.msg _ _) => true
  | _ => false

/-- Level `l`'s calls before its positions name `opening_message` and, at a non-final level, `squeeze_point_from`
on the level's columns. -/
def osPreNamesOk (c : OsCfg) (l : ℕ) : Bool :=
  if l = c.yrLevel then isMsgKind (omName (c.yrLen + (osLvA c l).folds, 1))
  else isMsgKind (omName (2 + (osLvA c l).folds, 1)) &&
    decide (osKindOf (spfName (osLvA c l).logCols) = some (.spf (osLvA c l).logCols))

/-- The head's and the finish's callees, and `is_zero`. -/
def osPlainNames (c : OsCfg) : List FnId :=
  fn_idx% «assert_small_g_power» :: fn_idx% «is_zero» :: foldFinalMsgName c.yrLog ::
    (List.range c.yrLevel).flatMap fun j => [osResidualName (osLvA c j), osSlowName c (osLvA c j)]

theorem osTok_check : (List.range 11).all (fun m => (List.range 4).all fun ri =>
    (keysNat (osSpKeys m ri) ++ osENat (osCfgR m ri)).Nodup &&
      (osCfgR m ri).yrLevel + 1 == (osCfgR m ri).levels.length &&
      (osCfgR m ri).levels.all (fun lv => decide (0 < lv.folds)) &&
      (List.range (osCfgR m ri).levels.length).all (osPreNamesOk (osCfgR m ri))) = true := by
  decide +kernel

theorem osPlainNames_check : (List.range 11).all (fun m => (List.range 4).all fun ri =>
    (osPlainNames (osCfgR m ri)).all fun f => osPlainRoots.contains (f - 1) && decide (0 < f)) = true := by
  decide +kernel

/-- **The static facts of a configuration** the decoration uses, against the sites' values `keys`. -/
structure OsTokOk (c : OsCfg) (keys : List ℕ) : Prop where
  nodup : (keys ++ osENat c).Nodup
  last : c.yrLevel + 1 = c.levels.length
  folds : ∀ lv ∈ c.levels, 0 < lv.folds
  names : ∀ l < c.levels.length, osPreNamesOk c l = true
  plain : ∀ f ∈ osPlainNames c, f - 1 ∈ osPlainRoots ∧ 0 < f

theorem osTokOk_of {m ri : ℕ} (hm : m < 11) (hri : ri < 4) : OsTokOk (osCfgR m ri) (keysNat (osSpKeys m ri)) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp osTok_check m (List.mem_range.mpr hm)) ri
    (List.mem_range.mpr hri)
  have h2 := List.all_eq_true.mp (List.all_eq_true.mp osPlainNames_check m (List.mem_range.mpr hm)) ri
    (List.mem_range.mpr hri)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h h2
  obtain ⟨⟨⟨hn, hl⟩, hf⟩, hN⟩ := h
  exact ⟨hn, hl, hf, hN, fun f hf' => ⟨List.contains_iff_mem.mp (h2 f hf').1, (h2 f hf').2⟩⟩

/-! ## The honest named callees load no token -/

/-- `opening_message`'s and `squeeze_point_from`'s deployed specializations, `opening_tail_round`. -/
def osLeafFns : List FnId :=
  omDeployed.map omName ++ spfDeployed.map spfName ++ [fn_idx% «opening_tail_round»]

/-- Their indices. -/
noncomputable def osLeafIdx : List ℕ := osLeafFns.map (· - 1)

theorem osLeaf_cover : coverIn osLeafIdx = true := by decide +kernel

theorem osLeaf_sub : subIn osLeafIdx osLeafIdx = true := by decide +kernel

theorem osLeaf_noLoad : noLoadIn osLeafIdx = true := by decide +kernel

theorem osLeaf_fns : ∀ f ∈ osLeafFns, f - 1 < coreProgram.length ∧ f = f - 1 + 1 := by
  rw [coreProgram_length]; decide +kernel

/-- **A valid tree of an honest named callee is covered.** -/
theorem os_cover_leaf {t : Tree} {rd : Reader} {args rets : List E} (hv : t.Valid coreProgram rd args rets)
    {f : FnId} (hf : f ∈ osLeafFns) (hn : t.name = f) : t.TokCover coreProgram guestTk :=
  LeanVM.Guest.B1.Tree.TokCover.of_noLoad osLeaf_cover osLeaf_sub osLeaf_noLoad hv
    ⟨f - 1, List.mem_map_of_mem hf, (osLeaf_fns f hf).1, hn.trans (osLeaf_fns f hf).2⟩

/-! ## The template's calls at their token values -/

theorem osPreA_calls_mid {c : OsCfg} {l : ℕ} (hl : l ≠ c.yrLevel) : ∃ a1 r1 a2 : List V,
    (osPreA c l).filterMap Main.Stmt.callS =
      [(none, omName (2 + (osLvA c l).folds, 1), .n (osRndEnd c l).tok :: a1, r1),
        (none, spfName (osLvA c l).logCols, .n (osOmRetN c l) :: a2, [.n (osCommitQ c l (osRndEnd c l))])] ∧
      r1[2]? = some (.n (osOmRetN c l)) := by
  rw [osPreA_callS]
  simp only [hl, ↓reduceIte, osOmRetN]
  unfold osCommit
  dsimp only
  simp only [List.filterMap_append, Arm.callS_atoms (Arm.osHeap_atoms _ _), Arm.callS_atoms (Arm.osCurS_atoms _),
    Arm.callS_atoms (Arm.gcInlineT_atoms _ _ _ _), Arm.callS_atoms (Arm.osMatS_atoms _ _ _ _), List.nil_append]
  exact ⟨_, _, _, rfl, rfl⟩

theorem osPreA_calls_fin {c : OsCfg} {l : ℕ} (hl : l = c.yrLevel) : ∃ a1 r1 : List V,
    (osPreA c l).filterMap Main.Stmt.callS =
      [(none, omName (c.yrLen + (osLvA c l).folds, 1), .n (osRndEnd c l).tok :: a1, r1)] ∧
      r1[2]? = some (.n (osOmRetN c l)) := by
  subst hl
  rw [osPreA_callS]
  simp only [↓reduceIte, osOmRetN]
  unfold osFinalMsg
  dsimp only
  simp only [List.filterMap_append, Arm.callS_atoms (Arm.osCurS_atoms _), List.nil_append]
  exact ⟨_, _, rfl, rfl⟩

theorem lvPosSt_eq (c : OsCfg) (l : ℕ) : Arm.lvPosSt c l (osLvA c l) (osLvSt c l) = osPosSt c l := rfl

/-- A non-final level's positions take its commitment's output token. -/
theorem osPosSt_tok_mid {c : OsCfg} {l : ℕ} (hl : l ≠ c.yrLevel) (d : OsLvSp) :
    (osPosSt c l).tok = (osCommitSite c l (osRndEnd c l) d).out + 2 := by
  simp only [osPosSt, hl, ↓reduceIte, osQGrind, osCommit, osCommitSite, osCommitQ, osRndEnd]

/-- The final level's positions take its message's returned token. -/
theorem osPosSt_tok_fin (c : OsCfg) : (osPosSt c c.yrLevel).tok = osOmRetN c c.yrLevel := by
  simp only [osPosSt, osOmRetN, ↓reduceIte, osQGrind, osFinalMsg, osRndEnd]

/-- A non-final level's `λ` takes its positions' returned token. -/
theorem osLamSite_tok {c : OsCfg} {l : ℕ} (hl : l ≠ c.yrLevel) (d : OsLvSp) :
    (osLamSite c (osLamSt c l (osLvA c l) (osLvSt c l)) d).tok = (osPosSt c l).k := by
  simp only [osLamSite, osLamSt, osPositions, osPosSt, hl, ↓reduceIte]

theorem osLevels_append (c : OsCfg) : ∀ (lvl : ℕ) (L1 L2 : List OsLv) (s : OsSt),
    (osLevels c lvl (L1 ++ L2) s).2 = (osLevels c (lvl + L1.length) L2 (osLevels c lvl L1 s).2).2
  | _, [], _, _ => rfl
  | lvl, lv :: L1, L2, s => by
    show (osLevels c (lvl + 1) (L1 ++ L2) (osLevel c lvl lv s).2).2 = _
    rw [osLevels_append c (lvl + 1) L1 L2, show lvl + 1 + L1.length = lvl + (lv :: L1).length by
      simp only [List.length_cons]; omega]
    rfl

/-- **The levels end at the final level's positions' returned token**, the final level the last. -/
theorem osLvsEnd_tok {c : OsCfg} (hlast : c.yrLevel + 1 = c.levels.length) :
    (osLvsEnd c).tok = (osPosSt c c.yrLevel).k := by
  have hlt : c.yrLevel < c.levels.length := by omega
  have hL : c.levels = c.levels.take c.yrLevel ++ [osLvA c c.yrLevel] := by
    conv_lhs => rw [← List.take_append_drop c.yrLevel c.levels]
    congr 1
    rw [List.drop_eq_getElem_cons hlt, Arm.levels_getElem_eq hlt, List.drop_eq_nil_of_le (by omega)]
  have hlen : (c.levels.take c.yrLevel).length = c.yrLevel := by simp only [List.length_take]; omega
  unfold osLvsEnd
  rw [hL, osLevels_append, hlen, Nat.zero_add]
  show (osLevel c c.yrLevel (osLvA c c.yrLevel) (osLvSt c c.yrLevel)).2.tok = _
  simp only [osLevel, ↓reduceIte]
  rw [osQueries_tok]
  simp only [osPosSt, ↓reduceIte]
  rfl

/-- A closing round's frame at its state. -/
def tlFrame (s : OsSt) : Option V × FnId × List V × List V :=
  (none, fn_idx% «opening_tail_round», [.n s.tok, .n (osCurS s).2.1, .n s.claim, .n osTabs],
    osRun (osCurS s).2.2.k 4)

theorem osTailRound_callS (tch j : ℕ) (s : OsSt) :
    (osTailRound tch j s).1.filterMap Main.Stmt.callS = [tlFrame s] := by
  unfold osTailRound
  dsimp only
  simp only [List.filterMap_append, Arm.callS_atoms (Arm.osCurS_atoms _), List.nil_append]
  rfl

theorem osTailRounds_get (tch : ℕ) : ∀ (n j : ℕ) (s : OsSt) (i : ℕ), i < n →
    ((osTailRounds tch j n s).1.filterMap Main.Stmt.callS)[i]? = some (tlFrame (tlSt tch j s i))
  | 0, _, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, s, i, h => by
    simp only [osTailRounds, List.filterMap_append, osTailRound_callS, List.singleton_append]
    cases i with
    | zero => rfl
    | succ i => exact osTailRounds_get tch n (j + 1) _ i (by omega)

theorem tlSt_tok (tch : ℕ) : ∀ (i j : ℕ) (s : OsSt), (tlSt tch j s (i + 1)).tok = (osCurS (tlSt tch j s i)).2.2.k
  | 0, _, _ => rfl
  | i + 1, j, s => tlSt_tok tch i (j + 1) (osTailRound tch j s).2

theorem osTlCallsA_eq (c : OsCfg) : osTlCallsA c =
    (osTailRounds ((osLvsEnd c).k + 1) 0 c.yrLog { osLvsEnd c with k := (osLvsEnd c).k + 2 }).1.filterMap
      Main.Stmt.callS := by
  unfold osTlCallsA osTail osLvsEnd
  dsimp only
  rw [List.filterMap_append, List.filterMap_append, Arm.callS_atoms (Arm.osHeap_atoms _ _),
    Arm.callS_atoms (l := List.flatten _) ?_]
  · simp only [List.nil_append, List.append_nil]
  · simp only [Arm.Atoms, List.all_flatten, List.all_map, List.all_eq_true, List.mem_range]
    intro i _
    rfl

/-- **Closing round `j`'s frame** at its state. -/
theorem osTl_get {c : OsCfg} {j : ℕ} (hj : j < c.yrLog) : (osTlCallsA c)[j]? = some (tlFrame (osTlSt c j)) := by
  rw [osTlCallsA_eq]
  exact osTailRounds_get _ _ _ _ _ hj

theorem osTlSt_succ_tok (c : OsCfg) (j : ℕ) : (osTlSt c (j + 1)).tok = osTlRetN c j := tlSt_tok _ _ _ _

theorem osTlSt_zero_tok (c : OsCfg) : (osTlSt c 0).tok = (osLvsEnd c).tok := rfl

/-! ## The sites the calls' tokens name -/

/-- Level `lvl + i`'s start: `A`, then level `lvl + i - 1`'s `λ` permutation. -/
def lvStartAt (D : ℕ → OsLvSp) (A : KeccakState) (lvl : ℕ) : ℕ → KeccakState
  | 0 => A
  | i + 1 => (⟨(D (lvl + i)).Q, []⟩ : Fs).perm

theorem lvStartAt_succ (D : ℕ → OsLvSp) (A : KeccakState) (lvl : ℕ) :
    ∀ i, lvStartAt D (⟨(D lvl).Q, []⟩ : Fs).perm (lvl + 1) i = lvStartAt D A lvl (i + 1)
  | 0 => by simp only [lvStartAt, Nat.add_zero]
  | i + 1 => by simp only [lvStartAt, show lvl + 1 + i = lvl + (i + 1) by omega]

theorem osLevels_cons_snd' (c : OsCfg) (lvl : ℕ) (lv : OsLv) (rest : List OsLv) (s : OsSt) :
    (osLevels c lvl (lv :: rest) s).2 = (osLevels c (lvl + 1) rest (osLevel c lvl lv s).2).2 := rfl

theorem osLevelsSites_sub (c : OsCfg) (D : ℕ → OsLvSp) : ∀ (lvl : ℕ) (lvs : List OsLv) (s : OsSt) (ext : Bool)
    (A : KeccakState) (i : ℕ) (hi : i < lvs.length), ∃ ext' : Bool,
      ∀ x ∈ osLevelSites c (lvl + i) lvs[i] (osLevels c lvl (lvs.take i) s).2 ext' (lvStartAt D A lvl i)
        (D (lvl + i)), x ∈ osLevelsSites c D lvl lvs s ext A
  | _, [], _, _, _, _, hi => absurd hi (by simp)
  | lvl, lv :: rest, s, ext, A, 0, _ => ⟨ext, fun x hx => by
      simp only [osLevelsSites]
      exact List.mem_append_left _ hx⟩
  | lvl, lv :: rest, s, ext, A, i + 1, hi => by
    obtain ⟨e', h⟩ := osLevelsSites_sub c D (lvl + 1) rest (osLevel c lvl lv s).2 (decide (lvl = c.yrLevel))
      (⟨(D lvl).Q, []⟩ : Fs).perm i (by simp only [List.length_cons] at hi; omega)
    refine ⟨e', fun x hx => ?_⟩
    rw [List.getElem_cons_succ, List.take_succ_cons, osLevels_cons_snd', ← lvStartAt_succ D A lvl i,
      show lvl + (i + 1) = lvl + 1 + i by omega] at hx
    simp only [osLevelsSites]
    exact List.mem_append_right _ (h x hx)

theorem lvStartAt_zero (D : ℕ → OsLvSp) (A : KeccakState) : ∀ l, lvStartAt D A 0 l = osLvStartA A D l
  | 0 => rfl
  | l + 1 => by simp only [lvStartAt, osLvStartA, Nat.zero_add]

/-- **Level `l`'s sites are the body's.** -/
theorem osSites_level {c : OsCfg} (A0 : KeccakState) (D : ℕ → OsLvSp) {l : ℕ} (hl : l < c.levels.length) :
    ∃ ext : Bool, ∀ x ∈ osLevelSites c l (osLvA c l) (osLvSt c l) ext (osLvStartA A0 D l) (D l),
      x ∈ osSites c A0 D := by
  obtain ⟨e, h⟩ := osLevelsSites_sub c D 0 c.levels (osHead c).2 true A0 l hl
  rw [Nat.zero_add, Arm.levels_getElem_eq hl, lvStartAt_zero] at h
  exact ⟨e, h⟩

theorem osRoundsSites_last (c : OsCfg) : ∀ (i n : ℕ) (s : OsSt) (ext : Bool) (A : KeccakState) (xs : List E),
    n ≠ 0 → ∃ y ∈ osRoundsSites c i n s ext A xs,
      (osRounds c i n s).2.tok = y.out + 2 ∧ y.s.perm = osRoundsA n A xs
  | _, 0, _, _, _, _, h => absurd rfl h
  | _, 1, s, _, A, xs, _ =>
    ⟨⟨osMsg [] (osZ c), s.k + 20, osRoundC s.k, ⟨rdS3 A (xs.take 5), []⟩, false⟩,
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl,
      (roundState_rdS3 A (xs.take 5)).symm⟩
  | i, n + 2, s, _, A, xs, _ => by
    obtain ⟨y, hy, ht, hp⟩ := osRoundsSites_last c (i + 1) (n + 1) (osRound c i s).2 false
      (roundState A (xs.take 5)) (xs.drop 5) (by omega)
    exact ⟨y, List.mem_append_right _ hy, ht, hp⟩

/-- **The site ending level `l`'s rounds**: its output token the one after the rounds, its permutation the state
the level's message starts from. -/
theorem msgIn_site {c : OsCfg} (A0 : KeccakState) (D : ℕ → OsLvSp) {l : ℕ} (hl : l < c.levels.length)
    (hf : 0 < (osLvA c l).folds) :
    ∃ y ∈ osSites c A0 D, (osRndEnd c l).tok = y.out + 2 ∧ y.s.perm = osMsgInA c A0 D l := by
  obtain ⟨e, h⟩ := osSites_level A0 D hl
  obtain ⟨y, hy, ht, hp⟩ := osRoundsSites_last c (osLvA c l).foldsOff (osLvA c l).folds
    (osRates c l (osLvSt c l)).2 e (osLvStartA A0 D l) (D l).rw (by omega)
  exact ⟨y, h y (List.mem_append_left _ hy), ht, hp⟩

/-- **A non-final level's commitment site is the body's.** -/
theorem commit_site {c : OsCfg} (A0 : KeccakState) (D : ℕ → OsLvSp) {l : ℕ} (hl : l < c.levels.length)
    (hfin : l ≠ c.yrLevel) : osCommitSite c l (osRndEnd c l) (D l) ∈ osSites c A0 D := by
  obtain ⟨e, h⟩ := osSites_level A0 D hl
  refine h _ ?_
  simp only [osLevelSites, hfin, ↓reduceIte]
  exact List.mem_append_right _ List.mem_cons_self

/-- **A non-final level's `λ` site is the body's.** -/
theorem lam_site {c : OsCfg} (A0 : KeccakState) (D : ℕ → OsLvSp) {l : ℕ} (hl : l < c.levels.length)
    (hfin : l ≠ c.yrLevel) : osLamSite c (osLamSt c l (osLvA c l) (osLvSt c l)) (D l) ∈ osSites c A0 D := by
  obtain ⟨e, h⟩ := osSites_level A0 D hl
  refine h _ ?_
  simp only [osLevelSites, hfin, ↓reduceIte]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

end
end LeanVM.Guest.B1.Whir
