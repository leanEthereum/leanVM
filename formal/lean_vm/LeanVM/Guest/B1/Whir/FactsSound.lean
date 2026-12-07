/-
  LeanVM.Guest.B1.Whir.FactsSound

  From a candidate's checked facts, its callees' meanings and its semantic facts (the vanishing
  tables, the high parts' normalizers, the loop helpers): `LevelsOk` and `FinStaticS`.
-/

module

public import LeanVM.Guest.B1.Whir.Levels
import LeanVM.Guest.B1.Whir.FinishSound
import LeanVM.Guest.B1.Whir.Flatness
public import LeanVM.Guest.B1.Whir.Witness
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.open_stacked__L
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.Facts
public import LeanVM.Guest.B1.Place.LsTable
public import LeanVM.Guest.B1.Whir.Finish
public import LeanVM.Guest.B1.Whir.Vanish
public import LeanVM.Guest.B1.Whir.InterfaceW
import LeanVM.Protocol.Compile.Prog
import Mathlib.Data.List.GetD

/-!
## `open_stacked__L{m}` computes `whirOpen`, from its configuration's facts and its callees'  meanings.
-/

/-!
# A candidate, soundly

`open_generic`: a specialization whose body is the template at `c` (`osBody c`), whose levels
have their facts and callees (`LevelsOk`) and their rows at the rate's selector (`LvRate`), and
whose finish has its static facts (`FinStaticS`): a call establishes `OpenOutW` at the
witness's words and openings. The head stores the root's halves and starts
level `0` (`osHead_roots`, `LvIn`); the levels and the closing rounds run `whirLevelsOpen`
(`osLevels_sound`); the finish returns the terminal (`osFinish_sound`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-! ## The pieces of the witness -/

theorem whirOpen_eq {μ r : ℕ} {cfg : List Whir.Level} (hdc : Whir.ladder μ r = some cfg)
    (target : E) :
    whirOpen μ r target = whirLevelsOpen μ ((cfg.head?.map (·.fold)).getD 0) 0 cfg ⟨target, [], []⟩ := by
  simp only [whirOpen, hdc, Verifier.liftOption, VerifierProgram.bind_eq, VerifierProgram.ret_bind]

theorem zipIdx_words (c : OsCfg) : ∀ (lvs : List OsLv) (k : ℕ),
    ((lvs.zipIdx k).map fun (p : OsLv × ℕ) ↦ lvWords c p.2 p.1).sum = lvsWords c k lvs
  | [], _ => rfl
  | lv :: rest, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_words c rest (k + 1), lvsWords]

theorem osWordsLen_eq (c : OsCfg) : osWordsLen c = lvsWords c 0 c.levels + 2 * c.yrLog := by
  rw [osWordsLen, ← zipIdx_words c c.levels 0]

theorem osReadN_of_readsAt {p : E} {xs : List E} (h : ReadsAt rd p xs) :
    osReadN rd p xs.length = xs := by
  refine List.ext_getElem (by simp [osReadN]) fun i h1 h2 ↦ ?_
  simp only [osReadN, List.getElem_map, List.getElem_range, osMemRead]
  rw [(h i h2).2]
  rfl

/-! ## The head -/

theorem osHead_roots {c : OsCfg} (h : AllOk C rd σ (osHead c).1) :
    LoadHolds rd (σ (.n (osRoots c))) 0 (σ (.n (valf% «open_stacked» "commit_root_0"))) ∧ LoadHolds rd (σ (.n (osRoots c))) 1 (σ (.n (valf% «open_stacked» "commit_root_1"))) := by
  have m1 : osLd 7 (osRoots c) 0 ∈ (osHead c).1 := by simp [osHead]
  have m2 : osLd 8 (osRoots c) 1 ∈ (osHead c).1 := by simp [osHead]
  exact ⟨(holds_load _ _ _).mp (h _ m1), (holds_load _ _ _).mp (h _ m2)⟩

theorem osHead_st (c : OsCfg) : (osHead c).2 =
    { k := osPadV c + 5, fs := [1, 2, 3, 4, 5], cb := osCur, co := 0, claim := 6, pad := some (osPadV c),
      mats := [] } := rfl

theorem osHead_pad {c : OsCfg} (h : AllOk C rd σ (osHead c).1) : PadOk σ (some (osPadV c)) := by
  have hp : AllOk C rd σ (osPad none (osPadV c)).1 := fun s hs ↦ h s (by
    unfold osHead; simp [hs])
  exact osPad_ok (fun p hp ↦ by simp at hp) hp

/-- The head's lane count statements (`osLanes`, `osLanesChk`). -/
theorem osHead_lanes {c : OsCfg} (h : AllOk C rd σ (osHead c).1) :
    AllOk C rd σ (osLanes c) ∧ AllOk C rd σ (osLanesChk c) :=
  ⟨fun s hs ↦ h s (by unfold osHead; simp [hs]), fun s hs ↦ h s (by unfold osHead; simp [hs])⟩

/-! ## A candidate -/

/-- The finish's static facts and the meanings of `fold_final_msg`, `is_zero` and
`level_residual_slow`. -/
structure FinStaticS (rd : Reader) (C : CallRel) (c : OsCfg) : Prop where
  n2 : 2 ≤ c.levels.length
  yr : c.yrLevel = c.levels.length - 1
  ylog : 1 ≤ c.yrLog
  ylen : 2 ^ c.yrLog = c.yrLen
  lv : ∀ i < c.yrLevel, LvFin c (c.levels.getD i default) (c.levels.getD (i + 1) default)
  res : ∀ i < c.yrLevel, ∀ a r,
    a.getD 4 0 = gen ^ ((c.levels.getD i default).queries / resBatch) →
    a.getD 5 0 = gen ^ ((c.levels.getD i default).queries % resBatch) →
    C (osResidualName (c.levels.getD i default)) a r →
    MeaningLevelResidual (c.levels.getD i default).queries (c.levels.getD i default).logCols
      (c.levels.getD i default).folds (c.levels.getD i default).highBits rd a r
  nlen : c.levels.length ≤ 64
  nF : lvsFolds c.levels = c.nFolds
  lane : (c.levels.headD default).folds ≤ c.nFolds
  mu40 : c.nFolds + c.yrLog ≤ pointCap
  ffm : ∀ a r, C (foldFinalMsgName c.yrLog) a r → MeaningFoldFinalMsg c.yrLog rd a r
  iz : ∀ a r, C fn_idx% «is_zero» a r → MeaningIsZero a r
  slow : ∀ i < c.yrLevel, ∀ a r, C (osSlowName c (c.levels.getD i default)) a r →
    SlowRet (c.levels.getD i default).queries (c.levels.getD i default).prefixLen c.yrLog
      (c.levels.getD i default).vanish rd a r

/-- **A candidate, soundly**: from its body, its levels' facts, callees and rows at the rate's
selector, its finish's facts and its head's pin of the lane count (`hpin`, `osLanes_pin`), a call
establishes `OpenOutW` at the witness's words and openings, each level's openings agreeing where
they meet. -/
theorem open_generic {V : FrameMap} (hU : UnfoldsV rd C V)
    {c : OsCfg} {μ r lanes : ℕ} {cfg : List Whir.Level} (hdc : Whir.ladder μ r = some cfg)
    (hmu : c.nFolds + c.yrLog = μ)
    (hshape : stackShape μ r = ((c.levels.headD default).depth, lvWidth 0 (c.levels.headD default)))
    (hoff0 : (c.levels.headD default).foldsOff = 0)
    (hlane : (cfg.head?.map (·.fold)).getD 0 = (c.levels.headD default).folds)
    (hw0 : lvWidth 0 (c.levels.headD default) = lanes0)
    (hLOk : LevelsOk rd C σ c μ 0 c.levels cfg) (hFS : FinStaticS rd C c)
    (hpin : AllOk C rd σ (osLanes c) → AllOk C rd σ (osLanesChk c) →
      lanes ≤ lanes0 ∧ lanes0 - lanes < zeroLanesCap ∧ σ (.n (osZeros c)) = gen ^ (lanes0 - lanes))
    {fn : Fn} (hfp : fn.params = osParams 13) (hfb : fn.body = osBody c)
    {root : Digest256} {sel : E} {fs : List E} {target root0 root1 gtot cur tabs sq : E}
    {rets : List E}
    (hfs : fs.length = 5) (hroot : (root0, root1) = digestHalves root) (hwt : WinTabs rd tabs)
    (hst : SplitTabs rd tabs)
    (hp : fn.params.map σ = sel :: fs ++ [target, root0, root1, gtot, cur, tabs, sq])
    (hh : Stmt.HoldsList C rd σ fn.body False (fun rs ↦ rs = rets)) :
    OpenOutW rd μ r lanes root fs target cur rets
      (osReadN rd (σ (.n (valf% «open_stacked» "cursor@1"))) (osWordsLen c))
      (osLevelsW rd V σ c 0 c.levels (osHead c).2) := by
  -- the parameters
  obtain ⟨f0, f1, f2, f3, f4, rfl⟩ : ∃ f0 f1 f2 f3 f4, fs = [f0, f1, f2, f3, f4] := by
    match fs, hfs with
    | [f0, f1, f2, f3, f4], _ => exact ⟨f0, f1, f2, f3, f4, rfl⟩
  rw [hfp] at hp
  simp only [osParams, List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, List.cons.injEq, and_true] at hp
  obtain ⟨-, p0, p1, p2, p3, p4, p5, p6, p7, -, p8, p9, -⟩ := hp
  -- the body
  rw [hfb, osBody_eq, holdsList_flat_ret _ (osBodyA_flat c)] at hh
  obtain ⟨hA, hret⟩ := hh
  simp only [osBodyA, allOk_append] at hA
  obtain ⟨hH, hL, hT, hFin⟩ := hA
  obtain ⟨lv0, rest, hlv⟩ : ∃ lv0 rest, c.levels = lv0 :: rest := by
    rcases h : c.levels with _ | ⟨lv0, rest⟩
    · have := hFS.n2; rw [h] at this; simp at this
    · exact ⟨lv0, rest, rfl⟩
  have hhead : c.levels.headD default = lv0 := by rw [hlv]; rfl
  rw [hhead] at hshape hoff0 hlane
  -- level 0's start
  obtain ⟨hr0, hr1⟩ := osHead_roots hH
  have hwt' : WinTabs rd (σ (.n osTabs)) := by rw [show osTabs = 11 from rfl, p9]; exact hwt
  have hst' : SplitTabs rd (σ (.n osTabs)) := by rw [show osTabs = 11 from rfl, p9]; exact hst
  obtain ⟨hl1, hl2⟩ := osHead_lanes hH
  obtain ⟨hln, hlz, hzv⟩ := hpin hl1 hl2
  rw [hhead] at hw0
  have hin : LvIn rd σ c 0 lv0 (osHead c).2 ⟨target, [], []⟩ [] [(root, stackRow μ r lanes)] root
      lanes := by
    have hpd := osHead_pad hH
    rw [osHead_st]
    refine ⟨rfl, Nat.zero_le _, hpd, ⟨_, rfl⟩, matsOk_nil σ, ?_, ?_,
      fun j h ↦ absurd h (by simp), rfl, ?_, by rw [hw0]; exact hln,
      fun _ ↦ by rw [hw0]; exact ⟨hlz, hzv⟩, fun h ↦ absurd rfl h, ?_, ?_, rfl,
      fun r hr ↦ absurd hr (by simp), rfl⟩
    · simp [recsDeficit, p5]
    · simp [hoff0]
    · simp [stackRow, hshape]
    · rw [p6] at hr0; rw [← hroot]; exact hr0
    · rw [p7] at hr1; rw [← hroot]; exact hr1
  rw [hlv] at hL hT hLOk
  obtain ⟨xs, recs', gs, fold, T, R', hxl, hrd, hrun, hag, hrl, hrecs, -, hgl, hfch, hfm, hfl, hTr,
    hTl, hmT, es, hes, hesl, hesr⟩ :=
    osLevels_sound hU hwt' hst' lv0.folds 0 lv0 rest cfg _ _ [] _ root _ hLOk hin hL hT
  simp only [List.nil_append] at hrun hfch hfch
  -- the finish
  have hy : c.yrLevel = rest.length := by rw [hFS.yr, hlv]; simp
  have hFI : FinishIn rd C σ c (osTail c (osLevels c 0 (lv0 :: rest) (osHead c).2).2).2.2 gs T fold
      recs' := by
    refine ⟨hFS.n2, hFS.yr, hFS.ylog, hFS.ylen, by rw [hrl, hy], fun i hi ↦ ?_, hFS.lv,
      hFS.res, hFS.nlen,
      by rw [hgl, ← hFS.nF, hlv], hfch, hTl, hTr, hfm, by rw [hfl]; omega, hFS.lane,
      hFS.mu40, hFS.ffm, hFS.iz, hFS.slow⟩
    have hi' : i < recs'.length := by rw [hrl, ← hy]; exact hi
    have := hrecs i hi'
    rw [Nat.zero_add, ← hlv] at this
    rw [List.getD_eq_getElem recs' default hi']
    exact this
  rw [hlv] at hFin
  have hrts : ∀ i < c.yrLevel, RtOk σ
      ((osTail c (osLevels c 0 (lv0 :: rest) (osHead c).2).2).2.1.rts.getD i []) (c.levels.getD i default) := by
    intro i hi
    rw [hes, osHead_st]
    simp only [List.nil_append]
    rw [hlv]
    exact hesr i (by rw [hesl, ← hy]; omega)
  obtain ⟨pt, pt1, hrv, hpt, hpt1⟩ := osFinish_sound hFI hrts hmT hFin
  rw [hhead, hmu] at hpt hpt1
  -- the words and the openings
  have hcur : (osHead c).2.cur σ = cur := by
    rw [osHead_st]; simp [OsSt.cur, p8]
  rw [hcur] at hrd
  have hwords : osReadN rd (σ (.n (valf% «open_stacked» "cursor@1"))) (osWordsLen c) = xs := by
    rw [p8, osWordsLen_eq, hlv, ← hxl]
    exact osReadN_of_readsAt hrd
  rw [hwords, hlv]
  -- the run and the returns
  have hF0 : (osHead c).2.F σ = ⟨[f0, f1, f2, f3, f4], []⟩ := by
    rw [osHead_st]; simp [OsSt.F, p0, p1, p2, p3, p4]
  rw [hF0] at hrun
  have hrun2 : RunsWith (whirOpen μ r target) ⟨[f0, f1, f2, f3, f4], []⟩ xs
      (osLevelsW rd V σ c 0 (lv0 :: rest) (osHead c).2) [(root, stackRow μ r lanes)]
      ⟨rotPt gs T lv0.folds,
        (recs'.flatMap recGlued).foldl (fun w g ↦ w + g.scalar * g.weightAt ((gs ++ T).drop g.foldStart)) 0,
        multilinearEval (fold.take c.yrLen) T,
        σ (.n (osTail c (osLevels c 0 (lv0 :: rest) (osHead c).2).2).2.1.claim) +
          T.prod * recsDeficit recs' gs⟩
      ((osTail c (osLevels c 0 (lv0 :: rest) (osHead c).2).2).2.1.F σ) R' := by
    rw [whirOpen_eq hdc, hlane]; exact hrun
  refine ⟨_, _, R', hrd, hrun2, ?_, hag, pt, pt1, ?_, hpt, hpt1⟩
  · simp [hgl, hTl, ← hFS.nF, hlv, ← hmu]; have := hFS.lane; rw [hhead, ← hFS.nF, hlv] at this
    omega
  · rw [← hret, ← hrv]
    simp only [osBodyRet, hlv]

end
end LeanVM.Guest.B1.Whir

/-!
# The checked facts, used

* `Callees rd C σ`: the meanings of every deployed callee `open_stacked` calls, under a call
  relation `C`;
* `SemOk c`: the semantic facts of configuration `c`'s levels (`vanishOk`, `hsScale`'s values);
* `levelsOk_of`: `levelsB`, the two and the rows at the rate's selector give `LevelsOk`;
  `finStatic_of`: `CandOk` and them give `FinStaticS`.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.Verifier

@[expose] public section

/-- The deployed callees' meanings under `C`. -/
structure Callees (rd : Reader) (C : CallRel) (σ : Val) : Prop where
  gc : GcOk C rd σ
  msg : ∀ p ∈ omDeployed, ∀ a r, C (omName p) a r → MeaningOpeningMessage p.1 p.2 rd a r
  spf : ∀ n ∈ spfDeployed, ∀ a r, C (spfName n) a r → MeaningSqueezePointFrom n rd a r
  dec : ∀ p ∈ queryWindowsShapes, ∀ a r, WinTabs rd (a.getD 2 0) → coreProgram.Rel rd p.1 a r →
    MeaningDecodeQueryWindows p.2.1 p.2.2 rd a r
  cap : ∀ p ∈ merkleCapNames, ∀ a r, C p.1 a r → MeaningVerifyMerkleCap p.2 rd a r
  oq : ∀ p ∈ openingQueriesLoops, ∀ (V : FrameMap), UnfoldsV rd C V → ∀ cd n, 2 ≤ cd → cd ≤ 8 →
    1 ≤ n → n < 2 ^ 32 → ∀ args, C p.1 args [] → args.getD 7 0 = gen ^ (n - 1) →
      QueryRecsOk rd (args.getD 3 0) n (p.2.2.2.pd + cd) cd → SplitTabs rd (args.getD 4 0) →
      ∃ N odd, MeaningOpeningQueries p.2.2.2 cd n N odd rd
        (oqsOf p.2.2.2.oq odd level0RowFns level0RowsFns p.2.2.1 p.2.1 N rd (V p.1 args []) V)
        args []
  lrp : ∀ n, 1 ≤ n → n ≤ 2 ^ 11 → ∀ a r, C levelRepeatsName a r →
    MeaningLevelRepeats n rd a r
  ff : ∀ e ∈ ffTable, 1 ≤ e.2.2.1 → e.2.2.2.1 ≤ e.2.1 + 1 → ∀ a r, C e.1 a r →
    MeaningFinalFolds e.2.1 e.2.2.1 e.2.2.2.1 rd a r
  tail : ∀ a r, C fn_idx% «opening_tail_round» a r → MeaningOpeningTailRound rd a r
  ffm : ∀ p ∈ foldFinalMsgNames, ∀ a r, C p.1 a r → MeaningFoldFinalMsg p.2 rd a r
  iz : ∀ a r, C fn_idx% «is_zero» a r → MeaningIsZero a r
  slow : ∀ e ∈ lrsTable, ∀ a r, C e.1 a r → ∀ Q, resBatch ≤ Q → Q < ordG → SlowRet Q e.2.1 e.2.2.1 e.2.2.2.1 rd a r

/-- A candidate's semantic facts. -/
structure SemOk (c : OsCfg) : Prop where
  van : ∀ l < c.levels.length,
    vanishOk (c.levels.getD l default).vanish ((c.levels.getD l default).logCols + 1) = true
  hsm : ∀ l < c.yrLevel, ∀ c' < (c.levels.getD l default).folds,
    K.ofBits (hsScale (c.levels.getD l default).vanish (c.levels.getD l default).highBits c'
      (vanishInv ((c.levels.getD l default).vanish + (c.levels.getD l default).logCols))) =
      ((subspaceRoots (c.levels.getD l default).logCols).getD (c.levels.getD l default).logCols 0)⁻¹ *
        hsNorm (c.levels.getD l default).logCols (c.levels.getD l default).highBits c'
  hsn : ∀ i < c.yrLen + (c.levels.getD c.yrLevel default).folds,
    K.ofBits (hsScale (c.levels.getD c.yrLevel default).vanish (c.yrLog + 1) i 1) =
      hsNorm c.yrLog (c.yrLog + 1) i

/-- A level's queries' callees, from the deployed callees' meanings. -/
theorem qCalls_of {rd : Reader} {C : CallRel} {σ : Val} (hcal : Callees rd C σ) {lvl : ℕ}
    {lv : OsLv} (hcap : (merkleCapName lv.capDepth, lv.capDepth) ∈ merkleCapNames)
    (hq0 : 0 < lv.queries) (hq11 : lv.queries ≤ 2 ^ 11) : QCalls rd C lvl lv := by
  refine ⟨fun a r hc ↦ hcal.cap _ hcap a r hc, fun V hU loop first sh hsh args hc h7 hrec hst ↦ ?_,
    fun a r hc ↦ hcal.lrp lv.queries hq0 hq11 a r hc⟩
  obtain ⟨hmem, -, -, -, hspd, hcd2, hcd8, hcdd⟩ := id hsh
  have hpdd : sh.pd + lv.capDepth = lv.depth := by rw [hspd]; omega
  exact hcal.oq _ hmem V hU lv.capDepth lv.queries hcd2 hcd8 hq0 (lt_of_le_of_lt hq11 (by decide)) args
    hc h7 (by rw [hpdd]; exact hrec) hst

theorem drop_cons_getD {l : List OsLv} {k : ℕ} {lv : OsLv} {rest : List OsLv}
    (h : l.drop k = lv :: rest) : l.getD k default = lv ∧ k < l.length ∧ l.drop (k + 1) = rest := by
  have hk : k < l.length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (by omega)] at h
    simp at h
  refine ⟨?_, hk, ?_⟩
  · rw [List.getD_eq_getElem _ _ hk]
    have := congrArg List.head? h
    rw [List.head?_drop, List.getElem?_eq_getElem hk] at this
    simpa using this
  · rw [← List.drop_drop, h]; rfl

theorem lvFin_of {c : OsCfg} {logN lvl : ℕ} {lv lv' : OsLv} {level next : Whir.Level}
    (h : MidOk c logN lvl lv level next lv') (hv : vanishOk lv.vanish (lv.logCols + 1) = true)
    (hs : ∀ c' < lv.folds, K.ofBits (hsScale lv.vanish lv.highBits c' (vanishInv (lv.vanish + lv.logCols))) =
      ((subspaceRoots lv.logCols).getD lv.logCols 0)⁻¹ * hsNorm lv.logCols lv.highBits c') :
    LvFin c lv lv' := by
  have ⟨_, _, _, h1, _, _, _, hqu, _, _, _, _, h2, _, _, _, _, _, _, _, _, h3, _, _, _, _, _, _, _,
    _, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h
  exact ⟨h4, h5, h6, h7, h3, h1, h8, h9, h10, h11, h12, h2, hqu, h13, vanish_val hv, vanish_inv hv, hs⟩

/-- **The levels' facts and callees** from the checked facts and the rows at the rate's
selector. -/
theorem levelsOk_of {rd : Reader} {C : CallRel} {σ : Val} {c : OsCfg} {logN : ℕ}
    (hcal : Callees rd C σ) (hsem : SemOk c) (hle : CallRel.Le C (coreProgram.Rel rd))
    (hrate : ∀ i < c.levels.length, LvRate σ c i (c.levels.getD i default)) :
    ∀ (lvl : ℕ) (lvs : List OsLv) (cfg : List Whir.Level), c.levels.drop lvl = lvs →
      levelsB c logN lvl lvs cfg = true → LevelsOk rd C σ c logN lvl lvs cfg
  | lvl, [lv], [level], hd, hb => by
    simp only [levelsB, decide_eq_true_eq] at hb
    obtain ⟨hlv, hk, -⟩ := drop_cons_getD hd
    have ⟨hfin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hpwQ,
      hq, hq128, hd64, hvan0, hff, hnhs1, h64, hn2, hlc, hom, hlp, hlq, hcap⟩ := hb
    have hvan := hsem.van lvl hk
    rw [hlv] at hvan
    have hr := hrate lvl hk
    rw [hlv] at hr
    refine ⟨⟨hfin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hpwQ,
      ⟨_, _, _, qshOk_sound hq⟩, hq128.1, hq128.2, hd64, hlc, fun i hi ↦ ?_, h64, hn2,
      fun i hi ↦ ?_⟩, ?_⟩
    · rw [hlc] at hvan
      rw [osVals_getD hi, word_eOfNat, eOfNat, ← vanish_val hvan i (by omega), hvan0]
    · have := hsem.hsn i (by rw [← hfin, hlv]; exact hi)
      rwa [← hfin, hlv] at this
    · refine ⟨hcal.gc, fun a r hc ↦ ?_, hr,
        fun a r hw hS hc ↦ lp_sound (lpOk_fn hlp).1 (lpOk_fn hlp).2 h10 h12 h13
          (fun a r ha hc ↦ hcal.dec _ hlp.2 a r ha hc) hw hS (hle _ _ _ hc),
        lqOk_fn hlq, qCalls_of hcal hcap h6 hq128.1,
        fun a r hc ↦ hcal.ff _ ((ff_mem _ _ _ _).mpr hff) hnhs1
          (by show c.yrLog + 1 ≤ lv.logCols + 1; omega) a r hc, hcal.tail⟩
      exact hcal.msg _ hom a r hc
  | lvl, lv :: lv' :: lvs, level :: next :: cfg, hd, hb => by
    simp only [levelsB, Bool.and_eq_true, decide_eq_true_eq] at hb
    obtain ⟨hm, hrest⟩ := hb
    obtain ⟨hlv, hk, hd'⟩ := drop_cons_getD hd
    have hr := hrate lvl hk
    rw [hlv] at hr
    have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, hq, h23, h24, hom, hspf, hlp, hlq, hcap, _⟩ := hm
    refine ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
        h20, h21, h22, ⟨_, _, _, qshOk_sound hq⟩, h23.1, h23.2, h24⟩, ?_,
      levelsOk_of hcal hsem hle hrate (lvl + 1) (lv' :: lvs) (next :: cfg) hd' hrest⟩
    refine ⟨hcal.gc, fun a r hc ↦ ?_, fun a r hc ↦ ?_, hr,
      fun a r hw hS hc ↦ lp_sound (lpOk_fn hlp).1 (lpOk_fn hlp).2 h11 h14 h15
        (fun a r ha hc ↦ hcal.dec _ hlp.2 a r ha hc) hw hS (hle _ _ _ hc),
      lqOk_fn hlq, qCalls_of hcal hcap h7 h23.1, hcal.iz⟩
    · exact hcal.msg _ hom a r hc
    · exact hcal.spf _ hspf a r hc
  | _, [], _, _, hb => by simp [levelsB] at hb
  | _, [_], [], _, hb => by simp [levelsB] at hb
  | _, [_], _ :: _ :: _, _, hb => by simp [levelsB] at hb
  | _, _ :: _ :: _, [], _, hb => by simp [levelsB] at hb
  | _, _ :: _ :: _, [_], _, hb => by simp [levelsB] at hb

/-- `levelsB` gives every non-final level's `MidOk`. -/
theorem midOk_of {c : OsCfg} {logN : ℕ} :
    ∀ (lvl : ℕ) (lvs : List OsLv) (cfg : List Whir.Level), levelsB c logN lvl lvs cfg = true →
      ∀ i, i + 1 < lvs.length → ∃ level next, MidOk c logN (lvl + i) (lvs.getD i default) level next
        (lvs.getD (i + 1) default)
  | lvl, [lv], [level], _, i, hi => by simp at hi
  | lvl, lv :: lv' :: lvs, level :: next :: cfg, hb, i, hi => by
    simp only [levelsB, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases i with _ | i
    · exact ⟨level, next, by simpa using hb.1⟩
    · obtain ⟨l, n, h⟩ := midOk_of (lvl + 1) (lv' :: lvs) (next :: cfg) hb.2 i (by simp at hi ⊢; omega)
      refine ⟨l, n, ?_⟩
      rw [show lvl + (i + 1) = lvl + 1 + i by ring]
      simpa using h
  | _, [], _, hb, _, _ => by simp [levelsB] at hb
  | _, [_], [], hb, _, _ => by simp [levelsB] at hb
  | _, [_], _ :: _ :: _, hb, _, _ => by simp [levelsB] at hb
  | _, _ :: _ :: _, [], hb, _, _ => by simp [levelsB] at hb
  | _, _ :: _ :: _, [_], hb, _, _ => by simp [levelsB] at hb

/-- **The finish's static facts** from the checked facts. -/
theorem finStatic_of {rd : Reader} {C : CallRel} {σ : Val} {m ri μ r : ℕ} {cfg : List Whir.Level}
    (hcal : Callees rd C σ) (hsem : SemOk (osCfgR m ri)) (hle : CallRel.Le C (coreProgram.Rel rd))
    (h : CandOk m ri μ r cfg) (hsl : lsInB (osCfgR m ri) = true) : FinStaticS rd C (osCfgR m ri) := by
  have ⟨_, _, _, _, hn2, hyr, hyl, hyn, hnF, hla, h40, hffm, hlen, hlv, _, _⟩ := h
  refine ⟨hn2, hyr, hyl, hyn, fun i hi ↦ ?_, fun i hi a r hB hR hc ↦ ?_, hlen, hnF, hla, h40,
    fun a r hc ↦ hcal.ffm _ hffm a r hc, hcal.iz, fun i hi a r hc ↦ ?_⟩
  · obtain ⟨level, next, hm⟩ := midOk_of 0 _ cfg hlv i (by omega)
    rw [Nat.zero_add] at hm
    exact lvFin_of hm (hsem.van i (by omega)) (hsem.hsm i hi)
  · obtain ⟨level, next, hm⟩ := midOk_of 0 _ cfg hlv i (by omega)
    rw [Nat.zero_add] at hm
    have ⟨_, _, _, h1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hlr, _, _, _, _, _, h2, h3, h4, _, _⟩ := hm
    exact lr_sound (lrOk_fn hlr).1 (lrOk_fn hlr).2.1 (lrOk_fn hlr).2.2 hlr.2.1 hlr.2.2 h1 h2 h3 h4
      hB hR (hle _ _ _ hc)
  · obtain ⟨level, next, hm⟩ := midOk_of 0 _ cfg hlv i (by omega)
    rw [Nat.zero_add] at hm
    have ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hlr, _⟩ := hm
    obtain ⟨e, he, h1, h2, h3, h4⟩ := lsIn_of hsl hi
    rw [← h1] at hc
    have := hcal.slow e he a r hc _ hlr.2.1 hlr.2.2
    rwa [h2, h3, h4] at this

end
end LeanVM.Guest.B1.Whir
