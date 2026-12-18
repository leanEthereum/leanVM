/-
  LeanVM.Guest.B1.Whir.CHonStep

  A level of open_stacked's body at the honest data's values: from the start the levels keep
  (`QAt`) to the next, its allocation and its helpers' dispatches (`RAt`).
-/

module

public import LeanVM.Guest.B1.Whir.CHonAlloc
public import LeanVM.Guest.B1.Whir.CHonLvC
public import LeanVM.Guest.B1.Whir.CFinEval

/-!
# A level's step

`QAt h Sp b tabs cur xs l st σ`: the state `st` before level `l` (`osStAt`), its invariants, the
head's buffers' pointers at `b`, the window table, the rate's selector at every level, the claim
and the cursor at the honest data's (`OsHD.claimAt`, `xsAt`), the sponge holding the run's state
`OsHD.SAt l` on every memory holding the sponge's data `Sp` (`SpHeld`).
`RAt h b tabs l pt rt σ'`: level `l`'s allocation (`bufsAt`, the final level's only) and its dispatches into
`level_positions` (through the pointer `pt`, returning `rt`) and `level_queries` at their honest
values, as `OsHelperVals` states them.

`lvMid_step`, `lvFin_step`: a level's block from `QAt l` to `QAt (l + 1)` and `RAt l`, from its
calls and memory (`MidC`, `FinC`) at the honest values from the sponge's state `OsHD.SAt l`
and the honest data's equalities, with the level's calls' values (`cvMid`, `cvFin`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Protocol LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile

@[expose] public section

namespace OsHD

variable (h : OsHD)

/-- Level `l`'s `λ`. -/
def lamAt (l : ℕ) : E := (h.L l).lam h.logN

end OsHD

/-- **The start of level `l`.** -/
structure QAt (h : OsHD) (Sp : OsSpD) (b : ℕ) (tabs cur : E) (xs : List E) (l : ℕ) (st : OsSt)
    (σ : Val) : Prop where
  eq : st = osStAt h.c l
  ok : st.Ok h.c σ
  ptr : ∀ i < 7, σ (.n (osB h.c + 12 + 2 * i)) = osPtrA h.c b i
  qp : σ (.n (osQpos h.c)) = osPtrA h.c b osIxQposA
  tabs : σ (.n osTabs) = tabs
  zs : σ (.n (osZeros h.c)) = gen ^ h.z
  rate : ∀ l' < h.c.levels.length, LvRate σ h.c l' (h.c.levels.getD l' default)
  claim : σ (.n st.claim) = h.claimAt l
  cur : st.cur σ = cur * gen ^ (xs.length - (h.xsAt l).length)
  co : st.co ≤ 4 * l
  /-- The sponge: the run's state, a run under `run`, else at the pointer. -/
  sp : ∀ rd, OsSpMemA rd h.c Sp → SpHeld rd σ st.run st.sp (h.SAt l)
  /-- A run past level `0`, the last `λ`'s; at level `0` the parameter pointer. -/
  run : l ≠ 0 → l ≤ h.c.yrLevel → st.run = true
  first : l = 0 → st.run = false ∧ σ (.n st.sp) = Sp.fs0
  /-- After the levels, the pointer `level_positions` returned last. -/
  last : l = h.c.yrLevel + 1 → st.run = false ∧ σ (.n st.sp) = Sp.fin.tq
  rtl : st.rts.length = l
  rts : ∀ l' < l, RtVals σ st.rts st.k l' (h.c.levels.getD l' default)

theorem QAt.agree {h : OsHD} {Sp : OsSpD} {b : ℕ} {tabs cur : E} {xs : List E} {l : ℕ} {st : OsSt}
    {σ σ' : Val} (hq : QAt h Sp b tabs cur xs l st σ) (ha : AgreeBelow st.k σ σ') :
    QAt h Sp b tabs cur xs l st σ' := by
  have k33 := hq.ok.sf.kB
  obtain ⟨e1, e3, e4⟩ := OsSt.agree hq.ok.sf.below ha
  refine ⟨hq.eq, hq.ok.agree ha, fun i hi ↦ by rw [ha _ (by omega)]; exact hq.ptr i hi,
    by rw [ha _ (by show osB h.c + 34 < st.k; omega)]; exact hq.qp,
    by rw [ha _ (by show 7 < st.k; simp only [osB] at k33; omega)]; exact hq.tabs,
    by rw [ha _ (osZeros_lt k33)]; exact hq.zs, fun l' hl' ↦ ?_,
    by rw [e3]; exact hq.claim, by rw [e4]; exact hq.cur, hq.co,
    fun rd hm ↦ OsSt.spHeld_agree hq.ok.sf.below ha (hq.sp rd hm), hq.run,
    fun h1 ↦ ⟨(hq.first h1).1, by rw [ha _ (hq.ok.sf.below.sp)]; exact (hq.first h1).2⟩,
    fun h1 ↦ ⟨(hq.last h1).1, by rw [ha _ (hq.ok.sf.below.sp)]; exact (hq.last h1).2⟩, hq.rtl,
    fun l' hl' ↦ (hq.rts l' hl').agree le_rfl ha⟩
  obtain ⟨ri, hri, hx, hlen, hlv⟩ := hq.rate l' hl'
  exact ⟨ri, hri, by rw [ha _ (show 0 < st.k by omega)]; exact hx, hlen, hlv⟩

/-- **Level `l`'s allocation and its helpers' dispatches' values**, `level_positions` through the
pointer `pt`, returning `rt`. -/
def RAt (h : OsHD) (b : ℕ) (tabs : E) (l : ℕ) (pt rt : E) (σ' : Val) : Prop :=
  let c := h.c
  let lv := c.levels.getD l default
  AllocsAt σ' (osLevel c l lv (osStAt c l)).1 = (if l = c.yrLevel then bufsAt c b 9 1 else []) ∧
  (osLpCallOf c l).1.map σ' = [h.word l 0, pt, osPtrA c b osIxQposA * gen ^ lv.posOff, tabs, gen ^ lv.squeezes] ∧
  (osLpCallOf c l).2.map σ' = [rt] ∧
  (osLqCallOf c l).1.map σ' =
    [if l = c.yrLevel then 0 else h.lamAt l,
      osPtrA c b osIxFchA * gen ^ lv.foldsOff, osHsPtrA c b l,
      osPtrA c b osIxQposA * gen ^ lv.posOff, gen ^ h.z, tabs] ∧
  (osLqCallOf c l).2.map σ' =
    [(digestHalves (h.root l)).1, (digestHalves (h.root l)).2,
      (if l = c.yrLevel then 0 else h.lamAt l) ^ lv.queries]

/-! ## The states -/

theorem osStFrom_get (c : OsCfg) : ∀ (lvl : ℕ) (lvs : List OsLv) (s : OsSt) (i : ℕ), i < lvs.length →
    osStFrom c lvl lvs s (i + 1) = (osLevel c (lvl + i) (lvs.getD i default) (osStFrom c lvl lvs s i)).2
  | _, [], _, _, h => absurd h (by simp)
  | lvl, lv :: rest, s, 0, _ => by simp [osStFrom, osLevels]
  | lvl, lv :: rest, s, i + 1, h => by
    rw [osStFrom_succ, osStFrom_succ, osStFrom_get c (lvl + 1) rest _ i (by simp at h; omega)]
    simp only [List.getD_cons_succ, show lvl + 1 + i = lvl + (i + 1) by ring]

/-- A level adds at most four to the cursor's offset. -/
theorem osLevel_co (c : OsCfg) (lvl : ℕ) (lv : OsLv) (st : OsSt) :
    (osLevel c lvl lv st).2.co ≤ st.co + 4 := by
  have hr := (osRndSt_fields c lvl lv st).2.2
  by_cases hf : lvl = c.yrLevel
  · have e : (osLevel c lvl lv st).2 = (osQueries c lvl lv (osHsFinal c lv (osPositions c lvl
        (osQGrind (osFinalMsg c (osRndSt c lvl lv st)).2).2).2).2).2 := by
      simp only [osLevel, hf, ↓reduceIte]; rfl
    rw [e, (osQueries_fields c lvl lv _).2.2.2.2.2.2.2]
    show 0 ≤ _
    omega
  · have e : (osLevel c lvl lv st).2 = (osGlue c lvl (osQueries c lvl lv (osLam (osPositions c lvl
        (osQGrind (osCommit c lvl lv (osRndSt c lvl lv st)).2).2).2).2).2).2 := by
      simp only [osLevel, hf, ↓reduceIte]; rfl
    rw [e]
    show (osQueries c lvl lv _).2.co ≤ _
    rw [(osQueries_fields c lvl lv _).2.2.2.2.2.2.2]
    show (osCommit c lvl lv (osRndSt c lvl lv st)).2.co ≤ _
    rw [(osCommit_lt c lvl lv _).2.2.2.2]
    omega

/-! ## The allocations' values -/

theorem logG_gw {e : ℕ} (he : e < 2 ^ 64 - 1) : logG (gw e) = e := by
  rw [gw_eq (show e < u128Bound by unfold u128Bound; omega), logG_gen_pow he]

theorem allocsAt_one {σ : Val} {ss : List Stmt} {a1 s1 : ℕ}
    (hf : ss.filterMap Stmt.allocSz = [(.n a1, .inr (.n s1))]) :
    AllocsAt σ ss = [(σ (.n a1), logG (σ (.n s1)))] := by
  simp [AllocsAt, hf]

theorem allocsAt_nil {σ : Val} {ss : List Stmt} (hf : ss.filterMap Stmt.allocSz = []) :
    AllocsAt σ ss = [] := by
  simp [AllocsAt, hf]

/-! ## The sponge's memory -/

/-- The parameter pointer names the state entering level `0`. -/
theorem OsSpMemA.fs0 {rd : Reader} {c : OsCfg} {Sp : OsSpD} (h : OsSpMemA rd c Sp) :
    PtrAt rd Sp.fs0 Sp.S0 := h.1

/-! ## A non-final level -/

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-- The next level's start from a level's block: the state's invariants, pointers, rates and
`level_rate` values. -/
theorem QAt.next {h : OsHD} {Sp : OsSpD} {b : ℕ} {tabs cur : E} {xs : List E} {l : ℕ} {st : OsSt} {σ σ' : Val}
    (hq : QAt h Sp b tabs cur xs l st σ) (hl : l < h.c.levels.length)
    (hstep : OsStep h.c σ σ' st (osLevel h.c l (h.c.levels.getD l default) st).2)
    (hk9 : osRatesK st + 9 ≤ (osLevel h.c l (h.c.levels.getD l default) st).2.k)
    (hpo : (h.c.levels.getD l default).posOff < u128Bound) (hqu : (h.c.levels.getD l default).queries < u128Bound)
    (hrv : ∀ j < 4, σ' (.n (osRatesK st + 2 * j + 1)) = gw ((osRateVals (h.c.levels.getD l default)).getD j 0))
    (hcl : σ' (.n (osLevel h.c l (h.c.levels.getD l default) st).2.claim) = h.claimAt (l + 1))
    (hcur : (osLevel h.c l (h.c.levels.getD l default) st).2.cur σ' =
      cur * gen ^ (xs.length - (h.xsAt (l + 1)).length))
    (hsp : ∀ rd, OsSpMemA rd h.c Sp → SpHeld rd σ' (osLevel h.c l (h.c.levels.getD l default) st).2.run
      (osLevel h.c l (h.c.levels.getD l default) st).2.sp (h.SAt (l + 1)))
    (hrun : l + 1 ≤ h.c.yrLevel → (osLevel h.c l (h.c.levels.getD l default) st).2.run = true)
    (hlast : l + 1 = h.c.yrLevel + 1 → (osLevel h.c l (h.c.levels.getD l default) st).2.run = false ∧
      σ' (.n (osLevel h.c l (h.c.levels.getD l default) st).2.sp) = Sp.fin.tq) :
    QAt h Sp b tabs cur xs (l + 1) (osLevel h.c l (h.c.levels.getD l default) st).2 σ' := by
  have k33 := hq.ok.sf.kB
  have hrts := osLevel_fields h.c l (h.c.levels.getD l default) st
  have hco : (osLevel h.c l (h.c.levels.getD l default) st).2.co ≤ 4 * (l + 1) := by
    have := osLevel_co h.c l (h.c.levels.getD l default) st
    have := hq.co
    omega
  refine ⟨?_, hstep.ok, fun i hi ↦ by rw [hstep.agree _ (by omega)]; exact hq.ptr i hi,
    by rw [hstep.agree _ (by show osB h.c + 34 < st.k; omega)]; exact hq.qp,
    by rw [hstep.agree _ (by show 7 < st.k; simp only [osB] at k33; omega)]; exact hq.tabs,
    by rw [hstep.agree _ (osZeros_lt k33)]; exact hq.zs, fun l' hl' ↦ ?_, hcl, hcur, hco, hsp,
    fun _ h1 ↦ hrun h1, fun h1 ↦ absurd h1 (by omega), hlast, by rw [hrts, List.length_append, hq.rtl]; rfl, fun l' hl' ↦ ?_⟩
  · rw [hq.eq, osStAt, osStAt, osStFrom_get h.c 0 h.c.levels _ l hl, Nat.zero_add]
  · obtain ⟨ri, hri, hx, hlen, hlv'⟩ := hq.rate l' hl'
    exact ⟨ri, hri, by rw [hstep.agree _ (show 0 < st.k by omega)]; exact hx, hlen, hlv'⟩
  · rw [hrts]
    rcases Nat.lt_or_ge l' l with h1 | h1
    · exact ((hq.rts l' h1).agree hstep.le hstep.agree).append _ (by rw [hq.rtl]; exact h1)
    · obtain rfl : l' = l := by omega
      exact rtVals_new hq.rtl (by omega) hpo hqu hrv

/-- **A non-final level's step.** -/
theorem lvMid_step {h : OsHD} {Sp : OsSpD} {b : ℕ} {tabs cur : E} {xs : List E} {l : ℕ} (hS : BodyStatic h.c)
    (hl : l < h.c.yrLevel) {st : OsSt} {σ : Val} (hq : QAt h Sp b tabs cur xs l st σ) (W : MidW)
    (rd0 : Reader) (hl0 : LowDef 11 rd0) (hpl : W.pairs.length = (h.c.levels.getD l default).folds)
    (hoff : (l + 1) * ligColsCap < u128Bound) (hpo : (h.c.levels.getD l default).posOff < u128Bound)
    (hsq : (h.c.levels.getD l default).squeezes < u128Bound)
    (hqu : (h.c.levels.getD l default).queries < u128Bound)
    (h3 : (h.c.levels.getD l default).foldsOff < u128Bound)
    (hiz : IsZeroC (HM M H))
    (haR : ∀ C rd, HM M H C rd → if st.run then RunHeld rd W.aR (h.SAt l) else W.aR = σ (.n st.sp))
    (hC : ∀ C rd, HM M H C rd → MidC C rd σ h.c l (h.c.levels.getD l default) (h.SAt l) (h.claimAt l)
      (cur * gen ^ (xs.length - (h.xsAt l).length)) W)
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) (hM : ∀ C rd, HM M H C rd → OsSpMemA rd h.c Sp)
    (hcl' : W.claimOut (h.c.levels.getD l default) (h.SAt l) (h.claimAt l) = h.claimAt (l + 1))
    (hcur' : xs.length - (h.xsAt l).length + (2 * (h.c.levels.getD l default).folds + 4) =
      xs.length - (h.xsAt (l + 1)).length)
    (hw0 : challengeOf (W.S2 (h.c.levels.getD l default) (h.SAt l) (h.claimAt l)) = h.word l 0)
    (hlamv : W.lam (h.c.levels.getD l default) (h.SAt l) (h.claimAt l) = h.lamAt l)
    (hSL : W.SL (h.c.levels.getD l default) (h.SAt l) (h.claimAt l) = h.SAt (l + 1))
    (hr0 : W.r0 = (digestHalves (h.root l)).1) (hr1 : W.r1 = (digestHalves (h.root l)).2) :
    BlkA M H σ st.k (osLevel h.c l (h.c.levels.getD l default) st).2.k
      (osLevel h.c l (h.c.levels.getD l default) st).1 (fun σ' ↦
      st.k ≤ (osLevel h.c l (h.c.levels.getD l default) st).2.k ∧
      QAt h Sp b tabs cur xs (l + 1) (osLevel h.c l (h.c.levels.getD l default) st).2 σ' ∧
      RAt h b tabs l W.aP W.tq σ' ∧
      cvOf (osLevel h.c l (h.c.levels.getD l default) st).1 σ' = cvMid l (h.c.levels.getD l default)
        (h.SAt l) (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length)) W (σ' (.n osRate))
        (osPtrA h.c b 5) (osPtrA h.c b 2) (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)) := by
  set c := h.c with hc
  set lv := c.levels.getD l default with hlv
  obtain ⟨-, hLv, -, hlen0, hyr0, -, -, -, -, -, -, h14, -, -, hlt0⟩ := hS
  have hyr : c.yrLevel + 1 = c.levels.length := hyr0
  have hn64 : c.levels.length < 2 ^ 64 - 1 := by
    have := hlt0 14 (by rw [hlen0]; omega); rwa [h14] at this
  have hst : st = osStAt c l := hq.eq
  have hcl := hq.claim
  have hcu := hq.cur
  have hfin : l ≠ c.yrLevel := by omega
  have hblk := osLevelMid_complete (M := M) (H := H) (c := c) (lvl := l) (lv := lv) (st := st) σ hq.ok.sf
    (fun _ _ _ ↦ hq.ok) hfin (h.SAt l) W rd0 hl0 hpl (by have := hq.co; unfold u128Bound; omega) hoff hpo hsq h3
    hiz (fun _ _ _ ↦ hq.rate l (by show l < c.levels.length; omega))
    (fun C rd hH ↦ hq.sp rd (hM C rd hH)) haR
    (fun C rd hH ↦ by rw [hcl, hcu]; exact hC C rd hH) hag0
  refine hblk.mono fun σ' ⟨hstep, ecur, ecl, hrv, pa, pr, qa, qr, hk9, hcv, hrun, hRun⟩ ↦ ?_
  have ht : σ (.n osTabs) = tabs := hq.tabs
  have hptr : ∀ i < 7, σ (.n (osB c + 12 + 2 * i)) = osPtrA c b i := hq.ptr
  rw [hcl, hcu] at *
  have ePos : osLpCallOf c l = osPosCall (osPosStL c l lv st) := by rw [hst]; rfl
  have eQ : osLqCallOf c l = osQCallOf c l lv (osPreQ c l lv st) := by rw [hst]; rfl
  refine ⟨hstep.le, hq.next (by show l < c.levels.length; omega) hstep hk9 hpo hqu hrv ?_ ?_
    (fun _ _ ↦ by rw [← hc, ← hlv]; simp only [SpHeld, hrun, ↓reduceIte]; rw [← hSL]; exact hRun)
    (fun _ ↦ hrun) (fun h1 ↦ by rw [← hc] at h1; exfalso; omega),
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ecl, hcl']
  · rw [ecur, ← hcur', MidW.cur1]
    simp only [mul_assoc, ← pow_add]
    ring_nf
  · have hf := hLv l (by omega)
    simp only [lvAllocsV, hfin, ↓reduceIte] at hf
    rw [← hst] at hf
    rw [show osStAt c l = st from hst.symm, allocsAt_nil hf, ite_eq_right_of_eq_false _ _ (eq_false hfin)]
  · rw [ePos, pa, hw0]
    have hqp : σ (.n (osQpos c)) = osPtrA c b osIxQposA := hq.qp
    simp only [lpArgsV, ht, hqp]
    rfl
  · rw [ePos, pr]
  · rw [eQ, qa, hlamv, show σ (.n (osFch c)) = osPtrA c b osIxFchA from hptr 2 (by norm_num),
      hq.qp, hq.zs, ht, ← hc]
    simp only [hfin, ↓reduceIte, OsHD.lamAt, osHsPtrA, hlv]
  · rw [eQ, qr, hlamv, hr0, hr1, ← hc]
    simp only [hfin, ↓reduceIte, OsHD.lamAt, hlv]
  · rw [hcv, show σ (.n osRate) = σ' (.n osRate) from (hstep.agree _ (by have := hq.ok.sf.kB; show 0 < st.k; omega)).symm,
      show σ (.n (osOodz c)) = osPtrA c b 5 from hptr 5 (by norm_num),
      show σ (.n (osFch c)) = osPtrA c b 2 from hptr 2 (by norm_num), hq.qp, ht, hq.zs]

/-! ## The final level -/

/-- **The final level's step.** -/
theorem lvFin_step {h : OsHD} {Sp : OsSpD} {b : ℕ} {tabs cur : E} {xs : List E} (hS : BodyStatic h.c)
    {st : OsSt} {σ : Val} (hq : QAt h Sp b tabs cur xs h.c.yrLevel st σ) (W : FinWD)
    (rd0 : Reader) (hl0 : LowDef 11 rd0)
    (hpl : W.pairs.length = (h.c.levels.getD h.c.yrLevel default).folds)
    (hpH : W.pH = osPtrA h.c b 9)
    (hpo : (h.c.levels.getD h.c.yrLevel default).posOff < u128Bound)
    (hsq : (h.c.levels.getD h.c.yrLevel default).squeezes < u128Bound)
    (hqu : (h.c.levels.getD h.c.yrLevel default).queries < u128Bound)
    (h3 : (h.c.levels.getD h.c.yrLevel default).foldsOff < u128Bound)
    (hM : ∀ C rd, HM M H C rd → OsSpMemA rd h.c Sp)
    (haR : ∀ C rd, HM M H C rd → if st.run then RunHeld rd W.aR (h.SAt h.c.yrLevel) else W.aR = σ (.n st.sp))
    (haF : ∀ C rd, HM M H C rd → if W.pairs = [] then
      (if st.run then RunHeld rd W.aF (h.SAt h.c.yrLevel) else W.aF = σ (.n st.sp))
      else W.aF = W.ts.getD (W.pairs.length - 1) 0)
    (hC : ∀ C rd, HM M H C rd → FinC C rd σ h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default)
      (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel) (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length)) W)
    (hag0 : ∀ C rd, H C rd → LowAgree rd rd0)
    (hcl' : W.cl1 (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel) = h.claimAt (h.c.yrLevel + 1))
    (hcur' : xs.length - (h.xsAt h.c.yrLevel).length +
        (2 * (h.c.levels.getD h.c.yrLevel default).folds + (h.c.yrLen + 1)) =
      xs.length - (h.xsAt (h.c.yrLevel + 1)).length)
    (hw0 : challengeOf (W.S2 (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)) = h.word h.c.yrLevel 0)
    (htq : ∀ rd, OsSpMemA rd h.c Sp → PtrAt rd W.tq (h.SAt (h.c.yrLevel + 1))) (hWtq : W.tq = Sp.fin.tq)
    (hr0 : W.r0 = (digestHalves (h.root h.c.yrLevel)).1)
    (hr1 : W.r1 = (digestHalves (h.root h.c.yrLevel)).2) :
    BlkA M H σ st.k (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).2.k
      (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).1 (fun σ' ↦
      st.k ≤ (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).2.k ∧
      QAt h Sp b tabs cur xs (h.c.yrLevel + 1)
        (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).2 σ' ∧
      RAt h b tabs h.c.yrLevel W.t W.tq σ' ∧
      cvOf (osLevel h.c h.c.yrLevel (h.c.levels.getD h.c.yrLevel default) st).1 σ' =
        cvFin h.c (h.c.levels.getD h.c.yrLevel default) (h.SAt h.c.yrLevel) (h.claimAt h.c.yrLevel)
          (cur * gen ^ (xs.length - (h.xsAt h.c.yrLevel).length)) W (σ' (.n osRate)) (osPtrA h.c b 0)
          (osPtrA h.c b 2) (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)) := by
  set c := h.c with hc
  set l := c.yrLevel with hl
  set lv := c.levels.getD l default with hlv
  obtain ⟨-, hLv, -, hlen0, hyr0, -, hlane0, -, -, -, -, -, -, -, hlt0⟩ := hS
  have hyr : c.yrLevel + 1 = c.levels.length := hyr0
  have hlane : (osSizesL c).getD 9 0 = c.yrLen := hlane0
  have hlt : ∀ j < (osSizesL c).length, (osSizesL c).getD j 0 < 2 ^ 64 - 1 := hlt0
  have hst : st = osStAt c l := hq.eq
  have hcl := hq.claim
  have hcu := hq.cur
  have hblk := osLevelFin_complete (M := M) (H := H) (c := c) (lvl := l) (lv := lv) (st := st) σ hq.ok.sf
    (fun _ _ _ ↦ hq.ok) rfl (h.SAt l) W rd0 hl0 hpl hpo hsq h3
    (fun _ _ _ ↦ hq.rate l (by show l < c.levels.length; omega))
    (fun C rd hH ↦ hq.sp rd (hM C rd hH)) haR haF
    (fun C rd hH ↦ by rw [hcl, hcu]; exact hC C rd hH) hag0
  refine hblk.mono fun σ' ⟨hstep, ecur, ecl, hrv, e3, e4, pa, pr, qa, qr, hk9, hcv, hsp', hrun'⟩ ↦ ?_
  have ht : σ (.n osTabs) = tabs := hq.tabs
  have hptr : ∀ i < 7, σ (.n (osB c + 12 + 2 * i)) = osPtrA c b i := hq.ptr
  rw [hcl, hcu] at *
  have ePos : osLpCallOf c l = osPosCall (osPosStL c l lv st) := by rw [hst]; rfl
  have eQ : osLqCallOf c l = osQCallOf c l lv (osPreQ c l lv st) := by rw [hst]; rfl
  have eH : (osPreQ c l lv st).hs = (osPositions c l (osPosStL c l lv st)).2.k + 1 := by
    simp only [osPreQ, osHsFinal, osPosStL, hl, ↓reduceIte]; rfl
  refine ⟨hstep.le, hq.next (by show l < c.levels.length; omega) hstep hk9 hpo hqu hrv ?_ ?_
    (fun rd hm ↦ by
      rw [← hc, ← hlv]
      simp only [SpHeld, hrun', Bool.false_eq_true, ↓reduceIte, hsp']
      exact htq rd hm)
    (fun h1 ↦ absurd h1 (by rw [← hl]; omega)) (fun _ ↦ ⟨hrun', by rw [hsp', hWtq]⟩),
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [ecl, hcl']
  · rw [ecur, ← hcur', MidW.cur1]
    simp only [mul_assoc, ← pow_add]
    ring_nf
  · have hf := hLv l (by omega)
    simp only [lvAllocsV, hl, ↓reduceIte] at hf
    rw [← hst] at hf
    have hP : osPosStL c l lv st = (osQGrind (osFinalMsg c (osRounds c lv.foldsOff lv.folds
        (osRates c l st).2).2).2).2 := by simp only [osPosStL, osRndSt, hl, ↓reduceIte]
    rw [← hP] at hf
    rw [show osStAt c l = st from hst.symm, allocsAt_one hf, e3, ← eH, e4, hpH, bufsAt_one, hlane,
      logG_gw (by have := hlt 9 (by rw [hlen0]; omega); rwa [hlane] at this), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  · rw [ePos, pa, hw0]
    have hqp : σ (.n (osQpos c)) = osPtrA c b osIxQposA := hq.qp
    simp only [lpArgsV, ht, hqp]
    rfl
  · rw [ePos, pr]
  · rw [eQ, qa, show σ (.n (osFch c)) = osPtrA c b osIxFchA from hptr 2 (by norm_num), hq.qp, hpH,
      hq.zs, ht, ← hc]
    simp only [hl, ↓reduceIte, osHsPtrA, hlv]
  · rw [eQ, qr, hr0, hr1, ← hc]
    simp only [hl, ↓reduceIte, hlv]
  · rw [hcv, show σ (.n osRate) = σ' (.n osRate) from (hstep.agree _ (by have := hq.ok.sf.kB; show 0 < st.k; omega)).symm,
      show σ (.n (osFmsg c)) = osPtrA c b 0 from hptr 0 (by norm_num),
      show σ (.n (osFch c)) = osPtrA c b 2 from hptr 2 (by norm_num), hq.qp, ht, hq.zs]

end
end LeanVM.Guest.B1.Whir
