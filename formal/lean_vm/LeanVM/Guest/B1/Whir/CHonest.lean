/-
  LeanVM.Guest.B1.Whir.CHonest

  The honest data of every accepting run of the stacked opening, as the placed lift takes it.
-/

module

import LeanVM.Guest.B1.Whir.CHonBodyRun0
public import LeanVM.Guest.B1.Whir.CHonBodyRun
import LeanVM.Guest.B1.Whir.CHonAllocAll
import LeanVM.Guest.B1.Whir.CHonStaticAll
import LeanVM.Guest.B1.Whir.CHonNamesAll
import LeanVM.Guest.B1.Whir.CHonFinRun
public import LeanVM.Guest.B1.Whir.CHonFields5
public import LeanVM.Guest.B1.Whir.OsKeccakRun
public import LeanVM.Guest.B1.Whir.CHonNamed
import LeanVM.Guest.B1.Whir.CHonRes
import LeanVM.Guest.B1.Whir.CHonLvs
import LeanVM.Guest.B1.Whir.CHonMemLv
import LeanVM.Guest.B1.Whir.CHonLvP
import LeanVM.Guest.B1.Whir.CHonRun
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD

/-!
## open_stacked's body on an accepting run: the run's honest data has the body's facts.
-/

/-!
# The body on a run

`HonRun.bodyFacts`: the run's honest data (`hdOf`) has `BodyFacts` at the arm's arguments, the
rate's selector `rateSel r` first, the configuration's facts decided (`*_all`), every other fact
from the run (`Whir/CHonBodyRun0`, `CHonFinRun`, `CHonRes`). `HonRun.body_run`: the body on the
run (`body_gen`), its calls' values fixed before the memory (`Stmt.callVarsS` is `callVs`), its
permutations writing the run's sponges' words (`osSites` from `S` at `lvSp`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

theorem callVarsS_eq : Stmt.callVarsS = callVs := by
  funext s
  cases s <;> rfl

/-- **Every load of the body reads a word the caller's memory facts fix**, from its loads holding on
every memory with those facts. -/
theorem osLoadsIn_of {c : OsCfg} {b : ℕ} {own : List (List E)} {cur tabs : E} {xs : List E} {σ : Val}
    (h : LoadsIn (OsM c b own cur tabs xs) (osBodyA c) σ) : OsLoadsIn c b own cur tabs xs σ := by
  intro q hq
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hq
  cases s with
  | atom a =>
    cases a with
    | load d p off =>
      simp only [B1.Stmt.loadS, Option.some.injEq] at he
      subst he
      exact ⟨σ d, fun rd' h1 h2 h3 ↦ h (Reader.freeOf rd')
        ⟨rfl, h1, h2, h3, fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
        (d, p, off) (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)⟩
    | _ => simp only [B1.Stmt.loadS, reduceCtorEq] at he
  | _ => simp only [B1.Stmt.loadS, reduceCtorEq] at he

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **The run's honest data has the body's facts.** -/
theorem bodyFacts (tok gt cur tabs sq : E) :
    BodyFacts (hdOf μ r lanes Ls)
      [rateSel r, tok, target, (digestHalves root).1, (digestHalves root).2, gt, cur, tabs, sq] xs
      ((cfg.head?.map (·.fold)).getD 0) w := by
  have hy := hR.yr
  have hm : μ - minOpenLog < 11 := hR.m11
  have hr4 : r - 1 < 4 := hR.r4
  refine ⟨⟨bodyStatic_all _ _ hm hr4, honStatic_all _ _ hm hr4, honNames_all _ _ hm hr4, hR.len,
    fun l hl ↦ hR.step hl, fun l hl ↦ hR.ix (by have h : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := hl; omega), fun l hl ↦ hR.mid hl, hR.last, hR.fin, hR.alphas, fun l hl ↦ (hR.recs l hl).1,
    fun l hl ↦ lvsAt_suffix hR.run l (by rw [hR.len]; exact hl), fun l hl ↦ hR.br_rootN hl,
    hR.br_G, hR.br_rl, fun l hl ↦ (hR.recRun_run l hl).z0, hR.br_lane,
    by show (osCfgR (μ - minOpenLog) (r - 1)).yrLevel ≠ 0; have := hR.n2; have := hR.yr; omega⟩,
    hR.br_tsuf, hR.br_pl, hR.finStatic_run, hR.recRun_run, hR.hylen, hR.hfold, hR.hffm,
    hR.fld_resEq, hR.fld_slowEq, ?_, ?_, ?_, fun l _ ↦ ?_, ?_⟩
  · rw [OsHD.claimAt_of _ (Nat.zero_le _)]
    show _ = (Ls.getD 0 default).s.claim + recsDeficit (lvsRecs μ Ls 0) (Ls.getD 0 default).s.alphas
    rw [hR.start.1]
    simp only [lvsRecs, List.take_zero, List.map_nil, recsDeficit, List.sum_nil, add_zero]
    rfl
  · rw [OsHD.xsAt_of _ (Nat.zero_le _)]
    show (Ls.getD 0 default).xs.length = _
    rw [hR.start.2.2.2]
  · show _ = digestHalves ((Ls.getD 0 default).R.getD 0 default).1
    rw [hR.start.2.2.1]
    rfl
  · refine ⟨r - 1, hr4, rfl, osCfgR_lvAt_length _ _ l, osCfgR_lvAt_getD l hr4⟩
  · refine ⟨r - 1, hr4, by show rateSel r = _; rw [rateSel, gen_pow_eq_ofK], ?_⟩
    refine (honStatic_all _ _ hm hr4).posTot hr4 ?_
    simp only [osCfgR, OsCfg.withLevels, osCfg]
    rw [List.getD_eq_getElem _ _ (by simpa using hr4)]
    simp only [List.getElem_map, List.getElem_range]

/-- **The body on the run**, its calls' values fixed before the memory: on `g^placed` for a stack
more than half filled, the commitment carrying the lanes `committedLanes placed μ`. -/
theorem body_run {placed : ℕ} {tok cur tabs sq : E} (h20 : minOpenLog ≤ μ) (hlo : 2 ^ (μ - 1) < placed)
    (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) (b : ℕ) :
    ∃ CV : List (List E), ∀ (rd0 : Reader), LowDef 11 rd0 →
    ∃ (kEnd : ℕ) (f : ℕ → E), ∀ (C : CallRel) (rd : Reader),
      OsHA C rd (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own cur tabs xs → LowAgree rd rd0 →
      BlkF C rd (Val.ofArgs ([rateSel r, tok, target, (digestHalves root).1, (digestHalves root).2,
          gen ^ placed, cur, tabs, sq]))
        9 kEnd f (osBodyA (osCfgR (μ - minOpenLog) (r - 1)))
        (fun σ' ↦ OsOutA (osCfgR (μ - minOpenLog) (r - 1)) b tabs
          ((hdOf μ r lanes Ls).tr.2.1 + (hdOf μ r lanes Ls).T.prod * recsDeficit (hdOf μ r lanes Ls).recs (hdOf μ r lanes Ls).G)
          (((hdOf μ r lanes Ls).recs.flatMap recGlued).foldl
            (fun w g ↦ w + g.scalar * g.weightAt (((hdOf μ r lanes Ls).G ++ (hdOf μ r lanes Ls).T).drop g.foldStart)) 0)
          (multilinearEval ((hdOf μ r lanes Ls).Lf.fw.fold.take (osCfgR (μ - minOpenLog) (r - 1)).yrLen)
            (hdOf μ r lanes Ls).T)
          (hdOf μ r lanes Ls).own (hdOf μ r lanes Ls).D (hdOf μ r lanes Ls).z
          (laneE (osCfgR (μ - minOpenLog) (r - 1)) placed)
          (laneE' (osCfgR (μ - minOpenLog) (r - 1)) placed μ) σ' ∧
          ((osBodyA (osCfgR (μ - minOpenLog) (r - 1))).filterMap Stmt.callVarsS).map (·.map σ') = CV ∧
          OsLoadsIn (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own cur tabs xs σ' ∧
          WinEx (osBodyA (osCfgR (μ - minOpenLog) (r - 1))) σ' ∧
          (∀ x ∈ osSites (osCfgR (μ - minOpenLog) (r - 1)) S (lvSp μ Ls), PermD σ' x) ∧
          OsNamedA (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own cur tabs xs S (lvSp μ Ls)
            (hdOf μ r lanes Ls).msgW (hdOf μ r lanes Ls).Lf.fw.pairs σ') := by
  have hm : μ - 20 < 11 := hR.m11
  have h20' : 20 ≤ μ := h20
  have hw := hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll := hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdig : lanes0 < 2 ^ (((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds + 1) := by
    simp only [lvWidth, rowLen, ↓reduceIte] at hw
    rw [pow_succ, hw]
    decide
  obtain ⟨hLn, -, -⟩ := lanesH_of hll (by show 6 ≤ μ; omega) (by show μ ≤ 30; omega) hlo hhi hdig
  refine ⟨(hdOf μ r lanes Ls).cvBody b tabs cur xs
    ([rateSel r, tok, target, (digestHalves root).1, (digestHalves root).2, gen ^ placed, cur, tabs, sq])
    (laneE (osCfgR (μ - minOpenLog) (r - 1)) placed) (laneE' (osCfgR (μ - minOpenLog) (r - 1)) placed μ),
    fun rd0 hl0 ↦ ?_⟩
  have F := hR.bodyFacts tok (gen ^ placed) cur tabs sq
  obtain ⟨kEnd, f, hf⟩ := body_gen F rfl hLn (by rw [hlanes]; rfl) rfl rfl b rd0 hl0
  have hS0 : (hdOf μ r lanes Ls).SAt 0 = S := by
    rw [OsHD.SAt_of _ (Nat.zero_le _)]
    exact hR.start.2.1
  refine ⟨kEnd, f, fun C rd hH hag ↦ (hf C rd hH hag).mono fun σ' ⟨o, cv, ld, wx, p, lv, tl⟩ ↦
    ⟨o, ?_, osLoadsIn_of ld, wx, ?_, ?_⟩⟩
  · rw [callVarsS_eq]
    exact cv
  · rw [hS0] at p
    exact p
  · have hn := F.named_of lv tl
    rw [hS0] at hn
    exact hn

end HonRun

end
end LeanVM.Guest.B1.Whir

/-!
## The stacked opening's terminal on an accepting run, in the honest data's terms.
-/

/-!
# The terminal at the honest data

On `hR : HonRun μ r … w cfg Ls`, at `h := hdOf μ r lanes Ls`: the run's terminal `w` is the guest's
(`finEnd_w` at the final level): its target the closing claim plus the deficit times the tail
challenges (`target_eq`), its inner sum the glued claims' weights (`inner_eq`), its residual the
final lane at the tail challenges (`residual_eq`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **The terminal, in the honest data's terms.** -/
theorem end_eq :
    w.target = (hdOf μ r lanes Ls).tr.2.1 + (hdOf μ r lanes Ls).T.prod * recsDeficit (hdOf μ r lanes Ls).recs (hdOf μ r lanes Ls).G ∧
    w.inner = ((hdOf μ r lanes Ls).recs.flatMap recGlued).foldl
      (fun x g ↦ x + g.scalar * g.weightAt (((hdOf μ r lanes Ls).G ++ (hdOf μ r lanes Ls).T).drop g.foldStart)) 0 ∧
    w.residual = multilinearEval ((hdOf μ r lanes Ls).Lf.fw.fold.take (hdOf μ r lanes Ls).c.yrLen) (hdOf μ r lanes Ls).T ∧
    w.point = rotPt (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T ((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds := by
  have hy := hR.yr
  obtain ⟨cF, -, -, clane, -, -, cyl, cylen, -⟩ := hR.cand
  obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := hR.fin
  obtain ⟨hrecF, hglued⟩ := hR.recs (osCfgR (μ - minOpenLog) (r - 1)).yrLevel (by omega)
  have hs1 := hR.fin_s1
  set Lf := Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default with hLf
  set lv := (osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default with hlv
  have hmu : Lf.mu μ = (osCfgR (μ - minOpenLog) (r - 1)).yrLog := by
    show μ - Lf.s1.alphas.length = _; rw [hs1]; omega
  have hdep : lv.depth = Lf.dp μ := by rw [hdepth]; show _ = Lf.mu μ + _; rw [hmu]
  have hF := hR.last
  rw [clane] at hF
  have E := finEqs hF hfold hdep hqueries hsq 0 0 0 (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel))
  obtain ⟨e1, e2, e3, e4, -⟩ := finEnd_w hF hfold hdep hqueries hsq hrecF hglued 0 0 0
  have htr : tailRun Lf.fw.pairs ((Lf.finWD 0 0 0).S3 lv Lf.S (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel)))
      ((Lf.finWD 0 0 0).cl1 lv Lf.S (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel))) =
      (hdOf μ r lanes Ls).tr := by
    rw [E.S3]; rfl
  rw [htr] at e1 e2 e3 e4
  refine ⟨e1, e2, ?_, e4⟩
  rw [e3, hmu, cylen]
  rfl

theorem target_eq :
    w.target = (hdOf μ r lanes Ls).tr.2.1 + (hdOf μ r lanes Ls).T.prod * recsDeficit (hdOf μ r lanes Ls).recs (hdOf μ r lanes Ls).G :=
  hR.end_eq.1

theorem inner_eq :
    w.inner = ((hdOf μ r lanes Ls).recs.flatMap recGlued).foldl
      (fun x g ↦ x + g.scalar * g.weightAt (((hdOf μ r lanes Ls).G ++ (hdOf μ r lanes Ls).T).drop g.foldStart)) 0 :=
  hR.end_eq.2.1

theorem residual_eq :
    w.residual = multilinearEval ((hdOf μ r lanes Ls).Lf.fw.fold.take (hdOf μ r lanes Ls).c.yrLen) (hdOf μ r lanes Ls).T :=
  hR.end_eq.2.2.1

end HonRun

end
end LeanVM.Guest.B1.Whir

/-!
# The honest data of an accepting run

`osHonest`: every accepting run (`HonRun`) has `OsHonestA` at the arm of `μ` and the rate `r`:
the buffers' honest words `own` (`Whir/CHonBuf`), the helpers' data `D` (`OsHD.D`), the stored
positions, the hinted caps and flags (`capW`, `flW`), the levels' opened positions (`COpened`), the
memory facts on every memory holding the buffers, and the body at values fixed before the callees
and the memory, returning the run's claim, point buffers, glued weight and residual
(`Whir/CHonBodyRun`), its permutations writing the run's sponges' words from `S` (`lvSp`).
`osHonest_fields`: its caps, flags and levels' data are the run's; `osHonest_keccak`: its sponges'
start and levels' data.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **OsHonestA's `qs_eq`.** -/
theorem fld_qs_eqA : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    ∀ k < (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).queries,
      ((Ls.getD l default).qs μ).getD k 0 =
        qwPosOf (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).depth
          (sqSample ((hdOf μ r lanes Ls).D l).w0 ((hdOf μ r lanes Ls).D l).S (k / osPerA (osCfgR (μ - minOpenLog) (r - 1)) l))
          (k % osPerA (osCfgR (μ - minOpenLog) (r - 1)) l) := by
  intro l hl k hk
  have ew : ((hdOf μ r lanes Ls).D l).w0 = (Ls.getD l default).word μ 0 := by simp [OsHD.D, OsHD.word]; rfl
  have ec : ((hdOf μ r lanes Ls).D l).S = (Ls.getD l default).qS μ := rfl
  rw [ew, ec, sqSample_word]
  exact hR.fld_qs_eq l hl k hk

/-- **OsHonestA's `rows0`**: level 0's rows lead with the zero lanes. -/
theorem fld_rows0 : ∀ j < ndW Ls 0,
    (opRow (Ls.getD 0 default).phase j).take (lanes0 - lanes) = List.replicate (lanes0 - lanes) 0 := by
  intro j hj
  have hn := hR.n2
  have hy := hR.yr
  have hl : 0 < (osCfgR (μ - minOpenLog) (r - 1)).levels.length := by omega
  obtain ⟨o, ho, -, -, -, e2, -⟩ := hR.opAt hl hj
  obtain ⟨rw, W, hd, -, -, -, -, hnext, -⟩ := hR.step (l := 0) (by omega)
  have hph : (Ls.getD 0 default).phase = W.phase := by unfold LvAt.phase; rw [hd]
  obtain ⟨rt, ht, wd, row', hR', -, hz, -⟩ := hnext.root
  rw [(hR.roots 0 hl).2] at hR'
  simp only [Option.some.injEq, Prod.mk.injEq] at hR'
  obtain ⟨-, -, e3, e4⟩ := hR'
  have e4' : lanes = row' := by simpa using e4
  have hw := hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?] at hw
  have e : (osCfgR (μ - minOpenLog) (r - 1)).levels[0]?.getD default =
      (osCfgR (μ - minOpenLog) (r - 1)).levels.getD 0 default := by
    simp [List.getD_eq_getElem?_getD]
  rw [e, e3] at hw
  rw [← e2, ← hw, e4']
  exact hz _ (hph ▸ ho)

/-- **A non-final level's commitment continues its out-of-domain point's squeezes**, on the run. -/
theorem spP_run (tok cur tabs sq : E) : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel, (lvSp μ Ls l).P =
    ((⟨osMsgOutA (osCfgR (μ - minOpenLog) (r - 1)) S (lvSp μ Ls) ((hdOf μ r lanes Ls).msgW l) l, []⟩ : Fs).squeezeN
      ((osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).logCols - 1)).2.state := by
  have hS0 : (hdOf μ r lanes Ls).SAt 0 = S := by
    rw [OsHD.SAt_of _ (Nat.zero_le _)]
    exact hR.start.2.1
  have hP := (hR.bodyFacts tok 0 cur tabs sq).spP_of
  rw [hS0] at hP
  exact hP

/-- **The honest data of a run**, on `g^placed` for a stack more than half filled, the commitment
carrying the lanes `committedLanes placed μ`. -/
noncomputable def osHonest {placed : ℕ} {tok cur tabs sq : E} (h20 : minOpenLog ≤ μ)
    (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) :
    OsHonestA (osCfgR (μ - minOpenLog) (r - 1))
      ([rateSel r, tok, target, (digestHalves root).1, (digestHalves root).2, gen ^ placed, cur, tabs,
        sq]) cur tabs xs
      w.target w.inner w.residual (w.point ++ List.replicate (pointCap - μ) 0)
      (w.point.map (1 + ·) ++ List.replicate (pointCap - μ) 1) :=
  by
  have hm : μ - 20 < 11 := hR.m11
  have h20' : 20 ≤ μ := h20
  have hw := hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll := hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdig : lanes0 < 2 ^ (((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds + 1) := by
    simp only [lvWidth, rowLen, ↓reduceIte] at hw
    rw [pow_succ, hw]
    decide
  have hLn := lanesH_of hll (by show 6 ≤ μ; omega) (by show μ ≤ 30; omega) hlo hhi hdig
  refine { own := (hdOf μ r lanes Ls).own
           own_len := ?_
           own_pt := ?_
           own_pt1 := ?_
           D := (hdOf μ r lanes Ls).D
           posW := ?_
           capW := capW Ls μ r
           flW := flW Ls μ r
           rounds := fun l ↦ (Ls.getD l default).rounds
           hsv := fun l ↦ if l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel then (hdOf μ r lanes Ls).hsFC else []
           qs := fun l k ↦ ((Ls.getD l default).qs μ).getD k 0
           nd := ndW Ls
           ops := fun l ↦ opPos (Ls.getD l default).phase
           slot := fun l ↦ opSlot (Ls.getD l default).phase
           rows := fun l ↦ opRow (Ls.getD l default).phase
           sibs := sibsW Ls μ r
           reps := fun l ↦ opRep (Ls.getD l default).phase
           z := lanes0 - lanes
           e1 := laneE (osCfgR (μ - minOpenLog) (r - 1)) placed
           e2 := laneE' (osCfgR (μ - minOpenLog) (r - 1)) placed μ
           z_lt := ?_
           e1_lt := hLn.2.1
           e2_lt := hLn.2.2
           rows0 := hR.fld_rows0
           rows_len := fun l hl j hj ↦ (hR.fld_op hl hj).2.2.2
           rounds_len := hR.fld_rounds_len
           hsv_len := ?_
           qs_eq := hR.fld_qs_eqA
           nd_pos := fun l hl ↦ hR.nd_pos hl
           nd_le := fun l hl ↦ ?_
           ops_lt := fun l hl j hj ↦ (hR.fld_op hl hj).1
           ops_mono := fun l _ j hj ↦ opPos_lt hj
           slot_ok := fun l hl j hj ↦ (hR.fld_op hl hj).2.1
           reps_ok := fun l hl q hq ↦ hR.fld_reps hl hq
           cover := fun l hl ↦ hR.fld_cover hl
           sibs_len := fun l hl j hj ↦ (hR.fld_op hl hj).2.2.1
           ties := fun l hl j hj ↦ hR.fld_ties hl hj
           caps := hR.fld_caps
           marks := fun l hl ↦ hR.fld_marks hl
           folds := fun l hl j hj k hk hqk ↦ hR.fld_folds hl hj hk hqk
           finals := ?_
           qMem := ?_
           A0 := S
           sp := lvSp μ Ls
           msg := (hdOf μ r lanes Ls).msgW
           tw := (hdOf μ r lanes Ls).Lf.fw.pairs
           spP := hR.spP_run tok cur tabs sq
           body := ?_ }
  · exact (hdOf μ r lanes Ls).own_len
  · exact hR.fld_own_pt
  · exact hR.fld_own_pt1
  · exact hR.fld_posW
  · rw [hlanes]; exact hLn.1.z
  · rw [ite_eq_left rfl]; exact fld_hsv_len
  · have := hR.nd_reps hl
    show ndW Ls l ≤ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries
    omega
  · intro j hj
    rw [ite_eq_left rfl]
    exact hR.fld_finals hj
  · intro b rd hM l hl
    refine ⟨(hR.fld_qMem b rd hM l hl).1, fun e ↦ ?_⟩
    rw [ite_eq_left e]
    exact (hR.fld_qMem b rd hM l hl).2 e
  · intro b
    have key := hR.body_run (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes b
    rw [← hR.target_eq, ← hR.inner_eq] at key
    rw [hR.residual_eq]
    exact key

/-- **The honest data's hints are the run's.** -/
theorem osHonest_fields {placed : ℕ} {tok cur tabs sq : E} (h20 : minOpenLog ≤ μ)
    (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) :
    (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).capW = capW Ls μ r ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).flW = flW Ls μ r ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).nd = ndW Ls ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).ops = (fun l ↦ opPos (Ls.getD l default).phase) ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).slot = (fun l ↦ opSlot (Ls.getD l default).phase) ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).rows = (fun l ↦ opRow (Ls.getD l default).phase) ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).sibs = sibsW Ls μ r ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).reps = (fun l ↦ opRep (Ls.getD l default).phase) ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).z = lanes0 - lanes := by
  unfold HonRun.osHonest
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The honest data's sponges are the run's**: the state the parameter token names and the levels'
data the permutations read. -/
theorem osHonest_keccak {placed : ℕ} {tok cur tabs sq : E} (h20 : minOpenLog ≤ μ)
    (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) :
    (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).A0 = S ∧
      (hR.osHonest (tok := tok) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).sp = lvSp μ Ls := by
  unfold HonRun.osHonest
  dsimp only
  exact ⟨rfl, rfl⟩

end HonRun

end
end LeanVM.Guest.B1.Whir
