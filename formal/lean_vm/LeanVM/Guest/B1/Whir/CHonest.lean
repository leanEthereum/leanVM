/-
  LeanVM.Guest.B1.Whir.CHonest

  The honest data of every accepting run of the stacked opening, as the placed lift takes it.
-/

module

public import LeanVM.Guest.B1.Whir.CHonBodyRun0
public import LeanVM.Guest.B1.Whir.CHonBodyRun
public import LeanVM.Guest.B1.Whir.CHonAllocAll
public import LeanVM.Guest.B1.Whir.CHonStaticAll
public import LeanVM.Guest.B1.Whir.CHonNamesAll
public import LeanVM.Guest.B1.Whir.CHonFinRun
public import LeanVM.Guest.B1.Whir.CHonFields5

/-!
## open_stacked's body on an accepting run: the run's honest data has the body's facts.
-/

/-!
# The body on a run

`HonRun.bodyFacts`: the run's honest data (`hdOf`) has `BodyFacts` at the arm's arguments, the
rate's selector `rateSel r` first, the configuration's facts decided (`*_all`), every other fact
from the run (`Whir/CHonBodyRun0`, `CHonFinRun`, `CHonRes`). `HonRun.body_run`: the body on the
run (`body_gen`), its calls' values fixed before the memory (`Stmt.callVarsS` is `callVs`).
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
  match s, he with
  | .atom (.load d p off), he =>
    simp only [B1.Stmt.loadS, Option.some.injEq] at he
    subst he
    exact ⟨σ d, fun rd' h1 h2 h3 ↦ h rd' ⟨h1, h2, h3, fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
      (d, p, off) (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)⟩

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r target S root xs os w cfg Ls)
include hR

/-- **The run's honest data has the body's facts.** -/
theorem bodyFacts (cur tabs : E) :
    BodyFacts (hdOf μ r Ls)
      (rateSel r :: capOf S ++ [target, (digestHalves root).1, (digestHalves root).2, cur, tabs]) xs
      ((cfg.head?.map (·.fold)).getD 0) w := by
  have hy := hR.yr
  have hm : μ - minOpenLog < 11 := hR.m11
  have hr4 : r - 1 < 4 := hR.r4
  refine ⟨⟨bodyStatic_all _ _ hm hr4, honStatic_all _ _ hm hr4, honNames_all _ _ hm hr4, hR.len,
    fun l hl ↦ hR.step hl, fun l hl ↦ hR.mid hl, hR.last, hR.fin, hR.alphas, fun l hl ↦ (hR.recs l hl).1,
    fun l hl ↦ lvsAt_suffix hR.run l (by rw [hR.len]; exact hl), hR.br_cap5, fun l hl ↦ hR.br_rootN hl,
    hR.br_G, hR.br_rl, fun l hl ↦ (hR.recRun_run l hl).z0, hR.br_lane⟩,
    hR.br_tsuf, hR.br_pl, br_f3, hR.finStatic_run, hR.recRun_run, hR.hylen, hR.hfold, hR.hffm,
    hR.fld_resEq, hR.fld_slowEq, ?_, ?_, ?_, ?_, fun l _ ↦ ?_, ?_⟩
  · rw [OsHD.capAt_of _ (Nat.zero_le _)]
    show _ = (Ls.getD 0 default).cap
    rw [hR.start.2.1]
    rfl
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

/-- **The body on the run**, its calls' values fixed before the memory. -/
theorem body_run {cur tabs : E} (b : ℕ) : ∃ CV : List (List E), ∀ (rd0 : Reader), LowDef 11 rd0 →
    ∃ (kEnd : ℕ) (f : ℕ → E), ∀ (C : CallRel) (rd : Reader),
      OsHA C rd (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r Ls).own cur tabs xs → LowAgree rd rd0 →
      BlkF C rd (Val.ofArgs (rateSel r :: capOf S ++ [target, (digestHalves root).1, (digestHalves root).2,
          cur, tabs]))
        11 kEnd f (osBodyA (osCfgR (μ - minOpenLog) (r - 1)))
        (fun σ' ↦ OsOutA (osCfgR (μ - minOpenLog) (r - 1)) b tabs
          ((hdOf μ r Ls).tr.2.1 + (hdOf μ r Ls).T.prod * recsDeficit (hdOf μ r Ls).recs (hdOf μ r Ls).G)
          (((hdOf μ r Ls).recs.flatMap recGlued).foldl
            (fun w g ↦ w + g.scalar * g.weightAt (((hdOf μ r Ls).G ++ (hdOf μ r Ls).T).drop g.foldStart)) 0)
          (multilinearEval ((hdOf μ r Ls).Lf.fw.fold.take (osCfgR (μ - minOpenLog) (r - 1)).yrLen)
            (hdOf μ r Ls).T)
          (hdOf μ r Ls).own (hdOf μ r Ls).D σ' ∧
          ((osBodyA (osCfgR (μ - minOpenLog) (r - 1))).filterMap Stmt.callVarsS).map (·.map σ') = CV ∧
          OsLoadsIn (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r Ls).own cur tabs xs σ' ∧
          WinEx (osBodyA (osCfgR (μ - minOpenLog) (r - 1))) σ') := by
  refine ⟨(hdOf μ r Ls).cvBody b tabs cur xs
    (rateSel r :: capOf S ++ [target, (digestHalves root).1, (digestHalves root).2, cur, tabs]), fun rd0 hl0 ↦ ?_⟩
  obtain ⟨kEnd, f, hf⟩ := body_gen (hR.bodyFacts cur tabs) rfl rfl b rd0 hl0
  refine ⟨kEnd, f, fun C rd hH hag ↦ (hf C rd hH hag).mono fun σ' ⟨o, cv, ld, wx⟩ ↦ ⟨o, ?_, osLoadsIn_of ld, wx⟩⟩
  rw [callVarsS_eq]
  exact cv

end HonRun

end
end LeanVM.Guest.B1.Whir

/-!
## The stacked opening's terminal on an accepting run, in the honest data's terms.
-/

/-!
# The terminal at the honest data

On `hR : HonRun μ r … w cfg Ls`, at `h := hdOf μ r Ls`: the run's terminal `w` is the guest's
(`finEnd_w` at the final level): its target the closing claim plus the deficit times the tail
challenges (`target_eq`), its inner sum the glued claims' weights (`inner_eq`), its residual the
final lane at the tail challenges (`residual_eq`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r target S root xs os w cfg Ls)
include hR

/-- **The terminal, in the honest data's terms.** -/
theorem end_eq :
    w.target = (hdOf μ r Ls).tr.2.1 + (hdOf μ r Ls).T.prod * recsDeficit (hdOf μ r Ls).recs (hdOf μ r Ls).G ∧
    w.inner = ((hdOf μ r Ls).recs.flatMap recGlued).foldl
      (fun x g ↦ x + g.scalar * g.weightAt (((hdOf μ r Ls).G ++ (hdOf μ r Ls).T).drop g.foldStart)) 0 ∧
    w.residual = multilinearEval ((hdOf μ r Ls).Lf.fw.fold.take (hdOf μ r Ls).c.yrLen) (hdOf μ r Ls).T ∧
    w.point = rotPt (hdOf μ r Ls).G (hdOf μ r Ls).T ((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds := by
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
  have E := finEqs hF hfold hdep hqueries hsq 0 0 0 0 (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel))
  obtain ⟨e1, e2, e3, e4, -⟩ := finEnd_w hF hfold hdep hqueries hsq hrecF hglued 0 0 0 0
  have htr : tailRun Lf.fw.pairs ((Lf.finWD 0 0 0 0).cap3 lv Lf.cap (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel)))
      ((Lf.finWD 0 0 0 0).cl1 lv Lf.cap (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel))) =
      (hdOf μ r Ls).tr := by
    rw [E.cap3]; rfl
  rw [htr] at e1 e2 e3 e4
  refine ⟨e1, e2, ?_, e4⟩
  rw [e3, hmu, cylen]
  rfl

theorem target_eq :
    w.target = (hdOf μ r Ls).tr.2.1 + (hdOf μ r Ls).T.prod * recsDeficit (hdOf μ r Ls).recs (hdOf μ r Ls).G :=
  hR.end_eq.1

theorem inner_eq :
    w.inner = ((hdOf μ r Ls).recs.flatMap recGlued).foldl
      (fun x g ↦ x + g.scalar * g.weightAt (((hdOf μ r Ls).G ++ (hdOf μ r Ls).T).drop g.foldStart)) 0 :=
  hR.end_eq.2.1

theorem residual_eq :
    w.residual = multilinearEval ((hdOf μ r Ls).Lf.fw.fold.take (hdOf μ r Ls).c.yrLen) (hdOf μ r Ls).T :=
  hR.end_eq.2.2.1

end HonRun

end
end LeanVM.Guest.B1.Whir

/-!
# The honest data of an accepting run

`osHonest`: every accepting run (`HonRun`) has `OsHonestA` at the arm of `μ` and the rate `r`:
the buffers' honest words `own` (`Whir/CHonBuf`), the helpers' data `D` (`OsHD.D`), the stored
positions, the hinted caps and flags (`capW`, `flW`), the levels' `opening_queries` data, the
memory facts on every memory holding the buffers, and the body at values fixed before the callees
and the memory, returning the run's claim, point buffers, glued weight and residual
(`Whir/CHonBodyRun`). `osHonest_fields`: its caps, flags and levels' data are the run's.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r target S root xs os w cfg Ls)
include hR

/-- The final level is the one whose `opening_queries` is final. -/
theorem final_iff {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).final = 1 ↔ l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by
  obtain ⟨-, -, -, -, hfinal, -⟩ := (hR.lvb hl).qsh
  rw [oqSA, oq_final, hfinal]
  by_cases h : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel <;> simp [h]

/-- **OsHonestA's `batched_eq`.** -/
theorem fld_batched_eq : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    ((hdOf μ r Ls).D l).batched = if (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).final = 1 then 0 else
      oqChain (oqOddA (osCfgR (μ - minOpenLog) (r - 1)) l) (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).base
        ((hdOf μ r Ls).D l).lamInv
        (fun k ↦ foldRow (lanesOf (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).base
          (((Ls.getD l default).phase.map (·.leaf)).getD k []))
          (K.ofBits (((Ls.getD l default).qs μ).getD k 0)) (Ls.getD l default).rounds)
        (oqNA (osCfgR (μ - minOpenLog) (r - 1)) l) := by
  intro l hl
  have hD := (hdOf μ r Ls).D_eq l
  rw [hD.2.2.2]
  unfold OsHD.bat
  rw [show (hdOf μ r Ls).c = osCfgR (μ - minOpenLog) (r - 1) from rfl,
    show (hdOf μ r Ls).L l = Ls.getD l default from rfl, show (hdOf μ r Ls).logN = μ from rfl]
  by_cases hf : (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).final = 1
  · simp only [hf, ↓reduceIte]
  · have hne : l ≠ (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := fun h ↦ hf ((hR.final_iff hl).2 h)
    have e : (hdOf μ r Ls).lamInv l = ((hdOf μ r Ls).D l).lamInv := by
      rw [(hD.2.2.1 hne).2]
      show (if l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel then 0 else (hdOf μ r Ls).li l) = _
      simp only [hne, ↓reduceIte]
    simp only [hf, ↓reduceIte]
    rw [e]

/-- **OsHonestA's `qs_eq`.** -/
theorem fld_qs_eqA : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    ∀ k < oqQA (osCfgR (μ - minOpenLog) (r - 1)) l,
      ((Ls.getD l default).qs μ).getD k 0 =
        qwPosOf (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).depth
          (sqSample ((hdOf μ r Ls).D l).w0 ((hdOf μ r Ls).D l).capL (k / osPerA (osCfgR (μ - minOpenLog) (r - 1)) l))
          (k % osPerA (osCfgR (μ - minOpenLog) (r - 1)) l) := by
  intro l hl k hk
  have ew : ((hdOf μ r Ls).D l).w0 = (Ls.getD l default).word μ 0 := by simp [OsHD.D, OsHD.word]; rfl
  have ec : ((hdOf μ r Ls).D l).capL = capOf ((Ls.getD l default).qS μ) := by simp [OsHD.D, OsHD.capL]; rfl
  rw [ew, ec, sqSample_word]
  exact hR.fld_qs_eq l hl k hk

/-- **The honest data of a run.** -/
noncomputable def osHonest {cur tabs : E} :
    OsHonestA (osCfgR (μ - minOpenLog) (r - 1))
      (rateSel r :: capOf S ++ [target, (digestHalves root).1, (digestHalves root).2, cur, tabs]) cur tabs xs
      w.target w.inner w.residual (w.point ++ List.replicate (pointCap - μ) 0)
      (w.point.map (1 + ·) ++ List.replicate (pointCap - μ) 1) :=
  by
  refine { own := (hdOf μ r Ls).own
           own_len := ?_
           own_pt := ?_
           own_pt1 := ?_
           D := (hdOf μ r Ls).D
           capL_len := ?_
           posW := ?_
           capW := capW Ls μ r
           flW := flW Ls μ r
           rounds := fun l ↦ (Ls.getD l default).rounds
           hsv := fun l ↦ if l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel then (hdOf μ r Ls).hsFC else []
           qs := fun l k ↦ ((Ls.getD l default).qs μ).getD k 0
           rows := fun l k ↦ ((Ls.getD l default).phase.map (·.leaf)).getD k []
           sibs := fun l k ↦ ((Ls.getD l default).phase.map (fun o ↦
             o.path.take (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth -
               ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth))).getD k []
           rounds_len := ?_
           hsv_len := ?_
           static := ?_
           qs_eq := ?_
           batched_eq := ?_
           caps := ?_
           qMem := ?_
           body := ?_ }
  · exact (hdOf μ r Ls).own_len
  · exact hR.fld_own_pt
  · exact hR.fld_own_pt1
  · intro l _; simp [OsHD.D, OsHD.capL, capOf]
  · exact hR.fld_posW
  · exact hR.fld_rounds_len
  · exact hR.fld_hsv_len
  · exact hR.fld_static
  · exact hR.fld_qs_eqA
  · exact hR.fld_batched_eq
  · exact hR.fld_caps
  · exact hR.fld_qMem
  · intro b
    have key := hR.body_run (cur := cur) (tabs := tabs) b
    rw [← hR.target_eq, ← hR.inner_eq] at key
    rw [hR.residual_eq]
    exact key

/-- **The honest data's hints are the run's.** -/
theorem osHonest_fields {cur tabs : E} :
    (hR.osHonest (cur := cur) (tabs := tabs)).capW = capW Ls μ r ∧
      (hR.osHonest (cur := cur) (tabs := tabs)).flW = flW Ls μ r ∧
      (hR.osHonest (cur := cur) (tabs := tabs)).qs = (fun l k ↦ ((Ls.getD l default).qs μ).getD k 0) ∧
      (hR.osHonest (cur := cur) (tabs := tabs)).rows =
        (fun l k ↦ ((Ls.getD l default).phase.map (·.leaf)).getD k []) ∧
      (hR.osHonest (cur := cur) (tabs := tabs)).sibs = (fun l k ↦ ((Ls.getD l default).phase.map (fun o ↦
        o.path.take (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth -
          ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth))).getD k []) := by
  unfold HonRun.osHonest
  dsimp only
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

end HonRun

end
end LeanVM.Guest.B1.Whir
