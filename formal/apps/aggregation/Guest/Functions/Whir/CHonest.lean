/-
  Guest.Functions.Whir.CHonest

  The honest data of every accepting run of the stacked opening, as the placed lift takes it.
-/

module

import Guest.Functions.Whir.CHonBodyRun0
public import Guest.Functions.Whir.CHonBodyRun
import Guest.Functions.Whir.CHonAllocAll
import Guest.Functions.Whir.CHonStaticAll
import Guest.Functions.Whir.CHonNamesAll
import Guest.Functions.Whir.CHonFinRun
public import Guest.Functions.Whir.CHonFields5
public import Guest.Functions.Whir.CHonNamed
import Guest.Functions.Whir.CHonRes
import Guest.Functions.Whir.CHonAddr
import Guest.Functions.Whir.CHonMemFin
import Guest.Functions.Whir.CHonLvs
import Guest.Functions.Whir.CHonMemLv
import Guest.Functions.Whir.CHonLvP
import Guest.Functions.Whir.CHonRun
import Guest.Value.Bits
import Mathlib.Data.List.GetD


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

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common Common.KeccakHash Common.Transcript
open Iop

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
    (0, 0, 0)
  obtain ⟨e1, e2, e3, e4, -⟩ := finEnd_w hF hfold hdep hqueries hsq hrecF hglued 0 0 0 (0, 0, 0)
  have htr : tailRun Lf.fw.pairs ((Lf.finWD 0 0 0 (0, 0, 0)).S3 lv Lf.S
      (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel)))
      ((Lf.finWD 0 0 0 (0, 0, 0)).cl1 lv Lf.S (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel))) =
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
end LeanVM.Guest.Functions.Whir


/-!
# The body on a run

`HonRun.bodyFacts`: the run's honest data (`hdOf`) has `BodyFacts` at the arm's arguments, the
rate's selector `rateSel r` first, the configuration's facts decided (`*_all`), every other fact
from the run (`Whir/CHonBodyRun0`, `CHonFinRun`, `CHonRes`). The sponge's honest data `OsHD.spD`
(the run's words, its pointer `fs0`) is on the run at every choice of the placement's pointers
(`LvFacts.spFacts_withP`). `BodyFacts.cvBody_eq`: the body's calls' values (`OsHD.cvBody`) are
`osCVA`, from the cursor's offsets (`LvFacts.curOff`), the levels' values free of the claim
(`cvMid_cl`, `cvFin_cl`) and the finish's (`BodyFacts.finCV_eq`). `BodyFacts.ffm_ok`,
`BodyFacts.named_ok`: `fold_final_msg`'s meaning and the named callees' reads on every memory holding
the caller's words.
-/

namespace LeanVM.Guest.Functions.Whir

open Common LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier
open Iop
open Common.KeccakHash Common.Transcript

@[expose] public section

theorem callVarsS_eq : Stmt.callVarsS = callVs := by
  funext s
  cases s <;> rfl

/-- **Every load of the body reads a word the caller's memory facts fix**, from its loads holding on
every memory with those facts. -/
theorem osLoadsIn_of {c : OsCfg} {b : ℕ} {own : List (List E)} {cur tabs : E} {xs : List E} {Sp : OsSpD}
    {σ : Val} (h : LoadsIn (OsM c b own cur tabs xs Sp) (osBodyA c) σ) : OsLoadsIn c b own cur tabs xs Sp σ := by
  intro q hq
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hq
  match s, he with
  | .atom (.load d p off), he =>
    simp only [Functions.Stmt.loadS, Option.some.injEq] at he
    subst he
    exact ⟨σ d, fun rd' hm ↦ h rd' ⟨hm, fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
      (d, p, off) (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)⟩

namespace OsHD

/-- **The sponge's honest data of the run**, its pointer `fs0` naming the state `S0` entering level
`0`, every other pointer zero (the placement's, `OsSpD.withP`): the levels' words and roots, the
closing rounds' words. -/
noncomputable def spD (h : OsHD) (fs0 : E) (S0 : KeccakState) : OsSpD where
  fs0 := fs0
  S0 := S0
  mid l := (h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 0 (0, 0, 0, 0, 0)
  fin := h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 0 (0, 0, 0)
  tw := h.Lf.fw.pairs
  ts := []

end OsHD

theorem MidW.SameSp.sl {W' W : MidW} (hW : W'.SameSp W) (lv : OsLv) (S : KeccakState) (cl cl' : E) :
    W'.SL lv S cl = W.SL lv S cl' := by
  simp only [MidW.SL, MidW.S3, hW.s2 lv S cl cl']

theorem FinWD.SameSp.s3 {W' W : FinWD} (hW : W'.SameSp W) (lv : OsLv) (S : KeccakState) (cl cl' : E) :
    W'.S3 lv S cl = W.S3 lv S cl' := by
  simp only [FinWD.S3, hW.s2 lv S cl cl']

namespace LvFacts

variable {h : OsHD} {xs : List E} {lane : ℕ} {w : WhirEnd} (F : LvFacts h xs lane w)
include F

/-- **A sponge's data on the run**: from the state entering level `0`, the levels' words, the
closing rounds' words. -/
theorem spFacts (Sp : OsSpD) (h0 : Sp.S0 = h.SAt 0)
    (hmid : ∀ l < h.c.yrLevel, ∀ pS, (Sp.mid l).SameSp
      ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 pS (midPtrs (Sp.mid l))))
    (hfin : ∀ pH, Sp.fin.SameSp
      (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 pH (finPtrs Sp.fin)))
    (htw : Sp.tw = h.Lf.fw.pairs) : SpFacts h Sp := by
  have hy := F.yrE
  have st : ∀ l ≤ h.c.yrLevel, osLvStA h.c Sp l = h.SAt l := by
    intro l
    induction l with
    | zero => intro _; exact h0
    | succ l ih =>
      intro hl
      have hl' : l < h.c.yrLevel := by omega
      obtain ⟨-, hfold, hcols, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l hl'
      have hmu : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols := by
        show h.logN - (h.L l).s1.alphas.length = _
        rw [LvAt.s1, roundsSpec_alphas_length, F.gam l (by omega), hfold]; exact hcols
      have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
        rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
      have E := midEqs (F.step l hl') hfold hmu hdep hqueries hsq (digestHalves (h.root l)).1
        (digestHalves (h.root l)).2 0 0 (midPtrs (Sp.mid l))
      show (Sp.mid l).SL (osLvA h.c l) (osLvStA h.c Sp l) 0 = _
      rw [ih (by omega), h.SAt_of (by omega), (hmid l hl' 0).sl _ _ 0 0, ← E.S', h.SAt_of hl]
  refine ⟨st, hmid, hfin, ?_, htw⟩
  obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.fin
  have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
    rw [hdepth]
    show _ = h.logN - h.Lf.s1.alphas.length + _
    rw [LvAt.s1, roundsSpec_alphas_length, F.gam _ (by omega), hfold, hlog]
  have E := finEqs F.last hfold hdep hqueries hsq (digestHalves (h.root h.c.yrLevel)).1
    (digestHalves (h.root h.c.yrLevel)).2 0 0 (finPtrs Sp.fin)
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  rw [st _ le_rfl, h.SAt_of le_rfl, (hfin 0).s3 _ _ 0 0, E.S3]
  simp only [OsHD.SAt, hn, ↓reduceIte]

/-- **The helpers' data's first state is the run's** query grind's permutation. -/
theorem dS {Sp : OsSpD} (G : SpFacts h Sp) : ∀ l < h.c.levels.length, (osLvDA h.c Sp l).S = (h.L l).qS h.logN := by
  intro l hl
  have hy := F.yrE
  by_cases hfin : l = h.c.yrLevel
  · subst hfin
    obtain ⟨-, hfold, hlog, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.fin
    have hdep : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
      rw [hdepth]
      show _ = h.logN - h.Lf.s1.alphas.length + _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam _ hl, hfold, hlog]
    have E := finEqs F.last hfold hdep hqueries hsq (digestHalves (h.root h.c.yrLevel)).1
      (digestHalves (h.root h.c.yrLevel)).2 0 0 (finPtrs Sp.fin)
    unfold osLvDA; simp only [↓reduceIte]
    rw [G.st _ le_rfl, h.SAt_of le_rfl, (G.fin 0).s2 _ _ 0 0, E.S2]
  · have hl' : l < h.c.yrLevel := by omega
    obtain ⟨-, hfold, hcols, -, hdepth, hqueries, -, -, -, hsq, -⟩ := F.mid l hl'
    have hmu : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols := by
      show h.logN - (h.L l).s1.alphas.length = _
      rw [LvAt.s1, roundsSpec_alphas_length, F.gam l hl, hfold]; exact hcols
    have hdep : (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
      rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [hmu]
    have E := midEqs (F.step l hl') hfold hmu hdep hqueries hsq (digestHalves (h.root l)).1
      (digestHalves (h.root l)).2 0 0 (midPtrs (Sp.mid l))
    unfold osLvDA; simp only [hfin, ↓reduceIte]
    rw [G.st l (by omega), h.SAt_of (by omega), (G.mid l hl' 0).s2 _ _ 0 0, E.S2]


/-- **The sponge's honest data is on the run**, at every choice of the placement's pointers. -/
theorem spFacts_withP {fs0 : E} {S0 : KeccakState} (h0 : S0 = h.SAt 0) (P : OsPtrs) :
    SpFacts h ((h.spD fs0 S0).withP P) :=
  F.spFacts _ h0 (fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl

/-- **The sponge's honest data is on the run**, at its own pointers. -/
theorem spFacts_spD {fs0 : E} {S0 : KeccakState} (h0 : S0 = h.SAt 0) : SpFacts h (h.spD fs0 S0) :=
  F.spFacts _ h0 (fun _ _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (fun _ ↦ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl

/-- **The cursor's offset at level `l`'s start** is the words of the stream before the level's. -/
theorem curOff (hx0 : (h.xsAt 0).length = xs.length) :
    ∀ l ≤ h.c.levels.length, (h.xsAt l).length + osCurOffA h.c l = xs.length
  | 0, _ => by rw [osCurOffA, Nat.add_zero]; exact hx0
  | l + 1, hl => by
    have ih := curOff hx0 l (by omega)
    have hy := F.yrE
    rw [osCurOffA]
    by_cases hf : l = h.c.yrLevel
    · subst hf
      simp only [↓reduceIte, osLvA]
      obtain ⟨-, hfold, hlog, hylen, -⟩ := F.fin
      obtain ⟨rw, W, hd, hrl, -, hxs, -, hok, -⟩ := F.last
      have hmu : h.Lf.mu h.logN = h.c.yrLog := by
        show h.logN - h.Lf.s1.alphas.length = _
        rw [LvAt.s1, roundsSpec_alphas_length, F.gam _ (by omega), hfold]; exact hlog
      have hrw : h.Lf.rw = rw := by unfold LvAt.rw; rw [hd]
      have hfw : h.Lf.fw = W := by unfold LvAt.fw; rw [hd]
      have hfl := hok.flen
      rw [← hrw] at hfl
      have e0 : W.fold.length = h.c.yrLen + (h.c.levels.getD h.c.yrLevel default).folds := by
        rw [hfl, show h.logN - h.Lf.s1.alphas.length = h.c.yrLog from hmu, hylen, hfold]
      have e1 := congrArg List.length hxs
      simp only [List.length_append, FinW.words, List.length_singleton] at e1
      rw [hrl, hfold, e0] at e1
      have hx0' : h.xsAt h.c.yrLevel = h.Lf.xs := by simp only [OsHD.xsAt, le_refl, ↓reduceIte]
      have hx1 : h.xsAt (h.c.yrLevel + 1) = tailWords h.Lf.fw.pairs := by
        simp only [OsHD.xsAt, show ¬ h.c.yrLevel + 1 ≤ h.c.yrLevel by omega, ↓reduceIte]
      rw [hx0'] at ih
      rw [hx1, hfw]
      omega
    · simp only [hf, ↓reduceIte, osLvA]
      have hl' : l < h.c.yrLevel := by omega
      obtain ⟨rw, W, hd, hrl, -, hxs, -, hnext, -⟩ := F.step l hl'
      obtain ⟨-, hfold, -⟩ := F.mid l hl'
      have e1 := congrArg List.length hxs
      simp only [List.length_append, NextW.words, List.length_cons, List.length_nil] at e1
      have e3 := hnext.hlen
      rw [e3, hfold] at e1
      rw [hrl, hfold] at e1
      rw [h.xsAt_of (show l ≤ h.c.yrLevel by omega)] at ih
      rw [h.xsAt_of (show l + 1 ≤ h.c.yrLevel by omega)]
      omega

/-- **Each level's message's words**, on the sponge's data on the run: the final level's lane, a
non-final level's two words and folds. -/
theorem msgLen {Sp : OsSpD} (G : SpFacts h Sp) : ∀ l < h.c.levels.length, (osMsgA h.c Sp l).1.length =
    if l = h.c.yrLevel then h.c.yrLen + (osLvA h.c l).folds else 2 + (osLvA h.c l).folds := by
  intro l hl
  by_cases hf : l = h.c.yrLevel
  · subst hf
    simp only [↓reduceIte]
    rw [(G.msgFin F).2]
    exact F.lane
  · have hl' : l < h.c.yrLevel := by have := F.yrE; omega
    simp only [hf, ↓reduceIte]
    rw [(G.msgMid F hl').2]
    obtain ⟨-, hfold, -⟩ := F.mid l hl'
    obtain ⟨rw, W', hd, -, -, -, -, hnext, -, -, -⟩ := id (F.step l hl')
    have hLnw : (h.L l).nw = W' := by simp only [LvAt.nw, hd]
    simp only [List.length_cons, hLnw, hnext.hlen, hfold, osLvA]
    omega

end LvFacts

/-! ## The calls' values -/

theorem MidW.sameSp_refl (W : MidW) : W.SameSp W :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FinWD.sameSp_refl (W : FinWD) : W.SameSp W := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem FinWD.S1_cl (W : FinWD) (lv : OsLv) (S : KeccakState) (cl cl' : E) : W.S1 lv S cl = W.S1 lv S cl' := by
  simp only [FinWD.S1, roundsTr_cap]

/-- A non-final level's calls' values do not depend on the claim. -/
theorem cvMid_cl (lvl : ℕ) (lv : OsLv) (S : KeccakState) (cl cl' cur : E) (W : MidW) (x oz cf hp qp tb zs : E) :
    cvMid lvl lv S cl cur W x oz cf hp qp tb zs = cvMid lvl lv S cl' cur W x oz cf hp qp tb zs := by
  unfold cvMid
  rw [MidW.S1_cl W lv S cl cl', (MidW.sameSp_refl W).s2 lv S cl cl', (MidW.sameSp_refl W).lam lv S cl cl']

/-- The final level's calls' values do not depend on the claim. -/
theorem cvFin_cl (c : OsCfg) (lv : OsLv) (S : KeccakState) (cl cl' cur : E) (W : FinWD) (x fm cf qp tb zs : E) :
    cvFin c lv S cl cur W x fm cf qp tb zs = cvFin c lv S cl' cur W x fm cf qp tb zs := by
  unfold cvFin
  rw [FinWD.S1_cl W lv S cl cl', (FinWD.sameSp_refl W).s2 lv S cl cl']

theorem basesCV_eq (c : OsCfg) (X : ℕ → ℕ → E) : ∀ (lvs : List OsLv) (lvl : ℕ),
    basesCV c X lvs lvl = (List.range lvs.length).map fun i ↦
      [∏ t ∈ Finset.range ((lvs.getD i default).prefixLen + c.yrLog), X (lvl + i) t,
        zeroOf (∏ t ∈ Finset.range ((lvs.getD i default).prefixLen + c.yrLog), X (lvl + i) t)]
  | [], _ => rfl
  | lv :: rest, lvl => by
    rw [basesCV, basesCV_eq c X rest (lvl + 1), List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map]
    simp only [List.getD_cons_zero, Nat.add_zero, List.cons.injEq, true_and]
    refine List.map_congr_left fun i _ ↦ ?_
    simp only [Function.comp_apply, List.getD_cons_succ, show lvl + 1 + i = lvl + (i + 1) by omega]

theorem resCV_eq (qp bd hs fch tc : E) (mu A P Q Lam SL : ℕ → E) : ∀ (lvs : List OsLv) (lvl : ℕ),
    resCV qp bd hs fch tc mu A P Q Lam SL lvs lvl = (List.range lvs.length).flatMap fun i ↦
      [[qp * gen ^ (lvs.getD i default).posOff, bd * gen ^ ((lvl + i) * ligColsCap),
          hs * gen ^ ((lvl + i) * hsStride), mu (lvl + i), gen ^ ((lvs.getD i default).queries / resBatch),
          gen ^ ((lvs.getD i default).queries % resBatch), P (lvl + i), Q (lvl + i)],
        [A (lvl + i), zeroOf (A (lvl + i))],
        [qp * gen ^ (lvs.getD i default).posOff, fch * gen ^ (lvs.getD i default).resFoldOff, tc, Lam (lvl + i),
          zeroOf (A (lvl + i)), gen ^ ((lvs.getD i default).queries / resBatch),
          gen ^ ((lvs.getD i default).queries % resBatch), SL (lvl + i)]]
  | [], _ => rfl
  | lv :: rest, lvl => by
    rw [resCV, resCV_eq qp bd hs fch tc mu A P Q Lam SL rest (lvl + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, Nat.add_zero, List.cons_append, List.nil_append, List.cons.injEq, true_and]
    refine List.flatMap_congr fun i _ ↦ ?_
    simp only [List.getD_cons_succ, show lvl + 1 + i = lvl + (i + 1) by omega]

/-- `level_after`'s stored products are the finish's. -/
theorem OsHD.own_la (h : OsHD) (hS : HonStatic h.c) {i : ℕ} (hi : i < h.c.levels.length) :
    osLaA h.c h.own i = (finLaC h.c h.G h.T h.recs).getD i 0 := by
  have hyr := hS.yr
  have hsz := hS.fin (k := 5) (by omega)
  unfold osLaA osOwnA osIxLaA
  rw [show 17 + h.c.yrLevel = 12 + h.c.yrLevel + 5 by omega, h.own_getD (hS.finLt (k := 5) (by omega)),
    OsHD.ownAt, fitTo_getD (by rw [hsz]; exact hi), h.ownW_fin (by omega)]
  rfl

namespace SpFacts

variable {h : OsHD} {Sp : OsSpD} (G : SpFacts h Sp)
include G

theorem osMidWA_eq (hS : HonStatic h.c) (b : ℕ) {l : ℕ} (hl : l < h.c.yrLevel) :
    osMidWA h.c b h.own Sp l = (h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
      (osPtrA h.c b (11 + l)) (midPtrs (Sp.mid l)) := by
  have hy := hS.yr
  obtain ⟨erw, ex0, ex1, ehi, en1, ey0, enq, -⟩ := G.mid l hl 0
  rw [← h.rootA hS (show l < h.c.levels.length by omega)]
  unfold osMidWA
  rw [erw, ex0, ex1, ehi, en1, ey0, enq]
  rfl

theorem osFinWA_eq (hS : HonStatic h.c) (b : ℕ) :
    osFinWA h.c b h.own Sp = h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b (11 + h.c.yrLevel)) (finPtrs Sp.fin) := by
  have hy := hS.yr
  obtain ⟨erw, ela, enq, -⟩ := G.fin 0
  rw [← h.rootA hS (show h.c.yrLevel < h.c.levels.length by omega)]
  unfold osFinWA
  rw [erw, ela, enq]
  rfl

end SpFacts

namespace BodyFacts

variable {h : OsHD} {args xs : List E} {lane : ℕ} {w : WhirEnd} (F : BodyFacts h args xs lane w)
include F

/-- **The finish's calls' values** are `osFinCVA`'s. -/
theorem finCV_eq {Sp : OsSpD} (G : SpFacts h Sp) (b : ℕ) (Y : E) :
    finCV h.c h.G h.T h.recs h.li (osPtrA h.c b 0) (osPtrA h.c b (12 + h.c.yrLevel)) (osPtrA h.c b 10)
      (osPtrA h.c b 6) (osPtrA h.c b 2) Y (osPtrA h.c b (15 + h.c.yrLevel)) =
      osFinCVA h.c b h.own (osLvDA h.c Sp) Y := by
  have hy := F.lv.yrE
  have hS := F.lv.hs
  have ht : (h.c.levels.take h.c.yrLevel).length = h.c.yrLevel := by simp only [List.length_take]; omega
  have hg : ∀ i < h.c.yrLevel, (h.c.levels.take h.c.yrLevel).getD i default = osLvA h.c i := fun i hi ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  have hla : ∀ i < h.c.yrLevel, osLaA h.c h.own i =
      ∏ t ∈ Finset.range ((osLvA h.c i).prefixLen + h.c.yrLog), finX h.G h.T h.recs i t := fun i hi ↦ by
    rw [h.own_la hS (by omega), finLaC, List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range]
    simp only [hi, ↓reduceIte]
  have hD : ∀ i < h.c.yrLevel, (osLvDA h.c Sp i).mu = h.li i ∧ (osLvDA h.c Sp i).lam = h.lamAt i := fun i hi ↦ by
    have e := (F.lv.dA G i (by omega)).2 (by omega)
    refine ⟨?_, e⟩
    rw [show (osLvDA h.c Sp i).mu = lamInvOf (osLvDA h.c Sp i).lam by
      unfold osLvDA; simp only [show i ≠ h.c.yrLevel by omega, ↓reduceIte], e]
    rfl
  unfold finCV osFinCVA
  rw [basesCV_eq, resCV_eq, ht]
  refine congrArg₂ List.cons rfl (congrArg₂ (· ++ ·) (List.map_congr_left fun i hi ↦ ?_)
    (List.flatMap_congr fun i hi ↦ ?_))
  · rw [List.mem_range] at hi
    rw [hg i hi, Nat.zero_add, hla i hi]
  · rw [List.mem_range] at hi
    obtain ⟨dmu, dlam⟩ := hD i hi
    obtain ⟨sl1, sl2, sl3⟩ := F.slow i hi
    rw [hg i hi, Nat.zero_add, dmu, dlam, ← F.res i hi, ← sl3, ← sl1,
      show osZA h.c h.own i = zeroOf (osLaA h.c h.own i) from rfl, h.own_la hS (by omega)]
    rfl

/-- **The body's calls' values** are `osCVA`'s, the claim entering the closing rounds the run's. -/
theorem cvBody_eq {Sp : OsSpD} (G : SpFacts h Sp) (b : ℕ) (cur tabs : E) (e e' : ℕ) :
    h.cvBody Sp b tabs cur xs args e e' = osCVA h.c args b cur tabs h.own h.z e e' Sp
      (h.claimAt h.c.levels.length) (multilinearEval (h.Lf.fw.fold.take h.c.yrLen) h.T) := by
  have hy := F.lv.yrE
  have hS := F.lv.hs
  have hcu : ∀ l ≤ h.c.levels.length,
      cur * gen ^ (xs.length - (h.xsAt l).length) = cur * gen ^ osCurOffA h.c l := fun l hl ↦ by
    have := F.lv.curOff F.x0 l hl
    rw [show xs.length - (h.xsAt l).length = osCurOffA h.c l by omega]
  have hlv : ∀ i ∈ List.range h.c.levels.length, h.cvLv Sp b tabs cur xs i (Val.ofArgs args (.n osRate)) =
      if i = h.c.yrLevel then
        cvFin h.c (osLvA h.c i) (osLvStA h.c Sp i) 0 (cur * gen ^ osCurOffA h.c i) (osFinWA h.c b h.own Sp)
          (args.getD 0 0) (osPtrA h.c b 0) (osPtrA h.c b osIxCoefsA) (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)
      else
        cvMid i (osLvA h.c i) (osLvStA h.c Sp i) 0 (cur * gen ^ osCurOffA h.c i) (osMidWA h.c b h.own Sp i)
          (args.getD 0 0) (osPtrA h.c b 7) (osPtrA h.c b osIxCoefsA) (osPtrA h.c b osIxHsA)
          (osPtrA h.c b osIxQposA) tabs (gen ^ h.z) := by
    intro i hi
    rw [List.mem_range] at hi
    unfold OsHD.cvLv
    by_cases hf : i = h.c.yrLevel
    · subst hf
      simp only [↓reduceIte]
      rw [cvFin_cl _ _ _ (h.claimAt _) 0, hcu _ (by omega), G.st _ le_rfl, G.osFinWA_eq hS b]
      rfl
    · simp only [hf, ↓reduceIte]
      rw [cvMid_cl _ _ _ (h.claimAt i) 0, hcu i (by omega), G.st i (by omega), G.osMidWA_eq hS b (by omega)]
      rfl
  unfold OsHD.cvBody osCVA
  rw [List.flatMap_congr hlv, G.tw, G.S3, hcu _ le_rfl, F.finCV_eq G b]

/-- **`fold_final_msg` on the final message and the tail challenges**, on every memory holding the
buffers. -/
theorem ffm_ok (b : ℕ) (rd : Reader) (hm : OsMemA rd h.c b h.own) :
    MeaningFoldFinalMsg h.c.yrLog rd [osPtrA h.c b 0, osPtrA h.c b (osIxTchA h.c)]
      [multilinearEval (h.Lf.fw.fold.take h.c.yrLen) h.T] := by
  have hS := F.lv.hs
  have hyr := hS.yr
  have hTl : h.T.length ≤ yrLogCap := by rw [F.finS.Tl]; exact hS.ylog
  have hs2 : (osSizesL h.c).getD 0 0 = h.c.yrLen + (h.c.levels.getD h.c.yrLevel default).folds := by
    rw [hS.head (j := 0) (by omega)]; rfl
  have hml : (h.Lf.fw.fold.take h.c.yrLen).length = 2 ^ h.c.yrLog := by
    rw [List.length_take, F.ylen]; have := F.fold; omega
  have hrm : ReadsAt rd (osPtrA h.c b 0) (h.Lf.fw.fold.take h.c.yrLen) := fun e he ↦ by
    rw [List.length_take] at he
    have := h.load hm (hS.headLt (j := 0) (by omega)) (by unfold osIxQposA; omega) (e := e) (by rw [hs2]; omega)
    rw [OsHD.ownW_fmsg, OsHD.fmsgC, List.getD_eq_getElem _ _ (by omega)] at this
    rwa [List.getElem_take]
  exact ffm_pre hml F.finS.Tl hrm (h.tail_reads hS hm hTl)

/-- **The named callees' reads at their honest values**, on every memory holding the caller's
words. -/
theorem named_ok {Sp : OsSpD} (G : SpFacts h Sp) (b : ℕ) (cur : E) :
    ∀ rd, OsMemC h.c b h.own cur xs rd → OsNamedR h.c b cur Sp rd := by
  intro rd hrd
  have hy := F.lv.yrE
  have hcu : ∀ l ≤ h.c.levels.length,
      cur * gen ^ osCurOffA h.c l = cur * gen ^ (xs.length - (h.xsAt l).length) := fun l hl ↦ by
    have := F.lv.curOff F.x0 l hl
    rw [show xs.length - (h.xsAt l).length = osCurOffA h.c l by omega]
  refine ⟨fun l hl ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hf : l = h.c.yrLevel
    · subst hf
      obtain ⟨-, hM⟩ := G.msgFin F.lv
      obtain ⟨r1, r2⟩ := F.reads_fin (b := b) (cur := cur) rd hrd
      refine ⟨?_, ?_, fun h0 ↦ absurd rfl h0⟩
      · rw [hM, hcu _ (by omega)]
        exact r1
      · simp only [↓reduceIte]
        rw [hM]
        exact r2
    · obtain ⟨hin, hM⟩ := G.msgMid F.lv (show l < h.c.yrLevel by omega)
      obtain ⟨r1, r2, r3⟩ := F.reads_mid (b := b) (cur := cur) (show l < h.c.yrLevel by omega) rd hrd
      refine ⟨?_, ?_, fun _ ↦ ?_⟩
      · rw [hM, hcu l (by omega)]
        exact r1
      · simp only [hf, ↓reduceIte]
        rw [hM]
        exact r2
      · rw [osMsgOutA, hin, hM]
        exact r3
  · rw [G.tw, hcu _ le_rfl]
    exact F.reads_tail hj rd hrd

end BodyFacts

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Pcs.Parameters.Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **The run's honest data has the body's facts.** -/
theorem bodyFacts (fs0 gt cur tabs sq : E) :
    BodyFacts (hdOf μ r lanes Ls)
      [rateSel r, fs0, target, (digestHalves root).1, (digestHalves root).2, gt, cur, tabs, sq] xs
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


theorem sAt0 : (hdOf μ r lanes Ls).SAt 0 = S := by
  rw [OsHD.SAt_of _ (Nat.zero_le _)]
  exact hR.start.2.1

/-- The lane count's bounds, on `g^placed` for a stack more than half filled. -/
theorem lanesH (h20 : minOpenLog ≤ μ) {placed : ℕ} (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ) :
    LanesH (osCfgR (μ - minOpenLog) (r - 1)) placed (committedLanes placed μ)
        (laneE (osCfgR (μ - minOpenLog) (r - 1)) placed) (laneE' (osCfgR (μ - minOpenLog) (r - 1)) placed μ) ∧
      laneE (osCfgR (μ - minOpenLog) (r - 1)) placed < 2 ^ 36 ∧
      laneE' (osCfgR (μ - minOpenLog) (r - 1)) placed μ < 2 ^ 36 := by
  have hm : μ - 20 < 11 := hR.m11
  have h20' : 20 ≤ μ := h20
  have hw := hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hll := hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hdig : lanes0 < 2 ^ (((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds + 1) := by
    simp only [lvWidth, rowLen, ↓reduceIte] at hw
    rw [pow_succ, hw]
    decide
  exact lanesH_of hll (by show 6 ≤ μ; omega) (by show μ ≤ 30; omega) hlo hhi hdig

/-- **The body on the run**, at every choice of the placement's pointers: on `g^placed` for a stack
more than half filled, the commitment carrying the lanes `committedLanes placed μ`. -/
theorem body_honest {placed : ℕ} {fs0 cur tabs sq : E} (h20 : minOpenLog ≤ μ) (hlo : 2 ^ (μ - 1) < placed)
    (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) (b : ℕ) (P : OsPtrs) (rd0 : Reader)
    (hl0 : LowDef 11 rd0) :
    ∃ (kEnd : ℕ) (f : ℕ → E), ∀ (C : CallRel) (rd : Reader),
      OsHA C rd (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own cur tabs xs
        (((hdOf μ r lanes Ls).spD fs0 S).withP P) → LowAgree rd rd0 →
      BlkF C rd (Val.ofArgs ([rateSel r, fs0, target, (digestHalves root).1, (digestHalves root).2,
          gen ^ placed, cur, tabs, sq])) 9 kEnd f (osBodyA (osCfgR (μ - minOpenLog) (r - 1))) (fun σ' ↦
        OsOutA (osCfgR (μ - minOpenLog) (r - 1)) b tabs w.target w.inner w.residual (hdOf μ r lanes Ls).own
          (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) (((hdOf μ r lanes Ls).spD fs0 S).withP P)) (lanes0 - lanes)
          (laneE (osCfgR (μ - minOpenLog) (r - 1)) placed) (laneE' (osCfgR (μ - minOpenLog) (r - 1)) placed μ) σ' ∧
        ((osBodyA (osCfgR (μ - minOpenLog) (r - 1))).filterMap Stmt.callVarsS).map (·.map σ') =
          osCVA (osCfgR (μ - minOpenLog) (r - 1))
            [rateSel r, fs0, target, (digestHalves root).1, (digestHalves root).2, gen ^ placed, cur, tabs, sq]
            b cur tabs (hdOf μ r lanes Ls).own (lanes0 - lanes) (laneE (osCfgR (μ - minOpenLog) (r - 1)) placed)
            (laneE' (osCfgR (μ - minOpenLog) (r - 1)) placed μ) (((hdOf μ r lanes Ls).spD fs0 S).withP P)
            ((hdOf μ r lanes Ls).claimAt (osCfgR (μ - minOpenLog) (r - 1)).levels.length) w.residual ∧
        OsLoadsIn (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own cur tabs xs
          (((hdOf μ r lanes Ls).spD fs0 S).withP P) σ' ∧
        WinEx (osBodyA (osCfgR (μ - minOpenLog) (r - 1))) σ' ∧
        OsNamedA (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own cur xs
          (((hdOf μ r lanes Ls).spD fs0 S).withP P) σ' ∧
        OsAddrA (osCfgR (μ - minOpenLog) (r - 1)) (((hdOf μ r lanes Ls).spD fs0 S).withP P) σ') := by
  have F := hR.bodyFacts fs0 (gen ^ placed) cur tabs sq
  have G := F.lv.spFacts_withP (fs0 := fs0) hR.sAt0.symm P
  obtain ⟨hLn, -, -⟩ := hR.lanesH h20 hlo hhi
  obtain ⟨kEnd, f, hf⟩ := body_gen F G rfl rfl hLn (by rw [hlanes]; rfl) rfl rfl b rd0 hl0
  have hrun := osRndSt_runAll hR.yr F.lv.y0 fun l hl ↦ (F.lv.mid l hl).folds_pos
  refine ⟨kEnd, f, fun C rd hH hag ↦ (hf C rd hH hag).mono fun σ' ⟨o, cv, ld, wx, lv, tl⟩ ↦
    ⟨?_, ?_, osLoadsIn_of ld, wx, F.named_of G lv tl, osAddrA_of hR.yr hrun F.lv.nm (F.named_of G lv tl) o.2.2.2.1⟩⟩
  · rw [hR.target_eq, hR.inner_eq, hR.residual_eq]
    exact o
  · rw [callVarsS_eq, hR.residual_eq]
    exact cv.trans (F.cvBody_eq G b cur tabs _ _)

end HonRun

end
end LeanVM.Guest.Functions.Whir

/-!
# The honest data of an accepting run

`osHonest`: every accepting run (`HonRun`) has `OsHonestA` at the arm of `μ` and the rate `r`:
the buffers' honest words `own` (`Whir/CHonBuf`), the sponge's honest data `OsHD.spD` (its pointer
the second argument, its state the run's), the stored positions, the hinted caps and flags (`capW`,
`flW`), the levels' opened positions (`COpened`), the memory facts on every memory holding the
buffers, `fold_final_msg`'s meaning and the named callees' reads, and the body at values fixed
before the callees and the memory (`HonRun.body_honest`). `osHonest_fields`: its caps, flags and
levels' data are the run's; `osHonest_sp`: its sponge starts from the run's state at `fs0`.
-/

namespace LeanVM.Guest.Functions.Whir

open Common LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Iop
open Common.KeccakHash Common.Transcript

@[expose] public section

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Pcs.Parameters.Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **OsHonestA's `posW`**, on the sponge's honest data. -/
theorem fld_posWA (fs0 : E) : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    ∀ j < (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).squeezes, ∀ i < osPerA (osCfgR (μ - minOpenLog) (r - 1)) l,
      (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD
          ((osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).posOff + j * osPerA (osCfgR (μ - minOpenLog) (r - 1)) l + i) 0 =
        eOfNat (qwPosOf (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).depth
          (sqSample (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).w0
            (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).S j) i) := by
  intro l hl j hj i hi
  have F := (hR.bodyFacts 0 0 0 0 0).lv
  have G := F.spFacts_spD (fs0 := fs0) hR.sAt0.symm
  have e1 : (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).w0 =
      (Ls.getD l default).word μ 0 := (F.dA G l hl).1
  have e2 : (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).S =
      (Ls.getD l default).qS μ := F.dS G l hl
  rw [e1, e2, sqSample_word]
  exact hR.fld_posW l hl j hj i hi

/-- **OsHonestA's `qs_eq`**, on the sponge's honest data. -/
theorem fld_qs_eqA (fs0 : E) : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    ∀ k < (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).queries,
      ((Ls.getD l default).qs μ).getD k 0 =
        qwPosOf (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).depth
          (sqSample (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).w0
            (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).S
            (k / osPerA (osCfgR (μ - minOpenLog) (r - 1)) l))
          (k % osPerA (osCfgR (μ - minOpenLog) (r - 1)) l) := by
  intro l hl k hk
  have F := (hR.bodyFacts 0 0 0 0 0).lv
  have G := F.spFacts_spD (fs0 := fs0) hR.sAt0.symm
  have e1 : (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).w0 =
      (Ls.getD l default).word μ 0 := (F.dA G l hl).1
  have e2 : (osLvDA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).S =
      (Ls.getD l default).qS μ := F.dS G l hl
  rw [e1, e2, sqSample_word]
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

/-- **`fold_final_msg` returns the run's residual**, on every memory holding the buffers. -/
theorem ffm_okA (b : ℕ) (rd : Reader) (hm : OsMemA rd (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own) :
    MeaningFoldFinalMsg (osCfgR (μ - minOpenLog) (r - 1)).yrLog rd
      [osPtrA (osCfgR (μ - minOpenLog) (r - 1)) b 0,
        osPtrA (osCfgR (μ - minOpenLog) (r - 1)) b (osIxTchA (osCfgR (μ - minOpenLog) (r - 1)))] [w.residual] := by
  rw [hR.residual_eq]
  exact (hR.bodyFacts 0 0 0 0 0).ffm_ok b rd hm

/-- **The named callees' reads at the run's words**, on every memory holding the caller's words. -/
theorem named_okA (fs0 cur : E) (b : ℕ) (rd : Reader)
    (hm : OsMemC (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own cur xs rd) :
    OsNamedR (osCfgR (μ - minOpenLog) (r - 1)) b cur ((hdOf μ r lanes Ls).spD fs0 S) rd := by
  have F := hR.bodyFacts 0 0 0 0 0
  exact F.named_ok (F.lv.spFacts_spD hR.sAt0.symm) b cur rd hm

/-- **OsHonestA's `msg_len`**: the messages' lengths of the sponge's honest data. -/
theorem fld_msg_len (fs0 : E) : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (osMsgA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).1.length =
      if l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel then
        (osCfgR (μ - minOpenLog) (r - 1)).yrLen + (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).folds
      else 2 + (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).folds :=
  have F := (hR.bodyFacts 0 0 0 0 0).lv
  F.msgLen (F.spFacts_spD hR.sAt0.symm)

/-- **OsHonestA's `tw_len`**: one pair of words per closing round. -/
theorem fld_tw_len (fs0 : E) :
    ((hdOf μ r lanes Ls).spD fs0 S).tw.length = (osCfgR (μ - minOpenLog) (r - 1)).yrLog :=
  (hR.bodyFacts 0 0 0 0 0).pl

/-- **The honest data of a run**, on `g^placed` for a stack more than half filled, the commitment
carrying the lanes `committedLanes placed μ`. -/
noncomputable def osHonest {placed : ℕ} {fs0 cur tabs sq : E} (h20 : minOpenLog ≤ μ)
    (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) :
    OsHonestA (osCfgR (μ - minOpenLog) (r - 1))
      ([rateSel r, fs0, target, (digestHalves root).1, (digestHalves root).2, gen ^ placed, cur, tabs,
        sq]) cur tabs xs
      w.target w.inner w.residual (w.point ++ List.replicate (pointCap - μ) 0)
      (w.point.map (1 + ·) ++ List.replicate (pointCap - μ) 1) where
  own := (hdOf μ r lanes Ls).own
  own_len := (hdOf μ r lanes Ls).own_len
  own_pt := hR.fld_own_pt
  own_pt1 := hR.fld_own_pt1
  Sp := (hdOf μ r lanes Ls).spD fs0 S
  sp_arg := rfl
  posW := hR.fld_posWA fs0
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
  z_lt := by rw [hlanes]; exact (hR.lanesH h20 hlo hhi).1.z
  e1_lt := (hR.lanesH h20 hlo hhi).2.1
  e2_lt := (hR.lanesH h20 hlo hhi).2.2
  rows0 := hR.fld_rows0
  rows_len := fun l hl j hj ↦ (hR.fld_op hl hj).2.2.2
  rounds_len := hR.fld_rounds_len
  hsv_len := by simp only [↓reduceIte]; exact fld_hsv_len
  qs_eq := hR.fld_qs_eqA fs0
  nd_pos := fun l hl ↦ hR.nd_pos hl
  nd_le := fun l hl ↦ by
    have := hR.nd_reps hl
    show ndW Ls l ≤ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries
    omega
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
  finals := fun j hj ↦ by simp only [↓reduceIte]; exact hR.fld_finals hj
  qMem := fun b rd hM l hl ↦ ⟨(hR.fld_qMem b rd hM l hl).1, fun e ↦ by
    subst e
    simpa only [↓reduceIte] using (hR.fld_qMem b rd hM _ hl).2 rfl⟩
  tcl := (hdOf μ r lanes Ls).claimAt (osCfgR (μ - minOpenLog) (r - 1)).levels.length
  ffm_ok := fun b rd hm ↦ hR.ffm_okA b rd hm.2
  named_ok := fun b rd hm ↦ hR.named_okA fs0 cur b rd hm
  msg_len := hR.fld_msg_len fs0
  tw_len := hR.fld_tw_len fs0
  body := fun b P rd0 hl0 ↦ hR.body_honest h20 hlo hhi hlanes b P rd0 hl0

/-- **The honest data's hints are the run's.** -/
theorem osHonest_fields {placed : ℕ} {fs0 cur tabs sq : E} (h20 : minOpenLog ≤ μ)
    (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) :
    (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).capW = capW Ls μ r ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).flW = flW Ls μ r ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).nd = ndW Ls ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).ops =
        (fun l ↦ opPos (Ls.getD l default).phase) ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).slot =
        (fun l ↦ opSlot (Ls.getD l default).phase) ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).rows =
        (fun l ↦ opRow (Ls.getD l default).phase) ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).sibs = sibsW Ls μ r ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).reps =
        (fun l ↦ opRep (Ls.getD l default).phase) ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).z = lanes0 - lanes :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The honest data's sponge starts from the run's state**, named by the pointer `fs0`. -/
theorem osHonest_sp {placed : ℕ} {fs0 cur tabs sq : E} (h20 : minOpenLog ≤ μ)
    (hlo : 2 ^ (μ - 1) < placed) (hhi : placed ≤ 2 ^ μ) (hlanes : lanes = committedLanes placed μ) :
    (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).Sp.S0 = S ∧
      (hR.osHonest (fs0 := fs0) (cur := cur) (tabs := tabs) (sq := sq) h20 hlo hhi hlanes).Sp.fs0 = fs0 :=
  ⟨rfl, rfl⟩

end HonRun

end
end LeanVM.Guest.Functions.Whir
