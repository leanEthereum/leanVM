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
public import LeanVM.Guest.B1.Whir.CHonNamed
import LeanVM.Guest.B1.Whir.CHonRes
import LeanVM.Guest.B1.Whir.CHonAddr
import LeanVM.Guest.B1.Whir.CHonMemFin
import LeanVM.Guest.B1.Whir.CHonLvs
import LeanVM.Guest.B1.Whir.CHonMemLv
import LeanVM.Guest.B1.Whir.CHonLvP
import LeanVM.Guest.B1.Whir.CHonRun
import LeanVM.Guest.Value.Bits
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

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- A final level's data with zero pointers. -/
def finWD0 : FinWD := ⟨[], [], 0, [], 0, 0, 0, 0, 0, 0, 0⟩

/-- A non-final level's data with zero pointers. -/
def midW0 : MidW := ⟨[], [], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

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
    w.residual = multilinearEval (hdOf μ r lanes Ls).Lf.fw.poly (hdOf μ r lanes Ls).T ∧
    w.point = rotPt (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T ((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds := by
  have hy := hR.yr
  obtain ⟨cF, -, -, clane, -, -, cyl, -, -⟩ := hR.cand
  obtain ⟨-, -, -, -, hdepth, hqueries, -, -, -, hsq, -⟩ := hR.fin
  obtain ⟨hrecF, hglued⟩ := hR.recs (osCfgR (μ - minOpenLog) (r - 1)).yrLevel (by omega)
  have hs1 := hR.fin_s1
  set Lf := Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default with hLf
  set lv := (osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default with hlv
  have hmu : Lf.mu μ = (osCfgR (μ - minOpenLog) (r - 1)).yrLog := by
    show μ - Lf.s1.alphas.length = _; rw [hs1]; omega
  have hdep : lv.depth = Lf.dp μ := by rw [hdepth]; show _ = Lf.mu μ + _; rw [hmu]
  have hF := hR.last
  rw [clane] at hF
  have E := finEqs hF hdep hqueries hsq 0 0 0 (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel))
    finWD0
  obtain ⟨e1, e2, e3, e4, -⟩ := finEnd_w hF hdep hqueries hsq hrecF hglued 0 0 0 finWD0
  have htr : tailRun Lf.fw.pairs ((Lf.finWD 0 0 0 finWD0).S3 lv Lf.S
      (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel)))
      ((Lf.finWD 0 0 0 finWD0).cl1 Lf.S (Lf.gcl (lvsRecs μ Ls (osCfgR (μ - minOpenLog) (r - 1)).yrLevel))) =
      (hdOf μ r lanes Ls).tr := by
    rw [E.S3]; rfl
  rw [htr] at e1 e2 e3 e4
  exact ⟨e1, e2, e3, e4⟩

theorem target_eq :
    w.target = (hdOf μ r lanes Ls).tr.2.1 + (hdOf μ r lanes Ls).T.prod * recsDeficit (hdOf μ r lanes Ls).recs (hdOf μ r lanes Ls).G :=
  hR.end_eq.1

theorem inner_eq :
    w.inner = ((hdOf μ r lanes Ls).recs.flatMap recGlued).foldl
      (fun x g ↦ x + g.scalar * g.weightAt (((hdOf μ r lanes Ls).G ++ (hdOf μ r lanes Ls).T).drop g.foldStart)) 0 :=
  hR.end_eq.2.1

theorem residual_eq :
    w.residual = multilinearEval (hdOf μ r lanes Ls).Lf.fw.poly (hdOf μ r lanes Ls).T :=
  hR.end_eq.2.2.1

end HonRun

end
end LeanVM.Guest.B1.Whir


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
theorem osLoadsIn_of {c : OsCfg} {b : ℕ} {own : List (List E)} {cur tabs : E} {xs : List E} {Sp : OsSpD}
    {σ : Val} (h : LoadsIn (OsM c b own cur tabs xs Sp) (osBodyA c) σ) : OsLoadsIn c b own cur tabs xs Sp σ := by
  intro q hq
  obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp hq
  match s, he with
  | .atom (.load d p off), he =>
    simp only [B1.Stmt.loadS, Option.some.injEq] at he
    subst he
    exact ⟨σ d, fun rd' hm ↦ h rd' ⟨hm, fun _ _ _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩
      (d, p, off) (List.mem_filterMap.mpr ⟨_, hs, rfl⟩)⟩

namespace OsHD

/-- **The sponge's honest data of the run**, its pointer `fs0` naming the state `S0` entering level
`0`, level `0`'s first round at `fs0`, every other pointer zero (the placement's, `OsSpD.withP`): the
levels' words and roots, the closing rounds' words. -/
noncomputable def spD (h : OsHD) (fs0 : E) (S0 : KeccakState) : OsSpD where
  fs0 := fs0
  S0 := S0
  mid l := (h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
    { midW0 with aR := if l = 0 then fs0 else 0 }
  fin := h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 0 finWD0
  tw := h.Lf.fw.pairs
  ts := []

end OsHD

theorem getD_zero_single (n : ℕ) : [(0 : E)].getD n 0 = 0 := by
  cases n <;> rfl

namespace LvFacts

variable {h : OsHD} {xs : List E} {lane : ℕ} {w : WhirEnd} (F : LvFacts h xs lane w)
include F

theorem mu_eqA {l : ℕ} (hl : l < h.c.yrLevel) : (h.L l).mu h.logN = (h.c.levels.getD l default).logCols := by
  have hy := F.yrE
  obtain ⟨-, -, hcols, -⟩ := F.mid l hl
  show h.logN - (h.L l).s1.alphas.length = _
  rw [LvAt.s1, rsSt_alphas_length, F.gam l (by omega), F.rl l (by omega)]
  exact hcols

theorem dep_mid {l : ℕ} (hl : l < h.c.yrLevel) :
    (h.c.levels.getD l default).depth = (h.L l).dp h.logN := by
  obtain ⟨-, -, -, -, hdepth, -⟩ := F.mid l hl
  rw [hdepth]; show _ = (h.L l).mu h.logN + _; rw [F.mu_eqA hl]

theorem dep_fin : (h.c.levels.getD h.c.yrLevel default).depth = h.Lf.dp h.logN := by
  have hy := F.yrE
  obtain ⟨-, -, hlog, -, hdepth, -⟩ := F.fin
  rw [hdepth]
  show _ = h.logN - h.Lf.s1.alphas.length + _
  rw [LvAt.s1, rsSt_alphas_length, F.gam _ (by omega), F.rl _ (by omega), hlog]

/-- A non-final level's sponges are the Spec's. -/
theorem midE {l : ℕ} (hl : l < h.c.yrLevel) (cl : E) (P : MidW) :
    MidEqs h.logN (h.L l) (h.L (l + 1)) (h.c.levels.getD l default) cl
      ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 P) := by
  obtain ⟨-, -, -, hcols1, -, hqueries, -, -, -, hsq, -⟩ := F.mid l hl
  exact midEqs (F.step l hl) (F.mu_eqA hl) (by omega) (F.dep_mid hl) hqueries hsq _ _ cl P

/-- The final level's sponges are the Spec's. -/
theorem finE (pH cl : E) (P : FinWD) :
    FinEqs h.logN h.Lf (h.c.levels.getD h.c.yrLevel default) cl
      (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 pH P) := by
  obtain ⟨-, -, -, -, -, hqueries, -, -, -, hsq, -⟩ := F.fin
  exact finEqs F.last F.dep_fin hqueries hsq _ _ pH cl P

/-- **A sponge's data on the run**: from the state entering level `0`, the levels' words, the
pointers of level `0`'s first round and of the final level's message, the closing rounds' words. -/
theorem spFacts (Sp : OsSpD) (h0 : Sp.S0 = h.SAt 0)
    (hmid : ∀ l < h.c.yrLevel,
      (Sp.mid l).SameWords ((h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (Sp.mid l)))
    (hfin : Sp.fin.SameWords
      (h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2 0 Sp.fin))
    (haR0 : (Sp.mid 0).aR = Sp.fs0) (haF : Sp.fin.aF = (Sp.fin.aR :: Sp.fin.ts).getD Sp.fin.pairs.length 0)
    (htw : Sp.tw = h.Lf.fw.pairs) : SpFacts h Sp := by
  have hy := F.yrE
  have st : ∀ l ≤ h.c.yrLevel, osLvStA h.c Sp l = h.SAt l := by
    intro l
    induction l with
    | zero => intro _; exact h0
    | succ l ih =>
      intro hl
      have hl' : l < h.c.yrLevel := by omega
      have E := F.midE hl' 0 (Sp.mid l)
      show (Sp.mid l).SL (osLvA h.c l) (osLvStA h.c Sp l) 0 = _
      rw [ih (by omega), h.SAt_of (by omega), ((hmid l hl').st _ _ 0 0).2.2.2.2.2.1, ← E.S', h.SAt_of hl]
  refine ⟨st, hmid, hfin, haR0, haF, ?_, htw⟩
  have E := F.finE 0 0 Sp.fin
  have hn : ¬ h.c.levels.length ≤ h.c.yrLevel := by omega
  rw [st _ le_rfl, h.SAt_of le_rfl, (hfin.st _ _ 0 0).2.2, E.S3]
  simp only [OsHD.SAt, hn, ↓reduceIte]

/-- **The helpers' data's first state is the run's** query grind's permutation. -/
theorem dS {Sp : OsSpD} (G : SpFacts h Sp) : ∀ l < h.c.levels.length, (osLvDA h.c Sp l).S = (h.L l).qS h.logN := by
  intro l hl
  have hy := F.yrE
  by_cases hfin : l = h.c.yrLevel
  · subst hfin
    have E := F.finE 0 0 Sp.fin
    unfold osLvDA; simp only [↓reduceIte]
    rw [G.st _ le_rfl, h.SAt_of le_rfl, (G.fin.st (osLvA h.c h.c.yrLevel) _ 0 0).2.1, E.S2]
  · have hl' : l < h.c.yrLevel := by omega
    have E := F.midE hl' 0 (Sp.mid l)
    unfold osLvDA; simp only [hfin, ↓reduceIte]
    rw [G.st l (by omega), h.SAt_of (by omega), ((G.mid l hl').st _ _ 0 0).2.2.2.1, E.S2]

/-- **The sponge's honest data is on the run**, at every choice of the placement's pointers. -/
theorem spFacts_withP {fs0 : E} {S0 : KeccakState} (h0 : S0 = h.SAt 0) (P : OsPtrs) :
    SpFacts h ((h.spD fs0 S0).withP P) :=
  F.spFacts _ h0 (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ (by simp [OsSpD.withP]) rfl rfl

/-- **The sponge's honest data is on the run**, at its own pointers. -/
theorem spFacts_spD {fs0 : E} {S0 : KeccakState} (h0 : S0 = h.SAt 0) : SpFacts h (h.spD fs0 S0) :=
  F.spFacts _ h0 (fun _ _ ↦ ⟨rfl, rfl, rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl⟩ (by simp [OsHD.spD, LvAt.midW])
    (getD_zero_single _).symm rfl

/-- **The cursor's offset at level `l`'s start** is the words of the stream before the level's. -/
theorem curOff (hx0 : (h.xsAt 0).length = xs.length) :
    ∀ l ≤ h.c.levels.length, (h.xsAt l).length + osCurOffA h.c l = xs.length
  | 0, _ => by rw [osCurOffA, Nat.add_zero]; exact hx0
  | l + 1, hl => by
    have ih := curOff hx0 l (by omega)
    have hy := F.yrE
    have hpl := F.rl l (by omega)
    rw [osCurOffA]
    by_cases hf : l = h.c.yrLevel
    · subst hf
      simp only [↓reduceIte, osLvA]
      obtain ⟨pairs, W, hd, -, hxs, -⟩ := F.last
      have hp : h.Lf.pairs = pairs := by unfold LvAt.pairs; rw [hd]
      have hfw : h.Lf.fw = W := by unfold LvAt.fw; rw [hd]
      have e0 : W.poly.length = h.c.yrLen := by rw [← hfw]; exact F.poly
      have e1 := congrArg List.length hxs
      simp only [List.length_append, FinW.words, List.length_singleton, tailWords_length] at e1
      have hpl' : pairs.length = (h.c.levels.getD h.c.yrLevel default).folds := by rw [← hp]; exact hpl
      have hx0' : h.xsAt h.c.yrLevel = h.Lf.xs := h.xsAt_of le_rfl
      have hx1 : h.xsAt (h.c.yrLevel + 1) = tailWords h.Lf.fw.pairs := by
        simp only [OsHD.xsAt, show ¬ h.c.yrLevel + 1 ≤ h.c.yrLevel by omega, ↓reduceIte]
      rw [hx0'] at ih
      rw [hx1, hfw, tailWords_length]
      omega
    · simp only [hf, ↓reduceIte, osLvA]
      have hl' : l < h.c.yrLevel := by omega
      obtain ⟨pairs, W, hd, -, hxs, -⟩ := F.step l hl'
      have hp : (h.L l).pairs = pairs := by unfold LvAt.pairs; rw [hd]
      have e1 := congrArg List.length hxs
      simp only [List.length_append, NextW.words, List.length_cons, List.length_nil, tailWords_length] at e1
      have hpl' : pairs.length = (h.c.levels.getD l default).folds := by rw [← hp]; exact hpl
      rw [h.xsAt_of (show l ≤ h.c.yrLevel by omega)] at ih
      rw [h.xsAt_of (show l + 1 ≤ h.c.yrLevel by omega)]
      omega

/-- **Each level's rounds' words**, one pair a fold, on the sponge's data on the run. -/
theorem pairsLen {Sp : OsSpD} (G : SpFacts h Sp) :
    ∀ l < h.c.levels.length, (osPairsA h.c Sp l).length = (osLvA h.c l).folds := by
  intro l hl
  have hy := F.yrE
  unfold osPairsA
  split_ifs with hf
  · subst hf; rw [G.fin.1]; exact F.rl _ hl
  · rw [(G.mid l (by omega)).1]; exact F.rl l hl

/-- **The final polynomial's length**, on the sponge's data on the run. -/
theorem polyLen {Sp : OsSpD} (G : SpFacts h Sp) : Sp.fin.poly.length = h.c.yrLen := by
  rw [G.fin.2.1]; exact F.poly

end LvFacts

/-! ## The calls' values -/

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

theorem resCV_eq (qp bd fch tc : E) (mu A P Q Lam SL : ℕ → E) : ∀ (lvs : List OsLv) (lvl : ℕ),
    resCV qp bd fch tc mu A P Q Lam SL lvs lvl = (List.range lvs.length).flatMap fun i ↦
      [[qp * gen ^ (lvs.getD i default).posOff, bd * gen ^ ((lvl + i) * ligColsCap),
          mu (lvl + i), gen ^ ((lvs.getD i default).queries / resBatch),
          gen ^ ((lvs.getD i default).queries % resBatch), P (lvl + i), Q (lvl + i)],
        [A (lvl + i), zeroOf (A (lvl + i))],
        [qp * gen ^ (lvs.getD i default).posOff, fch * gen ^ (lvs.getD i default).resFoldOff, tc, Lam (lvl + i),
          zeroOf (A (lvl + i)), gen ^ ((lvs.getD i default).queries / resBatch),
          gen ^ ((lvs.getD i default).queries % resBatch), SL (lvl + i)]]
  | [], _ => rfl
  | lv :: rest, lvl => by
    rw [resCV, resCV_eq qp bd fch tc mu A P Q Lam SL rest (lvl + 1), List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, Nat.add_zero, List.cons_append, List.nil_append, List.cons.injEq, true_and]
    refine List.flatMap_congr fun i _ ↦ ?_
    simp only [List.getD_cons_succ, show lvl + 1 + i = lvl + (i + 1) by omega]

/-- `level_after`'s stored products are the finish's. -/
theorem OsHD.own_la (h : OsHD) (hS : HonStatic h.c) {i : ℕ} (hi : i < h.c.levels.length) :
    osLaA h.own i = (finLaC h.c h.G h.T h.recs).getD i 0 := by
  have hyr := hS.yr
  have hsz := hS.fin (k := 5) (by omega)
  unfold osLaA osOwnA osIxLaA
  rw [show 15 = 10 + 5 by rfl, h.own_getD (hS.finLt (k := 5) (by omega)),
    OsHD.ownAt, fitTo_getD (by rw [hsz]; exact hi), h.ownW_fin (by omega)]
  rfl

namespace SpFacts

variable {h : OsHD} {Sp : OsSpD} (G : SpFacts h Sp)
include G

theorem osMidWA_eq (hS : HonStatic h.c) {l : ℕ} (hl : l < h.c.yrLevel) :
    osMidWA h.own Sp l = (h.L l).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2 (Sp.mid l) := by
  have hy := hS.yr
  obtain ⟨e1, e2, e3, e4, e5⟩ := G.mid l hl
  rw [← h.rootA hS (show l < h.c.levels.length by omega)]
  unfold osMidWA
  rw [e1, e2, e3, e4, e5]
  rfl

theorem osFinWA_eq (hS : HonStatic h.c) (b : ℕ) :
    osFinWA h.c b h.own Sp = h.Lf.finWD (digestHalves (h.root h.c.yrLevel)).1 (digestHalves (h.root h.c.yrLevel)).2
      (osPtrA h.c b osIxLaneA) Sp.fin := by
  have hy := hS.yr
  obtain ⟨e1, e2, e3⟩ := G.fin
  rw [← h.rootA hS (show h.c.yrLevel < h.c.levels.length by omega)]
  unfold osFinWA
  rw [e1, e2, e3]
  rfl

end SpFacts

namespace BodyFacts

variable {h : OsHD} {args xs : List E} {lane : ℕ} {w : WhirEnd} (F : BodyFacts h args xs lane w)
include F

/-- **The finish's calls' values** are `osFinCVA`'s. -/
theorem finCV_eq {Sp : OsSpD} (G : SpFacts h Sp) (b : ℕ) (Y : E) :
    finCV h.c h.G h.T h.recs h.li (osPtrA h.c b 0) (osPtrA h.c b osIxTchA) (osPtrA h.c b osIxQposA)
      (osPtrA h.c b osIxFchA) Y (osPtrA h.c b osIxBdA) =
      osFinCVA h.c b h.own (osLvDA h.c Sp) Y := by
  have hy := F.lv.yrE
  have hS := F.lv.hs
  have ht : (h.c.levels.take h.c.yrLevel).length = h.c.yrLevel := by simp only [List.length_take]; omega
  have hg : ∀ i < h.c.yrLevel, (h.c.levels.take h.c.yrLevel).getD i default = osLvA h.c i := fun i hi ↦ by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
  have hla : ∀ i < h.c.yrLevel, osLaA h.own i =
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
      show osZA h.own i = zeroOf (osLaA h.own i) from rfl, h.own_la hS (by omega)]

/-- **The body's calls' values** are `osCVA`'s, the claims entering the levels and the closing rounds
the run's. -/
theorem cvBody_eq {Sp : OsSpD} (G : SpFacts h Sp) (b : ℕ) (cur tabs : E) (e e' : ℕ) :
    h.cvBody Sp b tabs cur xs args e e' = osCVA h.c args b cur tabs h.own h.z e e' Sp (fun l ↦ h.claimAt l)
      (h.claimAt h.c.levels.length) (multilinearEval h.Lf.fw.poly h.T) := by
  have hy := F.lv.yrE
  have hS := F.lv.hs
  have hcu : ∀ l ≤ h.c.levels.length,
      cur * gen ^ (xs.length - (h.xsAt l).length) = cur * gen ^ osCurOffA h.c l := fun l hl ↦ by
    have := F.lv.curOff F.x0 l hl
    rw [show xs.length - (h.xsAt l).length = osCurOffA h.c l by omega]
  have hlv : ∀ i ∈ List.range h.c.levels.length, h.cvLv Sp b tabs cur xs i (Val.ofArgs args (.n osRate)) =
      if i = h.c.yrLevel then
        cvFin h.c (osLvA h.c i) (osLvStA h.c Sp i) (h.claimAt i) (cur * gen ^ osCurOffA h.c i)
          (osFinWA h.c b h.own Sp) (args.getD 0 0) (osPtrA h.c b 0) (osPtrA h.c b osIxFchA)
          (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)
      else
        cvMid i (osLvA h.c i) (osLvStA h.c Sp i) (h.claimAt i) (cur * gen ^ osCurOffA h.c i)
          (osMidWA h.own Sp i) (args.getD 0 0) (osPtrA h.c b osIxOodA) (osPtrA h.c b osIxFchA)
          (osPtrA h.c b osIxQposA) tabs (gen ^ h.z) := by
    intro i hi
    rw [List.mem_range] at hi
    unfold OsHD.cvLv
    by_cases hf : i = h.c.yrLevel
    · subst hf
      simp only [↓reduceIte]
      rw [hcu _ (by omega), G.st _ le_rfl, G.osFinWA_eq hS b]
      rfl
    · simp only [hf, ↓reduceIte]
      rw [hcu i (by omega), G.st i (by omega), G.osMidWA_eq hS (by omega)]
      rfl
  unfold OsHD.cvBody osCVA
  rw [List.flatMap_congr hlv, G.tw, G.S3, hcu _ le_rfl, F.finCV_eq G b]

/-- **`fold_final_msg` on the final polynomial and the tail challenges**, on every memory holding the
buffers. -/
theorem ffm_ok (b : ℕ) (rd : Reader) (hm : OsMemA rd h.c b h.own) :
    MeaningFoldFinalMsg h.c.yrLog rd [osPtrA h.c b 0, osPtrA h.c b osIxTchA]
      [multilinearEval h.Lf.fw.poly h.T] := by
  have hS := F.lv.hs
  have hyr := hS.yr
  have hTl : h.T.length ≤ yrLogCap := by rw [F.finS.Tl]; exact hS.ylog
  have hml : h.Lf.fw.poly.length = 2 ^ h.c.yrLog := by rw [F.lv.poly, F.ylen]
  have hrm : ReadsAt rd (osPtrA h.c b 0) h.Lf.fw.poly := fun k hk ↦ by
    have := (h.fin_hs hS hm (j := k) (by rw [← F.lv.poly]; exact hk)).1
    rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at this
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
  refine ⟨fun l hl ↦ ⟨fun j hj ↦ ?_, fun hf ↦ ?_, fun hf ↦ ?_⟩, fun j hj ↦ ?_⟩
  · have hP : osPairsA h.c Sp l = (h.L l).pairs := by
      unfold osPairsA
      split_ifs with hf
      · subst hf; exact G.fin.1
      · exact (G.mid l (by omega)).1
    rw [hP, hcu l (by omega)]
    exact F.lv.reads_rnd hl (by rw [F.lv.rl l hl]; exact hj) rd hrd
  · subst hf
    obtain ⟨r1, r2⟩ := F.reads_fin (b := b) (cur := cur) rd hrd
    rw [G.fin.2.1, G.fin.2.2, hcu _ (by omega)]
    exact ⟨r1, r2⟩
  · have hl' : l < h.c.yrLevel := by omega
    obtain ⟨e1, e2, e3, e4, e5⟩ := G.mid l hl'
    have hW := (G.mid l hl').st (osLvA h.c l) (osLvStA h.c Sp l) 0 0
    have E := F.lv.midE hl' 0 (Sp.mid l)
    have hP1 : (Sp.mid l).P1 (osLvStA h.c Sp l) 0 = commitP1 (h.L l).S1 (h.L l).nw.x0 (h.L l).nw.x1 := by
      rw [hW.2.1, G.st l (by omega), h.SAt_of (by omega), MidW.P1, E.S1]
      rfl
    rw [e2, e3, e4, e5, hcu l (by omega), hP1]
    refine ⟨?_, F.reads_ood hl' rd hrd⟩
    have hsuf : (h.L l).xs <:+ xs := by obtain ⟨p, hp⟩ := F.lv.suf l hl; exact ⟨p, hp.symm⟩
    obtain ⟨pairs, W', hd, -, hxsL, -⟩ := id (F.lv.step l hl')
    have hLp : (h.L l).pairs = pairs := by unfold LvAt.pairs; rw [hd]
    have hLnw : (h.L l).nw = W' := by unfold LvAt.nw; rw [hd]
    have hpl : pairs.length = (h.c.levels.getD l default).folds := by rw [← hLp]; exact F.lv.rl l hl
    have hxs' : (h.L l).xs = tailWords pairs ++ ([W'.x0, W'.x1, W'.y0, W'.nq] ++ (h.L (l + 1)).xs) := by
      rw [hxsL]; simp [NextW.words]
    have htw := tailWords_length pairs
    have hlen : (h.L l).xs.length = 2 * pairs.length + 4 + (h.L (l + 1)).xs.length := by
      rw [hxs']; simp [htw]; omega
    have := segR hrd.1 hsuf (k := 2 * pairs.length) (m := 4) (by omega)
    have e : ((h.L l).xs.drop (2 * pairs.length)).take 4 = [W'.x0, W'.x1, W'.y0, W'.nq] := by
      rw [hxs', ← htw, List.drop_left]; rfl
    rw [e] at this
    show ReadsAt rd (MidW.cur1 (osLvA h.c l) _) [(h.L l).nw.x0, (h.L l).nw.x1, (h.L l).nw.y0, (h.L l).nw.nq]
    rw [hLnw, MidW.cur1, h.xsAt_of (show l ≤ h.c.yrLevel by omega), mul_gen_pow_add]
    simp only [osLvA, ← hpl]
    exact this
  · rw [G.tw, hcu _ le_rfl]
    exact F.reads_tail hj rd hrd

end BodyFacts

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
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
    hR.br_G, hR.br_rl, fun l hl ↦ (hR.recRun_run l hl).z0, hR.hpoly,
    by show (osCfgR (μ - minOpenLog) (r - 1)).yrLevel ≠ 0; have := hR.n2; have := hR.yr; omega⟩,
    hR.br_tsuf, hR.br_pl, hR.finStatic_run, hR.recRun_run, hR.hylen, hR.hffm,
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
            (fun l ↦ (hdOf μ r lanes Ls).claimAt l) ((hdOf μ r lanes Ls).claimAt (osCfgR (μ - minOpenLog) (r - 1)).levels.length) w.residual ∧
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
  have hf1 : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
      1 ≤ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).folds := fun l hl ↦ by
    have hy := hR.yr
    by_cases hfl : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
    · subst hfl
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h1, -⟩ := F.lv.fin
      exact h1
    · exact (F.lv.mid l (by show l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel; omega)).folds_pos
  refine ⟨kEnd, f, fun C rd hH hag ↦ (hf C rd hH hag).mono fun σ' ⟨o, cv, ld, wx, lv, tl⟩ ↦
    ⟨?_, ?_, osLoadsIn_of ld, wx, F.named_of G lv tl,
      osAddrA_of hR.yr F.lv.y0 hf1 F.lv.nm (F.named_of G lv tl) o.2.2.2.1⟩⟩
  · rw [hR.target_eq, hR.inner_eq, hR.residual_eq]
    exact o
  · rw [callVarsS_eq, hR.residual_eq]
    exact cv.trans (F.cvBody_eq G b cur tabs _ _)

end HonRun

end
end LeanVM.Guest.B1.Whir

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

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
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
  obtain ⟨rw, W, hd, -, -, -, hnext, -⟩ := hR.step (l := 0) (by omega)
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
        osPtrA (osCfgR (μ - minOpenLog) (r - 1)) b osIxTchA] [w.residual] := by
  rw [hR.residual_eq]
  exact (hR.bodyFacts 0 0 0 0 0).ffm_ok b rd hm

/-- **The named callees' reads at the run's words**, on every memory holding the caller's words. -/
theorem named_okA (fs0 cur : E) (b : ℕ) (rd : Reader)
    (hm : OsMemC (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own cur xs rd) :
    OsNamedR (osCfgR (μ - minOpenLog) (r - 1)) b cur ((hdOf μ r lanes Ls).spD fs0 S) rd := by
  have F := hR.bodyFacts 0 0 0 0 0
  exact F.named_ok (F.lv.spFacts_spD hR.sAt0.symm) b cur rd hm

/-- **OsHonestA's `pairs_len`**: each level's rounds' words, one pair a fold. -/
theorem fld_pairs_len (fs0 : E) : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (osPairsA (osCfgR (μ - minOpenLog) (r - 1)) ((hdOf μ r lanes Ls).spD fs0 S) l).length =
      (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).folds :=
  have F := (hR.bodyFacts 0 0 0 0 0).lv
  F.pairsLen (F.spFacts_spD hR.sAt0.symm)

/-- **OsHonestA's `poly_len`**: the final polynomial's length. -/
theorem fld_poly_len (fs0 : E) :
    ((hdOf μ r lanes Ls).spD fs0 S).fin.poly.length = (osCfgR (μ - minOpenLog) (r - 1)).yrLen :=
  have F := (hR.bodyFacts 0 0 0 0 0).lv
  F.polyLen (F.spFacts_spD hR.sAt0.symm)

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
  alphas := fun l ↦ (Ls.getD l default).alphas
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
  alphas_len := hR.fld_alphas_len
  hsv_len := by simp only [↓reduceIte]; exact hR.fld_hsv_len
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
  lcl := fun l ↦ (hdOf μ r lanes Ls).claimAt l
  tcl := (hdOf μ r lanes Ls).claimAt (osCfgR (μ - minOpenLog) (r - 1)).levels.length
  ffm_ok := fun b rd hm ↦ hR.ffm_okA b rd hm.2
  named_ok := fun b rd hm ↦ hR.named_okA fs0 cur b rd hm
  pairs_len := hR.fld_pairs_len fs0
  poly_len := hR.fld_poly_len fs0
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
end LeanVM.Guest.B1.Whir
