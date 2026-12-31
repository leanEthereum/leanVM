/-
  LeanVM.Guest.B1.Whir.CHonInv

  The honest run's levels against the candidate's rows: their Spec levels and facts, their fold
  challenges so far, their records and glued claims, their words' offsets.
-/

module

import LeanVM.Guest.B1.Whir.CHonRun
public import LeanVM.Guest.B1.Whir.CHonBuf
public import LeanVM.Guest.B1.Whir.CCaps
import LeanVM.Guest.B1.Whir.CHonLvP
public import LeanVM.Guest.B1.Whir.Facts

/-!
## The honest data of an accepting run of the stacked opening and what the run gives of it.
-/

/-!
# The honest data of a run

`hdOf μ r lanes Ls`: the honest data at the arm of `μ` and the rate `r` (`osCfgR`) of the levels `Ls`, each level's cap
cells and flags its phase's (`capCellH`, `capFlH`) at its root's height. `HonRun h …`: `h` is the
honest data of an accepting run (`whirOpen_honest`, `LvsRun.data`, `lvsAt_run`), its levels'
openings agreeing, the configuration's checked facts (`CandOk`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- Level `l`'s root's height. -/
def heightAt (Ls : List LvAt) (l : ℕ) : ℕ := ((Ls.getD l default).R.getD l default).2.1

/-- **The honest data** of the levels `Ls` at the arm of `μ`, rate `r`, the commitment carrying
`lanes` lanes. -/
noncomputable def hdOf (μ r lanes : ℕ) (Ls : List LvAt) : OsHD :=
  ⟨osCfgR (μ - minOpenLog) (r - 1), μ, Ls,
    fun l ↦ capCellH (heightAt Ls l) ((Ls.getD l default).qs μ) (Ls.getD l default).phase,
    fun l ↦ capFlH (heightAt Ls l) ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth
      ((Ls.getD l default).qs μ) (Ls.getD l default).phase, lanes0 - lanes⟩

/-- **The run's facts** about its honest data. -/
structure HonRun (μ r lanes : ℕ) (target : E) (S : KeccakState) (root : Digest256) (xs : List E)
    (os : List (List Opening)) (w : WhirEnd) (cfg : List Whir.Level) (Ls : List LvAt) : Prop where
  m13 : μ - minOpenLog < 13
  r4 : r - 1 < 4
  hcfg : Whir.ladder μ r = some cfg
  cand : CandOk (μ - minOpenLog) (r - 1) μ r cfg
  run : LvsAtRun μ ((cfg.head?.map (·.fold)).getD 0) 0 cfg ⟨target, [], []⟩ S
    [(root, stackShape μ r lanes)] xs os w Ls
  agree : ∀ i < Ls.length, ∀ root height width, (Ls.getD i default).R[i]? = some (root, height, width) →
    Guest.Limits.OpeningsAgree height (((Ls.getD i default).qs μ).zip (Ls.getD i default).phase)
  /-- The stack's lanes fit a level-0 row. -/
  lanes_le : lanes ≤ 2 ^ Whir.initialFold

end
end LeanVM.Guest.B1.Whir

/-!
# The run's invariants

On `HonRun μ r … cfg Ls`, with `c := osCfgR (μ - minOpenLog) (r - 1)` and `L l := Ls.getD l default`:

* `HonRun.len`, `HonRun.level`: `Ls` has a level a row, level `l` is `cfg[l]`;
* `HonRun.mid`, `HonRun.fin`: the candidate's checked facts at each level of the run;
* `HonRun.step`, `HonRun.last`: the non-final levels' steps and the final level's end;
* `HonRun.alphas`: level `l` starts after `foldsOff` fold challenges;
* `HonRun.recs`: the records of the levels before `l` are what level `l`'s state glued, their `F`
  within its challenges;
* `HonRun.off`: each level's words' offset in the stream.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section


theorem osRec_F {L L' : LvAt} {logN index : ℕ} (hN : LvAt.NextStep logN index L L') :
    (L.osRec logN).F = L.s1.alphas.length := by
  obtain ⟨rw, W, hd, -⟩ := hN
  unfold LvAt.osRec; rw [hd]; rfl


namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

theorem cnt : (osCfgR (μ - minOpenLog) (r - 1)).levels.length = cfg.length :=
  (levelsB_at 0 _ cfg hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.1).1

theorem len : Ls.length = (osCfgR (μ - minOpenLog) (r - 1)).levels.length := by
  rw [hR.run.len, hR.cnt]

theorem n2 : 2 ≤ (osCfgR (μ - minOpenLog) (r - 1)).levels.length := hR.cand.2.2.2.2.1

theorem yr : (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 1 = (osCfgR (μ - minOpenLog) (r - 1)).levels.length := by
  have := hR.cand.2.2.2.2.2.1; have := hR.n2; omega

theorem level {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    cfg[l]? = some (Ls.getD l default).level :=
  hR.run.level l (by rw [hR.len]; exact hl)

/-- Level `l`'s index. -/
theorem ix {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (Ls.getD l default).ix = l := by
  have := hR.run.ix l (by rw [hR.len]; exact hl)
  omega

/-- The checked facts at a non-final level. -/
theorem mid {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) :
    MidOk (osCfgR (μ - minOpenLog) (r - 1)) μ l (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)) (Ls.getD l default).level
      (Ls.getD (l + 1) default).level (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (l + 1) default)) := by
  have hy := hR.yr
  have := (levelsB_at 0 _ cfg hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.1 l (by omega) _ _
    (hR.level (by omega)) (hR.level (by omega))
  simpa using this

/-- The checked facts at the final level. -/
theorem fin : FinOkF (osCfgR (μ - minOpenLog) (r - 1)) μ (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
    (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default))
    (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level := by
  have hy := hR.yr
  have e : (osCfgR (μ - minOpenLog) (r - 1)).levels.length - 1 = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by omega
  have := (levelsB_at 0 _ cfg hR.cand.2.2.2.2.2.2.2.2.2.2.2.2.2.1).2.2 _ (by rw [e]; exact hR.level (by omega))
  rw [e, Nat.zero_add] at this
  exact this

/-- A non-final level's step. -/
theorem step {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) :
    LvAt.NextStep μ l (Ls.getD l default) (Ls.getD (l + 1) default) := by
  have hy := hR.yr
  have := hR.run.next l (by rw [hR.len]; omega)
  simpa using this

/-- The final level's end. -/
theorem last : LvAt.FinStep μ ((cfg.head?.map (·.fold)).getD 0) (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
    (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default) w := by
  have hy := hR.yr
  have := hR.run.fin (by rw [hR.len]; omega)
  rw [hR.len, show (osCfgR (μ - minOpenLog) (r - 1)).levels.length - 1 = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel by omega,
    Nat.zero_add] at this
  exact this

/-- The first level's start. -/
theorem start : (Ls.getD 0 default).s = ⟨target, [], []⟩ ∧ (Ls.getD 0 default).S = S ∧
    (Ls.getD 0 default).R = [(root, stackShape μ r lanes)] ∧ (Ls.getD 0 default).xs = xs := by
  have := hR.run.start (by rw [hR.len]; have := hR.n2; omega)
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

theorem foldsOff0 : (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD 0 default)).foldsOff = 0 := by
  have h := hR.cand.2.2.1
  have hn := hR.n2
  rw [List.headD_eq_head?_getD, List.head?_eq_getElem?] at h
  simpa [List.getD_eq_getElem?_getD] using h

/-- The non-final level's next level starts after its folds' challenges, with its record glued. -/
theorem stepS {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) :
    (Ls.getD (l + 1) default).s.alphas = (Ls.getD l default).s1.alphas ∧
    (Ls.getD (l + 1) default).s.glued = (Ls.getD l default).s.glued ++ recGlued ((Ls.getD l default).osRec μ) := by
  obtain ⟨pairs, W, hd, -, -, -, -, hs, -, -⟩ := hR.step hl
  obtain ⟨e1, e2⟩ := NextW.glued_glued W μ l (Ls.getD l default).level (Ls.getD l default).s1
    (Ls.getD l default).F (Ls.getD l default).alphas
  have hpr : (Ls.getD l default).pairs = pairs := by unfold LvAt.pairs; rw [hd]
  have hrec : (Ls.getD l default).osRec μ = W.osRec μ l (Ls.getD l default).level (Ls.getD l default).s1
      (Ls.getD l default).F (Ls.getD l default).alphas := by
    unfold LvAt.osRec; rw [hd, hR.ix (by have := hR.yr; omega)]
  have hs' : (Ls.getD (l + 1) default).s = W.glued μ l (Ls.getD l default).level (Ls.getD l default).s1
      (Ls.getD l default).F (Ls.getD l default).alphas := by
    rw [hs]; simp only [LvAt.s1, LvAt.F, LvAt.alphas, hpr]
  rw [hs', hrec]
  exact ⟨e2, e1⟩

/-- **Level `l` starts after `foldsOff` fold challenges.** -/
theorem alphas : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (Ls.getD l default).s.alphas.length = (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).foldsOff
  | 0, _ => by rw [hR.start.1, hR.foldsOff0]; rfl
  | l + 1, hl => by
    have hy := hR.yr
    have ih := alphas l (by omega)
    obtain ⟨-, hf, -⟩ := hR.mid (l := l) (by omega)
    have hoff := hR.mid (l := l) (by omega)
    obtain ⟨pairs, W, hd, hpl, -⟩ := hR.step (l := l) (by omega)
    have hpr : (Ls.getD l default).pairs.length = (Ls.getD l default).level.fold := by
      unfold LvAt.pairs; rw [hd]; exact hpl
    rw [(hR.stepS (by omega)).1, LvAt.s1, rsSt_alphas_length, ih, hpr, hf]
    exact hoff.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm

/-- **The records before level `l`**: what its state glued, their `F` within its challenges. -/
theorem recs : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (∀ q ∈ lvsRecs μ Ls l, q.F ≤ (Ls.getD l default).s.alphas.length) ∧
    (Ls.getD l default).s.glued = (lvsRecs μ Ls l).flatMap recGlued
  | 0, _ => by
    refine ⟨fun q hq ↦ by simp [lvsRecs] at hq, ?_⟩
    rw [hR.start.1]; simp [lvsRecs]
  | l + 1, hl => by
    have hy := hR.yr
    obtain ⟨ih1, ih2⟩ := recs l (by omega)
    obtain ⟨e1, e2⟩ := hR.stepS (l := l) (by omega)
    have hlen := hR.len
    rw [lvsRecs_succ (by rw [hlen]; omega), e1, e2, ih2, List.flatMap_append, List.flatMap_singleton]
    refine ⟨fun q hq ↦ ?_, rfl⟩
    have hge : (Ls.getD l default).s.alphas.length ≤ (Ls.getD l default).s1.alphas.length := by
      rw [LvAt.s1, rsSt_alphas_length]; omega
    rcases List.mem_append.mp hq with hq | hq
    · exact le_trans (ih1 q hq) hge
    · rw [List.mem_singleton] at hq
      rw [hq, osRec_F (hR.step (l := l) (by omega))]

end HonRun

end
end LeanVM.Guest.B1.Whir
