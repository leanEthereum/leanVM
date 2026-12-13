/-
  Guest.Functions.Whir.CHonLvs

  Each level's step of open_stacked's body at an accepting run's honest data.
-/

module

public import Guest.Functions.Whir.Facts
import Guest.Functions.Whir.CHonLvP
public import Guest.Functions.Whir.CHonStep

/-!
# The levels' steps on a run

`lvMid_gen`: a non-final level's step from its calls and memory (`MidC`) at the honest data, every
other hypothesis of `lvMid_step` discharged from the level's facts (`LvAt.NextStep`, `MidOk`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Pcs.Verifier Common.KeccakHash Common.Parameters
open Pcs.Parameters

@[expose] public section

theorem OsHD.SAt_of (h : OsHD) {l : ℕ} (hl : l ≤ h.c.yrLevel) : h.SAt l = (h.L l).S := by
  simp [OsHD.SAt, hl]

theorem OsHD.claimAt_of (h : OsHD) {l : ℕ} (hl : l ≤ h.c.yrLevel) : h.claimAt l = h.gclAt l := by
  simp [OsHD.claimAt, hl]

theorem OsHD.xsAt_of (h : OsHD) {l : ℕ} (hl : l ≤ h.c.yrLevel) : h.xsAt l = (h.L l).xs := by
  simp [OsHD.xsAt, hl]

/-- A non-final level folds at least once. -/
theorem MidOk.folds_pos {c : OsCfg} {logN lvl : ℕ} {lv : OsLv} {level next : Whir.Level} {lv' : OsLv}
    (h : MidOk c logN lvl lv level next lv') : 1 ≤ lv.folds :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

variable {M : Reader → Prop} {H : CallRel → Reader → Prop}

/-- **A non-final level's step**, from the run's facts at the level. -/
theorem lvMid_gen {h : OsHD} {Sp : OsSpD} {p : E × E × E × E × E} {xs : List E} {b : ℕ} {tabs cur : E}
    (hS : BodyStatic h.c) {l : ℕ}
    (hl : l < h.c.yrLevel) (hy : h.c.yrLevel + 1 = h.c.levels.length) (hLl : l + 1 < h.Ls.length)
    (hN : LvAt.NextStep h.logN l (h.Ls.getD l default) (h.Ls.getD (l + 1) default))
    (hix : (h.Ls.getD l default).ix = l)
    (hmo : MidOk h.c h.logN l ((h.c.levels.getD l default)) (h.Ls.getD l default).level (h.Ls.getD (l + 1) default).level
      ((h.c.levels.getD (l + 1) default)))
    (hg : (h.Ls.getD l default).s.alphas.length = ((h.c.levels.getD l default)).foldsOff)
    (hrecF : ∀ q ∈ lvsRecs h.logN h.Ls l, q.F ≤ (h.Ls.getD l default).s.alphas.length)
    (hsuf : ∃ p, xs = p ++ (h.Ls.getD l default).xs)
    {st : OsSt} {σ : Val} (hq : QAt h Sp b tabs cur xs l st σ) (hiz : IsZeroC (HM M H))
    (hM : ∀ C rd, HM M H C rd → OsSpMemA rd h.c Sp)
    (haC : ∀ C rd, HM M H C rd → RunHeld rd p.1 (((h.Ls.getD l default).midW (digestHalves (h.root l)).1
      (digestHalves (h.root l)).2 (osPtrA h.c b (11 + l)) p).S1 (h.c.levels.getD l default) (h.SAt l)
        (h.claimAt l)))
    (rd0 : Reader) (hl0 : LowDef 11 rd0)
    (hMC : ∀ C rd, HM M H C rd → MidC C rd σ h.c l ((h.c.levels.getD l default)) (h.SAt l) (h.claimAt l)
      (cur * gen ^ (xs.length - (h.xsAt l).length))
      ((h.Ls.getD l default).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
        (osPtrA h.c b (11 + l)) p)) (hag0 : ∀ C rd, H C rd → LowAgree rd rd0) :
    BlkA M H σ st.k (osLevel h.c l ((h.c.levels.getD l default)) st).2.k (osLevel h.c l ((h.c.levels.getD l default)) st).1 (fun σ' ↦
      st.k ≤ (osLevel h.c l ((h.c.levels.getD l default)) st).2.k ∧
      QAt h Sp b tabs cur xs (l + 1) (osLevel h.c l ((h.c.levels.getD l default)) st).2 σ' ∧
      RAt h b tabs l p.2.2.2.1 p.2.2.2.2 σ' ∧
      cvOf (osLevel h.c l (h.c.levels.getD l default) st).1 σ' = cvMid l (h.c.levels.getD l default)
        (h.SAt l) (h.claimAt l) (cur * gen ^ (xs.length - (h.xsAt l).length))
        ((h.Ls.getD l default).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
          (osPtrA h.c b (11 + l)) p) (σ' (.n osRate)) (osPtrA h.c b 7) (osPtrA h.c b 3) (osPtrA h.c b 6)
        (osPtrA h.c b osIxQposA) tabs (gen ^ h.z)) := by
  have hf1 := hmo.folds_pos
  obtain ⟨hnf, hfold, hcols, hcols1, hdepth, hqueries, hq0, hqu, hP1, hsq, hpwP, hpwQ, hpo, hsq1, hsqo,
    hS5, hr3, hf5, hood, hh8, hshape, hfo', hqsh, -⟩ := hmo
  have hmu : (h.Ls.getD l default).mu h.logN = ((h.c.levels.getD l default)).logCols := by
    show h.logN - (h.Ls.getD l default).s1.alphas.length = _
    rw [LvAt.s1, roundsSpec_alphas_length, hg, hfold]; exact hcols
  have hdep : ((h.c.levels.getD l default)).depth = (h.Ls.getD l default).dp h.logN := by
    rw [hdepth]; show _ = (h.Ls.getD l default).mu h.logN + _; rw [hmu]
  have E := midEqs hN hfold hmu hdep hqueries hsq (digestHalves (h.root l)).1
    (digestHalves (h.root l)).2
    (osPtrA h.c b (11 + l))
    (h.claimAt l) p
  have hcapl : h.SAt l = (h.Ls.getD l default).S := h.SAt_of (show l ≤ h.c.yrLevel by omega)
  have hcl0 : h.claimAt l = (h.Ls.getD l default).gcl (lvsRecs h.logN h.Ls l) :=
    h.claimAt_of (show l ≤ h.c.yrLevel by omega)
  have hcl1 : h.claimAt (l + 1) = (h.Ls.getD (l + 1) default).gcl (lvsRecs h.logN h.Ls (l + 1)) :=
    h.claimAt_of (show l + 1 ≤ h.c.yrLevel by omega)
  have hx0 : h.xsAt l = (h.Ls.getD l default).xs :=
    h.xsAt_of (show l ≤ h.c.yrLevel by omega)
  have hx1 : h.xsAt (l + 1) = (h.Ls.getD (l + 1) default).xs :=
    h.xsAt_of (show l + 1 ≤ h.c.yrLevel by omega)
  have hC := midClaim hN hix hfold hmu hdep hqueries hsq hrecF (digestHalves (h.root l)).1
    (digestHalves (h.root l)).2
    (osPtrA h.c b (11 + l)) p
  have hrwl : ((h.Ls.getD l default).midW (digestHalves (h.root l)).1 (digestHalves (h.root l)).2
      (osPtrA h.c b (11 + l)) p).rw.length = 5 * (h.c.levels.getD l default).folds := by
    obtain ⟨rw, W, hd, hrl, -⟩ := hN
    show (h.Ls.getD l default).rw.length = _
    unfold LvAt.rw; rw [hd, hrl, hfold]
  exact lvMid_step (M := M) (H := H) (h := h) hS hl hq _ rd0 hl0 hrwl rfl hf5 hf1 hood hpo (by omega) hqu
    (by omega) hh8 hiz hM haC hMC hag0 (by rw [hcapl, hcl0, hcl1, lvsRecs_succ (by omega)]; exact hC.1)
    (by
      rw [hx0, hx1]
      obtain ⟨rw, W, hd, hrl, -, hxs, -, hnext, -⟩ := hN
      obtain ⟨p, hp⟩ := hsuf
      have e1 := congrArg List.length hxs
      have e2 := congrArg List.length hp
      have e3 := hnext.hlen
      simp only [List.length_append, NextW.words, List.length_cons, List.length_nil] at e1 e2
      rw [e3, hfold] at e1
      rw [hrl, hfold] at e1
      omega)
    (by rw [hcapl, E.S2]; exact ((lvAt_words _ h.logN hdep hqueries hsq).1).symm)
    (by rw [hcapl, E.lam]; rfl)
    (by rw [hcapl, ← E.S', h.SAt_of (show l + 1 ≤ h.c.yrLevel by omega)]) rfl rfl

end
end LeanVM.Guest.Functions.Whir
