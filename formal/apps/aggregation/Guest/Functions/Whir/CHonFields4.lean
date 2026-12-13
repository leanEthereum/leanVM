/-
  Guest.Functions.Whir.CHonFields4

  Each level's commitment and openings on the honest run, and OsHonest's memory fields.
-/

module

public import Guest.Functions.Whir.CHonInv
public import Guest.Functions.Whir.CHonStatic
public import Guest.Functions.Place.OsProtoSpec
import Guest.Functions.Whir.CHonFields0
import Guest.Functions.Whir.CHonStaticAll
import Guest.Functions.Whir.CHonMemFin
public import Guest.Functions.Whir.CCaps
public import Guest.Functions.Whir.CCapsHints
import Guest.Functions.Whir.CHonBodyRun0
import Guest.Functions.Whir.CHonRes
public import Guest.Facts.MerkleLeaf
import Guest.Functions.Whir.CHonMemLv
import Guest.Functions.Whir.CHonLvP
import Mathlib.Algebra.CharP.Two

/-!
## The honest data's point buffers, squeeze capacities, rounds, final lane and positions: OsHonest's  simpler fields.
-/

/-!
## Each level of the honest run against its row: the static facts the honest data's fields use.
-/

/-!
# A level against its row

`LvB c logN l L`: level `L` of the run at row `l` of the candidate `c`: its folds, depth, queries,
squeezes, fold challenges after its folds, message log, and its `opening_queries` shape (`QshOk`,
final at the final level). `HonRun.lvb`: every level of the run has them.
-/

namespace LeanVM.Guest.Functions.Whir

open Common LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Snark.Rom
open Common.Transcript

@[expose] public section

/-- **A level against its row.** -/
structure LvB (c : OsCfg) (logN l : ℕ) (L : LvAt) : Prop where
  fold : L.level.fold = ((c.levels.getD l default)).folds
  dep : ((c.levels.getD l default)).depth = L.dp logN
  q : L.level.queries = ((c.levels.getD l default)).queries
  sq : ((c.levels.getD l default)).squeezes = sqCount (128 / ((c.levels.getD l default)).depth) ((c.levels.getD l default)).queries
  g1 : L.s1.alphas.length = ((c.levels.getD l default)).foldsOff + ((c.levels.getD l default)).folds
  mu : L.mu logN = ((c.levels.getD l default)).logCols
  qsh : QshOk l ((c.levels.getD l default))
  P1 : 1 ≤ 128 / ((c.levels.getD l default)).depth

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Pcs.Parameters.Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

theorem s1_alphas {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (Ls.getD l default).s1.alphas.length =
      (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).foldsOff + (Ls.getD l default).level.fold := by
  rw [LvAt.s1, roundsSpec_alphas_length, hR.alphas l hl]

/-- **Every level of the run against its row.** -/
theorem lvb {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    LvB (osCfgR (μ - minOpenLog) (r - 1)) μ l (Ls.getD l default) := by
  have hy := hR.yr
  have hg := hR.s1_alphas hl
  by_cases hlt : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
  · obtain ⟨-, hfold, hcols, -, hdep, hq, -, -, hP1, hsq, -, -, -, -, -, -, -, -, -, -, -, -, hqsh,
      -⟩ := hR.mid hlt
    rw [hfold] at hg
    have hmu : (Ls.getD l default).mu μ = (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).logCols := by
      simp only [LvAt.mu]; rw [hg, hcols]
    refine ⟨hfold, ?_, hq, hsq, hg, hmu, hqsh, hP1⟩
    rw [hdep, LvAt.dp, hmu]
  · have he : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by omega
    subst he
    obtain ⟨-, hfold, hcols, -, hdep, hq, -, -, hP1, hsq, -, -, -, -, -, -, -, -, -, hqsh, -, -, -, -, -, -, -,
      hlc, -⟩ := hR.fin
    rw [hfold] at hg
    have hmu : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).mu μ =
        ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).logCols := by
      simp only [LvAt.mu]; rw [hg, hcols, hlc]
    refine ⟨hfold, ?_, hq, hsq, hg, hmu, hqsh, hP1⟩
    rw [hdep, LvAt.dp, hmu, hlc]

end HonRun

end
end LeanVM.Guest.Functions.Whir

/-!
# OsHonest's simpler fields

On `hR : HonRun μ r … cfg Ls`, `h := hdOf μ r lanes Ls`: the point buffers are the run's point
zero-padded and one plus it one-padded (`fld_own_pt`, `fld_own_pt1`), the squeezes' capacities
squeeze to the samples, each level's rounds
are its `opening_queries`' folds (`fld_rounds_len`), the final lane is its coefficients
(`fld_hsv_len`), and the positions are the samples' windows (`fld_qs_eq`).
-/

namespace LeanVM.Guest.Functions.Whir

open Common LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.Functions
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open Snark.Rom
open Common.Transcript

@[expose] public section

/-- The closing rounds' challenges do not depend on the claim. -/
theorem tailRun_fst (p : List (E × E)) (S : KeccakState) (a b : E) :
    (tailRun p S a).1 = (tailRun p S b).1 := by
  have := (tailRun_add p S a (a + b)).2.1
  rw [show a + (a + b) = b by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]] at this
  exact this.symm

theorem oq_folds (sh : OqShape) : sh.oq.folds = sh.folds := rfl
theorem oq_base (sh : OqShape) : sh.oq.base = sh.base := rfl
theorem oq_pd (sh : OqShape) : sh.oq.pd = sh.pd := rfl

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Pcs.Parameters.Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **The final level's terminal point**: the fold challenges, the tail challenges, rotated. -/
theorem finPt :
    (hdOf μ r lanes Ls).G.length = (osCfgR (μ - minOpenLog) (r - 1)).nFolds ∧
      (hdOf μ r lanes Ls).T.length = (osCfgR (μ - minOpenLog) (r - 1)).yrLog ∧
      w.point = rotPt (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T ((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds ∧
      (osCfgR (μ - minOpenLog) (r - 1)).nFolds + (osCfgR (μ - minOpenLog) (r - 1)).yrLog = μ ∧
      ((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds ≤ (osCfgR (μ - minOpenLog) (r - 1)).nFolds ∧
      (osCfgR (μ - minOpenLog) (r - 1)).nFolds + (osCfgR (μ - minOpenLog) (r - 1)).yrLog ≤ pointCap := by
  have hS : HonStatic (osCfgR (μ - minOpenLog) (r - 1)) := honStatic_all _ _ hR.m11 hR.r4
  have hy := hR.yr
  obtain ⟨hmu, -, -, hlane, -, -, -, -, -, hla, h40, -⟩ := hR.cand
  have hB := hR.lvb (l := (osCfgR (μ - minOpenLog) (r - 1)).yrLevel) (by omega)
  obtain ⟨rw, W, hd, -, -, -, -, hfin, hw⟩ := hR.last
  have hfw : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).fw = W := by unfold LvAt.fw; rw [hd]
  have hrw : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).rw = rw := by unfold LvAt.rw; rw [hd]
  have hF3 : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).F3 μ =
      W.F3 (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).F
        ((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).dp μ)
        (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.queries := by
    unfold LvAt.F3; rw [hd]
  have hG : (hdOf μ r lanes Ls).G = (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s1.alphas := rfl
  have hT : (hdOf μ r lanes Ls).T = (tailRun W.pairs ((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).F3 μ).state
      (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s1.claim).1 := by
    show (tailRun (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).fw.pairs _ _).1 = _
    rw [hfw]; exact tailRun_fst _ _ _ _
  have hpl := hfin.plen2
  rw [← hrw] at hpl
  have hGl : (hdOf μ r lanes Ls).G.length = (osCfgR (μ - minOpenLog) (r - 1)).nFolds := by
    rw [hG, hB.g1, hB.fold.symm.trans hB.fold, ← HonStatic.foT hS]
  refine ⟨hGl, ?_, ?_, hmu, hla, h40⟩
  · rw [hT, tailRun_length, hpl]
    have := hB.mu
    simp only [LvAt.mu] at this
    rw [this]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hlc, -⟩ := hR.fin
    exact hlc
  · subst hw
    rw [← hrw] at *
    simp only [FinW.wend, FinW.tail, rotPt, hlane]
    rw [hT, hF3, hG]

/-- **`point`'s buffer** is the run's point zero-padded. -/
theorem fld_own_pt :
    (hdOf μ r lanes Ls).own.getD (osIxPtA (hdOf μ r lanes Ls).c) [] = w.point ++ List.replicate (pointCap - μ) 0 := by
  have hS : HonStatic (osCfgR (μ - minOpenLog) (r - 1)) := honStatic_all _ _ hR.m11 hR.r4
  obtain ⟨hGl, hTl, hpt, hmu, hla, h40⟩ := hR.finPt
  have e : osIxPtA (hdOf μ r lanes Ls).c = 12 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 1 := by
    show 13 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel = _; ring
  have hsz := HonStatic.fin hS (k := 1) (by omega)
  have hown := OsHD.own_getD (hdOf μ r lanes Ls) (HonStatic.finLt hS (k := 1) (by omega))
  have hw : (hdOf μ r lanes Ls).ownW (12 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 1) =
      finPtC (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T :=
    OsHD.ownW_fin (hdOf μ r lanes Ls) (k := 1) (by omega)
  have e1 : ([yrLogCap, pointCap, pointCap, (osCfgR (μ - minOpenLog) (r - 1)).levels.length * ligColsCap,
      (osCfgR (μ - minOpenLog) (r - 1)).levels.length, (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
      2 * (osCfgR (μ - minOpenLog) (r - 1)).levels.length] : List ℕ).getD 1 0 = pointCap := rfl
  rw [e1] at hsz
  have hlen : (finPtC (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T).length = pointCap := by
    unfold finPtC rotPt
    simp only [List.length_append, List.length_replicate, List.length_drop, List.length_take, hGl, hTl]
    omega
  rw [e, hown, OsHD.ownAt, hw]
  change fitTo ((osSizesL (osCfgR (μ - minOpenLog) (r - 1))).getD (12 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 1) 0)
    (finPtC (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T) = _
  rw [hsz, fitTo_eq hlen]
  unfold finPtC
  rw [← hpt, hmu]

/-- **`point1`'s buffer** is one plus the run's point, one-padded. -/
theorem fld_own_pt1 :
    (hdOf μ r lanes Ls).own.getD (osIxPt1A (hdOf μ r lanes Ls).c) [] =
      w.point.map (1 + ·) ++ List.replicate (pointCap - μ) 1 := by
  have hS : HonStatic (osCfgR (μ - minOpenLog) (r - 1)) := honStatic_all _ _ hR.m11 hR.r4
  obtain ⟨hGl, hTl, hpt, hmu, hla, h40⟩ := hR.finPt
  have e : osIxPt1A (hdOf μ r lanes Ls).c = 12 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 2 := by
    show 14 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel = _; ring
  have hsz := HonStatic.fin hS (k := 2) (by omega)
  have hown := OsHD.own_getD (hdOf μ r lanes Ls) (HonStatic.finLt hS (k := 2) (by omega))
  have hw : (hdOf μ r lanes Ls).ownW (12 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 2) =
      finPt1C (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T :=
    OsHD.ownW_fin (hdOf μ r lanes Ls) (k := 2) (by omega)
  have e1 : ([yrLogCap, pointCap, pointCap, (osCfgR (μ - minOpenLog) (r - 1)).levels.length * ligColsCap,
      (osCfgR (μ - minOpenLog) (r - 1)).levels.length, (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
      2 * (osCfgR (μ - minOpenLog) (r - 1)).levels.length] : List ℕ).getD 2 0 = pointCap := rfl
  rw [e1] at hsz
  have hlen : (finPt1C (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T).length = pointCap := by
    unfold finPt1C rotPt
    simp only [List.length_append, List.length_replicate, List.length_map, List.length_drop,
      List.length_take, hGl, hTl]
    omega
  rw [e, hown, OsHD.ownAt, hw]
  change fitTo ((osSizesL (osCfgR (μ - minOpenLog) (r - 1))).getD (12 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 2) 0)
    (finPt1C (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r lanes Ls).G (hdOf μ r lanes Ls).T) = _
  rw [hsz, fitTo_eq hlen]
  unfold finPt1C
  rw [← hpt, hmu]

/-- **Each level's rounds** are its `opening_queries`' folds. -/
theorem fld_rounds_len : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (Ls.getD l default).rounds.length = (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).folds := by
  intro l hl
  have hB := hR.lvb hl
  obtain ⟨-, -, hfolds, -⟩ := hB.qsh
  rw [oqSA, oq_folds, hfolds, LvAt.rounds, roundsSpec_rounds_length, hB.fold]

omit hR in
/-- **The final lane** has the final level's coefficients' count. -/
theorem fld_hsv_len : (hdOf μ r lanes Ls).hsFC.length =
    (osCfgR (μ - minOpenLog) (r - 1)).yrLen + (osLvA (osCfgR (μ - minOpenLog) (r - 1)) (osCfgR (μ - minOpenLog) (r - 1)).yrLevel).folds := by
  simp only [OsHD.hsFC, List.length_map, List.length_range]
  rfl

/-- **The positions are the samples' windows.** -/
theorem fld_qs_eq : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    ∀ k < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries,
    ((Ls.getD l default).qs μ).getD k 0 =
      qwPosOf (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth
        ((Ls.getD l default).word μ (k / sqPer (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default))))
        (k % sqPer (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default))) := by
  intro l hl k hk
  have hB := hR.lvb hl
  exact (Ls.getD l default).qs_getD_eq μ hB.dep hB.q k hk

end HonRun

end
end LeanVM.Guest.Functions.Whir

/-!
# The levels' openings, and OsHonest's memory fields

`OsHD.rootA`: a level's root in `level_roots`. `HonRun.roots`: level `l`'s commitment is the `l`-th root, at the level's depth and row width.
`HonRun.opens`: its phase opens its positions against it. `HonRun.capv`: its cap cells and flags
(`capCellH`, `capFlH`) at its positions' nodes are the climbed digests and `1`.
`HonRun.fld_caps`, `fld_qMem`, `fld_posW`: OsHonest's memory fields.
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Parameters Common.Parameters Pcs.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest
  LeanVM.Guest.Functions Common Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
  Common Common.KeccakHash Common.Parameters Common.Transcript
open Snark.Rom

@[expose] public section

theorem getElem?_snoc {α : Type} (A : List α) (x : α) {n : ℕ} (h : A.length = n) : (A ++ [x])[n]? = some x := by
  rw [List.getElem?_append_right (by omega), h, Nat.sub_self]; rfl

theorem getD_snoc {α : Type} (A : List α) (x d : α) {n : ℕ} (h : A.length = n) : (A ++ [x]).getD n d = x := by
  rw [List.getD_eq_getElem?_getD, getElem?_snoc _ _ h]; rfl

theorem sqPositions_lt {d : ℕ} {w : ℕ → E} {n q : ℕ} (h : q ∈ sqPositions d w n) : q < 2 ^ d := by
  simp only [sqPositions, List.mem_map, List.mem_range] at h
  obtain ⟨k, -, rfl⟩ := h
  exact Nat.mod_lt _ (by positivity)

/-- **A level's root** in `level_roots`. -/
theorem OsHD.rootA (h : OsHD) (hHS : HonStatic h.c) {l : ℕ} (hl : l < h.c.levels.length) :
    osRootA h.own l = digestHalves (h.root l) := by
  have h1 := hHS.head (j := 1) (by omega)
  have hlt0 : 2 * l < (osSizesL h.c).getD 1 0 := by rw [h1]; show 2 * l < 2 * h.c.levels.length; omega
  have hlt1 : 2 * l + 1 < (osSizesL h.c).getD 1 0 := by rw [h1]; show _ < 2 * h.c.levels.length; omega
  unfold osRootA
  rw [h.own_word (hHS.headLt (j := 1) (by omega)) hlt0, h.own_word (hHS.headLt (j := 1) (by omega)) hlt1,
    OsHD.ownW_roots, OsHD.rootsC, getD_mapRange _ (by omega), getD_mapRange _ (by omega)]
  simp only [show 2 * l % 2 = 0 by omega, show (2 * l + 1) % 2 = 1 by omega, show 2 * l / 2 = l by omega,
    show (2 * l + 1) / 2 = l by omega, ↓reduceIte, one_ne_zero]

namespace HonRun

variable {μ r lanes : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r lanes target S root xs os w cfg Ls)
include hR

/-- **Level `l`'s commitment**: the `l`-th root, at the level's depth and row width, level 0's
carrying `lanes` words a leaf and the others whole. -/
theorem roots : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (Ls.getD l default).R.length = l + 1 ∧
      (Ls.getD l default).R[l]? = some (((Ls.getD l default).R.getD l default).1,
        (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth,
        lvWidth l (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)),
        if l = 0 then lanes else lvWidth l (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)))
  | 0, _ => by
    have hst := hR.start
    obtain ⟨-, hsh, -⟩ := hR.cand
    have hn := hR.n2
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?] at hsh
    have e : (osCfgR (μ - minOpenLog) (r - 1)).levels[0]?.getD default = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD 0 default) := by
      simp [List.getD_eq_getElem?_getD]
    rw [e] at hsh
    rw [hst.2.2.1]
    simp [stackRow, hsh]
  | l + 1, hl => by
    have hy := hR.yr
    obtain ⟨hlen, hRl⟩ := roots l (by omega)
    obtain ⟨rw, W, hd, -, -, -, -, -, -, -, hR'⟩ := hR.step (l := l) (by omega)
    have hB := hR.lvb (l := l) (by omega)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ := hR.mid (l := l) (by omega)
    have hrw : (Ls.getD l default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hmu := hB.mu
    simp only [LvAt.mu, LvAt.s1, hrw] at hmu
    obtain ⟨hs1, hs2⟩ := Prod.mk.inj hshape
    rw [hR', NextW.roots, hmu, hs1, hs2]
    refine ⟨by rw [List.length_append, hlen]; rfl, ?_⟩
    rw [getElem?_snoc _ _ hlen, getD_snoc _ _ _ hlen]
    simp

/-- **Level `l`'s phase opens its positions** against its commitment. -/
theorem opens {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ∃ (qs : List ℕ) (ph : List Opening), (Ls.getD l default).qs μ = qs ∧ (Ls.getD l default).phase = ph ∧
      ph.length = qs.length ∧ ∀ k (hk : k < qs.length) (ho : k < ph.length),
        Id.run (Snark.openOneWithHash (m := Id) keccak256 ((Ls.getD l default).R.getD l default).1
          (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth (lvWidth l (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default))) qs[k] ph[k]) =
          true := by
  have hy := hR.yr
  have hRl := (hR.roots l hl).2
  by_cases hlt : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
  · obtain ⟨rw, W, hd, -, -, -, -, hnext, -⟩ := hR.step hlt
    have hrw : (Ls.getD l default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hqs : (Ls.getD l default).qs μ = W.qs (rsF (Ls.getD l default).level (Ls.getD l default).S rw)
        (μ - (rsSt (Ls.getD l default).level (Ls.getD l default).s (Ls.getD l default).S rw).alphas.length)
        (μ - (rsSt (Ls.getD l default).level (Ls.getD l default).s (Ls.getD l default).S rw).alphas.length +
          (Ls.getD l default).level.logInvRate) (Ls.getD l default).level.queries := by
      unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    have hph : (Ls.getD l default).phase = W.phase := by unfold LvAt.phase; rw [hd]
    obtain ⟨rt, ht, wd, row', hR', -, -, hok⟩ := hnext.root
    rw [hRl] at hR'
    simp only [Option.some.injEq, Prod.mk.injEq] at hR'
    obtain ⟨e1, e2, e3, -⟩ := hR'
    refine ⟨_, _, hqs, hph, hnext.plen, fun k hk ho ↦ ?_⟩
    rw [e1, e2, e3]
    exact hok k hk ho
  · have he : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by omega
    subst he
    obtain ⟨rw, W, hd, -, -, -, -, hfin, -⟩ := hR.last
    have hrw : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hqs : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ =
        W.qs (rsF (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).S rw)
        (μ - (rsSt (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).S rw).alphas.length +
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.logInvRate)
        (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.queries := by
      unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    have hph : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase = W.phase := by
      unfold LvAt.phase; rw [hd]
    obtain ⟨rt, ht, wd, row', hR', -, -, hok⟩ := hfin.root
    rw [hRl] at hR'
    simp only [Option.some.injEq, Prod.mk.injEq] at hR'
    obtain ⟨e1, e2, e3, -⟩ := hR'
    refine ⟨_, _, hqs, hph, hfin.plen, fun k hk ho ↦ ?_⟩
    rw [e1, e2, e3]
    exact hok k hk ho

theorem qs_lt {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ∀ q ∈ (Ls.getD l default).qs μ, q < 2 ^ (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth := by
  intro q hq
  rw [LvAt.qs_eq_sq] at hq
  rw [(hR.lvb hl).dep]
  exact sqPositions_lt hq

theorem height_eq {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    heightAt Ls l = (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth := by
  unfold heightAt
  rw [List.getD_eq_getElem?_getD, (hR.roots l hl).2]
  rfl

/-- **Level `l`'s openings sit at its positions.** -/
theorem idx {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (Ls.getD l default).phase.map Opening.leafIndex = (Ls.getD l default).qs μ := by
  have hy := hR.yr
  by_cases hlt : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
  · obtain ⟨rw, W, hd, -, -, -, -, hnext, -⟩ := hR.step hlt
    have hrw : (Ls.getD l default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hqs : (Ls.getD l default).qs μ = W.qs (rsF (Ls.getD l default).level (Ls.getD l default).S rw)
        (μ - (rsSt (Ls.getD l default).level (Ls.getD l default).s (Ls.getD l default).S rw).alphas.length)
        (μ - (rsSt (Ls.getD l default).level (Ls.getD l default).s (Ls.getD l default).S rw).alphas.length +
          (Ls.getD l default).level.logInvRate) (Ls.getD l default).level.queries := by
      unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    have hph : (Ls.getD l default).phase = W.phase := by unfold LvAt.phase; rw [hd]
    rw [hqs, hph]
    exact hnext.idx
  · have he : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by omega
    subst he
    obtain ⟨rw, W, hd, -, -, -, -, hfin, -⟩ := hR.last
    have hrw : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hqs : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ =
        W.qs (rsF (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).S rw)
        (μ - (rsSt (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).S rw).alphas.length +
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.logInvRate)
        (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.queries := by
      unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    have hph : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase = W.phase := by
      unfold LvAt.phase; rw [hd]
    rw [hqs, hph]
    exact hfin.idx

/-- **Level `l`'s openings climb from below `2^depth`, by `depth` siblings.** -/
theorem phase_opens {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ∀ o ∈ (Ls.getD l default).phase, o.leafIndex < 2 ^ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth ∧
      o.path.length = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth := by
  obtain ⟨qs, ph, hq, hp, hlen, hok⟩ := hR.opens hl
  have hidx := hR.idx hl
  have hps := hR.qs_lt hl
  rw [hq, hp] at hidx
  rw [hq] at hps
  rw [hp]
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
  have hkq : k < qs.length := by omega
  have hi : ph[k].leafIndex = qs[k] := by
    have := congrArg (·[k]?) hidx
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkq,
      Option.map_some, Option.some.injEq] at this
    exact this
  obtain ⟨-, h2, -⟩ := openOne_facts (hok k hkq hk)
  exact ⟨by rw [hi]; exact hps _ (List.getElem_mem hkq), h2⟩

/-- **Level `l`'s leaves** have its row's width. -/
theorem phase_leaf {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ∀ o ∈ (Ls.getD l default).phase, o.leaf.length = lvWidth l ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default) := by
  obtain ⟨qs, ph, hq, hp, hlen, hok⟩ := hR.opens hl
  rw [hp]
  intro o ho
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
  exact (openOne_facts (hok k (by omega) hk)).1

/-- The shape's path depth and base, and the cap depth's range. -/
theorem cdpd {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth - ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth ∧
      2 ≤ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth ∧ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth ≤ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth ∧
      (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).base = lvBase l := by
  obtain ⟨-, hbase, -, hpd, hcd2, -, hcdd⟩ := (hR.lvb hl).qsh
  exact ⟨by rw [oqSA, oq_pd, hpd], hcd2, hcdd, by rw [oqSA, oq_base, hbase]⟩

/-- Level `l`'s phase has its queries' count. -/
theorem phase_length {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (Ls.getD l default).phase.length = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries := by
  have h := congrArg List.length (hR.idx hl)
  rwa [List.length_map, LvAt.qs_length, (hR.lvb hl).q] at h

/-- **Level `l`'s openings, each at its leaf index, agree.** -/
theorem agreeAt {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    Guest.Limits.OpeningsAgree ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth (atIdx (Ls.getD l default).phase) := by
  have hag := hR.agree l (by rw [hR.len]; exact hl) _ _ _ _ (hR.roots l hl).2
  rw [← hR.idx hl, ← List.map_prod_right_eq_zip] at hag
  exact hag

/-- **Level `l`'s openings open its commitment.** -/
theorem opensAt {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    BatchOpens ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth ((Ls.getD l default).R.getD l default).1 (atIdx (Ls.getD l default).phase) := by
  obtain ⟨qs, ph, hq, hp, hlen, hok⟩ := hR.opens hl
  have hps := hR.qs_lt hl
  have hidx := hR.idx hl
  rw [hq] at hps
  rw [hq, hp] at hidx
  have h := batchOpens_of hlen hok hps
  rw [hp, atIdx, List.map_prod_right_eq_zip, hidx]
  exact h

/-- Level `l`'s hinted cap cells. -/
noncomputable def capW (Ls : List LvAt) (μ r l : ℕ) : List E :=
  (List.range (4 * 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth)).map ((hdOf μ r 0 Ls).cv l)

/-- Level `l`'s hinted cap flags. -/
noncomputable def flW (Ls : List LvAt) (μ r l : ℕ) : List E :=
  (List.range (2 * 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth)).map ((hdOf μ r 0 Ls).fv l)

/-- Level `l`'s distinct positions' count. -/
def ndW (Ls : List LvAt) (l : ℕ) : ℕ := (Hints.openedPositions (Ls.getD l default).phase).length

/-- Level `l`'s opened position `j`'s siblings below the cap. -/
def sibsW (Ls : List LvAt) (μ r l j : ℕ) : List Digest256 :=
  (opPath (Ls.getD l default).phase j).take (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth - ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth)

/-- Level `l`'s cap cells and flags are its phase's, each opening at its leaf index. -/
theorem cv_eq {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (hdOf μ r lanes Ls).cv l = capCell ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth (atIdx (Ls.getD l default).phase) ∧
      (hdOf μ r lanes Ls).fv l = capFl ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth (atIdx (Ls.getD l default).phase) ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth := by
  have hidx := hR.idx hl
  refine ⟨?_, ?_⟩
  · show capCellH (heightAt Ls l) _ _ = _
    rw [hR.height_eq hl, capCellH, ← hidx, ← List.map_prod_right_eq_zip]
    rfl
  · show capFlH (heightAt Ls l) _ _ _ = _
    rw [hR.height_eq hl, capFlH, ← hidx, ← List.map_prod_right_eq_zip]
    rfl

/-- **Level `l` opens a position.** -/
theorem nd_pos {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) : 1 ≤ ndW Ls l := by
  have hq0 := hR.br_q0 l hl
  rw [LvAt.qs_length, (hR.lvb hl).q, ← hR.phase_length hl] at hq0
  obtain ⟨o, ho⟩ := List.exists_mem_of_length_pos hq0
  have hm : o.leafIndex ∈ (Hints.openedPositions (Ls.getD l default).phase).map (·.1.leafIndex) := by
    rw [opened_positions, mem_distinctPositions]
    exact List.mem_map.mpr ⟨o, ho, rfl⟩
  have := List.length_pos_of_mem hm
  rwa [List.length_map] at this

/-- The opened positions and the repeats are level `l`'s queries. -/
theorem nd_reps {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ndW Ls l + (repeatsOf (Ls.getD l default).phase).length = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries := by
  rw [← hR.phase_length hl]
  exact repeatsOf_length _

/-- **Opened position `j`'s opening**: its opener's, a query's. -/
theorem opAt {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {j : ℕ} (hj : j < ndW Ls l) :
    ∃ o ∈ (Ls.getD l default).phase, opSlot (Ls.getD l default).phase j < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries ∧
      (Ls.getD l default).phase[opSlot (Ls.getD l default).phase j]? = some o ∧ o.leafIndex = opPos (Ls.getD l default).phase j ∧
      o.leaf = opRow (Ls.getD l default).phase j ∧ o.path = opPath (Ls.getD l default).phase j := by
  obtain ⟨o, ho, h1, h2, h3⟩ := opSlot_spec hj
  refine ⟨o, List.mem_of_getElem? ho, ?_, ho, h1, h2, h3⟩
  have := (List.getElem?_eq_some_iff.mp ho).1
  rwa [hR.phase_length hl] at this

/-- A query's position, from its opening. -/
theorem qs_of_phase {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {k : ℕ} {o : Opening}
    (ho : (Ls.getD l default).phase[k]? = some o) : ((Ls.getD l default).qs μ).getD k 0 = o.leafIndex := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp ho
  rw [← hR.idx hl, getD_map_lt _ _ _ hk]

/-- **OsHonestA's `ops_lt`, `slot_ok`, `sibs_len`, `rows_len`.** -/
theorem fld_op {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {j : ℕ} (hj : j < ndW Ls l) :
    opPos (Ls.getD l default).phase j < 2 ^ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth ∧
      (opSlot (Ls.getD l default).phase j < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries ∧
        ((Ls.getD l default).qs μ).getD (opSlot (Ls.getD l default).phase j) 0 = opPos (Ls.getD l default).phase j) ∧
      (sibsW Ls μ r l j).length = (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd ∧
      (opRow (Ls.getD l default).phase j).length = rowLen (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).base (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).folds := by
  obtain ⟨o, ho, hs, hg, e1, e2, e3⟩ := hR.opAt hl hj
  obtain ⟨hpd, -, hcdd, hbase⟩ := hR.cdpd hl
  obtain ⟨-, -, hfolds, -⟩ := (hR.lvb hl).qsh
  obtain ⟨hlt, hpl⟩ := hR.phase_opens hl o ho
  refine ⟨e1 ▸ hlt, ⟨hs, by rw [hR.qs_of_phase hl hg, e1]⟩, ?_, ?_⟩
  · rw [sibsW, ← e3, List.length_take, hpl, hpd]
    omega
  · rw [← e2, hR.phase_leaf hl o ho, hbase, oqSA, oq_folds, hfolds]
    rfl

/-- **OsHonestA's `reps_ok`.** -/
theorem fld_reps {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {q : ℕ}
    (hq : q < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries - ndW Ls l) :
    (opRep (Ls.getD l default).phase q).1 < ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries ∧
      (∃ j < ndW Ls l, opSlot (Ls.getD l default).phase j = (opRep (Ls.getD l default).phase q).2) ∧
      ((Ls.getD l default).qs μ).getD (opRep (Ls.getD l default).phase q).1 0 =
        ((Ls.getD l default).qs μ).getD (opRep (Ls.getD l default).phase q).2 0 := by
  have hn := hR.nd_reps hl
  obtain ⟨-, h1, h2, h3⟩ := opRep_spec (phase := (Ls.getD l default).phase) (r := q) (by omega)
  rw [hR.idx hl] at h3
  exact ⟨by rwa [hR.phase_length hl] at h1, h2, h3⟩

/-- **OsHonestA's `cover`.** -/
theorem fld_cover {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ((List.range (ndW Ls l)).map (opSlot (Ls.getD l default).phase) ++
      (List.range (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries - ndW Ls l)).map fun q ↦ (opRep (Ls.getD l default).phase q).1).Perm
      (List.range ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries) := by
  have hn := hR.nd_reps hl
  have h := opSlot_perm (Ls.getD l default).phase
  rwa [hR.phase_length hl, show (repeatsOf (Ls.getD l default).phase).length = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries - ndW Ls l by omega] at h

/-- **OsHonestA's `ties`.** -/
theorem fld_ties {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) {j : ℕ} (hj : j + 1 < ndW Ls l)
    (ht : Nat.log2 (opPos (Ls.getD l default).phase (j + 1) ^^^ opPos (Ls.getD l default).phase j) < (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd) :
    (sibsW Ls μ r l (j + 1)).getD (Nat.log2 (opPos (Ls.getD l default).phase (j + 1) ^^^ opPos (Ls.getD l default).phase j)) default =
        climbD (merkleLeafDigest (opRow (Ls.getD l default).phase j)) (opPos (Ls.getD l default).phase j)
          ((sibsW Ls μ r l j).take (Nat.log2 (opPos (Ls.getD l default).phase (j + 1) ^^^ opPos (Ls.getD l default).phase j))) ∧
      (sibsW Ls μ r l j).getD (Nat.log2 (opPos (Ls.getD l default).phase (j + 1) ^^^ opPos (Ls.getD l default).phase j)) default =
        climbD (merkleLeafDigest (opRow (Ls.getD l default).phase (j + 1))) (opPos (Ls.getD l default).phase (j + 1))
          ((sibsW Ls μ r l (j + 1)).take (Nat.log2 (opPos (Ls.getD l default).phase (j + 1) ^^^ opPos (Ls.getD l default).phase j))) ∧
      ∀ k, Nat.log2 (opPos (Ls.getD l default).phase (j + 1) ^^^ opPos (Ls.getD l default).phase j) < k → k < (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd →
        (sibsW Ls μ r l (j + 1)).getD k default = (sibsW Ls μ r l j).getD k default := by
  obtain ⟨hpd, -, hcdd, -⟩ := hR.cdpd hl
  have hj0 : j < (Hints.openedPositions (Ls.getD l default).phase).length := by unfold ndW at hj; omega
  have hj1 : j + 1 < (Hints.openedPositions (Ls.getD l default).phase).length := hj
  obtain ⟨-, -, -, -, -, t1, t2, t3⟩ := opened_tie (fun o ho ↦ (hR.phase_opens hl o ho).1) (hR.agreeAt hl) hj1
  simp only [opPos, opRow, sibsW, opPath, getD_map_lt _ _ _ hj0, getD_map_lt _ _ _ hj1] at ht ⊢
  rw [hpd] at ht
  have hg : ∀ (n : ℕ) (p : List Digest256) (k : ℕ), k < n →
      (p.take n).getD k default = p.getD k default := fun n p k hk ↦ by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hk]
  have htk : ∀ (n : ℕ) (p : List Digest256) (k : ℕ), k ≤ n → (p.take n).take k = p.take k :=
    fun n p k hk ↦ by rw [List.take_take, min_eq_left hk]
  rw [hg _ _ _ ht, hg _ _ _ ht, htk _ _ _ ht.le, htk _ _ _ ht.le]
  refine ⟨t1, t2, fun k h1 h2 ↦ ?_⟩
  rw [hpd] at h2
  rw [hg _ _ _ h2, hg _ _ _ h2]
  exact (t3 k h1 (by omega)).symm

/-- **OsHonestA's `caps`.** -/
theorem fld_caps : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (capW Ls μ r l).length = 4 * 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth ∧
    (flW Ls μ r l).length = 2 * 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth ∧
    (∀ (rd : Reader) (CAP FL : E), ReadsAt rd CAP (capW Ls μ r l) → ReadsAt rd FL (flW Ls μ r l) →
      MeaningVerifyMerkleCap (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth rd [CAP, FL]
        [(osRootA (hdOf μ r lanes Ls).own l).1, (osRootA (hdOf μ r lanes Ls).own l).2]) ∧
    ∀ j < ndW Ls l,
      (capW Ls μ r l).getD (2 * (2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth +
          opPos (Ls.getD l default).phase j / 2 ^ (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd)) 0 =
        (digestHalves (climbD (merkleLeafDigest (opRow (Ls.getD l default).phase j)) (opPos (Ls.getD l default).phase j) (sibsW Ls μ r l j))).1 ∧
      (capW Ls μ r l).getD (2 * (2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth +
          opPos (Ls.getD l default).phase j / 2 ^ (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd) + 1) 0 =
        (digestHalves (climbD (merkleLeafDigest (opRow (Ls.getD l default).phase j)) (opPos (Ls.getD l default).phase j) (sibsW Ls μ r l j))).2 ∧
      (flW Ls μ r l).getD (2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth +
          opPos (Ls.getD l default).phase j / 2 ^ (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd) 0 = 1 := by
  intro l hl
  have hS : HonStatic (hdOf μ r lanes Ls).c := honStatic_all _ _ hR.m11 hR.r4
  obtain ⟨hpd, hcd2, hcdd, -⟩ := hR.cdpd hl
  obtain ⟨hcv, hfv⟩ := hR.cv_eq hl
  have hrootA := (hdOf μ r lanes Ls).rootA hS hl
  have hcd : (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth := rfl
  have e4 : 2 ^ (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth + 2) = 4 * 2 ^ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth := by rw [pow_add]; ring
  have e2 : 2 ^ (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth + 1) = 2 * 2 ^ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth := by rw [pow_add]; ring
  have hcapG : ∀ k < 4 * 2 ^ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth,
      (capW Ls μ r l).getD k 0 = (hdOf μ r lanes Ls).cv l k := fun k hk ↦ by
    unfold capW; rw [getD_mapRange _ (by rw [hcd]; exact hk)]; rfl
  have hflG : ∀ k < 2 * 2 ^ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth,
      (flW Ls μ r l).getD k 0 = (hdOf μ r lanes Ls).fv l k := fun k hk ↦ by
    unfold flW; rw [getD_mapRange _ (by rw [hcd]; exact hk)]; rfl
  rw [hcd]
  refine ⟨by simp [capW], by simp [flW], fun rd CAP FL hc hf ↦ ?_, fun j hj ↦ ?_⟩
  · have hne : atIdx (Ls.getD l default).phase ≠ [] := by
      have := hR.nd_pos hl
      have hq := hR.nd_reps hl
      have hp := hR.phase_length hl
      intro h0
      rw [atIdx, List.map_eq_nil_iff] at h0
      rw [h0, List.length_nil] at hp
      omega
    rw [hrootA]
    refine cap_meaning hcd2 hcdd (hR.opensAt hl) (hR.agreeAt hl) hne (fun k _ hk ↦ ?_) (fun k _ hk ↦ ?_)
    · rw [e4] at hk
      have := readsAt_getD' hc (j := k) (by simp only [capW, List.length_map, List.length_range, hcd]; exact hk)
      rwa [hcapG k hk, hcv] at this
    · rw [e2] at hk
      have := readsAt_getD' hf (j := k) (by simp only [flW, List.length_map, List.length_range, hcd]; exact hk)
      rwa [hflG k hk, hfv] at this
  · obtain ⟨o, ho, -, -, e1, e2', e3⟩ := hR.opAt hl hj
    obtain ⟨hlt, -⟩ := hR.phase_opens hl o ho
    have hmem : (o.leafIndex, o) ∈ atIdx (Ls.getD l default).phase := List.mem_map.mpr ⟨o, ho, rfl⟩
    obtain ⟨c1, c2, c3⟩ := cap_writes (by omega) hcdd hmem (hR.agreeAt hl)
    have hd1 : o.leafIndex / 2 ^ (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth - ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth) < 2 ^ ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth :=
      Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.sub_add_cancel hcdd]; exact hlt)
    rw [hpd, ← e1, ← e2', sibsW, ← e3]
    refine ⟨?_, ?_, ?_⟩
    · rw [hcapG _ (by omega), hcv]; exact c1
    · rw [hcapG _ (by omega), hcv]; exact c2
    · rw [hflG _ (by omega), hfv]; exact c3

/-- **OsHonestA's `qMem`.** -/
theorem fld_qMem : ∀ b (rd : Reader), OsMemA rd (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r lanes Ls).own →
    ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    RoundsAt rd (osPtrA (osCfgR (μ - minOpenLog) (r - 1)) b osIxCoefsA *
      gen ^ (2 * (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).foldsOff)) (Ls.getD l default).rounds ∧
    (l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel → WordsAt rd (osHsPtrA (osCfgR (μ - minOpenLog) (r - 1)) b l)
      (hdOf μ r lanes Ls).hsFC) := by
  intro b rd hm l hl
  have hS : HonStatic (hdOf μ r lanes Ls).c := honStatic_all _ _ hR.m11 hR.r4
  have hrl : ∀ i < (hdOf μ r lanes Ls).c.levels.length,
      ((hdOf μ r lanes Ls).L i).rounds.length = ((hdOf μ r lanes Ls).c.levels.getD i default).folds := fun i hi ↦ by
    show (Ls.getD i default).rounds.length = _
    rw [LvAt.rounds, roundsSpec_rounds_length, (hR.lvb hi).fold]
    rfl
  obtain ⟨k1, k2⟩ := (hdOf μ r lanes Ls).qMem_at hS hm hR.len hrl hl
  refine ⟨k1, fun hfl ↦ ?_⟩
  have k3 := k2 hfl
  rw [hfl] at k3 ⊢
  exact k3

omit hR in
/-- A level's samples from its first word and the query grind's permutation. -/
theorem sqSample_word (L : LvAt) (logN j : ℕ) :
    sqSample (L.word logN 0) (L.qS logN) j = L.word logN j := by
  rcases j with _ | j
  · simp [sqSample]
  · simp [LvAt.word, sqSample]

/-- **OsHonestA's `posW`**, on the run's samples. -/
theorem fld_posW : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    ∀ j < (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).squeezes, ∀ i < osPerA (osCfgR (μ - minOpenLog) (r - 1)) l,
      (osOwnA (hdOf μ r lanes Ls).own osIxQposA).getD
          ((osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).posOff + j * osPerA (osCfgR (μ - minOpenLog) (r - 1)) l + i) 0 =
        eOfNat (qwPosOf (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).depth ((Ls.getD l default).word μ j) i) :=
  fun _ hl _ hj _ hi ↦ (hdOf μ r lanes Ls).posW_at (honStatic_all _ _ hR.m11 hR.r4) hl hj hi

end HonRun

end
end LeanVM.Guest.Functions.Whir
