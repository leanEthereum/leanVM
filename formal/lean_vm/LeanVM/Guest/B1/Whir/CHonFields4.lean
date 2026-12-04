/-
  LeanVM.Guest.B1.Whir.CHonFields4

  Each level's commitment and openings on the honest run, and OsHonest's memory fields.
-/

module

public import LeanVM.Guest.B1.Whir.CHonInv
public import LeanVM.Guest.B1.Whir.CHonFields0
public import LeanVM.Guest.B1.Whir.CHonStaticAll
public import LeanVM.Guest.B1.Whir.CHonMemFin
public import LeanVM.Guest.B1.Whir.CCaps
public import LeanVM.Guest.B1.Whir.CHonBodyRun0
public import LeanVM.Guest.B1.Whir.CHonBodyRun
public import LeanVM.Facts.MerkleLeaf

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

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **A level against its row.** -/
structure LvB (c : OsCfg) (logN l : ℕ) (L : LvAt) : Prop where
  fold : L.level.fold = ((c.levels.getD l default)).folds
  dep : ((c.levels.getD l default)).depth = L.dp logN
  q : L.level.queries = ((c.levels.getD l default)).queries
  sq : ((c.levels.getD l default)).squeezes = sqCount (128 / ((c.levels.getD l default)).depth) ((c.levels.getD l default)).queries
  g1 : L.s1.alphas.length = ((c.levels.getD l default)).foldsOff + ((c.levels.getD l default)).folds
  mu : L.mu logN = ((c.levels.getD l default)).logCols
  qsh : QshOk c l ((c.levels.getD l default)) (if l = c.yrLevel then 1 else 0)
  P1 : 1 ≤ 128 / ((c.levels.getD l default)).depth

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r target S root xs os w cfg Ls)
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
  · obtain ⟨hne, hfold, hcols, -, hdep, hq, -, -, hP1, hsq, -, -, -, -, -, -, -, -, -, -, -, -, hqsh,
      -⟩ := hR.mid hlt
    rw [hfold] at hg
    have hmu : (Ls.getD l default).mu μ = (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).logCols := by
      simp only [LvAt.mu]; rw [hg, hcols]
    refine ⟨hfold, ?_, hq, hsq, hg, hmu, by simpa [hne] using hqsh, hP1⟩
    rw [hdep, LvAt.dp, hmu]
  · have he : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by omega
    subst he
    obtain ⟨-, hfold, hcols, -, hdep, hq, -, -, hP1, hsq, -, -, -, -, -, -, -, -, -, -, -, hqsh, -, -, -, -, -,
      hlc, -⟩ := hR.fin
    rw [hfold] at hg
    have hmu : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).mu μ =
        ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).logCols := by
      simp only [LvAt.mu]; rw [hg, hcols, hlc]
    refine ⟨hfold, ?_, hq, hsq, hg, hmu, by simpa using hqsh, hP1⟩
    rw [hdep, LvAt.dp, hmu, hlc]

end HonRun

end
end LeanVM.Guest.B1.Whir

/-!
# OsHonest's simpler fields

On `hR : HonRun μ r … cfg Ls`, `h := hdOf μ r Ls`: the point buffers are the run's point
zero-padded and one plus it one-padded (`fld_own_pt`, `fld_own_pt1`), the squeezes' capacities
squeeze to the samples, each level's rounds
are its `opening_queries`' folds (`fld_rounds_len`), the final lane is its coefficients
(`fld_hsv_len`), and the positions are the samples' windows (`fld_qs_eq`).
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- The closing rounds' challenges do not depend on the claim. -/
theorem tailRun_fst (p : List (E × E)) (cap : List E) (a b : E) :
    (tailRun p cap a).1 = (tailRun p cap b).1 := by
  have := (tailRun_add p cap a (a + b)).2.1
  rw [show a + (a + b) = b by rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add]] at this
  exact this.symm

theorem oq_folds (sh : OqShape) : sh.oq.folds = sh.folds := rfl
theorem oq_final (sh : OqShape) : sh.oq.final = sh.final := rfl
theorem oq_nHs (sh : OqShape) : sh.oq.nHs = sh.nHs := rfl
theorem oq_base (sh : OqShape) : sh.oq.base = sh.base := rfl
theorem oq_pd (sh : OqShape) : sh.oq.pd = sh.pd := rfl
theorem oq_vs (sh : OqShape) : sh.oq.vs = sh.vs := rfl
theorem oq_hsBits (sh : OqShape) : sh.oq.hsBits = sh.hsBits := rfl

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r target S root xs os w cfg Ls)
include hR

/-- **The final level's terminal point**: the fold challenges, the tail challenges, rotated. -/
theorem finPt :
    (hdOf μ r Ls).G.length = (osCfgR (μ - minOpenLog) (r - 1)).nFolds ∧
      (hdOf μ r Ls).T.length = (osCfgR (μ - minOpenLog) (r - 1)).yrLog ∧
      w.point = rotPt (hdOf μ r Ls).G (hdOf μ r Ls).T ((osCfgR (μ - minOpenLog) (r - 1)).levels.headD default).folds ∧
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
  have hG : (hdOf μ r Ls).G = (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s1.alphas := rfl
  have hT : (hdOf μ r Ls).T = (tailRun W.pairs ((Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).F3 μ).cap
      (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s1.claim).1 := by
    show (tailRun (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).fw.pairs _ _).1 = _
    rw [hfw]; exact tailRun_fst _ _ _ _
  have hpl := hfin.plen2
  rw [← hrw] at hpl
  have hGl : (hdOf μ r Ls).G.length = (osCfgR (μ - minOpenLog) (r - 1)).nFolds := by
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
    (hdOf μ r Ls).own.getD (osIxPtA (hdOf μ r Ls).c) [] = w.point ++ List.replicate (pointCap - μ) 0 := by
  have hS : HonStatic (osCfgR (μ - minOpenLog) (r - 1)) := honStatic_all _ _ hR.m11 hR.r4
  obtain ⟨hGl, hTl, hpt, hmu, hla, h40⟩ := hR.finPt
  have e : osIxPtA (hdOf μ r Ls).c = 13 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 1 := by
    show 14 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel = _; ring
  have hsz := HonStatic.fin hS (k := 1) (by omega)
  have hown := OsHD.own_getD (hdOf μ r Ls) (HonStatic.finLt hS (k := 1) (by omega))
  have hw : (hdOf μ r Ls).ownW (13 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 1) =
      finPtC (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r Ls).G (hdOf μ r Ls).T :=
    OsHD.ownW_fin (hdOf μ r Ls) (k := 1) (by omega)
  have e1 : ([yrLogCap, pointCap, pointCap, (osCfgR (μ - minOpenLog) (r - 1)).levels.length * ligColsCap,
      (osCfgR (μ - minOpenLog) (r - 1)).levels.length, (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
      2 * (osCfgR (μ - minOpenLog) (r - 1)).levels.length] : List ℕ).getD 1 0 = pointCap := rfl
  rw [e1] at hsz
  have hlen : (finPtC (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r Ls).G (hdOf μ r Ls).T).length = pointCap := by
    unfold finPtC rotPt
    simp only [List.length_append, List.length_replicate, List.length_drop, List.length_take, hGl, hTl]
    omega
  rw [e, hown, OsHD.ownAt, hw]
  change fitTo ((osSizesL (osCfgR (μ - minOpenLog) (r - 1))).getD (13 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 1) 0)
    (finPtC (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r Ls).G (hdOf μ r Ls).T) = _
  rw [hsz, fitTo_eq hlen]
  unfold finPtC
  rw [← hpt, hmu]

/-- **`point1`'s buffer** is one plus the run's point, one-padded. -/
theorem fld_own_pt1 :
    (hdOf μ r Ls).own.getD (osIxPt1A (hdOf μ r Ls).c) [] =
      w.point.map (1 + ·) ++ List.replicate (pointCap - μ) 1 := by
  have hS : HonStatic (osCfgR (μ - minOpenLog) (r - 1)) := honStatic_all _ _ hR.m11 hR.r4
  obtain ⟨hGl, hTl, hpt, hmu, hla, h40⟩ := hR.finPt
  have e : osIxPt1A (hdOf μ r Ls).c = 13 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 2 := by
    show 15 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel = _; ring
  have hsz := HonStatic.fin hS (k := 2) (by omega)
  have hown := OsHD.own_getD (hdOf μ r Ls) (HonStatic.finLt hS (k := 2) (by omega))
  have hw : (hdOf μ r Ls).ownW (13 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 2) =
      finPt1C (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r Ls).G (hdOf μ r Ls).T :=
    OsHD.ownW_fin (hdOf μ r Ls) (k := 2) (by omega)
  have e1 : ([yrLogCap, pointCap, pointCap, (osCfgR (μ - minOpenLog) (r - 1)).levels.length * ligColsCap,
      (osCfgR (μ - minOpenLog) (r - 1)).levels.length, (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
      2 * (osCfgR (μ - minOpenLog) (r - 1)).levels.length] : List ℕ).getD 2 0 = pointCap := rfl
  rw [e1] at hsz
  have hlen : (finPt1C (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r Ls).G (hdOf μ r Ls).T).length = pointCap := by
    unfold finPt1C rotPt
    simp only [List.length_append, List.length_replicate, List.length_map, List.length_drop,
      List.length_take, hGl, hTl]
    omega
  rw [e, hown, OsHD.ownAt, hw]
  change fitTo ((osSizesL (osCfgR (μ - minOpenLog) (r - 1))).getD (13 + (osCfgR (μ - minOpenLog) (r - 1)).yrLevel + 2) 0)
    (finPt1C (osCfgR (μ - minOpenLog) (r - 1)) (hdOf μ r Ls).G (hdOf μ r Ls).T) = _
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

/-- **The final lane** has the final level's coefficients' count. -/
theorem fld_hsv_len : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).final = 1 →
      (if l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel then (hdOf μ r Ls).hsFC else []).length =
        (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).nHs := by
  intro l hl hf
  have hB := hR.lvb hl
  obtain ⟨-, -, -, -, hfinal, -⟩ := hB.qsh
  rw [oqSA, oq_final, hfinal] at hf
  rw [oqSA, oq_nHs]
  by_cases he : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
  · subst he
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnHs, -⟩ := hR.fin
    simp only [↓reduceIte]
    rw [hnHs, OsHD.hsFC, List.length_map, List.length_range]
    rfl
  · simp [he] at hf

/-- **The positions are the samples' windows.** -/
theorem fld_qs_eq : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length, ∀ k < oqQA (osCfgR (μ - minOpenLog) (r - 1)) l,
    ((Ls.getD l default).qs μ).getD k 0 =
      qwPosOf (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth
        ((Ls.getD l default).word μ (k / sqPer (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default))))
        (k % sqPer (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default))) := by
  intro l hl k hk
  have hB := hR.lvb hl
  obtain ⟨-, hbase, -⟩ := hB.qsh
  have hcount : oqCount (oqOddA (osCfgR (μ - minOpenLog) (r - 1)) l) (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).base
      (oqNA (osCfgR (μ - minOpenLog) (r - 1)) l) = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).queries := by
    rw [oqSA, oq_base, hbase]
    simp only [oqCount, oqOddA, oqNA, lqOdd, lqIters, osLvA, lvBase]
    split_ifs <;> omega
  simp only [oqQA] at hk
  rw [hcount] at hk
  exact (Ls.getD l default).qs_getD_eq μ hB.dep hB.q k hk

end HonRun

end
end LeanVM.Guest.B1.Whir

/-!
# The levels' openings, and OsHonest's memory fields

`HonRun.roots`: level `l`'s commitment is the `l`-th root, at the level's depth and row width.
`HonRun.opens`: its phase opens its positions against it. `HonRun.capv`: its cap cells and flags
(`capCellH`, `capFlH`) at its positions' nodes are the climbed digests and `1`.
`HonRun.fld_caps`, `fld_qMem`, `fld_posW`: OsHonest's memory fields.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

theorem getElem?_snoc {α : Type} (A : List α) (x : α) {n : ℕ} (h : A.length = n) : (A ++ [x])[n]? = some x := by
  rw [List.getElem?_append_right (by omega), h, Nat.sub_self]; rfl

theorem getD_snoc {α : Type} (A : List α) (x d : α) {n : ℕ} (h : A.length = n) : (A ++ [x]).getD n d = x := by
  rw [List.getD_eq_getElem?_getD, getElem?_snoc _ _ h]; rfl

theorem sqPositions_lt {d : ℕ} {w : ℕ → E} {n q : ℕ} (h : q ∈ sqPositions d w n) : q < 2 ^ d := by
  simp only [sqPositions, List.mem_map, List.mem_range] at h
  obtain ⟨k, -, rfl⟩ := h
  exact Nat.mod_lt _ (by positivity)

theorem map_getD_eq {α β : Type} (f : α → β) (l : List α) (d : β) {k : ℕ} (hk : k < l.length) :
    (l.map f).getD k d = f l[k] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

/-- The cap's node and flag indices of a position. -/
theorem cap_idx {q pd cd : ℕ} (hq : q < 2 ^ (pd + cd)) (hcd : 2 ≤ cd) :
    2 * (2 ^ cd + q / 2 ^ pd) + 1 < 4 * 2 ^ cd ∧ 2 ^ (cd - 1) + q / 2 ^ (pd + 1) < 2 ^ cd := by
  have hd1 : q / 2 ^ pd < 2 ^ cd := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hq)
  have hd2 : q / 2 ^ (pd + 1) < 2 ^ (cd - 1) :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add, show pd + 1 + (cd - 1) = pd + cd by omega]; exact hq)
  have hc1 : 2 ^ cd = 2 * 2 ^ (cd - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ cd)]
  omega

namespace HonRun

variable {μ r : ℕ} {target : E} {S : KeccakState} {root : Digest256} {xs : List E}
  {os : List (List Opening)} {w : WhirEnd} {cfg : List Whir.Level} {Ls : List LvAt}
  (hR : HonRun μ r target S root xs os w cfg Ls)
include hR

/-- **Level `l`'s commitment**: the `l`-th root, at the level's depth and row width. -/
theorem roots : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (Ls.getD l default).R.length = l + 1 ∧
      (Ls.getD l default).R[l]? = some (((Ls.getD l default).R.getD l default).1,
        (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth, lvWidth l (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)))
  | 0, _ => by
    have hst := hR.start
    obtain ⟨-, hsh, -⟩ := hR.cand
    have hn := hR.n2
    rw [List.headD_eq_head?_getD, List.head?_eq_getElem?] at hsh
    have e : (osCfgR (μ - minOpenLog) (r - 1)).levels[0]?.getD default = ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD 0 default) := by
      simp [List.getD_eq_getElem?_getD]
    rw [e] at hsh
    rw [hst.2.2.1]
    simp [hsh]
  | l + 1, hl => by
    have hy := hR.yr
    obtain ⟨hlen, hRl⟩ := roots l (by omega)
    obtain ⟨rw, W, hd, -, -, -, -, -, -, -, hR'⟩ := hR.step (l := l) (by omega)
    have hB := hR.lvb (l := l) (by omega)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ := hR.mid (l := l) (by omega)
    have hrw : (Ls.getD l default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hmu := hB.mu
    simp only [LvAt.mu, LvAt.s1, hrw] at hmu
    rw [hR', NextW.roots, hmu, hshape]
    refine ⟨by rw [List.length_append, hlen]; rfl, ?_⟩
    rw [getElem?_snoc _ _ hlen, getD_snoc _ _ _ hlen]

/-- **Level `l`'s phase opens its positions** against its commitment. -/
theorem opens {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ∃ (qs : List ℕ) (ph : List Opening), (Ls.getD l default).qs μ = qs ∧ (Ls.getD l default).phase = ph ∧
      ph.length = qs.length ∧ ∀ k (hk : k < qs.length) (ho : k < ph.length),
        Id.run (Compile.openOneWithHash (m := Id) keccak256 ((Ls.getD l default).R.getD l default).1
          (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth (lvWidth l (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default))) qs[k] ph[k]) =
          true := by
  have hy := hR.yr
  have hRl := (hR.roots l hl).2
  by_cases hlt : l < (osCfgR (μ - minOpenLog) (r - 1)).yrLevel
  · obtain ⟨rw, W, hd, -, -, -, -, hnext, -⟩ := hR.step hlt
    have hrw : (Ls.getD l default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hqs : (Ls.getD l default).qs μ = W.qs (rsF (Ls.getD l default).level (Ls.getD l default).cap rw)
        (μ - (rsSt (Ls.getD l default).level (Ls.getD l default).s (Ls.getD l default).cap rw).alphas.length)
        (μ - (rsSt (Ls.getD l default).level (Ls.getD l default).s (Ls.getD l default).cap rw).alphas.length +
          (Ls.getD l default).level.logInvRate) (Ls.getD l default).level.queries := by
      unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    have hph : (Ls.getD l default).phase = W.phase := by unfold LvAt.phase; rw [hd]
    obtain ⟨rt, ht, wd, hR', hok⟩ := hnext.root
    rw [hRl] at hR'
    simp only [Option.some.injEq, Prod.mk.injEq] at hR'
    obtain ⟨e1, e2, e3⟩ := hR'
    refine ⟨_, _, hqs, hph, hnext.plen, fun k hk ho ↦ ?_⟩
    rw [e1, e2, e3]
    exact hok k hk ho
  · have he : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by omega
    subst he
    obtain ⟨rw, W, hd, -, -, -, -, hfin, -⟩ := hR.last
    have hrw : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).rw = rw := by unfold LvAt.rw; rw [hd]
    have hqs : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).qs μ =
        W.qs (rsF (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).cap rw)
        (μ - (rsSt (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).s
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).cap rw).alphas.length +
          (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.logInvRate)
        (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).level.queries := by
      unfold LvAt.qs; rw [hd]; simp only [LvAt.F, LvAt.mu, LvAt.dp, LvAt.s1, hrw]
    have hph : (Ls.getD (osCfgR (μ - minOpenLog) (r - 1)).yrLevel default).phase = W.phase := by
      unfold LvAt.phase; rw [hd]
    obtain ⟨rt, ht, wd, hR', hok⟩ := hfin.root
    rw [hRl] at hR'
    simp only [Option.some.injEq, Prod.mk.injEq] at hR'
    obtain ⟨e1, e2, e3⟩ := hR'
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

/-- The shape's cap depth and path depth. -/
theorem cdpd {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth = (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).capDepth ∧
      (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd =
        (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth - (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).capDepth ∧
      2 ≤ (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).capDepth ∧
      (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).capDepth ≤ (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth ∧
      oqQA (osCfgR (μ - minOpenLog) (r - 1)) l = ((Ls.getD l default).qs μ).length := by
  obtain ⟨-, hbase, -, hpd, -, hcd2, -, hcdd⟩ := (hR.lvb hl).qsh
  refine ⟨rfl, by rw [oqSA, oq_pd, hpd], hcd2, hcdd, ?_⟩
  simp only [oqQA]
  rw [oqSA, oq_base, hbase, LvAt.qs_length, (hR.lvb hl).q]
  simp only [oqCount, oqOddA, oqNA, lqOdd, lqIters, osLvA, lvBase]
  split_ifs <;> omega

/-- **Level `l`'s cap cells and flags at its positions' nodes.** -/
theorem capv {l : ℕ} (hl : l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length) :
    ∀ k < oqQA (osCfgR (μ - minOpenLog) (r - 1)) l,
      (hdOf μ r Ls).cv l (2 * (2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth +
          ((Ls.getD l default).qs μ).getD k 0 / 2 ^ (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd)) =
        (digestHalves (climbD (merkleLeafDigest (((Ls.getD l default).phase.map (·.leaf)).getD k []))
          (((Ls.getD l default).qs μ).getD k 0)
          (((Ls.getD l default).phase.map (fun o ↦ o.path.take ((((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth -
            (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).capDepth))).getD k []))).1 ∧
      (hdOf μ r Ls).cv l (2 * (2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth +
          ((Ls.getD l default).qs μ).getD k 0 / 2 ^ (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd) + 1) =
        (digestHalves (climbD (merkleLeafDigest (((Ls.getD l default).phase.map (·.leaf)).getD k []))
          (((Ls.getD l default).qs μ).getD k 0)
          (((Ls.getD l default).phase.map (fun o ↦ o.path.take ((((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth -
            (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).capDepth))).getD k []))).2 ∧
      (hdOf μ r Ls).fv l (2 ^ ((osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth - 1) +
          ((Ls.getD l default).qs μ).getD k 0 / 2 ^ ((oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd + 1)) = 1 := by
  intro k hk
  obtain ⟨hcdq, hpd, hcd2, hcdd, hQ⟩ := hR.cdpd hl
  have hag := hR.agree l (by rw [hR.len]; exact hl) _ _ _ (hR.roots l hl).2
  have hps := hR.qs_lt hl
  obtain ⟨qs, ph, hq, hp, hlen, hok⟩ := hR.opens hl
  rw [hq, hp] at hag
  rw [hq] at hps hQ
  have hk' : k < qs.length := by omega
  obtain ⟨c1, c2, c3, -, -, -⟩ := capH_query hlen hok hps hag hcd2 hcdd k hk'
  have hcv : (hdOf μ r Ls).cv l = capCellH (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth qs ph := by
    show capCellH (heightAt Ls l) _ _ = _
    rw [hR.height_eq hl, hq, hp]
  have hfv : (hdOf μ r Ls).fv l =
      capFlH (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).depth (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default)).capDepth qs ph := by
    show capFlH (heightAt Ls l) _ _ _ = _
    rw [hR.height_eq hl, hq, hp]
  rw [hcv, hfv, hcdq, hpd, hq, hp, List.getD_eq_getElem _ _ hk', map_getD_eq _ _ _ (by omega),
    map_getD_eq _ _ _ (by omega)]
  exact ⟨c1, c2, c3⟩

/-- Level `l`'s hinted cap cells. -/
noncomputable def capW (Ls : List LvAt) (μ r l : ℕ) : List E :=
  (List.range (4 * 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth)).map ((hdOf μ r Ls).cv l)

/-- Level `l`'s hinted cap flags. -/
noncomputable def flW (Ls : List LvAt) (μ r l : ℕ) : List E :=
  (List.range (2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth)).map ((hdOf μ r Ls).fv l)

/-- **OsHonestA's `caps`.** -/
theorem fld_caps : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    (capW Ls μ r l).length = 4 * 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth ∧
    (flW Ls μ r l).length = 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth ∧
    (∀ (rd : Reader) (CAP FL : E), ReadsAt rd CAP (capW Ls μ r l) → ReadsAt rd FL (flW Ls μ r l) →
      MeaningVerifyMerkleCap (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth rd [CAP, FL]
        [(osRootA (hdOf μ r Ls).own l).1, (osRootA (hdOf μ r Ls).own l).2]) ∧
    ∀ k < oqQA (osCfgR (μ - minOpenLog) (r - 1)) l,
      (capW Ls μ r l).getD (2 * (2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth +
          ((Ls.getD l default).qs μ).getD k 0 / 2 ^ (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd)) 0 =
        (digestHalves (climbD (merkleLeafDigest (((Ls.getD l default).phase.map (·.leaf)).getD k []))
          (((Ls.getD l default).qs μ).getD k 0)
          (((Ls.getD l default).phase.map (fun o ↦ o.path.take
            (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth -
              ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth))).getD k []))).1 ∧
      (capW Ls μ r l).getD (2 * (2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth +
          ((Ls.getD l default).qs μ).getD k 0 / 2 ^ (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd) + 1) 0 =
        (digestHalves (climbD (merkleLeafDigest (((Ls.getD l default).phase.map (·.leaf)).getD k []))
          (((Ls.getD l default).qs μ).getD k 0)
          (((Ls.getD l default).phase.map (fun o ↦ o.path.take
            (((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth -
              ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth))).getD k []))).2 ∧
      (flW Ls μ r l).getD (2 ^ ((osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth - 1) +
          ((Ls.getD l default).qs μ).getD k 0 / 2 ^ ((oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd + 1)) 0 = 1 := by
  intro l hl
  have hS : HonStatic (hdOf μ r Ls).c := honStatic_all _ _ hR.m11 hR.r4
  obtain ⟨hcdq, hpd, hcd2, hcdd, hQ⟩ := hR.cdpd hl
  have hrootA := (hdOf μ r Ls).rootA hS hl
  have e4 : 2 ^ ((osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth + 2) =
      4 * 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth := by rw [pow_add]; ring
  have hcapG : ∀ k < 4 * 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth,
      (capW Ls μ r l).getD k 0 = (hdOf μ r Ls).cv l k := fun k hk ↦ by
    unfold capW; rw [getD_mapRange _ hk]
  have hflG : ∀ k < 2 ^ (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth,
      (flW Ls μ r l).getD k 0 = (hdOf μ r Ls).fv l k := fun k hk ↦ by
    unfold flW; rw [getD_mapRange _ hk]
  refine ⟨by simp [capW], by simp [flW], fun rd CAP FL hc hf ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨qs, ph, hq, hp, hlen, hok⟩ := hR.opens hl
    have hag := hR.agree l (by rw [hR.len]; exact hl) _ _ _ (hR.roots l hl).2
    have hps := hR.qs_lt hl
    have hne := hR.br_q0 l hl
    rw [hq, hp] at hag
    rw [hq] at hps hne
    rw [hrootA, hcdq]
    have hcv : (hdOf μ r Ls).cv l =
        capCellH ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth qs ph := by
      show capCellH (heightAt Ls l) _ _ = _
      rw [hR.height_eq hl, hq, hp]
    have hfv : (hdOf μ r Ls).fv l = capFlH ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth
        ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).capDepth qs ph := by
      show capFlH (heightAt Ls l) _ _ _ = _
      rw [hR.height_eq hl, hq, hp]
    refine capH_meaning hlen hok hps hag hcd2 hcdd hne (fun k _ hk ↦ ?_) (fun k _ hk ↦ ?_)
    · rw [← hcdq, e4] at hk
      have := readsAt_getD' hc (j := k) (by simp only [capW, List.length_map, List.length_range]; exact hk)
      rwa [hcapG k hk, hcv] at this
    · rw [← hcdq] at hk
      have := readsAt_getD' hf (j := k) (by simp only [flW, List.length_map, List.length_range]; exact hk)
      rwa [hflG k hk, hfv] at this
  · have hk' : k < ((Ls.getD l default).qs μ).length := by omega
    have hqlt : ((Ls.getD l default).qs μ).getD k 0 <
        2 ^ ((oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd + (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth) := by
      rw [show (oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).pd + (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).capDepth =
        ((osCfgR (μ - minOpenLog) (r - 1)).levels.getD l default).depth by omega,
        List.getD_eq_getElem _ _ hk']
      exact hR.qs_lt hl _ (List.getElem_mem hk')
    obtain ⟨b1, b2⟩ := cap_idx hqlt (by omega)
    obtain ⟨c1, c2, c3⟩ := hR.capv hl k hk
    exact ⟨by rw [hcapG _ (by omega)]; exact c1, by rw [hcapG _ b1]; exact c2, by rw [hflG _ b2]; exact c3⟩

/-- **OsHonestA's `qMem`.** -/
theorem fld_qMem : ∀ b rd, OsMemA rd (osCfgR (μ - minOpenLog) (r - 1)) b (hdOf μ r Ls).own →
    ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    RoundsAt rd (osPtrA (osCfgR (μ - minOpenLog) (r - 1)) b osIxCoefsA *
      gen ^ (2 * (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).foldsOff)) (Ls.getD l default).rounds ∧
    ((oqSA (osCfgR (μ - minOpenLog) (r - 1)) l).final = 1 → WordsAt rd (osHsPtrA (osCfgR (μ - minOpenLog) (r - 1)) b l)
      (if l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel then (hdOf μ r Ls).hsFC else [])) := by
  intro b rd hm l hl
  have hS : HonStatic (hdOf μ r Ls).c := honStatic_all _ _ hR.m11 hR.r4
  obtain ⟨-, -, -, -, hfinal, -⟩ := (hR.lvb hl).qsh
  have hrl : ∀ i < (hdOf μ r Ls).c.levels.length,
      ((hdOf μ r Ls).L i).rounds.length = ((hdOf μ r Ls).c.levels.getD i default).folds := fun i hi ↦ by
    show (Ls.getD i default).rounds.length = _
    rw [LvAt.rounds, roundsSpec_rounds_length, (hR.lvb hi).fold]
    rfl
  obtain ⟨k1, k2⟩ := (hdOf μ r Ls).qMem_at hS hm hR.len hrl hl
  refine ⟨k1, fun hf ↦ ?_⟩
  have hfl : l = (osCfgR (μ - minOpenLog) (r - 1)).yrLevel := by
    rw [oqSA, oq_final, hfinal] at hf
    by_contra hne
    simp [hne] at hf
  have k3 := k2 hfl
  simp only [hfl, ↓reduceIte]
  rw [hfl] at k3
  exact k3

omit hR in
/-- A level's samples from its first word and capacity. -/
theorem sqSample_word (L : LvAt) (logN j : ℕ) :
    sqSample (L.word logN 0) (capOf (L.qS logN)) j = L.word logN j := by
  rcases j with _ | j
  · simp [sqSample]
  · simp [LvAt.word, sqSample]

/-- **OsHonestA's `posW`.** -/
theorem fld_posW : ∀ l < (osCfgR (μ - minOpenLog) (r - 1)).levels.length,
    ∀ j < (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).squeezes, ∀ i < osPerA (osCfgR (μ - minOpenLog) (r - 1)) l,
      (osOwnA (hdOf μ r Ls).own osIxQposA).getD
          ((osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).posOff + j * osPerA (osCfgR (μ - minOpenLog) (r - 1)) l + i) 0 =
        eOfNat (qwPosOf (osLvA (osCfgR (μ - minOpenLog) (r - 1)) l).depth
          (sqSample ((hdOf μ r Ls).D l).w0 ((hdOf μ r Ls).D l).capL j) i) := by
  intro l hl j hj i hi
  have hS : HonStatic (hdOf μ r Ls).c := honStatic_all _ _ hR.m11 hR.r4
  have := (hdOf μ r Ls).posW_at hS hl hj hi
  have ew : ((hdOf μ r Ls).D l).w0 = (Ls.getD l default).word μ 0 := by simp [OsHD.D, OsHD.word]; rfl
  have ec : ((hdOf μ r Ls).D l).capL = capOf ((Ls.getD l default).qS μ) := by simp [OsHD.D, OsHD.capL]; rfl
  rw [ew, ec, sqSample_word]
  exact this

end HonRun

end
end LeanVM.Guest.B1.Whir
