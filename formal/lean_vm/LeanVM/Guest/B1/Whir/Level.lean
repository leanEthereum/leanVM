/-
  LeanVM.Guest.B1.Whir.Level

  A level of `open_stacked`: its start against the Spec's state, its records, its facts and
  callees, and its `level_queries` call opened.
-/

module

public import LeanVM.Guest.B1.Whir.LevelB
public import LeanVM.Guest.B1.Whir.LpSound
import LeanVM.Guest.B1.Whir.LqSound
public import LeanVM.Guest.B1.Whir.DataSpec
public import LeanVM.Guest.B1.Main.Frames
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.B1.Whir.LrpSound
public import LeanVM.Guest.B1.Whir.IsZeroDef
public import LeanVM.Guest.B1.Whir.Commit
public import LeanVM.Guest.B1.Whir.LevelSpec
public import LeanVM.Guest.B1.Whir.Witness
public import LeanVM.Guest.B1.Fs.PlainRoundP
public import LeanVM.Guest.B1.Merkle.Meaning
public import LeanVM.Protocol.OpenDecode
import LeanVM.Guest.B1.Whir.QOpen
import LeanVM.Guest.Value.Bits
import Mathlib.Data.List.GetD
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# A level

`LvIn` is the guest's state at a level's start against the Spec's: the padding run once set, the
claim the guest's plus the deficit `recsDeficit` of the levels so far (each level's query batch
`λ² Σ_k λ^k foldRow(row_k, α)`, which the residual pass adds, scaled by the `α`s drawn after it),
the `α`s stored in `fold_challenges`, the commitments so far and the level's root in
`level_roots`, the glued claims those of the records (`recGlued`).

`osLvQueries_sound`: a level's `level_queries` dispatch, from the positions its decodes wrote and
the level's `α`s at `fold_challenges·g^foldsOff`: the witness's openings (`osLevelW`), one a
sampled query, are at the positions, pass `openOneWithHash` against the level's root and agree
where they meet; query `s`'s fold cell holds its row's fold at the `α`s; at level 0 every row
leads with the zeros `zeros` names; at the final level `final_folds` is called; `λ^n` returned.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Guest.Value LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier

@[expose] public section

variable {C : CallRel} {rd : Reader} {σ : Val} {c : OsCfg}

/-! ## The positions -/

/-- **The decoded positions**: query `k` of the squeezes' samples, its word in the queries' cells
and its windows behind its pointer, `qWins` past it. -/
theorem sq_positions {d cd po S Q : ℕ} {w : ℕ → E} {queries tabs : E} (hP : 1 ≤ 192 / d)
    (hS : S = sqCount (192 / d) Q)
    (hdec : ∀ j < S, MeaningDecodeQueryWindows d cd rd
      [w j, queries * gen ^ (po + j * (192 / d)), tabs] []) :
    ∀ k < Q, LoadHolds rd (queries * gen ^ po) k (eOfNat ((sqPositions d w Q).getD k 0)) ∧
      (sqPositions d w Q).getD k 0 < 2 ^ d ∧
      ∃ bp, LoadHolds rd (queries * gen ^ po) (qWins + k) bp ∧
        FrameRun rd bp (qwN d cd) fun i ↦ gen ^ qwVal d cd ((sqPositions d w Q).getD k 0) i := by
  intro k hk
  set P := 192 / d with hPd
  have hj : k / P < S := by
    rw [hS, sqCount]
    have h1 : (k + P) / P = k / P + 1 := Nat.add_div_right k (by omega)
    have h2 : (k + P) / P ≤ (Q + P - 1) / P := Nat.div_le_div_right (by omega)
    omega
  have hD := hdec (k / P) hj
  simp only [MeaningDecodeQueryWindows] at hD
  obtain ⟨-, hD⟩ := hD
  obtain ⟨hpos, bp, hbp, hfr⟩ := hD (k % P) (Nat.mod_lt _ (by omega))
  have hg : (sqPositions d w Q).getD k 0 = qwPosOf d (w (k / P)) (k % P) := by
    rw [List.getD_eq_getElem _ _ (by simpa [sqPositions] using hk)]
    simp [sqPositions, hPd]
  have hk' : po + k / P * P + k % P = po + k := by
    rw [Nat.add_assoc, Nat.div_add_mod']
  have hk2 : po + k / P * P + (qWins + k % P) = po + (qWins + k) := by omega
  rw [hg]
  refine ⟨?_, Nat.mod_lt _ (by positivity), bp, ?_, hfr⟩
  · rw [loadHolds_mul_gen_pow] at hpos ⊢
    rwa [hk'] at hpos
  · rw [loadHolds_mul_gen_pow] at hbp ⊢
    rwa [hk2] at hbp

/-! ## Records and the deficit -/

/-- What a non-final level glues, for the finish: its `λ`, the folds before its claims, its
message log, its out-of-domain point, its positions and its queries' rows' folds. -/
structure OsRec where
  lam : E
  F : ℕ
  mu : ℕ
  z0 : List E
  qs : List ℕ
  folds : List E

/-- The claims a non-final level glues (`glueLevel`). -/
def recGlued (r : OsRec) : List GluedClaim :=
  [⟨r.lam, r.F, fun x ↦ eqEval r.z0 x⟩,
    ⟨r.lam * r.lam, r.F, inducedWeight r.mu r.qs (powers r.lam r.qs.length)⟩]

/-- A level's batch, `Σ_k λ^k fold_k`, each query's row's fold. -/
def recH (r : OsRec) : E :=
  ∑ k ∈ Finset.range r.qs.length, r.lam ^ k * r.folds.getD k 0

/-- **The deficit**: the Spec's claim less the guest's, each level's batch `λ²·recH` times the
`α`s drawn after it, which the residual pass adds. -/
def recsDeficit (recs : List OsRec) (alphas : List E) : E :=
  (recs.map fun r ↦ r.lam ^ 2 * recH r * (alphas.drop r.F).prod).sum

theorem recsDeficit_append_alphas (recs : List OsRec) (alphas gs : List E)
    (h : ∀ r ∈ recs, r.F ≤ alphas.length) :
    recsDeficit recs (alphas ++ gs) = gs.prod * recsDeficit recs alphas := by
  unfold recsDeficit
  rw [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r hr ↦ ?_)
  rw [List.drop_append_of_le_length (h r hr), List.prod_append]
  ring

theorem recsDeficit_snoc (recs : List OsRec) (r : OsRec) (alphas : List E)
    (h : r.F = alphas.length) :
    recsDeficit (recs ++ [r]) alphas = recsDeficit recs alphas + r.lam ^ 2 * recH r := by
  simp [recsDeficit, h]

/-! ## The batch -/

theorem sumE_eq_sum' (l : List E) : sumE l = l.sum := by
  unfold sumE
  rw [List.sum_eq_foldl]

theorem length_powersFrom (acc lam : E) : ∀ t, (powersFrom acc lam t).length = t
  | 0 => rfl
  | t + 1 => by simp [powersFrom, length_powersFrom _ _ t]

theorem getD_powersFrom (acc lam : E) : ∀ (t k : ℕ), k < t →
    (powersFrom acc lam t).getD k 0 = acc * lam ^ k
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | t + 1, 0, _ => by simp [powersFrom]
  | t + 1, k + 1, h => by
    rw [powersFrom, List.getD_cons_succ, getD_powersFrom _ _ t k (by omega), pow_succ]
    ring

/-- A batch with `powers λ` as `Σ_k λ^k f(k)`. -/
theorem sumE_zipWith_powers {α : Type} [Inhabited α] (f : α → E) (lam : E) :
    ∀ (l : List α) (acc : E),
      sumE (List.zipWith (fun a w ↦ w * f a) l (powersFrom acc lam l.length)) =
        ∑ k ∈ Finset.range l.length, acc * lam ^ k * f (l.getD k default)
  | [], _ => by simp [sumE]
  | a :: l, acc => by
    have ih := sumE_zipWith_powers f lam l (acc * lam)
    have e : ∀ k ∈ Finset.range l.length, acc * lam * lam ^ k * f (l.getD k default) =
        acc * lam ^ (k + 1) * f ((a :: l).getD (k + 1) default) := fun k _ ↦ by
      rw [List.getD_cons_succ, pow_succ]; ring
    rw [sumE_eq_sum'] at ih ⊢
    rw [List.length_cons, show powersFrom acc lam (l.length + 1) =
        acc :: powersFrom (acc * lam) lam l.length from rfl, List.zipWith_cons_cons, List.sum_cons, ih,
      Finset.sum_congr rfl e, Finset.sum_range_succ' _ l.length, List.getD_cons_zero, pow_zero, mul_one,
      add_comm]

/-- **The Spec's batch** as `Σ_k λ^k foldRow(row_k, α)`. -/
theorem levelBatched_eq (index : ℕ) (alphas : List E) (words : List (List K)) (lam : E) (n : ℕ)
    (hl : words.length = n) :
    levelBatched index alphas words lam n =
      ∑ k ∈ Finset.range n, lam ^ k * foldRow (specLanes index (words.getD k [])) alphas := by
  subst hl
  unfold levelBatched powers
  rw [sumE_zipWith_powers (fun row ↦ foldRow (specLanes index row) alphas) lam words 1]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [one_mul]; rfl

/-! ## A level's start -/

/-- The width of level `lvl`'s rows in `K` words. -/
def lvWidth (lvl : ℕ) (lv : OsLv) : ℕ := rowLen (if lvl = 0 then 1 else 0) lv.folds

/-- **A level's start**: the guest's state against the Spec's, the level's commitment carrying
`row` words a leaf: level 0's leaves lead with the zeros `zeros` names, the others are whole. -/
structure LvIn (rd : Reader) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (st : OsSt) (ws : WhirState)
    (recs : List OsRec) (R : List (Digest256 × ℕ × ℕ × ℕ)) (root : Digest256) (row : ℕ) : Prop where
  co : st.co ≤ 4
  pad : PadOk σ st.pad
  mats : MatsOk σ st.mats
  claim : ws.claim = σ (.n st.claim) + recsDeficit recs ws.alphas
  glen : ws.alphas.length = lv.foldsOff
  fch : ∀ j (h : j < ws.alphas.length), LoadHolds rd (σ (.n (osFch c))) j ws.alphas[j]
  rlen : R.length = lvl + 1
  R : R[lvl]? = some (root, lv.depth, lvWidth lvl lv, row)
  rowLe : row ≤ lvWidth lvl lv
  zeros : lvl = 0 → lvWidth lvl lv - row < l0Zeros ∧
    σ (.n (osZeros c)) = gen ^ (lvWidth lvl lv - row)
  whole : lvl ≠ 0 → row = lvWidth lvl lv
  r0 : LoadHolds rd (σ (.n (osRoots c))) (2 * lvl) (digestHalves root).1
  r1 : LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 1) (digestHalves root).2
  glued : ws.glued = recs.flatMap recGlued
  recF : ∀ r ∈ recs, r.F ≤ ws.alphas.length
  rtl : st.rts.length = lvl

/-- **The level's openings lead with its commitment's zeros**: at level 0 the `z` zeros `zeros`
names are the lanes the commitment leaves out, and a deeper level's leaves are whole. -/
theorem LvIn.leaves {lvl row : ℕ} {lv : OsLv} {st : OsSt} {ws : WhirState} {recs : List OsRec}
    {R : List (Digest256 × ℕ × ℕ × ℕ)} {root : Digest256}
    (hin : LvIn rd σ c lvl lv st ws recs R root row) {os : List Opening}
    (hz : lvBase lvl = 1 → ∀ o ∈ os, ∃ z < l0Zeros, σ (.n (osZeros c)) = gen ^ z ∧
      o.leaf.take z = List.replicate z 0) :
    ∀ o ∈ os, o.leaf.take (lvWidth lvl lv - row) = List.replicate (lvWidth lvl lv - row) 0 := by
  intro o ho
  by_cases h0 : lvl = 0
  · obtain ⟨hlt, hzv⟩ := hin.zeros h0
    obtain ⟨z, hz1, hz2, hz3⟩ := hz (by simp [lvBase, h0]) o ho
    have hl : l0Zeros < 2 ^ 64 - 1 := by decide
    obtain rfl : z = lvWidth lvl lv - row :=
      gen_pow_inj (lt_trans hz1 hl) (lt_trans hlt hl) (hz2.symm.trans hzv)
    exact hz3
  · rw [hin.whole h0, Nat.sub_self]
    rfl

/-- A level's `level_rate` values `e` (`osRates`): its row's `g^posOff`, `g^squeezes`,
`g^(n / resBatch)`, `g^(n % resBatch)`. -/
def RtOk (σ : Val) (e : List ℕ) (lv : OsLv) : Prop :=
  ∀ j < 4, σ (.n (e.getD j 0)) = gw ((osRateVals lv).getD j 0)

/-- What the finish rereads of a non-final level's record. -/
structure RecStored (rd : Reader) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) (r : OsRec) : Prop where
  F : r.F = lv.foldsOff + lv.folds
  mu : r.mu = lv.logCols
  qlen : r.qs.length = lv.queries
  lam1 : LoadHolds rd (σ (.n (osOodSc c))) (lvl + 1) r.lam
  z0len : r.z0.length = lv.logCols
  z0 : ReadsAt rd (σ (.n (osOodz c)) * gen ^ ((lvl + 1) * ligColsCap)) r.z0
  beta : LoadHolds rd (σ (.n (osBetas c))) lvl (r.lam ^ 2 * r.lam ^ lv.queries)
  mus : ∃ li, LoadHolds rd (σ (.n (osMus c))) lvl li ∧ (r.lam ≠ 0 → r.lam * li = 1)
  pos : ∀ k < lv.queries, LoadHolds rd (σ (.n (osQpos c))) (lv.posOff + k) (eOfNat (r.qs.getD k 0))
  flen : r.folds.length = lv.queries
  fold : ∀ k < lv.queries, LoadHolds rd (σ (.n (osQpos c))) (qFold + lv.posOff + k) (r.folds.getD k 0)

/-! ## The level's facts and callees -/

/-- The level's `opening_queries` specialization: its entry (its loop and its first position's
function) and its shape against the row, and the row's cap depth in range. -/
def QShapeOk (lvl : ℕ) (lv : OsLv) (loop first : FnId) (sh : OqShape) : Prop :=
  (osOqName lvl lv, loop, first, sh) ∈ openingQueriesLoops ∧
    oqEntry (osOqName lvl lv) = some (osOqName lvl lv, loop, first, sh) ∧
    sh.base = lvBase lvl ∧ sh.folds = lv.folds ∧ sh.pd = lv.depth - lv.capDepth ∧
    2 ≤ lv.capDepth ∧ lv.capDepth ≤ 8 ∧ lv.capDepth ≤ lv.depth

/-- A non-final level's facts: its row against the Spec's level and the next. -/
structure MidFacts (c : OsCfg) (logN lvl : ℕ) (lv : OsLv) (level next : Whir.Level) (lv' : OsLv) :
    Prop where
  nf : lvl ≠ c.yrLevel
  fold : level.fold = lv.folds
  cols : logN - (lv.foldsOff + lv.folds) = lv.logCols
  cols2 : 2 ≤ lv.logCols
  depth : lv.depth = lv.logCols + level.logInvRate
  queries : level.queries = lv.queries
  q0 : 0 < lv.queries
  qu : lv.queries < u128Bound
  P1 : 1 ≤ 192 / lv.depth
  sq : lv.squeezes = sqCount (192 / lv.depth) lv.queries
  pw : digitsVal (osPowDigits (192 / lv.depth)) 1 = 192 / lv.depth
  pwQ : digitsVal (osPowDigits lv.queries) 1 = lv.queries
  posOff : lv.posOff < u128Bound
  sq1 : 1 ≤ lv.squeezes
  sqo : lv.squeezes < ordG
  sq5 : lv.squeezes * 5 < u128Bound
  r3 : 2 * (lv.foldsOff + lv.folds) < u128Bound
  f5 : 2 * lv.folds + 4 < u128Bound
  ood : (lvl + 1) * ligColsCap < u128Bound
  shape : (levelHeight lv.logCols next, 3 * 2 ^ next.fold) = (lv'.depth, lvWidth (lvl + 1) lv')
  off' : lv'.foldsOff = lv.foldsOff + lv.folds
  qsh : ∃ loop first sh, QShapeOk lvl lv loop first sh
  q11 : lv.queries ≤ 2 ^ 11
  it : lv.queries / (1 + lvBase lvl) < 128
  d64 : lv.depth ≤ 64
  folds1 : 1 ≤ lv.folds
  folds7 : lv.folds < 7

/-- A level's queries' callees, by their meanings: the cap's check, the opened positions
(`opening_queries`, its paths those its frames name, under any frame map the calls unfold at) and
the repeats (`level_repeats`). -/
structure QCalls (rd : Reader) (C : CallRel) (lvl : ℕ) (lv : OsLv) : Prop where
  cap : ∀ a r, C (merkleCapName lv.capDepth) a r →
    MeaningVerifyMerkleCap lv.capDepth rd a r
  oq : ∀ (V : FrameMap), UnfoldsV rd C V → ∀ loop first sh, QShapeOk lvl lv loop first sh →
    ∀ args, C (osOqName lvl lv) args [] → args.getD 7 0 = gen ^ (lv.queries - 1) →
      QueryRecsOk rd (args.getD 3 0) lv.queries lv.depth lv.capDepth →
      SplitTabs rd (args.getD 4 0) →
      ∃ N odd, MeaningOpeningQueries sh lv.capDepth lv.queries N odd rd
        (oqsOf sh.oq odd level0RowFns level0RowsFns first loop N rd
          (V (osOqName lvl lv) args []) V) args []
  lrp : ∀ a r, C levelRepeatsName a r → MeaningLevelRepeats lv.queries rd a r

/-- A non-final level's callees, by their meanings. -/
structure MidCalls (rd : Reader) (C : CallRel) (σ : Val) (c : OsCfg) (lvl : ℕ) (lv : OsLv) :
    Prop where
  gc : GcOk C rd σ
  spf : ∀ a r, C (spfName lv.logCols) a r →
    MeaningSqueezePointFrom lv.logCols rd a r
  rate : LvRate σ c lvl lv
  lp : ∀ a r, WinTabs rd (a.getD 3 0) → a.getD 4 0 = gen ^ lv.squeezes → C (osPositionsName lv) a r →
    MeaningLevelPositions lv.squeezes lv.depth lv.capDepth rd a r
  lq : FnIs (osQueriesName c lvl lv) (osParams 6) (osLqBody c lvl lv)
  q : QCalls rd C lvl lv
  iz : ∀ a r, C fn_idx% «is_zero» a r → MeaningIsZero a r
  pr : ∀ a r, C fn_idx% «plain_round» a r → MeaningPlainRound rd a r

theorem lanesOf_base (lvl : ℕ) : lanesOf (if lvl = 0 then 1 else 0) = specLanes lvl := by
  funext row
  by_cases h : lvl = 0 <;> simp [lanesOf, specLanes, h]

theorem oqEntry_shape {name loop first : FnId} {sh : OqShape}
    (h : oqEntry name = some (name, loop, first, sh)) :
    oqShapeOf name = sh ∧ oqLoopOf name = loop ∧ oqFirstOf name = first := by
  simp [oqShapeOf, oqLoopOf, oqFirstOf, h]

/-- A fact of every opening at its position is one of each sampled position and its opening. -/
theorem open_at {os : List Opening} {qs : List ℕ} (hidx : os.map (·.leafIndex) = qs)
    {P : ℕ → Opening → Prop} (h : ∀ o ∈ os, P o.leafIndex o) :
    ∀ k (hk : k < qs.length) (ho : k < os.length), P qs[k] os[k] := by
  intro k hk ho
  have e : qs[k] = os[k].leafIndex := by
    subst hidx
    simp
  rw [e]
  exact h _ (List.getElem_mem _)

/-! ## The level's queries -/

/-- **`level_queries`, unfolded** (`lq_unfold`), the frame's values named: at challenges `alphas`
read at the second argument, the eq table the `opening_queries` call reads holds them. -/
theorem lq_unfold_named {V : FrameMap} (hU : UnfoldsV rd C V) {name : FnId}
    {q base folds leaf d cd mu fin : ℕ} (hf : FnIs name (osParams 6) (lqBody q base folds leaf d cd mu fin))
    (hq1 : q < u128Bound) (hc1 : 2 ^ (cd + 1) < u128Bound) (hfo : 1 ≤ folds) (hfo' : folds < 7)
    (hq : digitsVal (osPowDigits q) 1 = q) {alphas : List E} (hal : alphas.length = folds)
    {args rets : List E} (hc : C name args rets) (hA : ReadsAt rd (args.getD 1 0) alphas) :
    let σ := V name args rets
    ∃ cap flags capL flagsL eqw nG oddG nLast dist rep r0 r1 : E,
      σ (.n (lqCap (eqEnd folds))) = cap ∧
      (lqOqArgsV q base folds cd).map σ =
        [capL, flagsL, eqw, args.getD 3 0, args.getD 5 0, nG, oddG, nLast, args.getD 4 0] ∧
      C (merkleCapName cd) [cap, flags] [r0, r1] ∧
      capL = cap * gen ^ 2 ^ (cd + 1) ∧ flagsL = flags * gen ^ 2 ^ cd ∧
      EqwAt rd eqw alphas ∧ nLast = gen ^ (q - 1) ∧
      dist = (if base = 1 then nG * nG * oddG else nG) ∧ (base ≠ 1 → oddG = 1) ∧
      C (oqName base folds leaf (d - cd)) ((lqOqArgsV q base folds cd).map σ) [] ∧
      gen ^ q = rep * dist ∧
      C levelRepeatsName [args.getD 3 0, rep, gen ^ (q - 1)] [] ∧
      (fin = 1 → C (finalFoldsName mu) [args.getD 3 0, args.getD 2 0, gen ^ q] []) ∧
      rets = [r0, r1, args.getD 0 0 ^ q] := by
  intro σ
  obtain ⟨hp, heq, hcap, hcl, hfl, hlast, hdist, hodd, hoq, hall, hrep, hff, hret⟩ :=
    lq_unfold hU hf hq1 hc1 hfo hfo' hq hc
  have hp' : ∀ i < 6, σ (.n i) = args.getD i 0 := hp
  have hm : (lqOqArgsV q base folds cd).map σ =
      [σ (.n (lqCapL q base folds cd)), σ (.n (lqFlagsL q base folds cd)),
        σ (.n (lqEqw q base folds cd)), args.getD 3 0, args.getD 5 0, σ (.n (lqItersG (eqEnd folds))),
        σ (.n (lqOddG q base folds cd)), σ (.n (lqLast q base folds cd)), args.getD 4 0] := by
    rw [show (lqOqArgsV q base folds cd).map σ =
      [σ (.n (lqCapL q base folds cd)), σ (.n (lqFlagsL q base folds cd)),
        σ (.n (lqEqw q base folds cd)), σ (.n 3), σ (.n 5), σ (.n (lqItersG (eqEnd folds))),
        σ (.n (lqOddG q base folds cd)), σ (.n (lqLast q base folds cd)), σ (.n 4)] from rfl,
      hp' 3 (by decide), hp' 4 (by decide), hp' 5 (by decide)]
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, hm, hcap, hcl, hfl, heq alphas hal hA, hlast, hdist,
    hodd, by rw [hm]; exact hoq, hall, hrep, hff, hret⟩

/-- **A level's queries, opened.** The dispatch into `level_queries` on `osQArgs`, over the split
tables, the positions `qs` the decodes wrote in the queries' cells and the level's `α`s at
`fold_challenges·g^foldsOff`, its root in `level_roots`: the witness's openings (`osLevelW`), one
a sampled query, are at `qs`, pass `openOneWithHash` against the root and agree where they meet;
query `s`'s fold cell holds its row's fold at the `α`s; at level 0 every row leads with the zeros
`zeros` names; at the final level `final_folds` is called on the queries and the polynomial;
`λ^n` is `λ`'s power. -/
theorem osLvQueries_sound {V : FrameMap} (hU : UnfoldsV rd C V) {c : OsCfg} {lvl : ℕ} {lv : OsLv}
    {st : OsSt} (hr : LvRate σ c lvl lv)
    (hlq : FnIs (osQueriesName c lvl lv) (osParams 6) (osLqBody c lvl lv))
    {loop first : FnId} {sh : OqShape} (hsh : QShapeOk lvl lv loop first sh) (hcal : QCalls rd C lvl lv)
    (hqu : lv.queries < u128Bound) (hpwQ : digitsVal (osPowDigits lv.queries) 1 = lv.queries)
    (hq11 : lv.queries ≤ 2 ^ 11)
    (hit : lv.queries / (1 + lvBase lvl) < 128) (hd64 : lv.depth ≤ 64)
    (hf1 : 1 ≤ lv.folds) (hf7 : lv.folds < 7) (hm : MatsOk σ st.mats) (hf : lv.foldsOff < u128Bound)
    (hlp : σ (.n st.lp) = σ (.n (osQpos c)) * gen ^ lv.posOff)
    {alphas : List E} (hal : alphas.length = lv.folds)
    (hA : ReadsAt rd (σ (.n (osFch c)) * gen ^ lv.foldsOff) alphas) {root : Digest256}
    (hr0 : LoadHolds rd (σ (.n (osRoots c))) (2 * lvl) (digestHalves root).1)
    (hr1 : LoadHolds rd (σ (.n (osRoots c))) (2 * lvl + 1) (digestHalves root).2)
    (hst : SplitTabs rd (σ (.n osTabs))) (qs : List ℕ) (hqs : qs.length = lv.queries)
    (hpos : ∀ k < lv.queries,
      LoadHolds rd (σ (.n (osQpos c)) * gen ^ lv.posOff) k (eOfNat (qs.getD k 0)) ∧
      qs.getD k 0 < 2 ^ lv.depth ∧
      ∃ bp, LoadHolds rd (σ (.n (osQpos c)) * gen ^ lv.posOff) (qWins + k) bp ∧
        FrameRun rd bp (qwN lv.depth lv.capDepth) fun i ↦
          gen ^ qwVal lv.depth lv.capDepth (qs.getD k 0) i)
    (hok : AllOk C rd σ (osQueries c lvl lv st).1) :
    let A := osQArgs σ c lvl lv st
    let os := osLevelW rd V c lvl lv A ((osQCallOf c lvl lv st).2.map σ)
    (osQCallOf c lvl lv st).1.map σ = A ∧
      os.map (·.leafIndex) = qs ∧
      (∀ o ∈ os, Id.run (Compile.openOneWithHash (m := Id) keccak256 root lv.depth (lvWidth lvl lv)
        o.leafIndex o) = true) ∧
      PhaseAgrees keccak256 os ∧
      (∀ s < lv.queries, LoadHolds rd (σ (.n (osQpos c)) * gen ^ lv.posOff) (qFold + s)
        (foldRow (specLanes lvl ((os.map (·.leaf)).getD s [])) alphas)) ∧
      (lvBase lvl = 1 → ∀ o ∈ os, ∃ z < l0Zeros, σ (.n (osZeros c)) = gen ^ z ∧
        o.leaf.take z = List.replicate z 0) ∧
      (lvl = c.yrLevel → C (finalFoldsName lv.logCols)
        [σ (.n (osQpos c)) * gen ^ lv.posOff, A.getD 2 0, gen ^ lv.queries] []) ∧
      σ (.n (osQueries c lvl lv st).2.lamPow) = A.getD 0 0 ^ lv.queries ∧
      MatsOk σ (osQueries c lvl lv st).2.mats ∧
      (osQueries c lvl lv st).2 = { st with
        k := (osQueries c lvl lv st).2.k
        mats := (osQueries c lvl lv st).2.mats
        lamPow := (osQueries c lvl lv st).2.lamPow } := by
  intro A os
  obtain ⟨-, hent, hbase, hsf, hspd, hcd2, hcd8, hcdd⟩ := id hsh
  have hpdd : sh.pd + lv.capDepth = lv.depth := by rw [hspd]; omega
  obtain ⟨hshape, hloop, hfirst⟩ := oqEntry_shape hent
  obtain ⟨ha, hC, ⟨r0, r1, hR, l0, l1⟩, hm', hst'⟩ := osQueries_sound hr hm hf hlp hok
  have hA3 : A.getD 3 0 = σ (.n (osQpos c)) * gen ^ lv.posOff := rfl
  have hA4 : A.getD 4 0 = σ (.n (osZeros c)) := rfl
  have hA5 : A.getD 5 0 = σ (.n osTabs) := rfl
  have hA1 : ReadsAt rd (A.getD 1 0) alphas := hA
  have hc1 : 2 ^ (lv.capDepth + 1) < u128Bound :=
    lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega : lv.capDepth + 1 ≤ 9)) (by decide)
  simp only [osLqBody] at hlq
  set R := (osQCallOf c lvl lv st).2.map σ with hRd
  set Vq := V (osQueriesName c lvl lv) A R with hVq
  obtain ⟨cap, flags, capL, flagsL, eqw, nG, oddG, nLast, dist, rep, r0', r1', hcapv, hargs, hcapC,
    hcl, hfl, heqw, hlast, hdist, hodd, hoq, hall, hrep, hff, hret⟩ :=
    lq_unfold_named hU hlq hqu hc1 hf1 hf7 hpwQ hal hC hA1
  have hret' := hR.symm.trans hret
  simp only [List.cons.injEq, and_true] at hret'
  obtain ⟨e0, e1, e2⟩ := hret'
  have hroot : (r0', r1') = digestHalves root := by
    rw [← e0, ← e1, loadHolds_unique l0 hr0, loadHolds_unique l1 hr1]
  -- the opened positions
  have hb1 : lvBase lvl ≤ 1 := by unfold lvBase; split_ifs <;> omega
  have hq64 : ∀ q ∈ qs, q < 2 ^ 64 := fun q hq ↦ by
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have := (hpos k (by omega)).2.1
    rw [List.getD_eq_getElem _ _ hk] at this
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hd64)
  set A' := osOqArgs Vq lv (lvBase lvl) with hA'
  have hA'e : A' = [capL, flagsL, eqw, A.getD 3 0, A.getD 5 0, nG, oddG, nLast, A.getD 4 0] := hargs
  obtain ⟨N, odd, hmq⟩ := hcal.oq V hU loop first sh hsh A' hoq (by rw [hA'e]; exact hlast)
    (fun j hj bp hbp ↦ by
      rw [hA'e] at hbp ⊢
      obtain ⟨h1, hlt, bp', hbp', hfr⟩ := hpos j hj
      refine ⟨_, hlt, h1, ?_⟩
      rw [loadHolds_unique hbp hbp']
      exact hfr) (by rw [hA'e, hA5]; exact hst)
  set ws := oqsOf sh.oq odd level0RowFns level0RowsFns first loop N rd
    (V (osOqName lvl lv) A' []) V with hws
  have hm2 : MeaningOpeningQueries sh lv.capDepth lv.queries N odd rd ws
      [capL, flagsL, eqw, A.getD 3 0, A.getD 5 0, nG, oddG, nLast, A.getD 4 0] [] := by
    rw [← hA'e]; exact hmq
  have hcapM := hcal.cap _ _ hcapC
  obtain ⟨-, hnG, -, hoddG, hoddle, hwl, -⟩ := id hm2
  rw [hbase] at hoddG hoddle hwl
  have hle := opened_le hm2 hcl hfl hcapM hroot hcd2 (by omega)
  -- the witness's counts are the opened positions'
  have hodd' : min (gLog7 oddG) (lvBase lvl) = odd := by
    by_cases h1 : lvBase lvl = 1
    · rw [hoddG h1, gLog7_gen_pow (by omega), Nat.min_eq_left hoddle]
    · have h0 : lvBase lvl = 0 := by omega
      rw [h0] at hoddle ⊢
      omega
  have hN' : min (gLog7 nG) ((lv.queries - odd) / (1 + lvBase lvl)) = N := by
    have hNle : N ≤ (lv.queries - odd) / (1 + lvBase lvl) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      unfold oqCount at hwl
      split_ifs at hwl with h1
      · rw [h1]; omega
      · have : lvBase lvl = 0 := by omega
        rw [this]; omega
    have hN128 : N < 128 :=
      lt_of_le_of_lt (le_trans hNle (Nat.div_le_div_right (Nat.sub_le _ _))) hit
    rw [hnG, gLog7_gen_pow hN128, Nat.min_eq_left hNle]
  have hW : osOpenedW rd V lvl lv Vq = ws := by
    unfold osOpenedW
    simp only [← hA', hA'e, List.getD_cons_succ, List.getD_cons_zero, hshape, hloop, hfirst, hodd',
      hN', hws]
  -- the distinct positions' count
  have hD : dist = gen ^ ws.length := by
    rw [hdist, hwl, hnG]
    unfold oqCount
    split_ifs with h1
    · rw [hoddG h1, ← pow_add, ← pow_add]
      congr 1
      omega
    · rfl
  rw [hD] at hall
  obtain ⟨hidx, hop, hag, hfold, hz⟩ :=
    queries_open hm2 hcl hfl hcapM hroot hcd2 (by omega)
      (lt_of_le_of_lt hq11 (by decide)) hall (hcal.lrp _ _ hrep) qs hqs hq64
      (fun s hs ↦ (hpos s hs).1) (by rw [hal, hsf]) heqw
  have hLW : os = (List.range lv.queries).map fun s ↦
      toOpening rd cap lv.capDepth (sh.pd + lv.capDepth)
        (osOpenedAt ws (osQPos rd (A.getD 3 0) s)) := by
    show osLevelW rd V c lvl lv A R = _
    unfold osLevelW
    simp only [← hVq, hW, hpdd, ← hcapv]
    rfl
  rw [hLW]
  refine ⟨ha, hidx, fun o ho ↦ ?_, hag, fun s hs ↦ ?_, fun hb ↦ ?_, fun hfin ↦ ?_, ?_, hm', hst'⟩
  · have := (hop o ho).2
    rw [hbase, hsf, hpdd] at this
    exact this
  · have := hfold s hs
    rw [hbase, lanesOf_base] at this
    exact this
  · have := hz (by rw [hbase]; exact hb)
    rw [hA4] at this
    exact this
  · have h := hff (ite_eq_left hfin)
    rw [ite_eq_left hfin] at h
    exact h
  · rw [← e2]

end
end LeanVM.Guest.B1.Whir
