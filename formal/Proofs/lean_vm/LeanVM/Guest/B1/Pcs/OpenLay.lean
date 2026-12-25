/-
  LeanVM.Guest.B1.Pcs.OpenLay

  `pcs_open`'s ten callees on an accepted opening: the words each reads of its caller, and each
  complete with a demand by a tree of the callees' predicate.
-/

module

public import LeanVM.Guest.B1.Pcs.OpenKids
public import LeanVM.Guest.B1.Pcs.OpenLoop0
public import LeanVM.Guest.B1.Pcs.OpenNode
public import LeanVM.Guest.B1.Pcs.ShapePlaced
public import LeanVM.Guest.B1.Pcs.GluedAt
public import LeanVM.Guest.B1.Pcs.QueriesPlacedDefs
public import LeanVM.Guest.B1.Pcs.LevelBuf
public import LeanVM.Guest.B1.VerifySub.DeployedRuns

/-!
# `pcs_open`'s callees on an accepted opening

`pcs_open` allocates seven buffers and makes ten calls. Here are the words of an accepted opening
(`OpenDat`), where the function's words lie (`OpenAdr`), what the honest words satisfy
(`OpenDat.Facts`), the layout each callee reads, and the ten callees as `KidO`s, complete with a
demand by trees of `OpenKidT`.

* `OpenDat`, `OpenAdr`: the honest words and the addresses.
* `OpenDat.Facts`: the slices of the buffers' words that the callees read, and the callees' side
  conditions.
* `linShape`, `linLevel0`, `linLoop0`, `linFinal`, `linPlus`, `linLoop1`, `linEq0` to `linEq3`: the
  callees' layouts. The final level and the second loop read the levels' addresses from the
  layouts the levels returned, by position.
* `kidsO`, **`kidsO_dem`**: the ten callees, complete (`KidsDemO`) within the bounds of
  `openShp`'s kids.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.B1
open LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Guest.Budget LeanVM.Guest.Count
open LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.VerifySub (ptr ptr_add eqPrefixW)
open LeanPcs

@[expose] public noncomputable section

variable {cert : FnId → V → ℕ}

/-! ## The words and the addresses -/

/-- The words `ys` sit in `W` from the offset `k` (the form `readsAt_sub` takes). -/
abbrev SubAt (W : List E) (k : ℕ) (ys : List E) : Prop :=
  ∀ j (hj : j < ys.length), W[k + j]? = some ys[j]

/-- The stream's cursor at level `k` of an opening of `2^n` words. -/
abbrev openCur (n k : ℕ) : ℕ := ((List.range' 0 k).map (levelWordsLen n)).sum

/-- **The honest words of an accepted opening**: level `0`, the levels after it before the final
one, the final level, the claim's point, the out-of-domain point, the batching challenge, the
seeds of the second and fourth eq chains, and the words of the buffers `shape`, `stream`, `pt`,
`acc` and `eqc`. -/
structure OpenDat where
  H0 : LevelHonest
  Hs : List LevelHonest
  F : FinalHonest
  point : List E
  oodp : List E
  eps : E
  r0 : E
  r2 : E
  shape : List E
  stream : List E
  pt : List E
  acc : List E
  eqc : List E

/-- **Where `pcs_open`'s words lie**: the tables, the claim's record, its point and the
out-of-domain point in the caller's memory, the first buffer, and the run of the seed's second
permutation in the frame. -/
structure OpenAdr where
  sqE : ℕ
  crecE : ℕ
  pointE : ℕ
  oodpE : ℕ
  b : ℕ
  fsE : ℕ

namespace OpenAdr

variable (A : OpenAdr)

/-- The buffer `stream`. -/
def streamE : ℕ := A.b + (pcsHead + pcsLs * pcsMaxLevels)
/-- The buffer `pt`. -/
def ptE : ℕ := A.streamE + pcsStreamCap
/-- The buffer `pt1`. -/
def pt1E : ℕ := A.ptE + pcsMaxVars
/-- The buffer `chain`. -/
def chainE : ℕ := A.pt1E + pcsMaxVars
/-- The buffer `acc`. -/
def accE : ℕ := A.chainE + pcsLv * (pcsMaxLevels + 1)
/-- The buffer `eqc`. -/
def eqcE : ℕ := A.accE + 2 * pcsMaxLevels
/-- The levels' shape records. -/
def levelsE : ℕ := A.b + pcsHead

end OpenAdr

/-- The sizes of `pcs_open`'s seven buffers. -/
def openSizes : List ℕ :=
  [pcsHead + pcsLs * pcsMaxLevels, pcsStreamCap, pcsMaxVars, pcsMaxVars,
    pcsLv * (pcsMaxLevels + 1), 2 * pcsMaxLevels, 4 * (pcsMaxVars + 1)]

theorem bases_openSizes (A : OpenAdr) :
    bases A.b openSizes = [A.b, A.streamE, A.ptE, A.pt1E, A.chainE, A.accE, A.eqcE] := rfl

namespace OpenDat

variable (D : OpenDat)

/-- The levels before the final one. -/
abbrev levels : List LevelHonest := D.H0 :: D.Hs

/-- The buffer `pt1`'s words. -/
abbrev pt1 : List E := D.pt.map (1 + ·)

/-- The levels' openings in order, the final level's last. -/
abbrev ops : List (List LeanPcs.Opening) := D.levels.map (·.openings) ++ [D.F.openings]

/-- The closing point's coordinates after level `k`'s folds. -/
abbrev xAt (k : ℕ) : List E := D.pt.drop (pcsFold0 + pcsFold * k)

/-- The last level before the final one. -/
abbrev lastH : LevelHonest := D.levels[D.Hs.length]'(Nat.lt_succ_self _)

/-- **What the honest words satisfy**, for `2^n` words: the buffers' lengths, the shape record,
the slices of the stream and of the closing point each level reads, what `pcs_glued` asks at each
level, the running claims of `acc`, the four eq chains, the final level's start, and the
terminal's equation. -/
structure Facts (n : ℕ) : Prop where
  count : D.Hs.length + 2 = levelCount n
  shape_len : D.shape.length = pcsHead + pcsLs * pcsMaxLevels
  stream_len : D.stream.length = pcsStreamCap
  pt_len : D.pt.length = n
  acc_len : D.acc.length = 2 * (D.Hs.length + 2)
  eqc_len : D.eqc.length = 4 * (pcsMaxVars + 1)
  point_len : D.point.length = n
  oodp_len : D.oodp.length = n
  shape_at : ∀ (rd : Reader) (p : E), ReadsAt rd p D.shape → ShapeAt rd p n
  sh_mid : D.shape.getD shMid 0 = gen ^ (levelCount n - 2)
  sh_yr : D.shape.getD shYr 0 = gen ^ (residualVars n - 1)
  sh_rest : D.shape.getD shRest 0 = gen ^ (n - pcsFold0)
  ls_q : ∀ i < levelCount n, SubAt D.shape (pcsHead + pcsLs * i + lsQ) [gen ^ levelQueries n i]
  ls_sqz : ∀ i < levelCount n, SubAt D.shape (pcsHead + pcsLs * i + lsSqz)
    [gen ^ (levelSqueezes n i - 2), gen ^ levelFoldGrind n i, gen ^ levelPair n i,
      gen ^ (levelCapDepth n i - pcsCapMin), gen ^ (levelWindows n i - 1)]
  ls_mu : ∀ i, i + 1 < levelCount n → SubAt D.shape (pcsHead + pcsLs * i + lsMusel)
    [gen ^ (levelVars n i - pcsMuMin), gen ^ levelVars n i]
  ls_qb : ∀ i, i + 1 < levelCount n → SubAt D.shape (pcsHead + pcsLs * i + lsQb)
    [gen ^ (levelQueries n i / pcsResBatch), gen ^ (levelQueries n i % pcsResBatch)]
  cur_level : ∀ k (hk : k < D.levels.length), SubAt D.stream (openCur n k) (D.levels[k].words n k)
  cur_final : SubAt D.stream (openCur n D.levels.length) (D.F.words n)
  pt_level0 : SubAt D.pt 0 D.H0.alphas
  pt_level : ∀ k (hk : k < D.levels.length), 0 < k →
    SubAt D.pt (1 + pcsFold * k) D.levels[k].alphas
  pt_final : SubAt D.pt (1 + pcsFold * D.levels.length) (D.F.alphas ++ D.F.tail)
  ok : ∀ k (hk : k < D.levels.length), D.levels[k].Ok n k
  x_len : ∀ k, k < D.levels.length → (D.xAt k).length = levelVars n k
  g_li : ∀ k (hk : k < D.levels.length), (D.levels[k].data n k).lam ≠ 0 →
    D.levels[k].lamInv (levelVars n k) (levelSqueezes n k) = (D.levels[k].data n k).lam⁻¹
  g_ql : ∀ k (hk : k < D.levels.length), (D.levels[k].data n k).queries.length = levelQueries n k
  g_zl : ∀ k (hk : k < D.levels.length), (D.levels[k].data n k).oodPoint.length = levelVars n k
  g_fl : ∀ k (hk : k < D.levels.length),
    ((D.levels[k].data n k).folds k).length = (D.levels[k].data n k).queries.length
  g_fo : ∀ k (hk : k < D.levels.length), ∃ fo : E → E, ∀ j < levelQueries n k,
    ((D.levels[k].data n k).folds k).getD j 0 =
      fo (eOfNat ((D.levels[k].data n k).queries.getD j 0))
  g_q : ∀ k (hk : k < D.levels.length) (wins : List E),
    wins.length = levelSqueezes n k * (192 / levelDepth n k) →
    SubAt (levelQueriesW (levelPosW D.levels[k] n k) wins D.levels[k].marks
      (D.levels[k].folds k)) 0 ((D.levels[k].data n k).queries.map eOfNat)
  g_f : ∀ k (hk : k < D.levels.length) (wins : List E),
    wins.length = levelSqueezes n k * (192 / levelDepth n k) →
    SubAt (levelQueriesW (levelPosW D.levels[k] n k) wins D.levels[k].marks
      (D.levels[k].folds k)) qFold ((D.levels[k].data n k).folds k)
  acc_step : ∀ k (hk : k < D.levels.length),
    D.acc.getD (2 * k + 2) 0 = D.acc.getD (2 * k) 0 +
        (D.levels[k].data n k).lam * eqEval (D.levels[k].data n k).oodPoint (D.xAt k) +
        (D.levels[k].data n k).lam * (D.levels[k].data n k).lam *
          inducedWeight (levelVars n k) (D.levels[k].data n k).queries
            (powers (D.levels[k].data n k).lam (D.levels[k].data n k).queries.length) (D.xAt k) ∧
      D.acc.getD (2 * k + 3) 0 = D.acc.getD (2 * k + 1) 0 +
        (D.levels[k].data n k).lam * (D.levels[k].data n k).lam *
          (D.levels[k].data n k).batched k * (D.xAt k).prod
  acc0 : D.acc.getD 0 0 = 0
  acc1 : D.acc.getD 1 0 = D.F.claimF
  eq0 : SubAt D.eqc 0 (eqPrefixW 1 (D.point.take (n - pcsFold0)) (D.pt1.drop pcsFold0))
  eq1 : SubAt D.eqc (pcsMaxVars + 1)
    (eqPrefixW D.r0 (D.point.drop (n - pcsFold0)) (D.pt1.take pcsFold0))
  eq2 : SubAt D.eqc (2 * (pcsMaxVars + 1))
    (eqPrefixW D.eps (D.oodp.take (n - pcsFold0)) (D.pt1.drop pcsFold0))
  eq3 : SubAt D.eqc (3 * (pcsMaxVars + 1))
    (eqPrefixW D.r2 (D.oodp.drop (n - pcsFold0)) (D.pt1.take pcsFold0))
  eq_r0 : D.eqc.getD (n - pcsFold0) 0 = D.r0
  eq_r2 : D.eqc.getD (2 * (pcsMaxVars + 1) + (n - pcsFold0)) 0 = D.r2
  fin_S : D.F.S = D.lastH.S6 (levelVars n D.Hs.length) (levelSqueezes n D.Hs.length)
  fin_claim : D.F.claim = D.lastH.claim1 +
    D.lastH.lam (levelVars n D.Hs.length) (levelSqueezes n D.Hs.length) * D.lastH.y0
  fin_root : rootScalars D.F.root = (D.lastH.x0, D.lastH.x1)
  terminal : (D.acc.getD (2 * D.levels.length) 0 + D.eqc.getD (pcsMaxVars + 1 + pcsFold0) 0 +
      D.eqc.getD (3 * (pcsMaxVars + 1) + pcsFold0) 0) * multilinearEval D.F.fold D.F.tail =
    D.acc.getD (2 * D.levels.length + 1) 0

/-! ## The callees' layouts -/

variable (A : OpenAdr) (n : ℕ)

/-- Level `0`'s start: the seed's sponge, the stream, the claim and the root's two scalars. -/
def start0 : List E :=
  [ptr A.fsE, ptr A.streamE, D.H0.claim, (rootScalars D.H0.root).1, (rootScalars D.H0.root).2]

/-- What `pcs_shape` reads: the shape record's buffer. -/
def linShape : Layout := [(A.b, D.shape)]

/-- What level `0` reads, apart from its demand. -/
def linLevel0 : Layout :=
  [(A.sqE, expTabAllWords), (A.chainE + pcsLv * 0, D.start0 A),
    (A.levelsE + lsQ, [gen ^ levelQueries n 0]),
    (A.levelsE + lsSqz, [gen ^ (levelSqueezes n 0 - 2), gen ^ levelFoldGrind n 0,
      gen ^ levelPair n 0, gen ^ (levelCapDepth n 0 - pcsCapMin), gen ^ (levelWindows n 0 - 1)]),
    (A.levelsE + lsMusel, [gen ^ (levelVars n 0 - pcsMuMin), gen ^ levelVars n 0]),
    (A.fsE, cellsList D.H0.S), (A.streamE, D.H0.words n 0), (A.ptE, D.H0.alphas)]

/-- What the first loop reads, level `0` entered at `p0`. -/
def linLoop0 (cert : FnId → V → ℕ) (p0 : ℕ) : Layout :=
  (A.sqE, expTabAllWords) ::
    (levelsFix n A.levelsE A.ptE 1 (A.streamE + levelWordsLen n 0) D.Hs ++
      levelNext cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE p0)

/-- The address of level `k`'s out-of-domain point, in the levels' returned layouts `Lo`. -/
def oodAt (Lo : Layout) (k : ℕ) : ℕ := (Lo.getD (3 * k) (0, [])).1

/-- The address of level `k`'s query records. -/
def qAt (Lo : Layout) (k : ℕ) : ℕ := (Lo.getD (3 * k + 1) (0, [])).1

/-- The address of the run of level `k`'s last permutation. -/
def fsAt (Lo : Layout) (k : ℕ) : ℕ := (Lo.getD (3 * k + 2) (0, [])).1

/-- What the final level reads, the levels' returned layouts being `Lo`. -/
def linFinal (Lo : Layout) : Layout :=
  [(A.sqE, expTabAllWords),
    (A.chainE + pcsLv * (levelCount n - 1), [ptr (fsAt Lo D.Hs.length),
      ptr (A.streamE + openCur n (levelCount n - 1)), D.F.claim, (rootScalars D.F.root).1,
      (rootScalars D.F.root).2]),
    (fsAt Lo D.Hs.length, cellsList D.F.S),
    (A.levelsE + pcsLs * (levelCount n - 1) + lsQ, [gen ^ levelQueries n (levelCount n - 1)]),
    (A.levelsE + pcsLs * (levelCount n - 1) + lsSqz,
      [gen ^ (levelSqueezes n (levelCount n - 1) - 2), gen ^ levelFoldGrind n (levelCount n - 1),
        gen ^ levelPair n (levelCount n - 1),
        gen ^ (levelCapDepth n (levelCount n - 1) - pcsCapMin),
        gen ^ (levelWindows n (levelCount n - 1) - 1)]),
    (A.streamE + openCur n (levelCount n - 1), D.F.words n),
    (A.ptE + (1 + pcsFold * (levelCount n - 1)), D.F.alphas ++ D.F.tail)]

/-- What `plus_one_run` reads and writes. -/
def linPlus : Layout := [(A.ptE, D.pt), (A.pt1E, D.pt1)]

/-- What `pcs_glued` reads at level `k`, the level `H`, the levels' returned layouts being `Lo`. -/
def linGlued (Lo : Layout) (H : LevelHonest) (k : ℕ) : Layout :=
  [(A.chainE + pcsLv * k + lvQueries, [ptr (qAt Lo k), (H.data n k).lam,
      H.lamInv (levelVars n k) (levelSqueezes n k),
      (H.data n k).lam * (H.data n k).lam * (H.data n k).lam ^ (H.data n k).queries.length,
      ptr (oodAt Lo k)]),
    (A.levelsE + pcsLs * k + lsQb,
      [gen ^ (levelQueries n k / pcsResBatch), gen ^ (levelQueries n k % pcsResBatch)]),
    (A.levelsE + pcsLs * k + lsMusel, [gen ^ (levelVars n k - pcsMuMin), gen ^ levelVars n k]),
    (qAt Lo k, (H.data n k).queries.map eOfNat), (qAt Lo k + qFold, (H.data n k).folds k),
    (oodAt Lo k, (H.data n k).oodPoint),
    (A.ptE + (pcsFold0 + pcsFold * k), D.xAt k),
    (A.pt1E + (pcsFold0 + pcsFold * k), (D.xAt k).map (1 + ·)),
    (A.accE + 2 * k, [D.acc.getD (2 * k) 0, D.acc.getD (2 * k + 1) 0, D.acc.getD (2 * k + 2) 0,
      D.acc.getD (2 * k + 3) 0])]

/-- What the second loop reads: every level's `pcs_glued`'s words. -/
def linLoop1 (Lo : Layout) : Layout :=
  D.levels.zipIdx.flatMap fun p ↦ D.linGlued A n Lo p.1 p.2

/-- What the claim's point's first eq chain reads and writes. -/
def linEq0 : Layout :=
  [(A.eqcE, eqPrefixW 1 (D.point.take (n - pcsFold0)) (D.pt1.drop pcsFold0)),
    (A.pointE, D.point), (A.pt1E, D.pt1)]

/-- The claim's point's second eq chain's. -/
def linEq1 : Layout :=
  [(A.eqcE + (pcsMaxVars + 1), eqPrefixW D.r0 (D.point.drop (n - pcsFold0)) (D.pt1.take pcsFold0)),
    (A.pointE, D.point), (A.pt1E, D.pt1)]

/-- The out-of-domain point's first eq chain's. -/
def linEq2 : Layout :=
  [(A.eqcE + 2 * (pcsMaxVars + 1),
      eqPrefixW D.eps (D.oodp.take (n - pcsFold0)) (D.pt1.drop pcsFold0)),
    (A.oodpE, D.oodp), (A.pt1E, D.pt1)]

/-- The out-of-domain point's second eq chain's. -/
def linEq3 : Layout :=
  [(A.eqcE + 3 * (pcsMaxVars + 1),
      eqPrefixW D.r2 (D.oodp.drop (n - pcsFold0)) (D.pt1.take pcsFold0)),
    (A.oodpE, D.oodp), (A.pt1E, D.pt1)]

/-! ## The callees -/

/-- **`pcs_open`'s ten callees**, in call order: the shape record, level `0` (its demand its glue
cells and the next start), the first loop (entered when a level lies between the first and the
final one, reading level `0`'s frame pointer), the final level and the second loop (reading the
levels' addresses from the layouts returned before them), `plus_one_run`, and the four eq
chains. -/
def kidsO (cert : FnId → V → ℕ) : List KidO :=
  [⟨shapeFns.getD (n - pcsMinVars) 0, true, fun _ ↦ [ptr A.b], fun _ _ _ ↦ D.linShape A,
      fun _ ↦ KidOut [0] 0⟩,
    ⟨levelFn 0, true,
      fun _ ↦ [ptr (A.chainE + pcsLv * 0), ptr A.levelsE, ptr A.ptE, ptr A.sqE * gen ^ winTabAt],
      fun _ _ _ ↦ D.linLevel0 A n,
      fun ps ↦ LevelDemOut cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE (ps.getLastD 0)⟩,
    ⟨fn_idx% «pcs_open_loop0», !D.Hs.isEmpty,
      fun _ ↦ loop0Args n A.chainE A.levelsE A.ptE A.sqE 1,
      fun ps _ _ ↦ D.linLoop0 A n cert (ps.getD 1 0),
      fun _ ↦ Loop0Out cert n A.chainE 1 (A.streamE + levelWordsLen n 0) D.Hs 0⟩,
    ⟨fn_idx% «pcs_final», true,
      fun _ ↦ [ptr (A.chainE + pcsLv * (levelCount n - 1)),
        ptr (A.levelsE + pcsLs * (levelCount n - 1)),
        ptr (A.ptE + (1 + pcsFold * (levelCount n - 1))), ptr A.sqE * gen ^ winTabAt,
        gen ^ (residualVars n - 1)],
      fun _ os _ ↦ D.linFinal A n (os.flatMap (·.2)),
      fun _ ↦ KidOut [D.F.claimF, multilinearEval D.F.fold D.F.tail] 0⟩,
    ⟨plusOneArms.getD (n - pcsMinVars) 0, true, fun _ ↦ [ptr A.pt1E, ptr A.ptE],
      fun _ _ _ ↦ D.linPlus A, fun _ ↦ KidOut [0] 0⟩,
    ⟨fn_idx% «pcs_open_loop1», true,
      fun _ ↦ loop1Args n A.chainE A.levelsE A.ptE A.pt1E A.accE 0,
      fun _ os _ ↦ D.linLoop1 A n (os.flatMap (·.2)), fun _ ↦ KidOut [] 0⟩,
    ⟨fn_idx% «eq_prefix_chain», true,
      fun _ ↦ [ptr A.eqcE, 1, ptr A.pointE, ptr (A.pt1E + pcsFold0), gen ^ (n - pcsFold0)],
      fun _ _ _ ↦ D.linEq0 A n, fun _ ↦ KidOut [] 0⟩,
    ⟨fn_idx% «eq_prefix_chain», true,
      fun _ ↦ [ptr (A.eqcE + (pcsMaxVars + 1)), D.r0, ptr (A.pointE + (n - pcsFold0)),
        ptr A.pt1E, gen ^ pcsFold0],
      fun _ _ _ ↦ D.linEq1 A n, fun _ ↦ KidOut [] 0⟩,
    ⟨fn_idx% «eq_prefix_chain», true,
      fun _ ↦ [ptr (A.eqcE + 2 * (pcsMaxVars + 1)), D.eps, ptr A.oodpE,
        ptr (A.pt1E + pcsFold0), gen ^ (n - pcsFold0)],
      fun _ _ _ ↦ D.linEq2 A n, fun _ ↦ KidOut [] 0⟩,
    ⟨fn_idx% «eq_prefix_chain», true,
      fun _ ↦ [ptr (A.eqcE + 3 * (pcsMaxVars + 1)), D.r2, ptr (A.oodpE + (n - pcsFold0)),
        ptr A.pt1E, gen ^ pcsFold0],
      fun _ _ _ ↦ D.linEq3 A n, fun _ ↦ KidOut [] 0⟩]

end OpenDat

/-! ## Helpers -/

/-- `CompleteAtDem` with its results described otherwise. -/
theorem CompleteAtDem.mapOut {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {f : FnId}
    {Lin : ℕ → Layout} {args : List E} {Out Out' : ℕ → List E → Layout → Layout → Prop}
    {T : Reader → Tree → Prop} {B : ℕ} (h : CompleteAtDem fs cert κ f Lin args Out T B)
    (hO : ∀ fp rets Lout Ldem, Out fp rets Lout Ldem → Out' fp rets Lout Ldem) :
    CompleteAtDem fs cert κ f Lin args Out' T B := fun fp ↦
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, Ldem, hn, hO fp rets Lout Ldem ho, hw, hd, hr⟩

/-- A run of a memory's words from an offset, as a list's drop. -/
theorem readsAt_ptr_drop {rd : Reader} {a : ℕ} {xs : List E} (h : ReadsAt rd (ptr a) xs)
    (k : ℕ) : ReadsAt rd (ptr (a + k)) (xs.drop k) :=
  readsAt_sub h fun j hj ↦ by
    rw [List.getElem_drop, List.getElem?_eq_getElem]

/-- A run of a memory's first words. -/
theorem readsAt_ptr_take {rd : Reader} {a : ℕ} {xs : List E} (h : ReadsAt rd (ptr a) xs)
    (k : ℕ) : ReadsAt rd (ptr a) (xs.take k) :=
  readsAt_sub (k := 0) h fun j hj ↦ by
    rw [List.getElem_take, Nat.zero_add, List.getElem?_eq_getElem]

/-- **One of the four eq chains, placed**: on a layout holding the chain's cells at `b`, the
point `p` at `pE` and the closing point's `1 +` at `qE`, over the `m` coordinates `as` of `p` from
`i` and `bs` of `q` from `j`. -/
theorem eqChain_kid {b pE qE i j m : ℕ} {s : E} {p q as bs : List E} {Lin : Layout}
    (hm : m ≤ 40) (hi : i + m ≤ p.length) (hj : j + m ≤ q.length)
    (has : (p.drop i).take m = as) (hbs : (q.drop j).take m = bs)
    (hw : (b, eqPrefixW s as bs) ∈ Lin) (hp : (pE, p) ∈ Lin) (hq : (qE, q) ∈ Lin) :
    PlacedAt cert fn_idx% «eq_prefix_chain» Lin [ptr b, s, ptr (pE + i), ptr (qE + j), gen ^ m]
      (Returns []) (.leaf fn_idx% «eq_prefix_chain» []) [] := by
  subst has hbs
  have la : ((p.drop i).take m).length = m := by
    rw [List.length_take, List.length_drop]
    omega
  have lb : ((q.drop j).take m).length = m := by
    rw [List.length_take, List.length_drop]
    omega
  have h := eq_prefix_chain_placed (cert := cert) (b := b) (ba := pE + i) (bb := qE + j) (s := s)
    (as := (p.drop i).take m) (bs := (q.drop j).take m) (Lin := Lin) (by rw [la]; exact hm)
    (by rw [la, lb]) hw
    (fun rd _ hM ↦ ⟨readsAt_ptr_take (readsAt_ptr_drop (hM _ hp) i) m,
      readsAt_ptr_take (readsAt_ptr_drop (hM _ hq) j) m⟩)
    (fun x hx ↦ by
      rw [la] at hx
      rcases hx with hx | hx
      · exact ⟨_, hp, by show pE ≤ x; omega, by show x < pE + p.length; omega⟩
      · exact ⟨_, hq, by show qE ≤ x; omega, by show x < qE + q.length; omega⟩)
  rw [la] at h
  exact h

/-- A layout's entry, by its place. -/
local macro "lmem" : tactic =>
  `(tactic| repeat (first | with_reducible exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## The callees are complete -/

namespace OpenDat

variable {D : OpenDat} {A : OpenAdr} {n : ℕ}

/-- **Callee `j`, placed at its shape and pops on the caller's words at every frame pointer, is a
callee of the composition**: complete with no demand, within its shape's words, by trees of
`OpenKidT`. -/
theorem openKid_of {ops : List (List LeanPcs.Opening)} (j : ℕ) (hj : j < 10) {Lin : ℕ → Layout}
    {args rets : List E} {v : ℕ}
    (h : ∀ p, PlacedAt cert ((openKidNames n).getD j 0) (Lin p) args (Returns rets)
      ((openKidShps n).getD j (.skip 0)) ((openKidPops ops).getD j []))
    (hv : ((openKidShps n).getD j (.skip 0)).eval true wcertOf Deployed.fs = some v) :
    CompleteAtDem Deployed.fs cert 16 ((openKidNames n).getD j 0) Lin args (KidOut rets)
      (OpenKidT n ops) v :=
  kidDem_of_placed h hv fun _ _ hn hp ↦ ⟨j, hj, hn, hp⟩

/-- **`pcs_open`'s ten callees are complete**, each within its shape's words, by trees of
`OpenKidT`: from the levels' and the final level's placed statements, on the chain of the levels
after the first. -/
theorem kidsO_dem (hR : B1.VerifySub.DeployedRuns cert) (h16 : 16 ≤ n) (h32 : n ≤ 32) (hF : D.Facts n)
    (hlev : ∀ (H : LevelHonest) (k : ℕ), k + 1 < levelCount n → H.Ok n k → PcsLevelPlaced cert H n k)
    (hfin : PcsFinalPlaced cert D.F n)
    (hch : ChainC n 1 (D.H0.S6 (levelVars n 0) (levelSqueezes n 0))
      (D.H0.claim1 + D.H0.lam (levelVars n 0) (levelSqueezes n 0) * D.H0.y0)
      (rootOfScalars (D.H0.x0, D.H0.x1)) D.Hs D.F)
    (hx1 : D.H0.x1.c2 = 0) {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : ℕ}
    (h0 : (armShp pcsShapeArms (n - pcsMinVars) []).eval true wcertOf Deployed.fs = some v0)
    (h1 : (levelShp n 0).eval true wcertOf Deployed.fs = some v1)
    (h2 : (levelsShp n (levelCount n - 2) 1).eval true wcertOf Deployed.fs = some v2)
    (h3 : (finalShp n (levelCount n - 1)).eval true wcertOf Deployed.fs = some v3)
    (h4 : (armShp pcsPlusOneArms (n - pcsMinVars) []).eval true wcertOf Deployed.fs = some v4)
    (h5 : (gluedsShp n (levelCount n - 1) 0).eval true wcertOf Deployed.fs = some v5)
    (h6 : (Shp.leaf fn_idx% «eq_prefix_chain» []).eval true wcertOf Deployed.fs = some v6)
    (h7 : (Shp.leaf fn_idx% «eq_prefix_chain» []).eval true wcertOf Deployed.fs = some v7)
    (h8 : (Shp.leaf fn_idx% «eq_prefix_chain» []).eval true wcertOf Deployed.fs = some v8)
    (h9 : (Shp.leaf fn_idx% «eq_prefix_chain» []).eval true wcertOf Deployed.fs = some v9) :
    KidsDemO Deployed.fs cert 16 (OpenKidT n D.ops) (D.kidsO A n cert)
      [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9] := by
  have hL := hF.count
  have h6' : pcsFold0 = 6 := rfl
  have hpl := hF.pt_len
  have hp1 : D.pt1.length = n := by rw [List.length_map, hpl]
  rw [kidsO]
  refine ⟨fun _ ps os ds ↦ ?_, fun _ ps os ds ↦ ?_, fun ht ps os ds ↦ ?_, fun _ ps os ds ↦ ?_,
    fun _ ps os ds ↦ ?_, fun _ ps os ds ↦ ?_, fun _ ps os ds ↦ ?_, fun _ ps os ds ↦ ?_,
    fun _ ps os ds ↦ ?_, fun _ ps os ds ↦ ?_, trivial⟩
  · -- the shape record
    have h := pcs_shape_placed (cert := cert) h16 h32 A.b (D.linShape A)
      (fun rd _ hM ↦ hF.shape_at rd _ (hM _ List.mem_cons_self))
      (fun k hk ↦ ⟨_, List.mem_cons_self, Nat.le_add_right _ _, by
        show A.b + k < A.b + D.shape.length
        rw [hF.shape_len]
        exact Nat.add_lt_add_left hk _⟩)
    rw [show pcsShapeArms.getD (n - pcsMinVars) 0 = shapeFns.getD (n - pcsMinVars) 0 from
      congrArg (·.getD (n - pcsMinVars) 0) pcsShapeArms_eq] at h
    exact openKid_of 0 (by omega) (fun _ ↦ h) h0
  · -- level 0
    obtain ⟨v, hv, hc⟩ := pcs_level_dem
      (hlev D.H0 0 (by omega) (hF.ok 0 (Nat.zero_lt_succ _)))
      (A.chainE + pcsLv * 0) A.levelsE A.ptE A.sqE A.fsE A.streamE (D.linLevel0 A n)
      (by unfold linLevel0; lmem) (by unfold linLevel0 start0; lmem)
      (by unfold linLevel0; lmem) (by unfold linLevel0; lmem) (by unfold linLevel0; lmem)
      (by unfold linLevel0; lmem) (by unfold linLevel0; lmem) (by unfold linLevel0; lmem)
    obtain rfl : v = v1 := Option.some.inj (hv.symm.trans h1)
    refine CompleteAtDem.mapOut (CompleteAtDem.monoN hc le_rfl fun rd t _ hn _ hp ↦
      (⟨1, by omega,
        hn.trans (show levelFn 0 = (openKidNames n).getD 1 0 from rfl), hp⟩ :
        OpenKidT n D.ops rd t))
      fun fp rets Lo Ld ho ↦ ?_
    show LevelDemOut cert D.H0 n 0 (A.chainE + pcsLv * 0) A.streamE ((ps ++ [fp]).getLastD 0) rets Lo Ld
    rw [List.getLastD_concat]
    exact ho
  · -- the first loop
    have hne : D.Hs ≠ [] := by
      intro h
      rw [h] at ht
      exact Bool.false_ne_true ht
    have hlen : D.Hs.length = levelCount n - 2 := by omega
    have h2' : (levelsShp n D.Hs.length 1).eval true wcertOf Deployed.fs = some v2 := by
      rw [hlen]
      exact h2
    have e : D.ops.tail.dropLast = D.Hs.map (·.openings) := by simp
    intro fp
    have hl := openLoop0_placed h32 hlev hne (by decide) hch
      (fsE := levelFsAt cert 0 ((ps ++ [fp]).getD 1 0)) (curE := A.streamE + levelWordsLen n 0)
      (Lin := D.linLoop0 A n cert ((ps ++ [fp]).getD 1 0)) (sqE := A.sqE) (chainE := A.chainE)
      (levelsE := A.levelsE) (ptE := A.ptE) List.mem_cons_self
      (List.mem_cons_of_mem _ (List.mem_append_right _ (levelNext_start hx1)))
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
      (fun q hq ↦ List.mem_cons_of_mem _ (List.mem_append_left _ hq)) h2'
    exact CompleteAtDem.monoN hl le_rfl (fun rd t _ hn _ hp ↦ ⟨2, by omega, hn, by
      show PlacedT (levelsShp n (levelCount n - 2) 1)
        (Prover.pcsMerkleHints false D.ops.tail.dropLast) rd t
      rw [e, ← hlen]
      exact hp⟩) fp
  · -- the final level
    have e1 : decide (levelCount n - 1 = 0) = false := decide_eq_false (by omega)
    have e2 : D.ops.getLastD [] = D.F.openings := by simp
    have h := hfin (A.chainE + pcsLv * (levelCount n - 1))
      (A.levelsE + pcsLs * (levelCount n - 1)) (A.ptE + (1 + pcsFold * (levelCount n - 1)))
      A.sqE (fsAt (os.flatMap (·.2)) D.Hs.length) (A.streamE + openCur n (levelCount n - 1))
      (D.linFinal A n (os.flatMap (·.2)))
      (by unfold linFinal; lmem) (by unfold linFinal; lmem) (by unfold linFinal; lmem)
      (by unfold linFinal; lmem) (by unfold linFinal; lmem)
      (by unfold linFinal FinalHonest.words; lmem) (by unfold linFinal; lmem)
    rw [e1, ← e2] at h
    exact openKid_of 3 (by omega) (fun _ ↦ h) h3
  · -- the closing point's `1 +`
    have h := plus_one_run_placed (cert := cert) h16 h32 hpl (srcE := A.ptE) (outE := A.pt1E)
      (Lin := D.linPlus A) List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [show pcsPlusOneArms.getD (n - pcsMinVars) 0 = plusOneArms.getD (n - pcsMinVars) 0 from
      congrArg (·.getD (n - pcsMinVars) 0) pcsPlusOneArms_eq] at h
    exact openKid_of 4 (by omega) (fun _ ↦ h) h4
  · -- the second loop
    have h : PlacedAt cert fn_idx% «pcs_open_loop1» (D.linLoop1 A n (os.flatMap (·.2)))
        (loop1Args n A.chainE A.levelsE A.ptE A.pt1E A.accE 0) (Returns [])
        (gluedsShp n (levelCount n - 1) 0) [] := by
      refine openLoop1_placed h32 (by omega) (fun k hk ↦ ?_) h5
      have hk' : k < D.levels.length := by
        rw [List.length_cons]
        omega
      have hmem : ∀ q ∈ D.linGlued A n (os.flatMap (·.2)) D.levels[k] k,
          q ∈ D.linLoop1 A n (os.flatMap (·.2)) := fun q hq ↦
        List.mem_flatMap.mpr ⟨(D.levels[k], k),
          List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk'), hq⟩
      obtain ⟨fo, hfo⟩ := hF.g_fo k hk'
      obtain ⟨ha0, ha1⟩ := hF.acc_step k hk'
      have hacc := hmem (A.accE + 2 * k, [D.acc.getD (2 * k) 0, D.acc.getD (2 * k + 1) 0,
        D.acc.getD (2 * k + 2) 0, D.acc.getD (2 * k + 3) 0]) (by unfold linGlued; lmem)
      rw [ha0, ha1] at hacc
      exact pcs_glued_placed hR h16 h32 hk (D.levels[k].data n k) (D.xAt k) (hF.g_li k hk') rfl
        (hF.g_zl k hk') (hF.g_ql k hk') (hF.g_fl k hk') (hF.x_len k hk') hfo
        (hmem _ (by unfold linGlued; lmem)) (hmem _ (by unfold linGlued; lmem))
        (hmem _ (by unfold linGlued; lmem)) (hmem _ (by unfold linGlued; lmem))
        (hmem _ (by unfold linGlued; lmem)) (hmem _ (by unfold linGlued; lmem))
        (hmem _ (by unfold linGlued; lmem)) (hmem _ (by unfold linGlued; lmem)) hacc
    exact openKid_of 5 (by omega) (fun _ ↦ h) h5
  · -- the claim's point's first eq chain
    have h := eqChain_kid (cert := cert) (b := A.eqcE) (s := 1) (pE := A.pointE) (qE := A.pt1E) (i := 0)
      (j := pcsFold0) (m := n - pcsFold0) (p := D.point) (q := D.pt1) (Lin := D.linEq0 A n)
      (by omega) (by rw [hF.point_len]; omega) (by rw [hp1]; omega) rfl
      (List.take_of_length_le (by rw [List.length_drop, hp1]))
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact openKid_of 6 (by omega) (fun _ ↦ h) h6
  · -- its second
    have h := eqChain_kid (cert := cert) (b := A.eqcE + (pcsMaxVars + 1)) (s := D.r0) (pE := A.pointE)
      (qE := A.pt1E) (i := n - pcsFold0) (j := 0) (m := pcsFold0) (p := D.point) (q := D.pt1)
      (Lin := D.linEq1 A n) (by omega) (by rw [hF.point_len]; omega) (by rw [hp1]; omega)
      (List.take_of_length_le (by rw [List.length_drop, hF.point_len]; omega)) rfl
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact openKid_of 7 (by omega) (fun _ ↦ h) h7
  · -- the out-of-domain point's first eq chain
    have h := eqChain_kid (cert := cert) (b := A.eqcE + 2 * (pcsMaxVars + 1)) (s := D.eps) (pE := A.oodpE)
      (qE := A.pt1E) (i := 0) (j := pcsFold0) (m := n - pcsFold0) (p := D.oodp) (q := D.pt1)
      (Lin := D.linEq2 A n) (by omega) (by rw [hF.oodp_len]; omega) (by rw [hp1]; omega) rfl
      (List.take_of_length_le (by rw [List.length_drop, hp1]))
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact openKid_of 8 (by omega) (fun _ ↦ h) h8
  · -- its second
    have h := eqChain_kid (cert := cert) (b := A.eqcE + 3 * (pcsMaxVars + 1)) (s := D.r2) (pE := A.oodpE)
      (qE := A.pt1E) (i := n - pcsFold0) (j := 0) (m := pcsFold0) (p := D.oodp) (q := D.pt1)
      (Lin := D.linEq3 A n) (by omega) (by rw [hF.oodp_len]; omega) (by rw [hp1]; omega)
      (List.take_of_length_le (by rw [List.length_drop, hF.oodp_len]; omega)) rfl
      List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    exact openKid_of 9 (by omega) (fun _ ↦ h) h9

end OpenDat

end
end LeanVM.Guest.B1.Pcs
