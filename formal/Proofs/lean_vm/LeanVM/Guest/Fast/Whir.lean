module

import LeanVM.Guest.Fast.WhirTablesCheck
public import LeanVM.Guest.B1.Common.Spec
public import LeanVM.Guest.Fast.LogG
public import LeanVM.Guest.Fast.FunctionNames
public import LeanVM.Guest.B1.VerifySub.Proof
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.verify_sub
import LeanVM.ToMathlib.List
public import LeanVM.Guest.Fast.WhirCalls
import LeanVM.Guest.Value.Bits

/-!
# `verify_sub`'s child proof reader, computable

`vsPiOf rd σ V` (`B1/VerifySub/Proof.lean`) reads the child proof off `verify_sub`'s valuation,
the memory and the frame map `V : FnId → …`, through `open_stacked`'s template at the size `m`
and rate `r` (`osCfgR m (r - 1)`: `osQCalls`, `osWordsLen`) and classical exponent searches
(`dispatchIdx`, `rateOf`). `vsPiOfN rd σ Vn cl` reads the same words off the literal tables of
`Fast/WhirTables.lean`, the frames numbered (`Vn k = V (canonIndex k)`,
`Fast/FunctionNames.lean`) and the cursor's length a parameter `cl` (`cursorLen`);
`vsPiOfN_eq`: they are equal; `openNames_eq`: `open_stacked`'s specializations are the functions
`openStackedIdx m`.

* `oqsOfN`: `opening_queries`' opened positions (`oqsOf`), its first position's, its loop's and
  its level-0 rows' frames numbered (`canon_level0Row`, `canon_level0Rows`: the rows' functions
  are functions' indices);
* `levelOsN`: a level's openings (`osLevelW`) from its `level_queries` dispatch in numbers
  (`OsCall`): the opened positions off the callee's frame and its `opening_queries` call's
  (`lqOddOf`, `lqItersOf`: the hinted counts, capped by the level's queries), then one opening a
  sampled query, the opened position equal to the query's.

**Off arrays, consecutive cells incrementally.** `vsPiOfA T rd σ Vn cl` reads the same proof off
the tables `T` (`WhirTabs`: the lanes of `g^k`, the stream words and the calls of each candidate),
built once by the caller (`whirTabs`), and reads consecutive cells by stepping the address by `g`
(`wordsFrom`: `readN`, `wordsAt`), the hinted counts' and the zero lanes' exponents off the lanes
(`lqOddA`, `lqItersA`, `oqIterA`, `oqFirstA`: `gLog7` searches the powers of `g`), a level-0
iteration's rows' frame once (`oqIter1Z`, `oqFirstZ`), each loop iteration's frame at `x·g^j` by
stepping `x` (`oqItersFrom`), the loop's other arguments once (`oqLoopArgs σ`, an argument), the
selected candidate and its `open_stacked` frame once (`vsPiOfM`, `vsPiOfAt`); `vsPiOfA_tabs`: at
`whirTabs` it is `vsPiOfN`.
-/

namespace LeanVM.Guest.Fast

open LeanVM.Parameters LeanVM.Guest.Core LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Guest.B1.VerifySub LeanVM.Guest.B1.Sig LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

@[expose] public section

/-- **The opened positions of `opening_queries`** from its frame `σ`, its first position's and
its loop's the frames `first` and `loop` of `Vn`, its level-0 rows the frames of their functions
(`oqsOf`). -/
def oqsOfN (s : Oq) (odd first loop N : ℕ) (rd : Reader) (σ : Val) (Vn : NFrames) : List QW :=
  oqsOf s odd level0RowFns level0RowsFns first loop N rd σ Vn

/-- The shape of the call `c`'s callee. -/
def OsCall.shape (c : OsCall) : OqShape := oqShapeAt c.sh

/-- The call `c`'s `opening_queries` arguments in `level_queries`' frame `Vq` (`osOqArgs`). -/
def lqArgsOf (c : OsCall) (Vq : Val) : List E := (lqOqArgsV c.queries c.base c.shape.folds c.cd).map Vq

/-- The position opened alone before the loop of the call `c`'s `opening_queries`, from
`level_queries`' frame `Vq`: the hinted `odd_g`'s exponent, at most the level's base. -/
def lqOddOf (c : OsCall) (Vq : Val) : ℕ := min (gLog7 ((lqArgsOf c Vq).getD 6 0)) c.base

/-- The iterations of the call `c`'s `opening_queries` loop, from `level_queries`' frame `Vq`: the
hinted `g^iters`' exponent, at most what the level's queries leave. -/
def lqItersOf (c : OsCall) (Vq : Val) : ℕ :=
  min (gLog7 ((lqArgsOf c Vq).getD 5 0)) ((c.queries - lqOddOf c Vq) / (1 + c.base))

/-- **A level's openings** from its `level_queries` dispatch `c`, the caller's frame `σ`
(`osLevelW`): the opened positions off the `opening_queries` call's frames in the callee's frame
`Vq`, then one opening a sampled query, the opened position equal to the query's. -/
def levelOsN (rd : Reader) (σ : Val) (Vn : NFrames) (c : OsCall) : List Opening :=
  let A := c.args.map fun k ↦ σ (.n k)
  let Vq := Vn c.lq A (c.rets.map fun k ↦ σ (.n k))
  let ws := oqsOfN c.shape.oq (lqOddOf c Vq) c.first c.loop (lqItersOf c Vq) rd
    (Vn c.fn (lqArgsOf c Vq) []) Vn
  (List.range c.queries).map fun j ↦
    toOpening rd (Vq (.n (lqCap (eqEnd c.shape.folds)))) c.cd c.depth
      (osOpenedAt ws (osQPos rd (A.getD 3 0) j))

/-- **The child proof `verify_sub` checks** (`vsPiOf`), the frames numbered, `cl` the cursor's
length (`cursorLen`). -/
def vsPiOfN (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) : Read :=
  let m := logGT (σ (.n (val% «verify_sub» "size_sel"))) 11
  let j := logGT (σ (.n (val% «verify_sub» "rate_sel"))) 4 * 11 + m
  let fr := Vn (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ)
  ⟨wordsAt rd (σ (.n (val% «verify_sub» "stream")))
      (cl (σ (.n (val% «verify_sub» "stream"))) (σ (.n (val% «verify_sub» "cursor@3")))) ++
      readN rd (fr (.n osCur)) (osWordsTab.getD j 0),
    (osCallsTab.getD j []).map (levelOsN rd fr Vn)⟩

/-! ## Equal to the original -/

/-- `open_stacked`'s specializations are the functions `openStackedIdx m`. -/
theorem openNames_eq :
    openNames = (List.range ligNSizes).map fun m ↦ canonIndex (openStackedIdx m) := by
  decide +kernel

theorem gIdx_eq_logGT (N : ℕ) (hN : N ≤ 256) (x : E) : gIdx N x = logGT x N := by
  rw [← logG_eq_logGT _ hN]
  unfold gIdx logG
  congr 2

theorem dispatchIdx_eq_logGT (x : E) : dispatchIdx x = logGT x 11 :=
  gIdx_eq_logGT 11 (by norm_num) x

theorem rateOf_sub_one (x : E) : VerifySub.rateOf x - 1 = logGT x 4 := by
  unfold VerifySub.rateOf
  rw [gIdx_eq_logGT 4 (by norm_num) x, Nat.add_sub_cancel]

theorem map_vIdx {σ : Val} : ∀ {l : List V}, l.all isN = true →
    (l.map vIdx).map (fun k ↦ σ (.n k)) = l.map σ
  | [], _ => rfl
  | v :: l, h => by
      simp only [List.all_cons, Bool.and_eq_true, isN, beq_iff_eq] at h
      simp only [List.map_cons, vIdx, map_vIdx h.2, ← h.1]

/-- A list's entry, or `1`, is a function's index when the list's entries are. -/
theorem canon_getD {l : List ℕ} (h : ∀ f ∈ l, canonIndex f = f) (z : ℕ) :
    canonIndex (l.getD z 1) = l.getD z 1 := by
  by_cases hz : z < l.length
  · rw [List.getD_eq_getElem _ _ hz]
    exact h _ (List.getElem_mem hz)
  · rw [List.getD_eq_default _ _ (by omega)]
    decide

/-- `level0_row`'s specializations are functions' indices. -/
theorem canon_level0Row (z : ℕ) : canonIndex (level0RowFns.getD z 1) = level0RowFns.getD z 1 :=
  canon_getD (by decide +kernel) z

/-- `level0_rows`' specializations are functions' indices. -/
theorem canon_level0Rows (z : ℕ) : canonIndex (level0RowsFns.getD z 1) = level0RowsFns.getD z 1 :=
  canon_getD (by decide +kernel) z

theorem oqsOfN_eq (s : Oq) (odd first loop N : ℕ) (rd : Reader) (σ : Val) (Fm : FrameMap) :
    oqsOfN s odd first loop N rd σ (fun k ↦ Fm (canonIndex k)) =
      oqsOf s odd level0RowFns level0RowsFns (canonIndex first) (canonIndex loop) N rd σ Fm := by
  simp only [oqsOfN, oqsOf, oqFirstW, oqIterOf, oqRowsFrame, canon_level0Row, canon_level0Rows]

theorem levelOsN_eq (rd : Reader) (σ : Val) (Fm : FrameMap) {c : OsCfg} {r : OsCall}
    {q : ℕ × OsLv × List V × List V} (h : callMatch c r q = true) :
    levelOsN rd σ (fun k ↦ Fm (canonIndex k)) r =
      osLevelW rd Fm c q.1 q.2.1 (q.2.2.1.map σ) (q.2.2.2.map σ) := by
  obtain ⟨lvl, lv, args, rets⟩ := q
  obtain ⟨sh, lq, fn, first, loop, queries, base, depth, cd, rargs, rrets⟩ := r
  simp only [callMatch, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hlq⟩, hn⟩, hf⟩, hl⟩, hq⟩, hb⟩, hdep⟩, hcd⟩, hfo⟩, hra⟩, hrr⟩, ha⟩, hr⟩ := h
  subst hq hb hdep hcd hra hrr
  have hs' : oqShapeAt sh = oqShapeOf (osOqName lvl lv) := eq_of_shapeBEq hs
  have hfo' : (oqShapeOf (osOqName lvl lv)).folds = lv.folds := hs' ▸ hfo
  dsimp only [levelOsN, osLevelW, osOpenedW, OsCall.shape, lqOddOf, lqItersOf, lqArgsOf, osOqArgs, lqCapV]
  rw [oqsOfN_eq]
  simp only [map_vIdx ha, map_vIdx hr, hn, hf, hl, hlq, hs', hfo']

theorem map_zip_eq {α β γ : Type} {g : α → γ} {h : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length →
      (∀ p ∈ l₁.zip l₂, g p.1 = h p.2) → l₁.map g = l₂.map h
  | [], [], _, _ => rfl
  | a :: l₁, b :: l₂, hl, hp => by
      simp only [List.map_cons]
      rw [hp (a, b) (by simp), map_zip_eq (by simpa using hl)
        (fun p hm ↦ hp p (List.mem_cons_of_mem _ hm))]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem vsPiOfN_eq (rd : Reader) (σ : Val) (Fm : FrameMap) :
    vsPiOfN rd σ (fun k ↦ Fm (canonIndex k)) cursorLen = vsPiOf rd σ Fm := by
  have hm := B1.Sig.logG_lt (σ (.n (val% «verify_sub» "size_sel"))) (bound := 11) (by norm_num)
  rw [logG_eq_logGT _ (by norm_num)] at hm
  have hr := B1.Sig.logG_lt (σ (.n (val% «verify_sub» "rate_sel"))) (bound := 4) (by norm_num)
  rw [logG_eq_logGT _ (by norm_num)] at hr
  unfold vsPiOfN vsPiOf piOfW vsOsW open_stacked_osW
  rw [dispatchIdx_eq_logGT, rateOf_sub_one]
  generalize logGT (σ (.n (val% «verify_sub» "size_sel"))) 11 = m at hm ⊢
  generalize logGT (σ (.n (val% «verify_sub» "rate_sel"))) 4 = ri at hr ⊢
  have hj : ri * 11 + m < ligNSizes * ligNRates := by unfold ligNSizes ligNRates; omega
  have hjm : (ri * 11 + m) % ligNSizes = m := by unfold ligNSizes; omega
  have hjr : (ri * 11 + m) / ligNSizes = ri := by unfold ligNSizes; omega
  have hname : canonIndex (openStackedIdx m) = openNames.getD m 0 := by
    rw [openNames_eq, List.getD_map_range _ hm]
  obtain ⟨hlen, hok⟩ := callsOK _ hj
  unfold osQCalls osCfgAt at hlen hok
  rw [hjm, hjr] at hlen hok
  have hw : osWordsTab.getD (ri * 11 + m) 0 = osWordsLen (osCfgR m ri) := by
    rw [osWordsTab_eq, List.getD_map_range _ hj, osCfgAt, hjm, hjr]
  dsimp only
  rw [hname, hw, osLevelsW_eq]
  refine congrArg (Read.mk _) ?_
  exact map_zip_eq hlen fun p hp ↦ levelOsN_eq rd _ Fm (List.all_eq_true.mp hok p hp)

/-! ## Consecutive cells, incrementally -/

/-- **The `n` words from the address `a` on**, each address the last's times `g` (`0` where the
memory has none). -/
def wordsFrom (rd : Reader) : K → ℕ → List E
  | _, 0 => []
  | a, n + 1 => (rd a).getD 0 :: wordsFrom rd (a * Parameters.g) n

theorem wordsFrom_gpow (rd : Reader) (a : K) : ∀ n k, wordsFrom rd (a *
    Parameters.addressOfIndex k) n =
    (List.range' k n).map fun i ↦ (rd (a * Parameters.addressOfIndex i)).getD 0
  | 0, _ => rfl
  | n + 1, k => by
    rw [wordsFrom, List.range'_succ, List.map_cons,
      show a * Parameters.addressOfIndex k * Parameters.g = a * Parameters.addressOfIndex (k + 1) by
        show a * Parameters.g ^ k * Parameters.g = a * Parameters.g ^ (k + 1)
        rw [pow_succ, mul_assoc],
      wordsFrom_gpow rd a n (k + 1)]

theorem wordsFrom_eq (rd : Reader) (a : K) (n : ℕ) :
    wordsFrom rd a n = (List.range n).map fun i ↦ (rd (a * Parameters.addressOfIndex i)).getD
        0 := by
  have h := wordsFrom_gpow rd a n 0
  rw [show a * Parameters.addressOfIndex 0 = a
      by show a * Parameters.g ^ 0 = a; rw [pow_zero, mul_one]] at h
  rw [h, List.range_eq_range']

theorem readN_eq_wordsAt (rd : Reader) (p : E) (n : ℕ) : readN rd p n = wordsAt rd p n := rfl

theorem wordsAt_eq_wordsFrom (rd : Reader) (p : E) (n : ℕ) :
    wordsAt rd p n = wordsFrom rd (p.limb 0) n := by
  rw [wordsFrom_eq]; rfl

/-! ## The opened positions, the loop's frames stepped -/

/-- `gLog7` off the lanes. -/
theorem gLog7_eq_logGT (x : E) : gLog7 x = logGT x 128 := by
  rw [← logG_eq_logGT _ (by norm_num)]
  unfold gLog7 logG
  congr 2
  funext n
  rw [LeanVM.Guest.Value.gen_pow_eq_ofK]
  simp only [eq_comm]

/-- A level-0 iteration's two positions, its zero lanes `z` and its rows' frame `fr` given. -/
def oqIter1At (s : Oq) (rd : Reader) (σ : Val) (z : ℕ) (fr : Val) : List QW :=
  [oqQuery1W s rd (σ (.n 17)) (l0Row z 3 fr) oqAa σ,
    oqQuery1W s rd (σ (.n 24)) (l0Row z (l0B1 z) fr) (oqAb s) σ]

/-- A level-0 iteration's positions, its zero lanes `z` given: its rows' frame read once
(`oqRowsFrame`). -/
def oqIter1Z (s : Oq) (rd : Reader) (Vn : NFrames) (σ : Val) (z : ℕ) : List QW :=
  oqIter1At s rd σ z (Vn (level0RowsFns.getD z 1) [σ (.n oqEqw), σ (.n 17), σ (.n 24)]
    [σ (.n 26), σ (.n 27), σ (.n 28), σ (.n 29)])

/-- A loop iteration's positions, from its frame (`oqIterOf`): at level 0 its zero lanes read once
off the lanes. -/
def oqIterA (s : Oq) (lanes : List ℕ) (rd : Reader) (Vn : NFrames) (σ : Val) : List QW :=
  if s.base = 1 then oqIter1Z s rd Vn σ (logGTWith lanes (σ (.n oqZeros)) 128)
  else [oqQueryW s rd σ]

theorem oqIterA_eq (s : Oq) (rd : Reader) (Vn : NFrames) (σ : Val) :
    oqIterA s gLanes rd Vn σ = oqIterOf s level0RowsFns rd Vn σ := by
  simp only [oqIterA, oqIter1Z, oqIter1At, oqIterOf, oqRowsFrame, logGTWith_gLanes,
    ← gLog7_eq_logGT]

/-- **The loop's iterations from the frame at `x`**, `n` of them, the next at `x·g`: each the
positions of the frame of the loop's call `x :: la` (`la` the loop's other arguments). -/
def oqItersFrom (s : Oq) (lanes : List ℕ) (loop : ℕ) (rd : Reader) (Vn : NFrames)
    (la : List E) : ℕ → E → List QW
  | 0, _ => []
  | n + 1, x =>
    oqIterA s lanes rd Vn (Vn loop (x :: la) []) ++ oqItersFrom s lanes loop rd Vn la n (x * gen)

theorem oqItersFrom_gen (s : Oq) (loop : ℕ) (rd : Reader) (Vn : NFrames) (la : List E) :
    ∀ n k, oqItersFrom s gLanes loop rd Vn la n (gen ^ k) =
      (List.range' k n).flatMap fun j ↦
        oqIterOf s level0RowsFns rd Vn (Vn loop (gen ^ j :: la) [])
  | 0, _ => rfl
  | n + 1, k => by
    rw [oqItersFrom, ← pow_succ, oqItersFrom_gen s loop rd Vn la n (k + 1), List.range'_succ,
      List.flatMap_cons, oqIterA_eq]

/-- The first position of level 0, off `opening_first`'s frame `σ`, its zero lanes `z` given:
its row's frame read once (`oqFirstW`). -/
def oqFirstZ (s : Oq) (rd : Reader) (Vn : NFrames) (σ : Val) (z : ℕ) : QW :=
  oqQuery1W s rd (σ (.n 13))
    (l0Row z 2 (Vn (level0RowFns.getD z 1) [σ (.n oqFEqw), σ (.n 13)]
      [σ (.n 15), σ (.n 16)])) oqAf σ

/-- The first position of level 0 (`oqFirstW`), its zero lanes read once off the lanes. -/
def oqFirstA (s : Oq) (lanes : List ℕ) (rd : Reader) (Vn : NFrames) (σ : Val) : QW :=
  oqFirstZ s rd Vn σ (logGTWith lanes (σ (.n oqFZeros)) 128)

theorem oqFirstA_eq (s : Oq) (rd : Reader) (Vn : NFrames) (σ : Val) :
    oqFirstA s gLanes rd Vn σ = oqFirstW s level0RowFns rd Vn σ := by
  simp only [oqFirstA, oqFirstZ, oqFirstW, logGTWith_gLanes, ← gLog7_eq_logGT]

/-- **`opening_queries`' opened positions** (`oqsOfN`): its first position's frame and its loop's
other arguments read once, each iteration's frame at the next power of `g`. -/
def oqsOfA (s : Oq) (lanes : List ℕ) (odd first loop N : ℕ) (rd : Reader) (σ : Val)
    (Vn : NFrames) : List QW :=
  (if odd = 1 then [oqFirstA s lanes rd Vn (Vn first (oqFirstArgs σ) [])] else []) ++
    oqItersFrom s lanes loop rd Vn (oqLoopArgs s σ) N 1

theorem oqsOfA_eq (s : Oq) (odd first loop N : ℕ) (rd : Reader) (σ : Val) (Vn : NFrames) :
    oqsOfA s gLanes odd first loop N rd σ Vn = oqsOfN s odd first loop N rd σ Vn := by
  have h := oqItersFrom_gen s loop rd Vn (oqLoopArgs s σ) N 0
  rw [pow_zero] at h
  unfold oqsOfA oqsOfN oqsOf
  rw [h, oqFirstA_eq, List.range_eq_range']

/-- The position opened alone before the loop (`lqOddOf`), the exponent off the lanes. -/
def lqOddA (lanes : List ℕ) (c : OsCall) (fr : Val) : ℕ :=
  min (logGTWith lanes ((lqArgsOf c fr).getD 6 0) 128) c.base

/-- The loop's iterations (`lqItersOf`), the exponent off the lanes, `odd` the position opened
alone. -/
def lqItersA (lanes : List ℕ) (c : OsCall) (fr : Val) (odd : ℕ) : ℕ :=
  min (logGTWith lanes ((lqArgsOf c fr).getD 5 0) 128) ((c.queries - odd) / (1 + c.base))

/-- A level's openings, its opened positions `ws`, the cap's pointer `cap` and the queries'
`qs` given: one a sampled query, the opened position equal to the query's. -/
def levelOsOf (rd : Reader) (c : OsCall) (cap qs : E) (ws : List QW) : List Opening :=
  (List.range c.queries).map fun j ↦
    toOpening rd cap c.cd c.depth (osOpenedAt ws (osQPos rd qs j))

/-- A level's openings, the frame `fr` of its `level_queries` callee, the `opening_queries`
call's argument words `a` and the position opened alone `odd` given (`levelOsN`). -/
def levelOsAt (lanes : List ℕ) (rd : Reader) (fr : Val) (Vn : NFrames) (c : OsCall) (qs : E)
    (a : List E) (odd : ℕ) : List Opening :=
  levelOsOf rd c (fr (.n (lqCap (eqEnd c.shape.folds)))) qs
    (oqsOfA c.shape.oq lanes odd c.first c.loop (lqItersA lanes c fr odd) rd (Vn c.fn a []) Vn)

/-- A level's openings, the `level_queries` dispatch's argument words `A` and the callee's frame
`fr` given: the `opening_queries` call's argument words and the position opened alone read
once. -/
def levelOsQ (lanes : List ℕ) (rd : Reader) (A : List E) (fr : Val) (Vn : NFrames) (c : OsCall) :
    List Opening :=
  levelOsAt lanes rd fr Vn c (A.getD 3 0) (lqArgsOf c fr) (lqOddA lanes c fr)

/-- A level's openings, the `level_queries` dispatch's argument words `A` given: its callee's frame
read once. -/
def levelOsF (lanes : List ℕ) (rd : Reader) (σ : Val) (Vn : NFrames) (c : OsCall) (A : List E) :
    List Opening :=
  levelOsQ lanes rd A (Vn c.lq A (c.rets.map fun k ↦ σ (.n k))) Vn c

/-- **A level's openings** (`levelOsN`), its dispatch's argument words read once. -/
def levelOsA (lanes : List ℕ) (rd : Reader) (σ : Val) (Vn : NFrames) (c : OsCall) :
    List Opening :=
  levelOsF lanes rd σ Vn c (c.args.map fun k ↦ σ (.n k))

theorem levelOsA_eq (rd : Reader) (σ : Val) (Vn : NFrames) (c : OsCall) :
    levelOsA gLanes rd σ Vn c = levelOsN rd σ Vn c := by
  simp only [levelOsA, levelOsF, levelOsQ, levelOsAt, levelOsOf, levelOsN, lqOddA, lqItersA,
    lqOddOf, lqItersOf, oqsOfA_eq, logGTWith_gLanes, ← gLog7_eq_logGT]

/-- `open_stacked`'s tables, as arrays: the lanes of `g^k` (`gLanes`), each size and rate's stream
words (`osWordsTab`) and `level_queries` dispatches (`osCallsTab`). -/
structure WhirTabs where
  lanes : List ℕ
  words : Array ℕ
  calls : Array (List OsCall)

/-- **`open_stacked`'s tables**, built from the literals. -/
def whirTabs : WhirTabs := ⟨gLanes, osWordsTab.toArray, osCallsTab.toArray⟩

/-- The child proof, the index `j` of its size and rate and the frame `fr` of its `open_stacked`
call given (`vsPiOfN`). -/
def vsPiOfAt (T : WhirTabs) (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) (j : ℕ)
    (fr : Val) : Read :=
  ⟨wordsFrom rd ((σ (.n (val% «verify_sub» "stream"))).limb 0)
      (cl (σ (.n (val% «verify_sub» "stream"))) (σ (.n (val% «verify_sub» "cursor@3")))) ++
      wordsFrom rd ((fr (.n osCur)).limb 0) (T.words.getD j 0),
    (T.calls.getD j []).map (levelOsA T.lanes rd fr Vn)⟩

/-- The child proof, its size `m` and the index `j` of its size and rate given: the frame of
`open_stacked__L{m}`'s call read once. -/
def vsPiOfM (T : WhirTabs) (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) (m j : ℕ) :
    Read :=
  vsPiOfAt T rd σ Vn cl j (Vn (openStackedIdx m) (vsOsArgs σ) (vsOsRets σ))

/-- The child proof, its size `m` given. -/
def vsPiOfS (T : WhirTabs) (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) (m : ℕ) :
    Read :=
  vsPiOfM T rd σ Vn cl m (logGTWith T.lanes (σ (.n (val% «verify_sub» "rate_sel"))) 4 * 11 + m)

/-- **The child proof `verify_sub` checks, off the tables `T`** (`vsPiOfN`). -/
def vsPiOfA (T : WhirTabs) (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) : Read :=
  vsPiOfS T rd σ Vn cl (logGTWith T.lanes (σ (.n (val% «verify_sub» "size_sel"))) 11)

/-- **Off the tables built, the reader is `vsPiOfN`.** -/
theorem vsPiOfA_tabs (rd : Reader) (σ : Val) (Vn : NFrames) (cl : E → E → ℕ) :
    vsPiOfA whirTabs rd σ Vn cl = vsPiOfN rd σ Vn cl := by
  have hl : levelOsA gLanes rd = levelOsN rd := funext fun σ ↦ funext fun Vn ↦ funext fun c ↦
    levelOsA_eq rd σ Vn c
  simp only [vsPiOfA, vsPiOfS, vsPiOfM, vsPiOfAt, vsPiOfN, whirTabs, logGTWith_gLanes,
    List.getD_toArray, hl, ← wordsAt_eq_wordsFrom, readN_eq_wordsAt]

end
end LeanVM.Guest.Fast
