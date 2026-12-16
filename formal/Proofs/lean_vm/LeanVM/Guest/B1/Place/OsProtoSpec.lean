/-
  LeanVM.Guest.B1.Place.OsProtoSpec

  What the placed lift of an opening arm takes of the body's completeness at honest values: the
  honest data of every accepting run, in the lift's own terms (the statement; the body's
  completeness, `Whir/C*`, proves it).
-/

module

public import LeanVM.Guest.B1.Place.OsMean
public import LeanVM.Guest.B1.Whir.LrSound
public import LeanVM.Guest.B1.Whir.FfSound
public import LeanVM.Guest.B1.Whir.CLow
public import LeanVM.Guest.B1.Whir.FinishSplit
public import LeanVM.Guest.B1.Whir.CVal
public import LeanVM.Guest.B1.Whir.Squeezes
public import LeanVM.Guest.B1.Whir.SlowSpec
public import LeanVM.Guest.B1.Whir.WinEx
public import LeanVM.Facts.MerkleLeaf
public import LeanVM.Guest.B1.Place.OsBos
public import LeanVM.Guest.B1.Opening.Interface
public import LeanVM.Guest.B1.Whir.Calls
public import LeanVM.Guest.B1.Whir.CLevel
public import LeanVM.Guest.B1.Whir.CTail

/-!
# The body at honest values, as the lift takes it

An arm `open_stacked__L{m}` at the rate `ri` runs the body `osBody (osCfgR m ri)` (its levels the
rate's rows). Each level dispatches on the rate's selector into three helpers, which the lift
places by their own placed statements: `level_positions` (the first word and the sponge's
pointer, the queries' cells, the window table), `level_queries` (`λ`, `0` at the final level, the
level's fold challenges, the final level's normalized polynomial or `0`, the queries' cells,
`zeros`, the window table), and, at a non-final level, `level_residual` (the queries' cells, the
row of `basis_d`, `μ`).
`osLpCallOf c l`, `osLqCallOf c l`, `osLrCalls c`: those dispatches' arguments and returns, in the
template's values.

The sponge's honest data `OsSpD`: the parameter pointer `fs0` and its state `S0`, each level's data
(`MidW`, `FinWD`: its rounds' words and returned pointers, its root halves or polynomial, the
pointers its positions materialize, its callees' returned pointers), the closing rounds' words and
returned pointers;
`OsSpD.withP`: the same data at the pointers `OsPtrs` the placement picks. `osLvStA`: the state entering each level; `OsSpMemA`: what the memory holds for the sponge (each
pointer naming its state, each materialized or returned output run held); `osLvDA`: each level's
helpers' data (`level_positions`' first word, state, pointer and return; `λ`, `μ`).

`OsHonestA c args cur tabs xs tgt inn res pt pt1`: the honest data of an accepting run at the
configuration `c`:

* `own`: the buffers' words in allocation order, of their sizes (`osSizesL`), the point buffers'
  `pt`, `pt1`; the queries' windows' pointers (the queries' cells from `qWins` to `qMark`) are not
  read (the decoders write them);
* `Sp`: the sponge's honest data, its pointer the second argument;
* per level `l`: the positions the decoders store (`posW`); `level_queries`' hinted cap and flags
  (`capW`, `flW`) checked to the level's root (`caps`), its `nd l` distinct positions in increasing
  order (`ops`, each with the query that opens it, its row and its siblings below the cap, tied to
  the one before it, `ties`), its repeats (`reps`), which with the openers are every query once
  (`cover`), the marks and folds the queries' cells end with (`marks`, `folds`), the final level's
  folds the final polynomial's values (`finals`);
* on every memory holding the buffers at the base `b` (`OsMemA`): the fold challenges and the
  final polynomial where the queries read them (`qMem`);
* `z`, `e1`, `e2`: level 0's zero lanes (`zeros = g^z`, which its rows lead with) and the exponents
  of the two small powers the head asserts (`assert_small_g_power`, which the lift places apart);
* `tcl`: the claim entering the closing rounds; `fold_final_msg` returning `res` (`ffm_ok`); the named
  callees' reads at their honest values (`named_ok`, `OsNamedR`), the rounds' and the polynomial's
  lengths and the closing rounds' count (`pairs_len`, `poly_len`, `tw_len`);
* **the body**: at every base, every choice of the sponge's pointers (`OsPtrs`) and every memory
  `rd0` defined below `2^11`, values on which the body
  before its return holds for every callee relation `C` and memory satisfying `OsHA` (the words at
  the cursor, the window table, the buffers, the sponge's (`OsSpMemA`), every named callee's
  meaning on loads fixed by those memories, `C` true on the helpers) and agreeing with `rd0` where
  the inline grinds' range checks read (`LowAgree`), returning `[tgt, PT, PT1, inn, res]`,
  allocating the buffers at their bases, every call at its honest values (`osCVA`), the helpers'
  dispatches at their honest values
  (`OsHelperVals`), the inline grinds' windows exact (`WinEx`), the named callees `plain_round`,
  `opening_message` and `squeeze_point_from` at their honest values from the sponge's states
  (`OsNamedA`), its frame addresses at the sponge's pointers (`OsAddrA`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir

@[expose] public section

/-! ## The buffers -/

/-- `level_roots`, `fold_challenges`, `ood_z` (`osSizesL`'s order). -/
abbrev osIxRootsA : ℕ := 1
abbrev osIxFchA : ℕ := 2
abbrev osIxOodA : ℕ := 5
/-- The queries' cells (`queries`): each level's positions from its `posOff`, their marks `qMark`
further and their rows' folds `qFold` further. -/
abbrev osIxQposA : ℕ := 8

/-- The final level's normalized polynomial `hs`, the tail's challenges, the point, `point1`,
`basis_d`. -/
abbrev osIxLaneA : ℕ := 9
abbrev osIxTchA : ℕ := 10
abbrev osIxPtA : ℕ := 11
abbrev osIxPt1A : ℕ := 12
abbrev osIxBdA : ℕ := 13

/-- Buffer `j`'s pointer, the buffers from `b`. -/
def osPtrA (c : OsCfg) (b j : ℕ) : E := ofK (addressOfIndex ((bases b (osSizesL c)).getD j 0))

/-- Buffer `j`'s words. -/
def osOwnA (own : List (List E)) (j : ℕ) : List E := own.getD j []

/-- The coefficients level `l`'s queries read: the final level's normalized polynomial, else the
constant `0`. -/
def osHsPtrA (c : OsCfg) (b l : ℕ) : E :=
  if l = c.yrLevel then osPtrA c b osIxLaneA else 0

/-! ## The helpers' dispatches -/

/-- The state before level `l`'s positions. -/
def osPosSt (c : OsCfg) (l : ℕ) : OsSt := osPosStL c l (osLvA c l) (osLvSt c l)

/-- Level `l`'s dispatch into `level_positions`: its arguments and returns. -/
def osLpCallOf (c : OsCfg) (l : ℕ) : List V × List V := osPosCall (osPosSt c l)

/-- Level `l`'s dispatch into `level_queries`: its arguments and returns. -/
def osLqCallOf (c : OsCfg) (l : ℕ) : List V × List V :=
  osQCallOf c l (osLvA c l) (osPreQ c l (osLvA c l) (osLvSt c l))

/-- The non-final levels' dispatches into `level_residual` from level `lvl`, in order. -/
def osResCallsL (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) : ℕ → List OsLv → List OsMat →
    ℕ → List (List V × List V)
  | _, [], _, _ => []
  | lvl, lv :: rest, mats, k =>
    let rt := rts.getD lvl []
    let bp := osMatP c.plan mats bd (lvl * ligColsCap) (k + 1)
    ([.n k, .n bp.2.1, .n bp.2.2, .n (rt.getD 2 0), .n (rt.getD 3 0)], osRun (bp.2.2 + 1) 2) ::
      osResCallsL c rts tch ich bd ls la (lvl + 1) rest
        (osResidual c rts tch ich bd ls la lvl lv mats k).2.1 (osResidual c rts tch ich bd ls la lvl lv mats k).2.2

/-- The non-final levels' calls of `level_residual_slow` from level `lvl`, in order. -/
def osSlowCallsL (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) : ℕ → List OsLv → List OsMat →
    ℕ → List (List V × List V)
  | _, [], _, _ => []
  | lvl, lv :: rest, mats, k =>
    osSlowCall1 c rts tch bd lvl lv mats k ::
      osSlowCallsL c rts tch ich bd ls la (lvl + 1) rest
        (osResidual c rts tch ich bd ls la lvl lv mats k).2.1 (osResidual c rts tch ich bd ls la lvl lv mats k).2.2

/-- The non-final levels' dispatches into `level_residual` (`osFinishA`'s), in order. -/
def osLrCalls (c : OsCfg) : List (List V × List V) :=
  let tl := osTail c (osLevels c 0 c.levels (osHead c).2).2
  let st := tl.2.1
  let pt := st.k + 1
  let pts := osPtBlks c pt (pt + 1) tl.2.2 0 pointCap (pt + 2)
  let bs := osBases c tl.2.2 (pts.2 + 1) (pts.2 + 3) (pts.2 + 5) 0 (c.levels.take c.yrLevel)
    (pts.2 + 6)
  osResCallsL c st.rts tl.2.2 (bs.2 + 1) (pts.2 + 1) (pts.2 + 3) (pts.2 + 5) 0 (c.levels.take c.yrLevel)
    st.mats (bs.2 + 3)

/-- The non-final levels' calls of `level_residual_slow` (`osFinishA`'s), in order. -/
def osSlowCalls (c : OsCfg) : List (List V × List V) :=
  let tl := osTail c (osLevels c 0 c.levels (osHead c).2).2
  let st := tl.2.1
  let pt := st.k + 1
  let pts := osPtBlks c pt (pt + 1) tl.2.2 0 pointCap (pt + 2)
  let bs := osBases c tl.2.2 (pts.2 + 1) (pts.2 + 3) (pts.2 + 5) 0 (c.levels.take c.yrLevel)
    (pts.2 + 6)
  osSlowCallsL c st.rts tl.2.2 (bs.2 + 1) (pts.2 + 1) (pts.2 + 3) (pts.2 + 5) 0 (c.levels.take c.yrLevel)
    st.mats (bs.2 + 3)

/-! ## The honest data -/

/-- Level `l`'s `opening_queries` shape. -/
def oqSA (c : OsCfg) (l : ℕ) : Oq := (oqShapeOf (osOqName l (osLvA c l))).oq

/-- The positions a level's squeezes decode per squeeze. -/
abbrev osPerA (c : OsCfg) (l : ℕ) : ℕ := 192 / (osLvA c l).depth

/-- Level `l`'s root, its two cells in `level_roots`. -/
def osRootA (own : List (List E)) (l : ℕ) : E × E :=
  ((osOwnA own osIxRootsA).getD (2 * l) 0, (osOwnA own osIxRootsA).getD (2 * l + 1) 0)

/-- **`level_residual`'s chains** at a non-final level `l`, `μ = mu`, over the stored words: the
positions from the level's offset of the queries' cells with their folds, its row of `basis_d`. -/
def osLrRetA (c : OsCfg) (own : List (List E)) (l : ℕ) (mu : E) : E × E :=
  let lv := osLvA c l
  resFold (lrP lv.logCols fun s ↦ (osOwnA own osIxBdA).getD (l * ligColsCap + s) 0) mu (0, 0) ((List.range lv.queries).map fun k ↦
      ((osOwnA own osIxQposA).getD (lv.posOff + k) 0,
        (osOwnA own osIxQposA).getD (qFold + lv.posOff + k) 0))

/-- `level_after`'s index. -/
abbrev osIxLaA : ℕ := 15

/-- A non-final level `l`'s zero flag, from its stored product of coordinates. -/
def osZA (own : List (List E)) (l : ℕ) : E := zeroOf ((osOwnA own osIxLaA).getD l 0)

/-- **`level_residual_slow`'s sum** at a non-final level `l`, `λ = lam`, the flag `z`, over the
stored words: the positions from the level's offset of the queries' cells, its fold challenges
from `fold_challenges` past its folds, then the tail challenges. -/
def osSlowRetA (c : OsCfg) (own : List (List E)) (l : ℕ) (lam z : E) : E :=
  let lv := osLvA c l
  slowVal lv.queries (lv.prefixLen + c.yrLog) lv.vanish
    (fun k ↦ (osOwnA own osIxQposA).getD (lv.posOff + k) 0)
    (fun t ↦ if t < lv.prefixLen then (osOwnA own osIxFchA).getD (lv.resFoldOff + t) 0
      else (osOwnA own osIxTchA).getD (t - lv.prefixLen) 0) lam z

/-- **The memory holds the buffers** at the base `b`, but the queries' windows' pointers (the
queries' cells from `qWins` to `qMark`, which the decoders write). -/
def OsMemA (rd : K → Option E) (c : OsCfg) (b : ℕ) (own : List (List E)) : Prop :=
  ∀ j < (osSizesL c).length, ∀ i < (osOwnA own j).length,
    ¬ (j = osIxQposA ∧ qWins ≤ i ∧ i < qMark) →
      LoadHolds rd (osPtrA c b j) i ((osOwnA own j).getD i 0)

/-! ## The sponge -/

/-- **The sponge's honest data**: the parameter pointer `fs0` and the state `S0` it names, the
levels' data (`MidW`, `FinWD`: the rounds' and messages' words, the materialized pointers and the
callees' returned ones), the closing rounds' words `tw` and returned pointers `ts`. -/
structure OsSpD where
  fs0 : E
  S0 : KeccakState
  mid : ℕ → MidW
  fin : FinWD
  tw : List (E × E)
  ts : List E

/-- **The sponge's pointers**, which the placement picks: each non-final level's sponge pointer at
its first round (level `0`'s is the parameter pointer), its rounds' returns, the root halves' output
run, `squeeze_point_from`'s return, the positions' pointer and `level_positions`' return (`MidW.aR`,
`ts`, `t1`, `t2`, `aP`, `tq`); the final level's (`FinWD.aR`, `ts`, `t`, `tq`); the closing rounds'
returns. -/
structure OsPtrs where
  mid : ℕ → E × List E × E × E × E × E
  fin : E × List E × E × E
  ts : List E

/-- The sponge's honest data with the pointers `P`: level `0`'s first round at the parameter pointer,
the final level's message at its last round's return. -/
def OsSpD.withP (Sp : OsSpD) (P : OsPtrs) : OsSpD where
  fs0 := Sp.fs0
  S0 := Sp.S0
  mid l := ⟨(Sp.mid l).pairs, (P.mid l).2.1, if l = 0 then Sp.fs0 else (P.mid l).1, (Sp.mid l).x0,
    (Sp.mid l).x1, (Sp.mid l).y0, (Sp.mid l).nq, (Sp.mid l).r0, (Sp.mid l).r1, (P.mid l).2.2.1,
    (P.mid l).2.2.2.1, (P.mid l).2.2.2.2.1, (P.mid l).2.2.2.2.2⟩
  fin := ⟨Sp.fin.pairs, P.fin.2.1, P.fin.1, Sp.fin.poly, Sp.fin.nq, Sp.fin.r0, Sp.fin.r1, Sp.fin.pH,
    (P.fin.1 :: P.fin.2.1).getD Sp.fin.pairs.length 0, P.fin.2.2.1, P.fin.2.2.2⟩
  tw := Sp.tw
  ts := P.ts

/-- The state the sponge holds entering level `l`: `S0`, then each non-final level's `λ` run. -/
def osLvStA (c : OsCfg) (Sp : OsSpD) : ℕ → KeccakState
  | 0 => Sp.S0
  | l + 1 => (Sp.mid l).SL (osLvA c l) (osLvStA c Sp l) 0

/-- The state after level `l`'s rounds. -/
def osMsgInA (c : OsCfg) (Sp : OsSpD) (l : ℕ) : KeccakState :=
  if l = c.yrLevel then Sp.fin.S1 (osLvStA c Sp l) 0 else (Sp.mid l).S1 (osLvStA c Sp l) 0

/-- The final level's message: its polynomial's words and the query nonce. -/
def osMsgA (Sp : OsSpD) : List E × E := (Sp.fin.poly, Sp.fin.nq)

/-- The state the final level's `opening_message` leaves. -/
def osMsgOutA (c : OsCfg) (Sp : OsSpD) : KeccakState := Sp.fin.S2 (osLvStA c Sp c.yrLevel) 0

/-- The state round `j` of a level starts from: `S`, then the rounds before. -/
def osRndStA (pairs : List (E × E)) (S : KeccakState) (j : ℕ) : KeccakState :=
  (pairs.take j).foldl tailState S

/-- Round `j`'s sponge pointer: the first round's `aR`, then the round before's return. -/
def osRndPtrA (aR : E) (ts : List E) (j : ℕ) : E := (aR :: ts).getD j 0

/-- A closing round's state: its two words absorbed, its challenge squeezed. -/
def osTailStepA (S : KeccakState) (w : E × E) : KeccakState :=
  ((⟨S, []⟩ : Fs).absorbAll [w.1, w.2] dsObserve).squeeze.2.state

/-- The state closing round `j` starts from: the final level's after its positions, then the rounds
before. -/
def osTailStA (c : OsCfg) (Sp : OsSpD) (j : ℕ) : KeccakState :=
  (Sp.tw.take j).foldl osTailStepA (Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c Sp c.yrLevel) 0)

/-- **What the memory holds for the sponge**: the state `S0` at the parameter pointer; at each
level each round's returned run holding the state after it, and past level `0` the first
round's materialized run holding the state entering the level; at a non-final level the root
halves' output run (`MidW.t1`), `squeeze_point_from`'s returned run, the positions'
materialized pointer and `level_positions`' return; at the final level the run `opening_message`
returns and `level_positions`' return; the closing rounds' returns; each holding its state
(`MidC`'s and `FinC`'s memory facts). -/
def OsSpMemA (rd : Reader) (c : OsCfg) (Sp : OsSpD) : Prop :=
  PtrAt rd Sp.fs0 Sp.S0 ∧
  (∀ l < c.yrLevel,
    (∀ j < (Sp.mid l).pairs.length,
      RunHeld rd ((Sp.mid l).ts.getD j 0) (osRndStA (Sp.mid l).pairs (osLvStA c Sp l) (j + 1))) ∧
      RunHeld rd (Sp.mid l).t1 ((Sp.mid l).P1 (osLvStA c Sp l) 0) ∧
      RunHeld rd (Sp.mid l).t2 ((Sp.mid l).S2s (osLvA c l) (osLvStA c Sp l) 0) ∧
      RunHeld rd (Sp.mid l).aP ((Sp.mid l).S2 (osLvA c l) (osLvStA c Sp l) 0) ∧
      PtrAt rd (Sp.mid l).tq ((Sp.mid l).S3 (osLvA c l) (osLvStA c Sp l) 0) ∧
      (0 < l → RunHeld rd (Sp.mid l).aR (osLvStA c Sp l))) ∧
  (∀ j < Sp.fin.pairs.length,
    RunHeld rd (Sp.fin.ts.getD j 0) (osRndStA Sp.fin.pairs (osLvStA c Sp c.yrLevel) (j + 1))) ∧
  (0 < c.yrLevel → RunHeld rd Sp.fin.aR (osLvStA c Sp c.yrLevel)) ∧
  RunHeld rd Sp.fin.t (osMsgOutA c Sp) ∧
  PtrAt rd Sp.fin.tq (Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c Sp c.yrLevel) 0) ∧
  ∀ j < c.yrLog, RunHeld rd (Sp.ts.getD j 0) (osTailStA c Sp (j + 1))

/-- A memory holding the caller's words: the words at the cursor, the window table, the buffers at
`b`, the sponge's. -/
def OsMemQ (c : OsCfg) (b : ℕ) (own : List (List E)) (cur tabs : E) (xs : List E) (Sp : OsSpD)
    (rd : Reader) : Prop :=
  ReadsAt rd cur xs ∧ WinTabs rd tabs ∧ OsMemA rd c b own ∧ OsSpMemA rd c Sp

/-- A named callee's loads and capacity cells, fixed on every memory holding the caller's words. -/
def OsFixedA (c : OsCfg) (b : ℕ) (own : List (List E)) (cur tabs : E) (xs : List E) (Sp : OsSpD)
    (K : OsKind) (a : List E) : Prop :=
  (∀ q ∈ K.spec, ∃ ws : List E, ws.length = q.2 ∧ ∀ rd', OsMemQ c b own cur tabs xs Sp rd' →
    ReadsAt rd' (a.getD q.1 0) ws) ∧
  ∀ i ∈ K.capArgs, ∃ ws : List E, ws.length = 5 ∧ ∀ rd', OsMemQ c b own cur tabs xs Sp rd' →
    ∀ j < 5, LoadHolds rd' (a.getD i 0) (8 + j) (ws.getD j 0)

/-- **The callee relation and memory the body holds on.** -/
def OsHA (C : CallRel) (rd : Reader) (c : OsCfg) (b : ℕ) (own : List (List E)) (cur tabs : E)
    (xs : List E) (Sp : OsSpD) : Prop :=
  OsMemQ c b own cur tabs xs Sp rd ∧
    (∀ f K, osKindOf f = some K → ∀ a r, K.Pre rd a r → OsFixedA c b own cur tabs xs Sp K a →
      C f a r) ∧
    ∀ f a r, osKindOf f = none → C f a r

/-- The per-level data the helpers' dispatches carry: `level_positions`' first word, the state its
squeezes start from, its sponge pointer and return; `λ` and `μ`. -/
structure OsLvData where
  w0 : E
  S : KeccakState
  ptr : E
  ret : E
  lam : E
  mu : E

/-- Level `l`'s helpers' data, from the sponge's honest data. -/
def osLvDA (c : OsCfg) (Sp : OsSpD) (l : ℕ) : OsLvData :=
  let lv := osLvA c l
  let S := osLvStA c Sp l
  if l = c.yrLevel then
    ⟨challengeOf (Sp.fin.S2 S 0), Sp.fin.S2 S 0, Sp.fin.t, Sp.fin.tq, 0, 0⟩
  else
    ⟨challengeOf ((Sp.mid l).S2 lv S 0), (Sp.mid l).S2 lv S 0, (Sp.mid l).aP, (Sp.mid l).tq,
      (Sp.mid l).lam lv S 0, lamInvOf ((Sp.mid l).lam lv S 0)⟩

/-- **The helpers' dispatches at their honest values** under `σ'`, the buffers at `b`, level 0's
`z` zero lanes. -/
def OsHelperVals (c : OsCfg) (b : ℕ) (tabs : E) (own : List (List E)) (D : ℕ → OsLvData) (z : ℕ)
    (σ' : Val) : Prop :=
  ∀ l < c.levels.length,
    (osLpCallOf c l).1.map σ' = [(D l).w0, (D l).ptr,
      osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff, tabs, gen ^ (osLvA c l).squeezes] ∧
    (osLpCallOf c l).2.map σ' = [(D l).ret] ∧
    (osLqCallOf c l).1.map σ' =
      [if l = c.yrLevel then 0 else (D l).lam,
        osPtrA c b osIxFchA * gen ^ (osLvA c l).foldsOff, osHsPtrA c b l,
        osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff, gen ^ z, tabs] ∧
    (osLqCallOf c l).2.map σ' =
      [(osRootA own l).1, (osRootA own l).2,
        (if l = c.yrLevel then 0 else (D l).lam) ^ (osLvA c l).queries] ∧
    (l < c.yrLevel →
      ((osLrCalls c).getD l ([], [])).1.map σ' =
        [osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff,
          osPtrA c b osIxBdA * gen ^ (l * ligColsCap), (D l).mu,
          gen ^ ((osLvA c l).queries / resBatch), gen ^ ((osLvA c l).queries % resBatch)] ∧
      ((osLrCalls c).getD l ([], [])).2.map σ' =
        [(osLrRetA c own l (D l).mu).1, (osLrRetA c own l (D l).mu).2] ∧
      ((osSlowCalls c).getD l ([], [])).1.map σ' =
        [osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff,
          osPtrA c b osIxFchA * gen ^ (osLvA c l).resFoldOff, osPtrA c b osIxTchA, (D l).lam,
          osZA own l, gen ^ ((osLvA c l).queries / resBatch), gen ^ ((osLvA c l).queries % resBatch)] ∧
      ((osSlowCalls c).getD l ([], [])).2.map σ' = [osSlowRetA c own l (D l).lam (osZA own l)])

/-- **What the body returns and allocates** under `σ'`, the buffers at `b`: the returns, the
buffers' sizes and pointers, the helpers' dispatches, and the lane count's two small powers `g^e1`,
`g^e2` (`assert_small_g_power`'s arguments). -/
def OsOutA (c : OsCfg) (b : ℕ) (tabs tgt inn res : E) (own : List (List E)) (D : ℕ → OsLvData)
    (z e1 e2 : ℕ) (σ' : Val) : Prop :=
  (osBodyRet c).map σ' = [tgt, osPtrA c b osIxPtA, osPtrA c b osIxPt1A, inn, res] ∧
  ((osBodyA c).filterMap Main.Stmt.allocSz).map (fun x ↦ x.2.elim id fun s ↦ logG (σ' s)) =
    osSizesL c ∧
  (((osBodyA c).filterMap Main.Stmt.allocSz).map Prod.fst).map σ' =
    (bases b (osSizesL c)).map (fun e ↦ ofK (addressOfIndex e)) ∧
  OsHelperVals c b tabs own D z σ' ∧
  σ' (.n (osRest c)) = gen ^ e1 ∧ σ' (.n (osOver c)) = gen ^ e2

/-- The call statements' condition, selector, arguments and returns. -/
def Stmt.callVarsS : Stmt → Option (List V)
  | .call _ a r => some (a ++ r)
  | .callIf cv _ a => some (cv :: a)
  | .dispatch x _ a r => some (x :: a ++ r)
  | _ => none

/-- Every load of the body reads a word the caller's memory facts fix. -/
def OsLoadsIn (c : OsCfg) (b : ℕ) (own : List (List E)) (cur tabs : E) (xs : List E) (Sp : OsSpD)
    (σ' : Val) : Prop :=
  ∀ q ∈ (osBodyA c).filterMap Stmt.loadS, ∃ v : E, ∀ rd', OsMemQ c b own cur tabs xs Sp rd' →
    LoadHolds rd' (σ' q.1) q.2 v

/-! ## The named callees at their honest values -/

/-- Level `l` before its positions: its `level_rate` values, its rounds, its message, its query grind. -/
def osPreA (c : OsCfg) (l : ℕ) : List Stmt :=
  let lv := osLvA c l
  let rt := osRates c l (osLvSt c l)
  let f := osRounds c lv.foldsOff lv.folds rt.2
  let m := if l = c.yrLevel then osFinalMsg c f.2 else osCommit c l lv f.2
  rt.1 ++ f.1 ++ m.1 ++ (osQGrind m.2).1

/-- The closing rounds' frames. -/
def osTlCallsA (c : OsCfg) : List (Option V × FnId × List V × List V) :=
  (osTail c (osLevels c 0 c.levels (osHead c).2).2).1.filterMap Main.Stmt.callS

/-- **`opening_message`'s call at its honest values** from `S` on the words and nonce `m`, through
the pointer `t`, returning the pointer `t'` (`omRets`); on every memory `M` holds, the words and the
nonce at the cursor, the words at `out`. -/
def OmHonA (M : Reader → Prop) (S : KeccakState) (m : List E × E) (n : ℕ) (t t' : E) (a r : List E) :
    Prop :=
  m.1.length = n ∧ ∃ cu out, a = [t, cu, out] ∧ r = omRets S m.1 (some m.2) cu (n + 1) t' ∧
    ∀ rd, M rd → ReadsAt rd cu (m.1 ++ [m.2]) ∧ ReadsAt rd out m.1

/-- **`squeeze_point_from`'s call at its honest values** from `S`, through the pointer `t`,
returning the pointer `t'`: on every memory `M` holds, the point holding the first challenge and
the `n - 1` squeezes from `S`. -/
def SpfHonA (M : Reader → Prop) (S : KeccakState) (n : ℕ) (t t' : E) (a r : List E) : Prop :=
  ∃ z p, a = [t, z, p] ∧ r = [t'] ∧ ∀ rd, M rd → ReadsAt rd p (z :: ((⟨S, []⟩ : Fs).squeezeN (n - 1)).1)

/-- **`plain_round`'s call at its honest values** from `S` on the words `w`, through the pointer
`t`, returning the pointer `t'` (`tailRets`); on every memory `M` holds, the words at the cursor. -/
def OtrHonA (M : Reader → Prop) (S : KeccakState) (w : E × E) (t t' : E) (a r : List E) : Prop :=
  ∃ p cl, a = [t, p, cl] ∧ r = tailRets S p cl w t' ∧ ∀ rd, M rd → ReadsAt rd p [w.1, w.2]

/-- Level `l`'s rounds' words, their sponge pointer at the first round and their returns. -/
def osPairsA (c : OsCfg) (Sp : OsSpD) (l : ℕ) : List (E × E) :=
  if l = c.yrLevel then Sp.fin.pairs else (Sp.mid l).pairs
def osARA (c : OsCfg) (Sp : OsSpD) (l : ℕ) : E := if l = c.yrLevel then Sp.fin.aR else (Sp.mid l).aR
def osTsA (c : OsCfg) (Sp : OsSpD) (l : ℕ) : List E := if l = c.yrLevel then Sp.fin.ts else (Sp.mid l).ts

/-- Level `l`'s rounds' frames. -/
def osRndCallsA (c : OsCfg) (l : ℕ) : List (Option V × FnId × List V × List V) :=
  let lv := osLvA c l
  (osRounds c lv.foldsOff lv.folds (osRates c l (osLvSt c l)).2).1.filterMap Main.Stmt.callS

/-- A memory holding the caller's words at the cursor and its buffers at `b`. -/
def OsMemC (c : OsCfg) (b : ℕ) (own : List (List E)) (cur : E) (xs : List E) (rd : Reader) : Prop :=
  ReadsAt rd cur xs ∧ OsMemA rd c b own

/-- **The named calls at their honest values** under `σ`: level `l`'s round `j` from the state after
the rounds before it on its words, through the round before's return; the final level's
`opening_message` from the state after its rounds on its polynomial and nonce, through its
message's pointer; a non-final level's `squeeze_point_from` from its root halves' permutation,
through their output run; closing round `j` from `osTailStA` on the words `tw[j]`, through the final
level's positions' returned pointer, then the closing rounds'; each returning its pointer of `Sp`,
its other reads on every memory holding the caller's words at the cursor and its buffers. -/
def OsNamedA (c : OsCfg) (b : ℕ) (own : List (List E)) (cur : E) (xs : List E) (Sp : OsSpD)
    (σ : Val) : Prop :=
  (∀ l < c.levels.length, ∀ j < (osLvA c l).folds, ∀ x ∈ (osRndCallsA c l)[j]?,
    OtrHonA (OsMemC c b own cur xs) (osRndStA (osPairsA c Sp l) (osLvStA c Sp l) j)
      ((osPairsA c Sp l).getD j (0, 0)) (osRndPtrA (osARA c Sp l) (osTsA c Sp l) j)
      ((osTsA c Sp l).getD j 0) (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
  (∀ l < c.levels.length, ∀ x ∈ (osPreA c l).filterMap Main.Stmt.callS,
    (∀ n nonce, osKindOf x.2.1 = some (.msg n nonce) →
      OmHonA (OsMemC c b own cur xs) (osMsgInA c Sp l) (osMsgA Sp) n Sp.fin.aF Sp.fin.t
        (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
    ∀ n, osKindOf x.2.1 = some (.spf n) →
      SpfHonA (OsMemC c b own cur xs) ((Sp.mid l).P1 (osLvStA c Sp l) 0) n (Sp.mid l).t1 (Sp.mid l).t2
        (x.2.2.1.map σ) (x.2.2.2.map σ)) ∧
  ∀ j < c.yrLog, ∀ x ∈ (osTlCallsA c)[j]?,
    OtrHonA (OsMemC c b own cur xs) (osTailStA c Sp j) (Sp.tw.getD j (0, 0)) ((Sp.fin.tq :: Sp.ts).getD j 0)
      (Sp.ts.getD j 0) (x.2.2.1.map σ) (x.2.2.2.map σ)

/-- **The body's frame addresses at the sponge's pointers** under `σ`: its `frameAddr`s in body
order are, level by level, past level `0` the first round's pointer, then at a non-final level the
root halves' output run and the positions' pointer. -/
def OsAddrA (c : OsCfg) (Sp : OsSpD) (σ : Val) : Prop :=
  let fr := (osBodyA c).filterMap Main.Stmt.addrS
  (∀ l < c.yrLevel, σ (fr.getD (3 * l) default).1 = (Sp.mid l).t1 ∧
    σ (fr.getD (3 * l + 1) default).1 = (Sp.mid l).aP) ∧
  ∀ l, 0 < l → l ≤ c.yrLevel →
    σ (fr.getD (3 * l - 1) default).1 = osARA c Sp l

/-! ## The body's calls at their honest values -/

/-- The cursor's offset at level `l`'s start: the words of the levels before it (a level's rounds,
two words each; a non-final level's root halves, OOD value and query nonce; the final level's
polynomial and nonce), the closing rounds' at `l = levels`. -/
def osCurOffA (c : OsCfg) : ℕ → ℕ
  | 0 => 0
  | l + 1 => osCurOffA c l + (if l = c.yrLevel then 2 * (osLvA c l).folds + (c.yrLen + 1)
      else 2 * (osLvA c l).folds + 4)

/-- **The named callees' reads at their honest values** on a memory, the buffers at `b`: level
`l`'s rounds' words at its cursor; the final level's polynomial and nonce at its cursor (past its
rounds) and the polynomial in `final_msg`; a non-final level's root halves, OOD value and query
nonce at its cursor and its out-of-domain point at its `ood_z` slot (the halves' permutation's
challenge, then the squeezes after it); closing round `j`'s two words at its cursor. -/
def OsNamedR (c : OsCfg) (b : ℕ) (cur : E) (Sp : OsSpD) (rd : Reader) : Prop :=
  (∀ l < c.levels.length,
    (∀ j < (osLvA c l).folds, ReadsAt rd (cur * gen ^ osCurOffA c l * gen ^ (2 * j))
      [((osPairsA c Sp l).getD j (0, 0)).1, ((osPairsA c Sp l).getD j (0, 0)).2]) ∧
    (l = c.yrLevel → ReadsAt rd (MidW.cur1 (osLvA c l) (cur * gen ^ osCurOffA c l)) (Sp.fin.poly ++ [Sp.fin.nq]) ∧
      ReadsAt rd (osPtrA c b 0) Sp.fin.poly) ∧
    (l ≠ c.yrLevel → ReadsAt rd (MidW.cur1 (osLvA c l) (cur * gen ^ osCurOffA c l))
        [(Sp.mid l).x0, (Sp.mid l).x1, (Sp.mid l).y0, (Sp.mid l).nq] ∧
      ReadsAt rd (osPtrA c b osIxOodA * gen ^ ((l + 1) * ligColsCap))
        (challengeOf ((Sp.mid l).P1 (osLvStA c Sp l) 0) ::
          ((⟨(Sp.mid l).P1 (osLvStA c Sp l) 0, []⟩ : Fs).squeezeN ((osLvA c l).logCols - 1)).1))) ∧
  ∀ j < c.yrLog, ReadsAt rd (cur * gen ^ osCurOffA c c.levels.length * gen ^ (2 * j))
    [(Sp.tw.getD j (0, 0)).1, (Sp.tw.getD j (0, 0)).2]

/-- Non-final level `l`'s guest data at the base `b`: the sponge's words and pointers, the cap's
root from the buffers. -/
def osMidWA (own : List (List E)) (Sp : OsSpD) (l : ℕ) : MidW :=
  ⟨(Sp.mid l).pairs, (Sp.mid l).ts, (Sp.mid l).aR, (Sp.mid l).x0, (Sp.mid l).x1, (Sp.mid l).y0,
    (Sp.mid l).nq, (osRootA own l).1, (osRootA own l).2, (Sp.mid l).t1, (Sp.mid l).t2, (Sp.mid l).aP,
    (Sp.mid l).tq⟩

/-- The final level's guest data at the base `b`: its cap's root, its normalized polynomial's
pointer. -/
def osFinWA (c : OsCfg) (b : ℕ) (own : List (List E)) (Sp : OsSpD) : FinWD :=
  ⟨Sp.fin.pairs, Sp.fin.ts, Sp.fin.aR, Sp.fin.poly, Sp.fin.nq, (osRootA own c.yrLevel).1,
    (osRootA own c.yrLevel).2, osPtrA c b osIxLaneA, Sp.fin.aF, Sp.fin.t, Sp.fin.tq⟩

/-- Non-final level `l`'s basis product, as the buffers hold it. -/
def osLaA (own : List (List E)) (l : ℕ) : E := (osOwnA own osIxLaA).getD l 0

/-- **The finish's calls' values** at the base `b`: `fold_final_msg` on the final message and the
tail challenges returning `res`, each non-final level's basis row's `is_zero`, then each level's
`level_residual`, the `is_zero` of its basis product and `level_residual_slow`. -/
def osFinCVA (c : OsCfg) (b : ℕ) (own : List (List E)) (D : ℕ → OsLvData) (res : E) : List (List E) :=
  [osPtrA c b 0, osPtrA c b osIxTchA, res] ::
    ((List.range c.yrLevel).map fun l ↦ [osLaA own l, zeroOf (osLaA own l)]) ++
    (List.range c.yrLevel).flatMap fun l ↦
      [[osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff,
          osPtrA c b osIxBdA * gen ^ (l * ligColsCap), (D l).mu,
          gen ^ ((osLvA c l).queries / resBatch), gen ^ ((osLvA c l).queries % resBatch),
          (osLrRetA c own l (D l).mu).1, (osLrRetA c own l (D l).mu).2],
        [osLaA own l, zeroOf (osLaA own l)],
        [osPtrA c b osIxQposA * gen ^ (osLvA c l).posOff,
          osPtrA c b osIxFchA * gen ^ (osLvA c l).resFoldOff, osPtrA c b osIxTchA, (D l).lam,
          osZA own l, gen ^ ((osLvA c l).queries / resBatch), gen ^ ((osLvA c l).queries % resBatch),
          osSlowRetA c own l (D l).lam (osZA own l)]]

/-- **The body's calls' values** in body order (`Stmt.callVarsS`, each call's arguments then its
returns, a dispatch's selector first), on the arguments `args`, the buffers at `b`, the sponge's
data `Sp`, the claim `tcl` entering the closing rounds and the finish's `res`: the head's two
`assert_small_g_power`, each level's (`cvMid`, `cvFin` at its guest data `osMidWA`, `osFinWA`),
the closing rounds' (`tailCV`), the finish's (`osFinCVA`). -/
def osCVA (c : OsCfg) (args : List E) (b : ℕ) (cur tabs : E) (own : List (List E)) (z e1 e2 : ℕ)
    (Sp : OsSpD) (lcl : ℕ → E) (tcl res : E) : List (List E) :=
  [[gen ^ e1, args.getD 8 0], [gen ^ e2, args.getD 8 0]] ++
    (List.range c.levels.length).flatMap (fun l ↦
      if l = c.yrLevel then
        cvFin c (osLvA c l) (osLvStA c Sp l) (lcl l) (cur * gen ^ osCurOffA c l) (osFinWA c b own Sp)
          (args.getD 0 0) (osPtrA c b 0) (osPtrA c b osIxFchA) (osPtrA c b osIxQposA) tabs (gen ^ z)
      else
        cvMid l (osLvA c l) (osLvStA c Sp l) (lcl l) (cur * gen ^ osCurOffA c l) (osMidWA own Sp l)
          (args.getD 0 0) (osPtrA c b osIxOodA) (osPtrA c b osIxFchA) (osPtrA c b osIxQposA) tabs
          (gen ^ z)) ++
    tailCV Sp.tw (Sp.fin.S3 (osLvA c c.yrLevel) (osLvStA c Sp c.yrLevel) 0) Sp.fin.tq tcl
      (cur * gen ^ osCurOffA c c.levels.length) Sp.ts ++
    osFinCVA c b own (osLvDA c Sp) res

/-- **The body's completeness at honest values**, as the placed lift takes it. -/
structure OsHonestA (c : OsCfg) (args : List E) (cur tabs : E) (xs : List E) (tgt inn res : E)
    (pt pt1 : List E) where
  own : List (List E)
  own_len : List.Forall₂ (fun w s ↦ w.length = s) own (osSizesL c)
  own_pt : osOwnA own osIxPtA = pt
  own_pt1 : osOwnA own osIxPt1A = pt1
  /-- The sponge's honest data, its pointer the second argument; its other pointers are the
  placement's (`OsSpD.withP`). -/
  Sp : OsSpD
  sp_arg : args.getD 1 0 = Sp.fs0
  /-- The positions the decoders store: squeeze `j`'s position `i`. -/
  posW : ∀ l < c.levels.length, ∀ j < (osLvA c l).squeezes, ∀ i < osPerA c l,
    (osOwnA own osIxQposA).getD ((osLvA c l).posOff + j * osPerA c l + i) 0 =
      eOfNat (qwPosOf (osLvA c l).depth (sqSample (osLvDA c Sp l).w0 (osLvDA c Sp l).S j) i)
  capW : ℕ → List E
  flW : ℕ → List E
  /-- Level `l`'s fold challenges, and the final level's normalized polynomial. -/
  alphas : ℕ → List E
  hsv : ℕ → List E
  /-- Level `l`'s sampled positions, by query. -/
  qs : ℕ → ℕ → ℕ
  /-- Level `l`'s distinct positions: their count, then by rank `j` the position, the query that
  opens it, its row and its siblings below the cap. -/
  nd : ℕ → ℕ
  ops : ℕ → ℕ → ℕ
  slot : ℕ → ℕ → ℕ
  rows : ℕ → ℕ → List K
  sibs : ℕ → ℕ → List Digest256
  /-- Level `l`'s repeats, `queries - nd l` of them: the repeating query and the query that
  opened its position. -/
  reps : ℕ → ℕ → ℕ × ℕ
  /-- Level 0's zero lanes, which its rows lead with, and the exponents of the lane count's two
  small powers. -/
  z : ℕ
  e1 : ℕ
  e2 : ℕ
  z_lt : z < l0Zeros
  e1_lt : e1 < 2 ^ 36
  e2_lt : e2 < 2 ^ 36
  rows0 : ∀ j < nd 0, (rows 0 j).take z = List.replicate z 0
  rows_len : ∀ l < c.levels.length, ∀ j < nd l,
    (rows l j).length = rowLen (oqSA c l).base (oqSA c l).folds
  alphas_len : ∀ l < c.levels.length, (alphas l).length = (oqSA c l).folds
  hsv_len : (hsv c.yrLevel).length = 2 ^ (osLvA c c.yrLevel).logCols
  qs_eq : ∀ l < c.levels.length, ∀ k < (osLvA c l).queries,
    qs l k = qwPosOf (osLvA c l).depth (sqSample (osLvDA c Sp l).w0 (osLvDA c Sp l).S (k / osPerA c l))
      (k % osPerA c l)
  nd_pos : ∀ l < c.levels.length, 1 ≤ nd l
  nd_le : ∀ l < c.levels.length, nd l ≤ (osLvA c l).queries
  ops_lt : ∀ l < c.levels.length, ∀ j < nd l, ops l j < 2 ^ (osLvA c l).depth
  ops_mono : ∀ l < c.levels.length, ∀ j, j + 1 < nd l → ops l j < ops l (j + 1)
  slot_ok : ∀ l < c.levels.length, ∀ j < nd l,
    slot l j < (osLvA c l).queries ∧ qs l (slot l j) = ops l j
  reps_ok : ∀ l < c.levels.length, ∀ r < (osLvA c l).queries - nd l,
    (reps l r).1 < (osLvA c l).queries ∧ (∃ j < nd l, slot l j = (reps l r).2) ∧
      qs l (reps l r).1 = qs l (reps l r).2
  /-- The openers and the repeating queries are every query, once. -/
  cover : ∀ l < c.levels.length,
    ((List.range (nd l)).map (slot l) ++
      (List.range ((osLvA c l).queries - nd l)).map fun r ↦ (reps l r).1).Perm
        (List.range (osLvA c l).queries)
  sibs_len : ∀ l < c.levels.length, ∀ j < nd l, (sibs l j).length = (oqSA c l).pd
  /-- Two neighbouring positions parting below the cap, at level `t`: each one's sibling there is
  the other's node, and above it they have the same siblings. -/
  ties : ∀ l < c.levels.length, ∀ j, j + 1 < nd l →
    let t := Nat.log2 (ops l (j + 1) ^^^ ops l j)
    t < (oqSA c l).pd →
      (sibs l (j + 1)).getD t default =
          climbD (merkleLeafDigest (rows l j)) (ops l j) ((sibs l j).take t) ∧
        (sibs l j).getD t default =
          climbD (merkleLeafDigest (rows l (j + 1))) (ops l (j + 1)) ((sibs l (j + 1)).take t) ∧
        ∀ k, t < k → k < (oqSA c l).pd →
          (sibs l (j + 1)).getD k default = (sibs l j).getD k default
  /-- The hinted cap and flags, checked to the level's root, each opened position's leaf climbed
  to its cap leaf, which is flagged. -/
  caps : ∀ l < c.levels.length,
    (capW l).length = 4 * 2 ^ (osLvA c l).capDepth ∧
    (flW l).length = 2 * 2 ^ (osLvA c l).capDepth ∧
    (∀ (rd : Reader) (CAP FL : E), ReadsAt rd CAP (capW l) → ReadsAt rd FL (flW l) →
      MeaningVerifyMerkleCap (osLvA c l).capDepth rd [CAP, FL] [(osRootA own l).1, (osRootA own l).2]) ∧
    ∀ j < nd l,
      (capW l).getD (2 * (2 ^ (osLvA c l).capDepth + ops l j / 2 ^ (oqSA c l).pd)) 0 =
        (digestHalves (climbD (merkleLeafDigest (rows l j)) (ops l j) (sibs l j))).1 ∧
      (capW l).getD (2 * (2 ^ (osLvA c l).capDepth + ops l j / 2 ^ (oqSA c l).pd) + 1) 0 =
        (digestHalves (climbD (merkleLeafDigest (rows l j)) (ops l j) (sibs l j))).2 ∧
      (flW l).getD (2 ^ (osLvA c l).capDepth + ops l j / 2 ^ (oqSA c l).pd) 0 = 1
  /-- The queries' marks: `1` at an opener, `g^(r + 1)` at repeat `r`. -/
  marks : ∀ l < c.levels.length,
    (∀ j < nd l, (osOwnA own osIxQposA).getD (qMark + (osLvA c l).posOff + slot l j) 0 = 1) ∧
    ∀ r < (osLvA c l).queries - nd l,
      (osOwnA own osIxQposA).getD (qMark + (osLvA c l).posOff + (reps l r).1) 0 = gen ^ (r + 1)
  /-- The queries' folds: each query's is its position's row's. -/
  folds : ∀ l < c.levels.length, ∀ j < nd l, ∀ k < (osLvA c l).queries, qs l k = ops l j →
    (osOwnA own osIxQposA).getD (qFold + (osLvA c l).posOff + k) 0 =
      foldRow (lanesOf (oqSA c l).base (rows l j)) (alphas l)
  /-- The final level's folds are the final polynomial's values, as `final_folds` evaluates them
  from the normalized polynomial `hsv` (`ffVal`). -/
  finals : ∀ j < nd c.yrLevel,
    foldRow (lanesOf (oqSA c c.yrLevel).base (rows c.yrLevel j)) (alphas c.yrLevel) =
      ffVal (osLvA c c.yrLevel).logCols (hsv c.yrLevel) (eOfNat (ops c.yrLevel j))
  qMem : ∀ b (rd : Reader), OsMemA rd c b own → ∀ l < c.levels.length,
    ReadsAt rd (osPtrA c b osIxFchA * gen ^ (osLvA c l).foldsOff) (alphas l) ∧
    (l = c.yrLevel → WordsAt rd (osHsPtrA c b l) (hsv l))
  /-- The claim entering each level, and the closing rounds. -/
  lcl : ℕ → E
  tcl : E
  /-- `fold_final_msg` on the final message and the tail challenges returns `res`. -/
  ffm_ok : ∀ b (rd : Reader), OsMemC c b own cur xs rd →
    MeaningFoldFinalMsg c.yrLog rd [osPtrA c b 0, osPtrA c b osIxTchA] [res]
  /-- The named callees' reads (`plain_round`'s, `opening_message`'s, `squeeze_point_from`'s) at their
  honest values. -/
  named_ok : ∀ b (rd : Reader), OsMemC c b own cur xs rd → OsNamedR c b cur Sp rd
  /-- Each level's rounds' words, one pair a fold; the final level's polynomial. -/
  pairs_len : ∀ l < c.levels.length, (osPairsA c Sp l).length = (osLvA c l).folds
  poly_len : Sp.fin.poly.length = c.yrLen
  /-- One pair of words per closing round. -/
  tw_len : Sp.tw.length = c.yrLog
  body : ∀ b (P : OsPtrs) (rd0 : Reader), LowDef 11 rd0 →
    ∃ (kEnd : ℕ) (f : ℕ → E), ∀ (C : CallRel) (rd : Reader), OsHA C rd c b own cur tabs xs (Sp.withP P) →
      LowAgree rd rd0 → BlkF C rd (Val.ofArgs args) 9 kEnd f (osBodyA c) (fun σ' ↦
        OsOutA c b tabs tgt inn res own (osLvDA c (Sp.withP P)) z e1 e2 σ' ∧
        ((osBodyA c).filterMap Stmt.callVarsS).map (·.map σ') =
          osCVA c args b cur tabs own z e1 e2 (Sp.withP P) lcl tcl res ∧
        OsLoadsIn c b own cur tabs xs (Sp.withP P) σ' ∧ WinEx (osBodyA c) σ' ∧
        OsNamedA c b own cur xs (Sp.withP P) σ' ∧ OsAddrA c (Sp.withP P) σ')

/-- Level `l`'s helpers' data of the honest data at the pointers `P`. -/
abbrev OsHonestA.D {c : OsCfg} {args : List E} {cur tabs : E} {xs : List E} {tgt inn res : E}
    {pt pt1 : List E} (H : OsHonestA c args cur tabs xs tgt inn res pt pt1) (P : OsPtrs) (l : ℕ) :
    OsLvData :=
  osLvDA c (H.Sp.withP P) l

/-- The state after round `j + 1` is round `j`'s, run through pair `j`. -/
theorem osRndStA_succ {pairs : List (E × E)} {S : KeccakState} {j : ℕ} (hj : j < pairs.length) :
    osRndStA pairs S (j + 1) = tailState (osRndStA pairs S j) (pairs.getD j (0, 0)) := by
  simp only [osRndStA, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil, List.getD_eq_getElem?_getD, Option.getD_some]

end
end LeanVM.Guest.B1
