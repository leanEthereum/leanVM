/-
  LeanVM.Guest.B1.Whir.Template

  The core IR of `open_stacked`, generated from a size's configuration as the expansion numbers
  it: the levels (fold rounds, the next commitment or the final lane, the query positions' dispatch,
  `λ`, the high part, the queries' dispatch, the glue), the closing rounds, the point, the induced
  bases, the residual chains' dispatches and the out-of-domain weights.
-/

module

public import LeanVM.Guest.B1.Whir.Config
public import LeanVM.Guest.B1.Whir.Split
public import LeanVM.Guest.Word
public import LeanVM.Guest.Pow
public import LeanVM.Guest.Renumber
public import LeanVM.Guest.GuestConst
public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.B1.Bits.GrindT
public import LeanVM.Guest.QueryRecord
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.«level_positions__L_loop0»
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.Data.NameStrings

/-!
# The template of `open_stacked`

`osBody c` is the body of `open_stacked__L{c.m}` (`lean_ethereum.py`, `open_stacked`, G below) at
the configuration `c = osCfg m`, value by value as the expansion numbers it: every block takes the
state `OsSt` (the first free value `k`, the sponge's capacity cells, the cursor as a base value and
a word offset, the running claim, the shifted pointers materialized so far) and returns the next,
with the values later blocks read (`OsSt`'s transient fields). The body depends on the size alone:
where a rate changes a level's shape it dispatches on the rate's selector, value `0` (`.dispatch`),
into a helper specialized on that rate's row (`level_positions`, `level_queries`,
`level_residual`, their templates in `Whir/HelperT.lean`), the names taken from every rate's levels
(`OsCfg.lvAt`). The inline helpers are expanded in place: `fs_next`, `fs_pack`, `fs_absorb_nonce`,
`fs_cap`, `residual_query` and `novel_eval`.

`Whir/Data*.lean` check every size's body equal to this by kernel evaluation.
-/

namespace LeanVM.Guest.B1.Whir

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest LeanVM.Protocol

@[expose] public section

/-! ## Small blocks -/

/-- `g^e` as a word: below `2^20` by `Pow.gpowM`, one product on words in `ℕ` the kernel evaluates natively
(`gw_eq`). -/
def gw (e : ℕ) : E := E.ofLimbs (bif Nat.blt e (2 ^ 20) then K.ofBits (Pow.gpowM e) else gpowK e) 0

/-- A constant. -/
abbrev osCst (k : ℕ) (c : E) : Stmt := .atom (.const (.n k) c)

/-- `d = mem[p·g^off]`. -/
abbrev osLd (d p off : ℕ) : Stmt := .atom (.load (.n d) (.n p) off)

/-- `d = a·b`. -/
abbrev osMul (d a b : ℕ) : Stmt := .atom (.mul (.n d) (.n a) (.n b))

/-- `d = a + b`. -/
abbrev osAdd (d a b : ℕ) : Stmt := .atom (.add (.n d) (.n a) (.n b))

/-- `d = s`. -/
abbrev osCp (d s : ℕ) : Stmt := .atom (.copy (.n d) (.n s))

/-- Values `k .. k + n - 1`. -/
def osRun (k n : ℕ) : List V := (List.range n).map fun j ↦ .n (k + j)

/-- One `KECCAK` in the even layouts reading the cells `ins`, writing `out .. out + 12`. -/
def osKeccak (ins : List ℕ) (out : ℕ) : Stmt := .atom (.keccak (ins.map V.n) (osRun out 13) false false)

/-- `HeapBuf(g^e)` at `k`: its size `k`, its pointer `k + 1`. -/
def osHeap (e k : ℕ) : List Stmt :=
  [osCst k (gw e), .atom (.hint (.allocDyn (.n (k + 1)) (.n k)))]

/-! ## Products in `K` of the vanishing tables -/

/-- The normalizer of a high-part coefficient: the product of the vanishing
inverses `vanishInv (v + i)` over the set bits `i < bits` of `c`, from `init`, by `mulN`. -/
def hsScale (v bits c init : ℕ) : ℕ :=
  (List.range bits).foldl (fun sc i ↦ if c.testBit i then mulN sc (vanishInv (v + i)) else sc) init

/-! ## Materialized pointers -/

/-- A shifted pointer the body materialized (`Mat`, `Guest/Expand.lean`): `out = base·g^exp`,
made as `src·g^dist`. -/
structure OsMat where
  base : ℕ
  exp : ℕ
  out : ℕ
  src : ℕ
  dist : ℕ
  deriving Repr, Inhabited, DecidableEq

/-- The source and distance of a first materialization of `base·g^off`: from the materialization
`base·g^e` the plan names (`e < off`), when there is one, else from `base`. -/
def osMatSrc (plan : List (ℕ × ℕ × ℕ)) (mats : List OsMat) (base off : ℕ) : ℕ × ℕ :=
  match plan.find? (fun p ↦ p.1 == base && p.2.1 == off) with
  | some (_, _, e) =>
    match mats.find? (fun m ↦ m.base == base && m.exp == e) with
    | some m => if e < off then (m.out, off - e) else (base, off)
    | none => (base, off)
  | none => (base, off)

/-- The pointer `base·g^off` as the compiler materializes it, from `k`, the materializations so
far `mats`: none when the offset is zero; a second materialization repeats the first's product; a
first is from the base or, as the plan says, from an earlier one. The statements, the pointer's
value and the next free value. -/
def osMatP (plan : List (ℕ × ℕ × ℕ)) (mats : List OsMat) (base off k : ℕ) : List Stmt × ℕ × ℕ :=
  if off = 0 then ([], base, k)
  else
    let sd : ℕ × ℕ := match mats.find? (fun m ↦ m.base == base && m.exp == off) with
      | some m => (m.src, m.dist)
      | none => osMatSrc plan mats base off
    ([osCst k (gw sd.2), osMul (k + 1) sd.1 k], k + 1, k + 2)

/-- The materializations after `osMatP plan mats base off k`. -/
def osMatsAfter (plan : List (ℕ × ℕ × ℕ)) (mats : List OsMat) (base off k : ℕ) : List OsMat :=
  if off = 0 then mats
  else match mats.find? (fun m ↦ m.base == base && m.exp == off) with
    | some _ => mats
    | none =>
      let sd := osMatSrc plan mats base off
      mats ++ [⟨base, off, k + 1, sd.1, sd.2⟩]

/-- The pointer `base·g^off` of a value that is not one of the fixed buffers (the cursor, a loop's
parameter): materialized from `base` itself. -/
def osMat (base off k : ℕ) : List Stmt × ℕ × ℕ :=
  if off = 0 then ([], base, k) else ([osCst k (gw off), osMul (k + 1) base k], k + 1, k + 2)

/-! ## Powers and loops -/

/-- `x^e` by the compiler's square-and-multiply from `acc = x` over the digits after the leading
one, from `k`: the statements and the result. -/
def osPowSteps (x : ℕ) : List Bool → ℕ → ℕ → List Stmt × ℕ
  | [], acc, _ => ([], acc)
  | d :: ds, acc, k =>
    if d then
      let r := osPowSteps x ds (k + 1) (k + 2)
      (osMul k acc acc :: osMul (k + 1) k x :: r.1, r.2)
    else
      let r := osPowSteps x ds k (k + 1)
      (osMul k acc acc :: r.1, r.2)

/-- The binary digits of `e` after its leading one, most significant first. -/
def osPowDigits (e : ℕ) : List Bool := (Nat.bits e).reverse.tail

/-- The values `osPowSteps` takes for `e`'s digits. -/
def osPowLen (e : ℕ) : ℕ := (osPowDigits e).length + ((osPowDigits e).filter id).length

/-- The `mul_range` loop's tail (`x·g ≠ N`: call the loop at `x·g`), from `k`, for a helper of
`n` parameters, the first the counter and the second the bound. -/
def osLoopTail (name : FnId) (n k : ℕ) : List Stmt :=
  [osCst k (gw 1), osMul (k + 1) 0 k, osAdd (k + 2) (k + 1) 1, osCst (k + 3) (gw 1),
    osMul (k + 4) 0 (k + 3), .callIf (.n (k + 2)) name (.n (k + 4) :: (List.range (n - 1)).map fun i ↦ .n (i + 1)),
    .ret []]

/-- The zero run the sponge's padding reads, allocated at its first use: the statements, its first
cell (`1`; the next four are `0`) and the next free value. -/
def osPad (pad : Option ℕ) (k : ℕ) : List Stmt × ℕ × ℕ :=
  match pad with
  | some p => ([], p, k)
  | none => ([osCst k (word 1 0), osCst (k + 1) (word 0 0), osCst (k + 2) (word 0 0),
      osCst (k + 3) (word 0 0), osCst (k + 4) (word 0 0)], k, k + 5)

/-! ## `residual_query` and `novel_eval` inline -/

/-- One level of `novel_eval`'s fold: `out[m] = in[2m] + w·in[2m + 1]`, the last
copied when the count is odd; at level `0` the inputs are loaded from `hp·g^(ho + ·)`. The
statements, the outputs and the next free value. -/
def osNovelLevel (hp ho : ℕ) (ins : Option (List ℕ)) (nIn w : ℕ) : ℕ → ℕ → List Stmt × List ℕ × ℕ
  | 0, k => ([], [], k)
  | f + 1, k =>
    let m := (nIn + 1) / 2 - (f + 1)
    let two := 2 * m + 1 < nIn
    let lo : List Stmt × ℕ × ℕ := match ins with
      | none => ([osLd k hp (ho + 2 * m)], k, k + 1)
      | some vs => ([], vs.getD (2 * m) 0, k)
    let hi : List Stmt × ℕ × ℕ := if two then
        match ins with
        | none => ([osLd lo.2.2 hp (ho + 2 * m + 1)], lo.2.2, lo.2.2 + 1)
        | some vs => ([], vs.getD (2 * m + 1) 0, lo.2.2)
      else ([], 0, lo.2.2)
    let j := hi.2.2
    let o : List Stmt × ℕ × ℕ :=
      if two then ([osMul j w hi.2.1, osAdd (j + 1) lo.2.1 j], j + 1, j + 2)
      else ([osCp j lo.2.1], j, j + 1)
    let r := osNovelLevel hp ho ins nIn w f o.2.2
    (lo.1 ++ hi.1 ++ o.1 ++ r.1, o.2.1 :: r.2.1, r.2.2)

/-- `novel_eval(hs, ws, n, nbits)` on the coefficients at `hp·g^ho` and the values
`ws`: the levels `i .. nbits - 1`, the current values `ins` (`none` before level `0`). The
statements, the result and the next free value. -/
def osNovelLevels (hp ho n nbits : ℕ) (ws : List ℕ) : ℕ → ℕ → Option (List ℕ) → ℕ → List Stmt × ℕ × ℕ
  | 0, _, ins, k => ([], ((ins.getD []).headD 0), k)
  | f + 1, i, ins, k =>
    let nIn := (n + 2 ^ i - 1) / 2 ^ i
    let l := osNovelLevel hp ho ins nIn (ws.getD i 0) ((nIn + 1) / 2) k
    let r := osNovelLevels hp ho n nbits ws f (i + 1) (some l.2.1) l.2.2
    (l.1 ++ r.1, r.2)

/-- `novel_eval` from `k`: one load when `nbits = 0`, else the levels. -/
def osNovelEval (hp ho n nbits : ℕ) (ws : List ℕ) (k : ℕ) : List Stmt × ℕ × ℕ :=
  if nbits = 0 then ([osLd k hp ho], k, k + 1) else osNovelLevels hp ho n nbits ws nbits 0 none k

/-- The chain of `residual_query` from coordinate `t`: `chain ← chain·(chain + v)`
over the vanishing values from `vo`, the first `HIGH_BITS_CAP - 1` kept as `ws`, the product
`pe·(d_t + chain_t)` over the row at `bd·g^ro` but at the last. The statements, the final chain,
the product, the `ws` and the next free value. -/
def osResChain (bd ro vo ncols : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → List Stmt × ℕ × ℕ × List ℕ × ℕ
  | 0, _, ch, pe, ws, k => ([], ch, pe, ws, k)
  | f + 1, t, ch, pe, ws, k =>
    let ws' := if t < 3 then ws ++ [k + 2] else ws
    let up := [osCst k (word (vanishVal (vo + t - 1)) 0), osAdd (k + 1) ch k, osMul (k + 2) ch (k + 1)]
    if t = ncols then
      let r := osResChain bd ro vo ncols f (t + 1) (k + 2) pe ws' (k + 3)
      (up ++ r.1, r.2)
    else
      let r := osResChain bd ro vo ncols f (t + 1) (k + 2) (k + 5) ws' (k + 6)
      (up ++ ([osLd (k + 3) bd (ro + t), osAdd (k + 4) (k + 3) (k + 2), osMul (k + 5) pe (k + 4)] ++ r.1),
        r.2)

/-- `residual_query(pos, row_d, hs, …)` inline from `k`: `ws[0]` the position's
copy, the product's first factor, the chain, then the high part's share `chain·novel_eval(hs, ws)`
(the coefficients at `hp·g^ho`). The statements, the product, the share and the next free
value. -/
def osResQuery (pos bd ro hp ho vo ncols nhs hbits k : ℕ) : List Stmt × ℕ × ℕ × ℕ :=
  let c := osResChain bd ro vo ncols ncols 1 pos (k + 2) [k] (k + 3)
  let ne := osNovelEval hp ho nhs hbits c.2.2.2.1 c.2.2.2.2
  ([osCp k pos, osLd (k + 1) bd ro, osAdd (k + 2) (k + 1) pos] ++ (c.1 ++ (ne.1 ++
      [osMul ne.2.2 c.2.1 ne.2.1])),
    c.2.2.1, ne.2.2, ne.2.2 + 1)

/-- One query of a residual chain, its position loaded from `pp·g^j` and its row's fold from
`pp·g^(qFold + j)`: `h ← (h + eq)·μ`, `hh ← (hh + high + fold)·μ`. The statements, the new `h`,
`hh` and the next free value. -/
def osResStep (pp bd ro hp ho vo ncols nhs hbits mu j h hh k : ℕ) : List Stmt × ℕ × ℕ × ℕ :=
  let q := osResQuery k bd ro hp ho vo ncols nhs hbits (k + 1)
  let e := q.2.2.2
  (osLd k pp j :: q.1 ++
      [osAdd e h q.2.1, osMul (e + 1) e mu, osAdd (e + 2) hh q.2.2.1, osLd (e + 3) pp (qFold + j),
        osAdd (e + 4) (e + 2) (e + 3), osMul (e + 5) (e + 4) mu],
    e + 1, e + 5, e + 6)

/-- The steps at the position offsets `js`. -/
def osResSteps (pp bd ro hp ho vo ncols nhs hbits mu : ℕ) :
    List ℕ → ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ × ℕ
  | [], h, hh, k => ([], h, hh, k)
  | j :: js, h, hh, k =>
    let r := osResStep pp bd ro hp ho vo ncols nhs hbits mu j h hh k
    let t := osResSteps pp bd ro hp ho vo ncols nhs hbits mu js r.2.1 r.2.2.1 r.2.2.2
    (r.1 ++ t.1, t.2)

/-! ## The running state -/

/-- The values the body carries between its blocks, and the values a block leaves for later
ones. -/
structure OsSt where
  /-- The next free value. -/
  k : ℕ
  /-- The sponge's five capacity cells. -/
  fs : List ℕ
  /-- The cursor: a base value and a word offset. -/
  cb : ℕ
  co : ℕ
  /-- The running claim. -/
  claim : ℕ
  /-- The zero run, once allocated. -/
  pad : Option ℕ
  /-- The shifted pointers materialized so far (of the fixed buffers). -/
  mats : List OsMat
  /-- The last permutation's first two cells: the first query word, and the proof of work. -/
  word0 : ℕ := 0
  pow0 : ℕ := 0
  /-- A non-final level's sent words (`sent`) and its out-of-domain values. -/
  sent : ℕ := 0
  ys : List ℕ := []
  /-- A non-final level's `λ` and `1/(λ + is_zero(λ))`. -/
  lam : ℕ := 0
  lamInv : ℕ := 0
  /-- The final level's high-part buffer. -/
  hs : ℕ := 0
  /-- `λ^n`, the level's queries' last returned value. -/
  lamPow : ℕ := 0
  /-- The level's queries' cells, `queries·g^posOff`. -/
  lp : ℕ := 0
  /-- Each level so far's `level_rate` values: `g^posOff`, `g^squeezes`, `g^(n / resBatch)`,
  `g^(n % resBatch)`. -/
  rts : List (List ℕ) := []
  deriving Repr, Inhabited

/-- The rate's selector `g^r`, the body's first argument, which the dispatches read. -/
abbrev osRate : ℕ := 0

/-- The parameter `g_total`, `g^placed`. -/
abbrev osGTotal : ℕ := 9

/-- The parameter `cursor`. -/
abbrev osCur : ℕ := 10

/-- The parameter `tabs`. -/
abbrev osTabs : ℕ := 11

/-- The parameter `g_squares`. -/
abbrev osGSq : ℕ := 12

/-- `LANES_0`: level 0's lanes. -/
abbrev lanes0 : ℕ := guest_const% LANES_0

/-- `ZERO_LANES_CAP`: the bound on level 0's zero lanes. -/
abbrev zeroLanesCap : ℕ := guest_const% ZERO_LANES_CAP

/-- The hinted `lanes[0]`, `g^n` for the `n` lanes level 0 commits. -/
abbrev osLanesV : ℕ := 15

/-- `spread = lanes[0]^(2^laneLog)`, the last of the head's squarings. -/
def osSpread (c : OsCfg) : ℕ := 15 + c.laneLog

/-- `rest`, with `g_total·g^(2^laneLog - 1) = rest·spread`. -/
abbrev osRest (c : OsCfg) : ℕ := osSpread c + 3

/-- `zeros`, with `g^LANES_0 = zeros·lanes[0]`: the levels' queries' last argument. -/
abbrev osZeros (c : OsCfg) : ℕ := osSpread c + 5

/-- The fixed buffers' values come after the lane count's, `osB c` past where they would start
without them. -/
def osB (c : OsCfg) : ℕ := 14 + c.laneLog

/-- The fixed buffers' pointers, allocated by the head. -/
abbrev osFmsg (c : OsCfg) : ℕ := osB c + 12
abbrev osRoots (c : OsCfg) : ℕ := osB c + 14
abbrev osFch (c : OsCfg) : ℕ := osB c + 16
abbrev osCoefs (c : OsCfg) : ℕ := osB c + 18
abbrev osBetas (c : OsCfg) : ℕ := osB c + 20
abbrev osMus (c : OsCfg) : ℕ := osB c + 22
abbrev osHs (c : OsCfg) : ℕ := osB c + 24
abbrev osOodz (c : OsCfg) : ℕ := osB c + 26
abbrev osOodSc (c : OsCfg) : ℕ := osB c + 28
abbrev osPosTab (c : OsCfg) : ℕ := osB c + 29
/-- The queries' cells (`queries`): every level's positions at its `posOff`, then, `qWins`, `qMark`
and `qFold` further, their windows' pointers, marks and folds. -/
abbrev osQpos (c : OsCfg) : ℕ := osB c + 30 + ligNRates + 4
/-- `over`, with `spread = over·g_total`. -/
abbrev osOver (c : OsCfg) : ℕ := osB c + 30 + ligNRates + 5
/-- The zero/padding run, allocated by the head. -/
abbrev osPadV (c : OsCfg) : ℕ := osB c + 30 + ligNRates + 6

/-- A fixed buffer's pointer `base·g^off`, materialized as the plan says (`osMatP`), the state's
`k` and materializations moved on. -/
def osMatS (plan : List (ℕ × ℕ × ℕ)) (base off : ℕ) (s : OsSt) : List Stmt × ℕ × OsSt :=
  let r := osMatP plan s.mats base off s.k
  (r.1, r.2.1, { s with k := r.2.2, mats := osMatsAfter plan s.mats base off s.k })

/-- The cursor, materialized at its offset. -/
def osCurS (s : OsSt) : List Stmt × ℕ × OsSt :=
  let r := osMat s.cb s.co s.k
  (r.1, r.2.1, { s with k := r.2.2 })

/-! ## The head and the levels -/

/-- The lane count's pin, the head's first statements: `g_rounded = g_total·g^(2^laneLog - 1)`,
the hinted `lanes[0]`, `spread` by `laneLog` squarings, `rest` and `zeros` by the products that
define them, and `log(zeros) < ZERO_LANES_CAP`. -/
def osLanes (c : OsCfg) : List Stmt :=
  let p := osSpread c
  [osCst 13 (gw (2 ^ c.laneLog - 1)), osMul 14 osGTotal 13,
    .atom (.hint (.digitsExp (.n 14) (guest_const% SIZE_BITS) 1 ((c.levels.headD default).folds + 1)
      c.laneLog none (.stack [.n osLanesV])))] ⧺
    ((List.range c.laneLog).map fun i ↦ osMul (16 + i) (15 + i) (15 + i)) ⧺
    [osCst (p + 1) (gw (2 ^ c.laneLog - 1)), osMul (p + 2) osGTotal (p + 1), osMul (p + 2) (osRest c) p,
      osCst (p + 4) (gw lanes0), osMul (p + 4) (osZeros c) osLanesV,
      osCst (p + 6) (gw (zeroLanesCap - 1)),
      .atom (.rangeCheck (.n (osZeros c)) (.n (p + 7)) (.n (p + 8)) (.n (p + 9)) (.n (p + 6)))]

/-- The lane count's two bounds, after the positions' buffers: `rest` and `over = spread / g_total`
are small powers of `g` (`assert_small_g_power`). -/
def osLanesChk (c : OsCfg) : List Stmt :=
  [.call fn_idx% «assert_small_g_power» [.n (osRest c), .n osGSq] [],
    osMul (osSpread c) (osOver c) osGTotal,
    .call fn_idx% «assert_small_g_power» [.n (osOver c), .n osGSq] []]

/-- The head: the lane count's pin (`osLanes`), the fixed buffers, the commitment's root into
`level_roots`, the positions' totals by rate (`HeapBuf(LIG_N_RATES)`), the queries' cells sized
by the rate's (`g^qFold` times it), the lane count's bounds (`osLanesChk`), the zero run. The arguments are the rate's
selector `0`, the sponge `1 .. 5`, the target `6`, the root `7, 8`, `g_total` `9`, the cursor `10`,
the window table `11` and the squares' table `12`. -/
def osHead (c : OsCfg) : List Stmt × OsSt :=
  let n := c.levels.length
  let lastFolds := (c.levels.getD c.yrLevel default).folds
  let b := osB c
  let t := b + 30 + ligNRates
  (osLanes c ⧺ (osHeap (c.yrLen + lastFolds) (b + 11) ++ (osHeap (2 * n) (b + 13) ++
    ([osLd 7 (osRoots c) 0, osLd 8 (osRoots c) 1] ++
    (osHeap c.nFolds (b + 15) ++ (osHeap (2 * c.nFolds) (b + 17) ++ (osHeap n (b + 19) ++ (osHeap n (b + 21) ++
    (osHeap (n * hsStride) (b + 23) ++ (osHeap (n * ligColsCap) (b + 25) ++ (osHeap n (b + 27) ⧺
    ([.atom (.hint (.alloc (.n (osPosTab c)) ligNRates))] ⧺
    (((List.range ligNRates).map fun r ↦
      [osCst (b + 30 + r) (gw (c.posTotal.getD r 0)), osLd (b + 30 + r) (osPosTab c) r]).flatten ++
    ([osMul t (osPosTab c) osRate, osLd (t + 1) t 0, osCst (t + 2) (gw qFold), osMul (t + 3) (t + 1) (t + 2),
      .atom (.hint (.allocDyn (.n (osQpos c)) (.n (t + 3))))] ⧺
    (osLanesChk c ⧺
    (osPad none (osPadV c)).1)))))))))))))),
   { k := osPadV c + 5, fs := [1, 2, 3, 4, 5], cb := osCur, co := 0, claim := 6, pad := some (osPadV c),
     mats := [] })

/-- `FOLD_GRIND_BITS`. -/
abbrev foldGrind : ℕ := guest_const% FOLD_GRIND_BITS

/-- A fold round's core (`opening_round`, inline) from the value `b + 5`, its capacity cells `cap`,
the zero run at `p`, the cursor `cb·g^co` and the claim: the four scalars read at the cursor
(`fs_next`) and absorbed, the nonce read and absorbed with the zero run, its grind (`grind_check`,
inline), `β` squeezed, `α` stored at slot `i` of `fold_challenges` and `α, β` at slots `2i, 2i + 1`
of `round_coefs`, the folded claim at `osRoundD b + 9`. -/
def osRoundCore (c : OsCfg) (b p cb co claim i : ℕ) (cap : List ℕ) : List Stmt :=
  let A := b + 17
  let B := b + 33
  let C := b + 46 + gcLen foldGrind - 2
  let D := C + 13
  ((List.range 4).map fun t ↦
      [osLd (b + 5 + 3 * t) cb (co + t), osCp (b + 6 + 3 * t) (b + 5 + 3 * t),
        osCst (b + 7 + 3 * t) (word 0 1)]).flatten ⧺
    ([osKeccak ([b + 6, b + 7, b + 9, b + 10, b + 12, b + 13, b + 15, b + 16] ++ cap) A,
      osLd (b + 30) cb (co + 4), osCp (b + 31) (b + 30), osCst (b + 32) (word 0 4),
      osKeccak [b + 31, b + 32, p + 1, p + 1, p + 1, p + 2, p + 3, p + 4, A + 8, A + 9, A + 10, A + 11, A + 12] B] ⧺
    (gcInlineT foldGrind (b + 46) (.n (B + 1)) (.n osTabs) ⧺
    [osKeccak [p + 1, p + 1, p + 1, p + 1, p + 1, p + 2, p + 3, p + 4, B + 8, B + 9, B + 10, B + 11, B + 12] C,
      osLd B (osFch c) i, osLd B (osCoefs c) (2 * i), osLd C (osCoefs c) (2 * i + 1),
      osMul D C (b + 11), osAdd (D + 1) (b + 5) D, osAdd (D + 2) (b + 5) claim, osMul (D + 3) B (b + 8),
      osAdd (D + 4) (D + 2) (D + 3), osAdd (D + 5) (b + 11) (b + 14), osMul (D + 6) C (D + 5),
      osAdd (D + 7) (D + 4) (D + 6), osMul (D + 8) B (D + 7), osAdd (D + 9) (D + 1) (D + 8)]))

/-- The round's `β`, its first squeezed cell; its capacity after `β` at `+ 8 .. + 12`. -/
abbrev osRoundC (b : ℕ) : ℕ := b + 46 + gcLen foldGrind - 2

/-- The first value of the round's claim. -/
abbrev osRoundD (b : ℕ) : ℕ := osRoundC b + 13

/-- One fold round (`opening_round`, inline): the sponge's capacity copied (`cp`, the level's first
round; the later rounds' capacity cells are copies already), the core (`osRoundCore`), the
capacity copied (but after the level's `last` round). -/
def osRound (c : OsCfg) (cp last : Bool) (i : ℕ) (s : OsSt) : List Stmt × OsSt :=
  let k := s.k
  let b := if cp then k else k - 5
  let cap := if cp then (List.range 5).map (k + ·) else s.fs
  let C := osRoundC b
  let D := osRoundD b
  ((if cp then (List.range 5).map (fun i ↦ osCp (k + i) (s.fs.getD i 0)) else []) ++
    (osRoundCore c b (s.pad.getD (osPadV c)) s.cb s.co s.claim i cap ++
    (if last then [] else (List.range 5).map (fun i ↦ osCp (D + 10 + i) (C + 8 + i)))),
   if last then { s with k := D + 10, fs := (List.range 5).map (C + 8 + ·), co := s.co + 5, claim := D + 9 }
   else { s with k := D + 15, fs := (List.range 5).map (D + 10 + ·), co := s.co + 5, claim := D + 9 })

/-- The rounds `i .. i + n - 1`, the first copying the capacity (`cp`). -/
def osRounds (c : OsCfg) (cp : Bool) : ℕ → ℕ → OsSt → List Stmt × OsSt
  | _, 0, s => ([], s)
  | i, n + 1, s =>
    let r := osRound c cp (n == 0) i s
    let t := osRounds c false (i + 1) n r.2
    (r.1 ++ t.1, t.2)

/-- The final level's message: the final lane and the query nonce, `opening_message`
into `final_msg`. -/
def osFinalMsg (c : OsCfg) (lv : OsLv) (s : OsSt) : List Stmt × OsSt :=
  let cu := osCurS s
  let r := cu.2.2.k
  (cu.1 ⧺ [.call (omName (c.yrLen + lv.folds, 1))
      ((s.fs ++ [cu.2.1, (osFmsg c)]).map V.n) (osRun r 8)],
   { cu.2.2 with k := r + 8, fs := [r + 2, r + 3, r + 4, r + 5, r + 6], cb := r + 7, co := 0,
                 word0 := r, pow0 := r + 1 })

/-- `OOD_GRIND_BITS`, every later level's too. -/
abbrev levelOodGrind : ℕ := guest_const% OOD_GRIND_BITS

/-- A non-final level's next commitment: `sent` (the next root and the high part)
and the OOD nonce by `opening_message`, its grind (inline), the root into `level_roots`, the OOD point
(`squeeze_point_from`, its first coordinate the nonce's permutation's), its value and the query
nonce absorbed (`fs_next`, `fs_absorb_nonce`). -/
def osCommit (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : List Stmt × OsSt :=
  let k := s.k
  let sent := k + 1
  let cu := osCurS { s with k := k + 2 }
  let r := cu.2.2.k
  let g := r + 8 + gcLen levelOodGrind - 2
  let s1 : OsSt := { cu.2.2 with k := g + 2 }
  let o0 := osMatS c.plan (osOodz c) ((lvl + 1) * ligColsCap) s1
  let q := o0.2.2.k
  let b := q + 10
  let cb := r + 7
  let pd := osPad o0.2.2.pad (b + 6)
  let p := pd.2.1
  let j := pd.2.2
  (osHeap (2 + lv.folds) k ++ (cu.1 ⧺
    ([.call (omName (2 + lv.folds, 1)) ((s.fs ++ [cu.2.1, sent]).map V.n)
      (osRun r 8),
] ⧺
    (gcInlineT levelOodGrind (r + 8) (.n (r + 1)) (.n osTabs) ++
    ([osLd g sent 0, osLd g (osRoots c) (2 * lvl + 2), osLd (g + 1) sent 1, osLd (g + 1) (osRoots c) (2 * lvl + 3)] ++
    (o0.1 ⧺
    ([.call (spfName lv.logCols)
      ([r + 2, r + 3, r + 4, r + 5, r + 6, r, o0.2.1].map V.n) (osRun q 5)] ⧺
    (((List.range 5).map fun i ↦ osCp (q + 5 + i) (q + i)) ++
    ([osLd b cb 0, osCp (b + 1) b, osCst (b + 2) (word 0 1),
      osLd (b + 3) cb 1, osCp (b + 4) (b + 3), osCst (b + 5) (word 0 4)] ++ (pd.1 ++
    [osKeccak [b + 1, b + 2, b + 4, b + 5, p + 1, p + 2, p + 3, p + 4, q + 5, q + 6, q + 7, q + 8,
      q + 9] j]))))))))),
   { o0.2.2 with k := j + 13, fs := [j + 8, j + 9, j + 10, j + 11, j + 12], cb := cb, co := 2,
                 pad := some p, word0 := j, pow0 := j + 1, sent := sent, ys := [b] })

/-- `QUERY_GRIND_BITS`. -/
abbrev queryGrind : ℕ := guest_const% QUERY_GRIND_BITS

/-- The index of `level_positions`' specialization at a level's row. -/
def osPositionsName (lv : OsLv) : FnId := specId levelPositionsS [lv.depth, lv.capDepth]

/-- `RES_BATCH`: the queries a residual loop iteration takes. -/
abbrev resBatch : ℕ := guest_const% RES_BATCH

/-- A level's `level_rate` values: the hoisted `0x80` of the match, the match on the rate, arm `r`
setting `g^posOff`, `g^squeezes`, `g^(n / resBatch)`, `g^(n % resBatch)` of its row (the first
arm's constants then the four targets interleaved, the other arms' constants after them), then the
level's queries' cells `queries·g^posOff`. -/
def osRates (c : OsCfg) (lvl : ℕ) (s : OsSt) : List Stmt × OsSt :=
  let k := s.k + 1
  let vals := fun (lv : OsLv) ↦ [lv.posOff, lv.squeezes, lv.queries / resBatch, lv.queries % resBatch]
  let arm := fun (r : ℕ) (lv : OsLv) ↦
    ((vals lv).zipIdx.map fun (e, i) ↦
      let a := if r = 0 then k + 2 * i else k + 8 + 4 * (r - 1) + i
      [osCst a (gw e), osCp (k + 2 * i + 1) a]).flatten
  let m := k + 8 + 4 * (ligNRates - 1)
  (osCst s.k (word (2 ^ 63) 0) :: .match_ (.n osRate) ((c.lvAt lvl).zipIdx.map fun (lv, r) ↦ arm r lv) ::
      [osMul m (osQpos c) (k + 1)],
   { s with k := m + 1, lp := m,
            rts := s.rts ++ [[k + 1, k + 3, k + 5, k + 7]] })

/-- The query positions: the dispatch on the rate into `level_positions` (the first word decoded,
the other squeezes, `g^squeezes` the rate's, decoded), its returned capacity the sponge's. -/
def osPositions (c : OsCfg) (lvl : ℕ) (s : OsSt) : List Stmt × OsSt :=
  let j := s.k
  let sq := (s.rts.getLast?.getD []).getD 1 0
  ([.dispatch (.n osRate) ((c.lvAt lvl).map osPositionsName)
      ((s.word0 :: s.fs ++ [s.lp, osTabs, sq]).map V.n) (osRun j 5)],
   { s with k := j + 5, fs := [j, j + 1, j + 2, j + 3, j + 4] })

/-- `QUERY_GRIND_BITS`'s grind of the proof of work (`grind_check`, inline). -/
def osQGrind (s : OsSt) : List Stmt × OsSt :=
  (gcInlineT queryGrind s.k (.n s.pow0) (.n osTabs), { s with k := s.k + gcLen queryGrind - 2 })

/-- A non-final level's batching challenge: the sponge's capacity copied (`fs_cap`), the query
message's last squeeze (`squeeze`, the padding's cells), `λ` (the permutation's cell `0`) and
`1/(λ + is_zero(λ))`. -/
def osLam (s : OsSt) : List Stmt × OsSt :=
  let k := s.k
  let pd := osPad s.pad (k + 5)
  let p := pd.2.1
  let j := pd.2.2
  ((s.fs.zipIdx.map fun (f, i) ↦ osCp (k + i) f) ++ (pd.1 ++
    [osKeccak ([p + 1, p + 1, p + 1, p + 1, p + 1, p + 2, p + 3, p + 4] ++ [k, k + 1, k + 2, k + 3, k + 4]) j,
      osCst (j + 13) (word 1 0), .call fn_idx% «is_zero» [.n j] [.n (j + 14)], osAdd (j + 15) j (j + 14),
      osMul (j + 13) (j + 16) (j + 15)]),
   { s with k := j + 17, fs := [j + 8, j + 9, j + 10, j + 11, j + 12], pad := some p,
            lam := j, lamInv := j + 16 })

/-- A high-part coefficient scaled: loaded from `src·g^i`, times its normalizer
`sc` (no product when it is `1`), stored at `dst·g^o`. -/
def osHsCoef (src i sc dst o k : ℕ) : List Stmt × ℕ :=
  if sc = 1 then ([osLd k src i, osLd k dst o], k + 1)
  else ([osLd k src i, osCst (k + 1) (word sc 0), osMul (k + 2) k (k + 1), osLd (k + 2) dst o], k + 3)

/-- The coefficients `i ..` of a high part. -/
def osHsCoefs (src dst : ℕ) (sc : ℕ → ℕ) (si di : ℕ) : ℕ → ℕ → ℕ → List Stmt × ℕ
  | 0, _, k => ([], k)
  | n + 1, i, k =>
    let r := osHsCoef src (si + i) (sc i) dst (di + i) k
    let t := osHsCoefs src dst sc si di n (i + 1) r.2
    (r.1 ++ t.1, t.2)

/-- A non-final level's high part, normalized, into `level_hs`. -/
def osHsMid (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : List Stmt × OsSt :=
  let r := osHsCoefs s.sent (osHs c)
    (fun i ↦ hsScale lv.vanish lv.highBits i (vanishInv (lv.vanish + lv.logCols))) 2 (lvl * hsStride)
    lv.folds 0 s.k
  (r.1, { s with k := r.2 })

/-- The final level's lane, normalized, into a fresh `hs`. -/
def osHsFinal (c : OsCfg) (lv : OsLv) (s : OsSt) : List Stmt × OsSt :=
  let n := c.yrLen + lv.folds
  let hs := s.k + 1
  let r := osHsCoefs (osFmsg c) hs (fun i ↦ hsScale lv.vanish (c.yrLog + 1) i 1) 0 0 n 0 (s.k + 2)
  (osHeap n s.k ++ r.1, { s with k := r.2, hs := hs })

/-- The index of `level_queries`' specialization at a level's row: the queries, the base (`1` at
level `0`), the folds, the leaf's cells, the tree and cap depths, and at the final level the
message log, the lane's length and index bits and `1` (else zeros). -/
def osQueriesName (c : OsCfg) (lvl : ℕ) (lv : OsLv) : FnId :=
  let base := if lvl = 0 then 1 else 0
  let fin := lvl = c.yrLevel
  specId levelQueriesS [lv.queries, base, lv.folds, lv.leafCells, lv.depth, lv.capDepth,
    if fin then lv.logCols else 0, if fin then c.yrLen + lv.folds else 0,
    if fin then c.yrLog + 1 else 0, if fin then 1 else 0]

/-- The level's queries: `λ` (`0` at the final level), the round coefficients, the high part, the
queries' cells, `zeros`, the window table, the dispatch on the rate into `level_queries` (the cap
checked up to its root, the opened positions, the repeats, `λ^n`), the root into `level_roots`. -/
def osQueries (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : List Stmt × OsSt :=
  let fin := lvl = c.yrLevel
  let li : List Stmt × ℕ × OsSt :=
    if fin then ([osCst s.k (word 0 0)], s.k, { s with k := s.k + 1 }) else ([], s.lam, s)
  let cf := osMatS c.plan (osCoefs c) (2 * lv.foldsOff) li.2.2
  let hp : List Stmt × ℕ × OsSt :=
    if fin then ([], s.hs, cf.2.2) else osMatS c.plan (osHs c) (lvl * hsStride) cf.2.2
  let r := hp.2.2.k
  (li.1 ++ (cf.1 ++ (hp.1 ⧺
    [.dispatch (.n osRate) ((c.lvAt lvl).map (osQueriesName c lvl))
        ([li.2.1, cf.2.1, hp.2.1, s.lp, osZeros c, osTabs].map V.n) (osRun r 3),
      osLd r (osRoots c) (2 * lvl), osLd (r + 1) (osRoots c) (2 * lvl + 1)])),
   { hp.2.2 with k := r + 3, lamPow := r + 2 })

/-- A non-final level's claim glued: the out-of-domain claim with `λ` (stored in `ood_scalars`);
the query batch's scale `λ^2·λ^n` stored in `level_scales` and `1/(λ + is_zero(λ))` in
`level_lam_invs`, for the residual pass, which adds the batch. -/
def osGlue (c : OsCfg) (lvl : ℕ) (s : OsSt) : List Stmt × OsSt :=
  let k := s.k
  let lam := s.lam
  let y0 := s.ys.getD 0 0
  ([osLd lam (osOodSc c) (lvl + 1), osMul k lam y0, osAdd (k + 1) s.claim k, osMul (k + 2) lam lam,
    osMul (k + 3) (k + 2) s.lamPow, osLd (k + 3) (osBetas c) lvl, osLd s.lamInv (osMus c) lvl],
   { s with k := k + 4, claim := k + 1 })

/-- One level. -/
def osLevel (c : OsCfg) (lvl : ℕ) (lv : OsLv) (s : OsSt) : List Stmt × OsSt :=
  let fin := lvl = c.yrLevel
  let rt := osRates c lvl s
  let f := osRounds c true lv.foldsOff lv.folds rt.2
  let m := if fin then osFinalMsg c lv f.2 else osCommit c lvl lv f.2
  let gr := osQGrind m.2
  let sq := osPositions c lvl gr.2
  let la := if fin then (([] : List Stmt), sq.2) else osLam sq.2
  let h := if fin then osHsFinal c lv la.2 else osHsMid c lvl lv la.2
  let q := osQueries c lvl lv h.2
  let g := if fin then (([] : List Stmt), q.2) else osGlue c lvl q.2
  (rt.1 ++ (f.1 ++ (m.1 ++ (gr.1 ++ (sq.1 ++ (la.1 ++ (h.1 ++ (q.1 ++ g.1))))))), g.2)

/-- The levels `lvl ..`. -/
def osLevels (c : OsCfg) : ℕ → List OsLv → OsSt → List Stmt × OsSt
  | _, [], s => ([], s)
  | lvl, lv :: rest, s =>
    let r := osLevel c lvl lv s
    let t := osLevels c (lvl + 1) rest r.2
    (r.1 ++ t.1, t.2)

/-! ## The closing rounds and the rest -/

/-- One closing round, its challenge stored at `tch·g^j`: round `0` is `opening_echo_round` on the
final queries' first word, the others `opening_tail_round`. -/
def osTailRound (tch j : ℕ) (s : OsSt) : List Stmt × OsSt :=
  let cu := osCurS s
  let r := cu.2.2.k
  (cu.1 ⧺ [(if j = 0 then
        .call fn_idx% «opening_echo_round» ((s.fs ++ [cu.2.1, s.claim, osTabs, s.word0]).map V.n) (osRun r 8)
      else .call fn_idx% «opening_tail_round» ((s.fs ++ [cu.2.1, s.claim, osTabs]).map V.n) (osRun r 8)),
      osLd (r + 7) tch j],
   { cu.2.2 with k := r + 8, fs := [r, r + 1, r + 2, r + 3, r + 4], cb := r + 5, co := 0,
                 claim := r + 6 })

/-- The closing rounds `j ..`. -/
def osTailRounds (tch : ℕ) : ℕ → ℕ → OsSt → List Stmt × OsSt
  | _, 0, s => ([], s)
  | j, n + 1, s =>
    let r := osTailRound tch j s
    let t := osTailRounds tch (j + 1) n r.2
    (r.1 ++ t.1, t.2)

/-- The closing rounds into `tail_challenges` (`HeapBuf(g^5)` at `k + 1`), the
unused entries zeroed. The statements, the state and the buffer. -/
def osTail (c : OsCfg) (s : OsSt) : List Stmt × OsSt × ℕ :=
  let tch := s.k + 1
  let f := osTailRounds tch 0 c.yrLog { s with k := s.k + 2 }
  let j := f.2.k
  (osHeap yrLogCap s.k ++ (f.1 ++
    ((List.range (yrLogCap - c.yrLog)).map fun i ↦
      [osCst (j + i) (word 0 0), osLd (j + i) tch (c.yrLog + i)]).flatten),
   { f.2 with k := j + (yrLogCap - c.yrLog) }, tch)

/-- The source of entry `i` of the rotated point: the fold challenges past the lane
folds, the tail challenges, the lane folds; then zeros. -/
def osPtSrc (c : OsCfg) (tch i : ℕ) : Option (ℕ × ℕ) :=
  let lane := (c.levels.headD default).folds
  if i < c.nFolds - lane then some ((osFch c), lane + i)
  else if i < c.nFolds - lane + c.yrLog then some (tch, i - (c.nFolds - lane))
  else if i < c.nFolds + c.yrLog then some ((osFch c), i - (c.nFolds - lane) - c.yrLog)
  else none

/-- Entry `i` of the point at `pt` and of `point1` at `pt1`, from `k`; the next free value. -/
def osPtBlk (pt pt1 i k : ℕ) : Option (ℕ × ℕ) → List Stmt × ℕ
  | some (b, o) =>
    ([osLd k b o, osLd k pt i, osCst (k + 1) (word 1 0), osLd (k + 2) b o, osAdd (k + 3) (k + 1) (k + 2),
      osLd (k + 3) pt1 i], k + 4)
  | none => ([osCst k (word 0 0), osLd k pt i, osCst (k + 1) (word 1 0), osLd (k + 1) pt1 i], k + 2)

/-- The entries `i ..` of the point, from `k`. -/
def osPtBlks (c : OsCfg) (pt pt1 tch : ℕ) : ℕ → ℕ → ℕ → List Stmt × ℕ
  | _, 0, k => ([], k)
  | i, n + 1, k =>
    let r := osPtBlk pt pt1 i k (osPtSrc c tch i)
    let t := osPtBlks c pt pt1 tch (i + 1) n r.2
    (r.1 ++ t.1, t.2)

/-- The product of a level's coordinates, `after`, from the sources `srcs`: each loaded, times
the product so far `prev` (the first alone); from `k`. The statements, the product and the next
free value. -/
def osAfterRow : List (ℕ × ℕ) → Option ℕ → ℕ → List Stmt × Option ℕ × ℕ
  | [], prev, k => ([], prev, k)
  | src :: rest, none, k =>
    let t := osAfterRow rest (some k) (k + 1)
    (osLd k src.1 src.2 :: t.1, t.2)
  | src :: rest, some p, k =>
    let t := osAfterRow rest (some (k + 1)) (k + 2)
    (osLd k src.1 src.2 :: osMul (k + 1) p k :: t.1, t.2)

/-- One coordinate of a level's basis row: the challenge at `src`, its coefficient
`b = c·inv` (`c` itself when `inv = 1`), `d = (1 + c)·(1/(b·nz + z))` stored at `basis_d[slot]`
(`z` the level's zero flag, `nz = 1 + z`), the scale times `b`; from `k`. The statements, the new
scale and the next free value. -/
def osBasisBlk (bd slot : ℕ) (src : ℕ × ℕ) (inv sc z nz : ℕ) (k : ℕ) : List Stmt × ℕ × ℕ :=
  let b : List Stmt × ℕ × ℕ :=
    if inv = 1 then ([], k, k + 1) else ([osCst (k + 1) (word inv 0), osMul (k + 2) k (k + 1)], k + 2, k + 3)
  let j := b.2.2
  (osLd k src.1 src.2 :: b.1 ++
      [osCst j (word 1 0), osAdd (j + 1) j k, osCst (j + 2) (word 1 0), osMul (j + 3) b.2.1 nz,
        osAdd (j + 4) (j + 3) z, osMul (j + 2) (j + 5) (j + 4), osMul (j + 6) (j + 1) (j + 5),
        osLd (j + 6) bd slot, osMul (j + 7) sc b.2.1],
    j + 7, j + 8)

/-- A level's basis coordinates `(slot, source, inverse)`: the fold challenges after its folds,
then the tail challenges. -/
def osBasisCoords (c : OsCfg) (tch lvl : ℕ) (lv : OsLv) : List (ℕ × (ℕ × ℕ) × ℕ) :=
  (List.range (lv.prefixLen + c.yrLog)).map fun t ↦
    (lvl * ligColsCap + t,
      (if t < lv.prefixLen then ((osFch c), lv.resFoldOff + t) else (tch, t - lv.prefixLen)),
      vanishInv (lv.vanish + t))

/-- The coordinates of a basis row from the scale `sc` and `k`, at the zero flag `z`, `nz`. -/
def osBasisRow (bd : ℕ) : List (ℕ × (ℕ × ℕ) × ℕ) → ℕ → ℕ → ℕ → ℕ → List Stmt × ℕ × ℕ
  | [], sc, _, _, k => ([], sc, k)
  | (slot, src, inv) :: rest, sc, z, nz, k =>
    let r := osBasisBlk bd slot src inv sc z nz k
    let t := osBasisRow bd rest r.2.1 z nz r.2.2
    (r.1 ++ t.1, t.2)

/-- A non-final level's basis row from `k`: its scalar `β`, the product of its coordinates, its zero
flag (`is_zero`) and `1` plus it, the coordinates, the scale and the product stored. The
statements, the product, the flag and the scale. -/
def osBasisLv (c : OsCfg) (tch bd ls la lvl : ℕ) (lv : OsLv) (k : ℕ) : List Stmt × ℕ :=
  let cs := osBasisCoords c tch lvl lv
  let af := osAfterRow (cs.map (·.2.1)) none (k + 1)
  let a := af.2.1.getD 0
  let z := af.2.2
  let r := osBasisRow bd cs k z (z + 2) (z + 3)
  (osLd k (osBetas c) lvl :: af.1 ⧺
      ([.call fn_idx% «is_zero» [.n a] [.n z], osCst (z + 1) (word 1 0), osAdd (z + 2) (z + 1) z] ⧺
      (r.1 ++ [osLd r.2.1 ls lvl, osLd a la lvl])),
    r.2.2)

/-- The non-final levels' basis rows, scales and products, from `k`. -/
def osBases (c : OsCfg) (tch bd ls la : ℕ) : ℕ → List OsLv → ℕ → List Stmt × ℕ
  | _, [], k => ([], k)
  | lvl, lv :: rest, k =>
    let r := osBasisLv c tch bd ls la lvl lv k
    let t := osBases c tch bd ls la (lvl + 1) rest r.2
    (r.1 ++ t.1, t.2)

/-- `xr ** RES_BATCH` (`xr` the value `0`), by square and multiply from `k`: the statements and the
value holding the power. -/
def osBatchPow (k : ℕ) : List Stmt × ℕ := osPowSteps 0 (osPowDigits resBatch) 0 k

/-- The values `osBatchPow` takes. -/
abbrev batchLen : ℕ := osPowLen resBatch

/-- The index of `level_residual`'s specialization at a level's row: the message columns, the high
part's length and index bits. -/
def osResidualName (lv : OsLv) : FnId := specId levelResidualS [lv.logCols, lv.folds, lv.highBits]

/-- The index of `level_residual_slow`'s specialization at a level's row: its prefix's length, the tail's
and its vanishing offset. -/
def osSlowName (c : OsCfg) (lv : OsLv) : FnId := specId levelResidualSlowS [lv.prefixLen, c.yrLog, lv.vanish]

/-- Non-final level `lvl`'s residual chains, from `k` and the materializations `mats`: the level's
slots of `queries`, its row of `basis_d` and its high part materialized, `λ⁻¹` read from
`level_lam_invs`, the dispatch on the rate into `level_residual`; the level's zero flag
(`is_zero` of `level_after`), its slow sum (`level_residual_slow` at its positions, its fold challenges,
the tail challenges at `tch`, `λ`, the flag and the level's query counts); the level's
sums into `inner_chain`. The statements, the materializations after it
and the next free value. -/
def osResidual (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la lvl : ℕ) (lv : OsLv)
    (mats : List OsMat) (k : ℕ) : List Stmt × List OsMat × ℕ :=
  let P := c.plan
  let rt := rts.getD lvl []
  let bp := osMatP P mats bd (lvl * ligColsCap) (k + 1)
  let m2 := osMatsAfter P mats bd (lvl * ligColsCap) (k + 1)
  let hp := osMatP P m2 (osHs c) (lvl * hsStride) bp.2.2
  let m3 := osMatsAfter P m2 (osHs c) (lvl * hsStride) bp.2.2
  let j := hp.2.2
  let fp := osMatP P m3 (osFch c) lv.resFoldOff (j + 5)
  let m5 := osMatsAfter P m3 (osFch c) lv.resFoldOff (j + 5)
  let l := fp.2.2
  let s := l + 1
  let a := s + 1
  (osMul k (osQpos c) (rt.getD 0 0) :: bp.1 ++ (hp.1 ++
    ([osLd j (osMus c) lvl,
      .call (osResidualName lv) [.n k, .n bp.2.1, .n hp.2.1, .n j, .n (rt.getD 2 0), .n (rt.getD 3 0)]
        (osRun (j + 1) 2),
      osLd (j + 3) la lvl, .call fn_idx% «is_zero» [.n (j + 3)] [.n (j + 4)]] ++
    (fp.1 ++
    [osLd l (osOodSc c) (lvl + 1),
      .call (osSlowName c lv) [.n k, .n fp.2.1, .n tch, .n l, .n (j + 4), .n (rt.getD 2 0), .n (rt.getD 3 0)]
        (osRun s 1),
      osLd a ich (2 * lvl), osLd (a + 1) ls lvl, osMul (a + 2) (a + 1) (j + 1), osAdd (a + 3) a (a + 2),
      osAdd (a + 4) (a + 3) s, osLd (a + 4) ich (2 * lvl + 2), osLd (a + 5) ich (2 * lvl + 1),
      osLd (a + 6) (osBetas c) lvl, osLd (a + 7) la lvl, osMul (a + 8) (a + 6) (a + 7),
      osMul (a + 9) (a + 8) (j + 2), osAdd (a + 10) (a + 5) (a + 9), osLd (a + 10) ich (2 * lvl + 3)]))),
   m5, a + 11)

/-- The non-final levels' residual chains, from `k`. -/
def osResiduals (c : OsCfg) (rts : List (List ℕ)) (tch ich bd ls la : ℕ) :
    ℕ → List OsLv → List OsMat → ℕ → List Stmt × ℕ
  | _, [], _, k => ([], k)
  | lvl, lv :: rest, mats, k =>
    let r := osResidual c rts tch ich bd ls la lvl lv mats k
    let t := osResiduals c rts tch ich bd ls la (lvl + 1) rest r.2.1 r.2.2
    (r.1 ++ t.1, t.2)

/-- The factors of an out-of-domain weight over the coordinates `(z slot, source)`,
from the scalar `sc` at `k`: each `sc ← sc·(1 + z + c)`. The statements, the weight and the next
free value. -/
def osOodFacs (c : OsCfg) (sc : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → List Stmt × ℕ × ℕ
  | [], k => ([], sc, k)
  | (zo, src) :: rest, k =>
    let r := osOodFacs c (k + 5) rest (k + 6)
    ([osCst k (word 1 0), osLd (k + 1) (osOodz c) zo, osAdd (k + 2) k (k + 1), osLd (k + 3) src.1 src.2,
      osAdd (k + 4) (k + 2) (k + 3), osMul (k + 5) sc (k + 4)] ++ r.1, r.2)

/-- The out-of-domain claim of the commitment level `ol - 1` reads, after
`prevCols` message coordinates, from `k`: its scalar, then the factors. -/
def osOodWeight (c : OsCfg) (tch prevCols ol : ℕ) (lv : OsLv) (k : ℕ) : List Stmt × ℕ × ℕ :=
  let zf := prevCols - c.yrLog
  let row := ol * ligColsCap
  let r := osOodFacs c k ((List.range (zf + c.yrLog)).map fun t ↦
    (row + t, if t < zf then ((osFch c), lv.foldsOff + t) else (tch, t - zf))) (k + 1)
  (osLd k (osOodSc c) ol :: r.1, r.2)

/-- Add a weight to the running sum, the first one alone. -/
def osAcc (acc : Option ℕ) (w k : ℕ) : List Stmt × Option ℕ × ℕ :=
  match acc with
  | none => ([], some w, k)
  | some x => ([osAdd k x w], some k, k + 1)

/-- The out-of-domain weights of the levels `ol ..` (one each), summed into `acc`, from `k`: the
statements, the sum and the next free value. -/
def osOodWeights (c : OsCfg) (tch : ℕ) :
    ℕ → ℕ → List OsLv → Option ℕ → ℕ → List Stmt × Option ℕ × ℕ
  | _, _, [], acc, k => ([], acc, k)
  | prevCols, ol, lv :: rest, acc, k =>
    let w0 := osOodWeight c tch prevCols ol lv k
    let a0 := osAcc acc w0.2.1 w0.2.2
    let t := osOodWeights c tch lv.logCols (ol + 1) rest a0.2.1 a0.2.2
    (w0.1 ++ (a0.1 ++ t.1), t.2)

/-- The body after the closing rounds, from their state `st` and `tail_challenges`
at `tch`: the final lane's low part at the tail challenges, the point, the basis rows, the
residual sums, the out-of-domain weights, the returns. -/
def osFinish (c : OsCfg) (st : OsSt) (tch : ℕ) : List Stmt :=
  let n := c.levels.length
  let mid := c.levels.take c.yrLevel
  let yat := st.k
  let pt := yat + 1
  let pts := osPtBlks c pt (pt + 1) tch 0 pointCap (pt + 2)
  let bd := pts.2 + 1
  let ls := pts.2 + 3
  let la := pts.2 + 5
  let bs := osBases c tch bd ls la 0 mid (pts.2 + 6)
  let ich := bs.2 + 1
  let rs := osResiduals c st.rts tch ich bd ls la 0 mid st.mats (bs.2 + 3)
  let od := osOodWeights c tch ((c.levels.headD default).logCols) 1 c.levels.tail none rs.2
  let k := od.2.2
  [.call (foldFinalMsgName c.yrLog) [.n (osFmsg c), .n tch] [.n yat],
    .atom (.hint (.alloc (.n pt) pointCap)), .atom (.hint (.alloc (.n (pt + 1)) pointCap))] ⧺
    (pts.1 ⧺ (osHeap (n * ligColsCap) pts.2 ⧺ (osHeap n (pts.2 + 2) ⧺ (osHeap n (pts.2 + 4) ⧺ (bs.1 ⧺
    (osHeap (2 * n) bs.2 ⧺ ([osCst (bs.2 + 2) (word 0 0), osLd (bs.2 + 2) ich 0, osLd st.claim ich 1] ⧺
    (rs.1 ⧺ (od.1 ⧺
    [osLd k ich (2 * c.yrLevel + 1), osCp (k + 1) pt, osCp (k + 2) (pt + 1), osLd (k + 3) ich (2 * c.yrLevel),
      osAdd (k + 4) (k + 3) (od.2.1.getD 0), osCp (k + 5) yat,
      .ret [.n k, .n (k + 1), .n (k + 2), .n (k + 4), .n (k + 5)]])))))))))

/-- **The body of `open_stacked` at a configuration.** -/
def osBody (c : OsCfg) : List Stmt :=
  let h := osHead c
  let lv := osLevels c 0 c.levels h.2
  let tl := osTail c lv.2
  h.1 ⧺ (lv.1 ⧺ (tl.1 ⧺ osFinish c tl.2.1 tl.2.2))

/-! ## The loop helpers' templates at a level's row

`sqLoopBody` (one squeeze and its `decode_query_windows` an iteration) is `level_positions`' loop
(`lpLoopBody`, `Whir/HelperT.lean`);
the shape of `level_residual`'s batches' loop chains `resBatch` queries' induced products and high shares by
`μ = 1/λ` an iteration. -/

/-- The squeeze loop's body, at `xs, bound, sqz, queries, tabs` (values `0 .. 4`):
the row `sqz·xs^5`, its capacity loaded, one squeeze, the next capacity stored, the challenge's
positions and windows decoded into the records at `queries·xs^(128/depth)`, then the loop's
tail. -/
def sqLoopBody (lv : OsLv) (name : FnId) : List Stmt :=
  let pw := osPowSteps 0 (osPowDigits (128 / lv.depth)) 0 32
  let e := 32 + osPowLen (128 / lv.depth)
  [osMul 5 0 0, osMul 6 5 5, osMul 7 6 0, osMul 8 2 7] ⧺
    (((List.range 5).map fun i ↦ osLd (9 + i) 8 i) ⧺
    ([osCst 14 (word 1 0), osCst 15 (word 0 0), osCst 16 (word 0 0), osCst 17 (word 0 0),
      osCst 18 (word 0 0), osKeccak [15, 15, 15, 15, 15, 16, 17, 18, 9, 10, 11, 12, 13] 19] ⧺
    (((List.range 5).map fun i ↦ osLd (27 + i) 8 (5 + i)) ⧺
    (pw.1 ⧺ ([osMul e 3 pw.2] ⧺
    ([.call (dqwName lv.depth lv.capDepth)
      [.n (valf% «level_positions» «_loop0» "nxt[0]"), .n e, .n (valf% «level_positions» «_loop0» "tabs")] []] ⧺
    osLoopTail name 5 (e + 1)))))))

end
end LeanVM.Guest.B1.Whir
