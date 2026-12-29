/-
  LeanVM.Guest.B1.Bits.QueryWindowsT

  The template of `decode_query_windows`: its core IR at every depth and cap depth, generated as
  the expansion numbers it.
-/

module

public import LeanVM.Guest.B1.Common.Basic
public import LeanVM.Guest.WalkWindows
public import LeanVM.Guest.QueryRecord
public import LeanVM.Guest.GuestConst
import LeanVM.Guest.Data.Consts
import LeanVM.Guest.LitRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.decode_query_windows__L
public import LeanVM.Core.StmtsAppend
public import LeanVM.Guest.Data.NameStrings

/-!
# The template of `decode_query_windows` (`LeanVM/Guest/Program/`)

`decode_query_windows(word, queries, tabs, d, cd)` hints the squeezed word's bits in windows: each
of the `192 / d` positions `j` (from bit `j·d`) in `qwN d cd` windows (`qwWin`: the path bits six
at a time from the bottom, then the cap leaf's index), each hinted as `g^n` into the frame run
`wins` (`qwCap` cells), range checked below
`2^w` and read back as `n`'s bit pattern through the table `tabs` (`tabs[g^n] = n`), shifted to
its place (`COORD_BASIS[off]`) and summed into the position's low run (below the next limb
boundary `cut`) or high run. A window crossing the boundary is split (`query_window_split`): its
two runs hinted apart into fresh cells, each range checked and read back, and joined in the
exponent into its `wins` cell. Each position is stored in its query's record, at `queries[j]`,
and the pointer to the `wins` run from its first window (`addr` of the run's tail) at
`queries[qWins + j]`. The run's address is taken at the first of these stores: until then its cells
are numbered as they are written, so position `0`'s window cells are fresh values (`qwCell none`)
and the run's other cells follow the address (`qwBase`). The word is rebuilt from the positions and
7-bit windows of the bits above them (`qwRest`).

`qwBody d cd` is the expansion, value by value; `QueryWindowsData.lean` checks the
specializations against it by kernel evaluation.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Core LeanVM.Guest

@[expose] public section

/-- `COORD_BASIS[i]` as the data writes it: the word whose bit `i` is set. -/
def cbWord (i : ℕ) : E := word (2 ^ i % 2 ^ 64) (2 ^ i / 2 ^ 64 % 2 ^ 64) (2 ^ i / 2 ^ 128 % 2 ^ 64)

/-- `QUERY_WINDOWS_CAP`: the cells of the `wins` run. -/
def qwCap : ℕ := guest_const% QUERY_WINDOWS_CAP

/-- The first value past the parameters: position `0`'s first window cell. -/
def qwK0 : ℕ := valf% «decode_query_windows» "wins[0]"

/-- The cell of window `i` of the position whose windows start at `at0`, from `k`: a fresh value
before the run's address is taken (`none`), else the run's cell `at0 + i` past the base `b`. -/
def qwCell (w0 : Option ℕ) (at0 i k : ℕ) : V :=
  match w0 with
  | none => .n k
  | some b => .n (b + at0 + i)

/-- The next free value past the cell. -/
def qwNext (w0 : Option ℕ) (k : ℕ) : ℕ :=
  match w0 with
  | none => k + 1
  | some _ => k

/-- Window `i`'s value of the position `q`: its bits at the window's place. -/
def qwVal (d cd q i : ℕ) : ℕ := (q >>> (qwWin d cd i).1) % 2 ^ (qwWin d cd i).2

/-- `p` names a frame run of `n` cells holding `f`: every readable word at `p·g^i`, `i < n`, is
`f i` (`addr(run)`). -/
def FrameRun (rd : K → Option E) (p : E) (n : ℕ) (f : ℕ → E) : Prop :=
  IsInK p ∧ ∀ i < n, ∀ v, rd (p.limb 0 * Parameters.addressOfIndex i) = some v → v = f i

/-- The range check's bound for a window of `w` bits: `g^(2^w - 1)`. -/
def qwBound (w : ℕ) : E := E.ofLimbs (gpowK (2 ^ w - 1)) 0 0

/-- `x·COORD_BASIS[c]` from `k`, the unit factor folded: the statements, the next free value and
the product. -/
def qwScale (x : V) (c k : ℕ) : List Stmt × ℕ × V :=
  if c = 0 then ([], k, x)
  else ([.atom (.const (.n k) (cbWord c)), .atom (.mul (.n (k + 1)) x (.n k))], k + 2, .n (k + 1))

/-- `acc + t` from `k`, the zero sum folded. -/
def qwAcc (acc : Option V) (t : V) (k : ℕ) : List Stmt × ℕ × Option V :=
  match acc with
  | none => ([], k, some t)
  | some a => ([.atom (.add (.n k) a t)], k + 1, some (.n k))

/-- A window of `w` bits from bit `start` hinted into the cell `c` from `k`: the range check, the
table read. The statements, the next free value and the bit pattern's value. -/
def qwRead (c : V) (start w k : ℕ) : List Stmt × ℕ × V :=
  ([.atom (.hint (.windowsExp (.n (valf% «decode_query_windows» "squeezed_word")) start w 1 (.stack [c]))),
    .atom (.const (.n k) (qwBound w)),
    .atom (.rangeCheck c (.n (k + 1)) (.n (k + 2)) (.n (k + 3)) (.n k)),
    .atom (.mul (.n (k + 4)) (.n (valf% «decode_query_windows» "tabs")) c), .atom (.load (.n (k + 5)) (.n (k + 4)) 0)],
    k + 6, .n (k + 5))

/-- The squares `x^(2^a)` from `k`: the statements and the result. -/
def qwSquares (x : V) : ℕ → ℕ → List Stmt × V
  | 0, _ => ([], x)
  | a + 1, k =>
    let r := qwSquares (.n k) a (k + 1)
    (.atom (.mul (.n k) x x) :: r.1, r.2)

/-- A window crossing the limb boundary `a` bits in, from `k` (`query_window_split`): the two
runs hinted into `k`, `k + 1`, range checked, joined into the `wins` cell `c`, read back. The
statements, the next free value, the low run's pattern and the high run's. -/
def qwSplit (c : V) (start a w k : ℕ) : List Stmt × ℕ × V × V :=
  let sq := qwSquares (.n (k + 1)) a (k + 10)
  ([.atom (.hint (.windowsExp (.n (valf% «decode_query_windows» "squeezed_word")) start a 1 (.stack [.n k]))),
    .atom (.hint (.windowsExp (.n (valf% «decode_query_windows» "squeezed_word")) (start + a) (w - a) 1 (.stack [.n (k + 1)]))),
    .atom (.const (.n (k + 2)) (qwBound a)),
    .atom (.rangeCheck (.n k) (.n (k + 3)) (.n (k + 4)) (.n (k + 5)) (.n (k + 2))),
    .atom (.const (.n (k + 6)) (qwBound (w - a))),
    .atom (.rangeCheck (.n (k + 1)) (.n (k + 7)) (.n (k + 8)) (.n (k + 9)) (.n (k + 6)))] ⧺
    sq.1 ⧺
    [.atom (.mul c (.n k) sq.2),
      .atom (.mul (.n (k + 10 + a)) (.n (valf% «decode_query_windows» "tabs")) (.n k)),
      .atom (.load (.n (k + 11 + a)) (.n (k + 10 + a)) 0),
      .atom (.mul (.n (k + 12 + a)) (.n (valf% «decode_query_windows» "tabs")) (.n (k + 1))),
      .atom (.load (.n (k + 13 + a)) (.n (k + 12 + a)) 0)],
    k + 14 + a, .n (k + 11 + a), .n (k + 13 + a))

/-- Window `i` of the position at bit `base` (limb boundary `cut` bits in, windows from `at0`), from
`k₀`, onto the runs' sums `lo`, `hi`, its cell `qwCell w0 at0 i k₀`. -/
def qwWindow (d cd base cut at0 : ℕ) (w0 : Option ℕ) (i k₀ : ℕ) (lo hi : Option V) :
    List Stmt × ℕ × Option V × Option V :=
  let off := (qwWin d cd i).1
  let w := (qwWin d cd i).2
  let c := qwCell w0 at0 i k₀
  let k := qwNext w0 k₀
  if off + w ≤ cut then
    let r := qwRead c (base + off) w k
    let s := qwScale r.2.2 off r.2.1
    let a := qwAcc lo s.2.2 s.2.1
    (r.1 ++ s.1 ++ a.1, a.2.1, a.2.2, hi)
  else if off < cut then
    let r := qwSplit c (base + off) (cut - off) w k
    let s := qwScale r.2.2.1 off r.2.1
    let a := qwAcc lo s.2.2 s.2.1
    let b := qwAcc hi r.2.2.2 a.2.1
    (r.1 ++ s.1 ++ a.1 ++ b.1, b.2.1, a.2.2, b.2.2)
  else
    let r := qwRead c (base + off) w k
    let s := qwScale r.2.2 (off - cut) r.2.1
    let a := qwAcc hi s.2.2 s.2.1
    (r.1 ++ s.1 ++ a.1, a.2.1, lo, a.2.2)

/-- Windows `i ..< i + n` of a position. -/
def qwWindows (d cd base cut at0 : ℕ) (w0 : Option ℕ) : ℕ → ℕ → ℕ → Option V → Option V →
    List Stmt × ℕ × Option V × Option V
  | _, 0, k, lo, hi => ([], k, lo, hi)
  | i, n + 1, k, lo, hi =>
    let r := qwWindow d cd base cut at0 w0 i k lo hi
    let rest := qwWindows d cd base cut at0 w0 (i + 1) n r.2.1 r.2.2.1 r.2.2.2
    (r.1 ++ rest.1, rest.2)

/-- The cells of windows `i ..< i + n` of a position, in order. -/
def qwCells (d cd base cut at0 : ℕ) (w0 : Option ℕ) : ℕ → ℕ → ℕ → Option V → Option V → List V
  | _, 0, _, _, _ => []
  | i, n + 1, k, lo, hi =>
    let r := qwWindow d cd base cut at0 w0 i k lo hi
    qwCell w0 at0 i k :: qwCells d cd base cut at0 w0 (i + 1) n r.2.1 r.2.2.1 r.2.2.2

/-- Position `j`'s store and its reconstruction term from `k`, `recon` the sum so far. -/
def qwPr (j base cut d k : ℕ) (lo hi : V) (recon : Option V) : List Stmt × ℕ × Option V :=
  if cut < d then
    ([.atom (.const (.n k) (cbWord cut)), .atom (.mul (.n (k + 1)) (.n k) hi),
      .atom (.add (.n (k + 2)) lo (.n (k + 1))), .atom (.load (.n (k + 2)) (.n (valf% «decode_query_windows» "queries")) j),
      .atom (.const (.n (k + 3)) (cbWord base)), .atom (.mul (.n (k + 4)) (.n (k + 3)) lo),
      .atom (.const (.n (k + 5)) (cbWord (base + cut))),
      .atom (.mul (.n (k + 6)) (.n (k + 5)) hi), .atom (.add (.n (k + 7)) (.n (k + 4)) (.n (k + 6))),
      .atom (.add (.n (k + 8)) (recon.getD (.n (valf% «decode_query_windows» "squeezed_word"))) (.n (k + 7)))], k + 9, some (.n (k + 8)))
  else match recon with
    | none => ([.atom (.load lo (.n (valf% «decode_query_windows» "queries")) j)], k, some lo)
    | some rc => ([.atom (.load lo (.n (valf% «decode_query_windows» "queries")) j), .atom (.const (.n k) (cbWord base)),
        .atom (.mul (.n (k + 1)) (.n k) lo), .atom (.add (.n (k + 2)) rc (.n (k + 1)))],
        k + 3, some (.n (k + 2)))

/-- Position `j`'s window pointer from `k`, stored in its record: `addr` of the `wins` run from its
first window on, the cells `run` (a shifted `addr` pointer is the `addr` of the run's tail). The
statements, the next free value and the pointer's value. -/
def qwPtr (j k : ℕ) (run : List V) : List Stmt × ℕ × ℕ :=
  ([.atom (.frameAddr (.n k) run),
    .atom (.load (.n k) (.n (valf% «decode_query_windows» "queries")) (qWins + j))], k + 1, k)

/-- The `wins` run's cells past position `j`'s windows, its pointer at `k`: the values after the
pointer when the run's address is taken there (`none`), else the run's cells past the base `b`. -/
def qwTail (w0 : Option ℕ) (j n k : ℕ) : List V :=
  match w0 with
  | none => (List.range (lit% qwCap - n)).map fun i => .n (k + 1 + i)
  | some b => (List.range (lit% qwCap - (j + 1) * n)).map fun i => .n (b + (j + 1) * n + i)

/-- The values the run's address takes past the pointer: its cells after position `0`'s when it is
taken there (`none`). -/
def qwFresh (w0 : Option ℕ) (n : ℕ) : ℕ :=
  match w0 with
  | none => lit% qwCap - n
  | some _ => 0

/-- Position `j` from `k` up to its pointer: its windows, store and reconstruction term. -/
def qwPosPr (d cd : ℕ) (w0 : Option ℕ) (j k : ℕ) (recon : Option V) : List Stmt × ℕ × Option V :=
  let base := j * d
  let cut := 64 - base % 64
  let w := qwWindows d cd base cut (j * qwN d cd) w0 0 (qwN d cd) k none none
  let p := qwPr j base cut d w.2.1 (w.2.2.1.getD (.n (valf% «decode_query_windows» "squeezed_word"))) (w.2.2.2.getD (.n (valf% «decode_query_windows» "squeezed_word"))) recon
  (w.1 ++ p.1, p.2.1, p.2.2)

/-- Position `j`'s run from `k`, its pointer at `kp`: its windows' cells, then the run's tail. -/
def qwPosRun (d cd : ℕ) (w0 : Option ℕ) (j k kp : ℕ) : List V :=
  qwCells d cd (j * d) (64 - j * d % 64) (j * qwN d cd) w0 0 (qwN d cd) k none none ++
    qwTail w0 j (qwN d cd) kp

/-- Position `j` from `k`: its windows, store and reconstruction term, pointer. -/
def qwPos (d cd : ℕ) (w0 : Option ℕ) (j k : ℕ) (recon : Option V) : List Stmt × ℕ × Option V :=
  let p := qwPosPr d cd w0 j k recon
  let q := qwPtr j p.2.1 (qwPosRun d cd w0 j k p.2.1)
  (p.1 ++ q.1, q.2.1 + qwFresh w0 (qwN d cd), p.2.2)

/-- Positions `j ..< j + n`. -/
def qwPositions (d cd : ℕ) (w0 : Option ℕ) : ℕ → ℕ → ℕ → Option V → List Stmt × ℕ × Option V
  | _, 0, k, recon => ([], k, recon)
  | j, n + 1, k, recon =>
    let r := qwPos d cd w0 j k recon
    let rest := qwPositions d cd w0 (j + 1) n r.2.1 r.2.2
    (r.1 ++ rest.1, rest.2)

/-- The rest windows' count: 7-bit windows over the bits above the last position. -/
def qwRestN (d : ℕ) : ℕ := (192 - 192 / d * d + 6) / 7

/-- Rest window `i`'s start and width. -/
def qwRestWin (d i : ℕ) : ℕ × ℕ :=
  let start := 192 / d * d + 7 * i
  (start, if start + 7 ≤ 192 then 7 else 192 - start)

/-- Rest windows `i ..< i + n` from `k`, onto the reconstruction `recon`. -/
def qwRest (d : ℕ) : ℕ → ℕ → ℕ → Option V → List Stmt × ℕ × Option V
  | _, 0, k, recon => ([], k, recon)
  | i, n + 1, k, recon =>
    let r := qwRead (.n k) (qwRestWin d i).1 (qwRestWin d i).2 (k + 1)
    let s := qwScale r.2.2 (qwRestWin d i).1 r.2.1
    let a := qwAcc recon s.2.2 s.2.1
    let rest := qwRest d (i + 1) n a.2.1 a.2.2
    (r.1 ++ s.1 ++ a.1 ++ rest.1, rest.2)

/-- The base of the `wins` run's cells past position `0`'s, from the next free value `k` after
position `0`: cell `m ≥ qwN` is the value `k - qwCap + m`. -/
def qwBase (k : ℕ) : ℕ := k - lit% qwCap

/-- **The expansion of `decode_query_windows__L{d}_L{cd}`.** -/
def qwBody (d cd : ℕ) : List Stmt :=
  let p0 := qwPos d cd none 0 lit% qwK0 none
  let p := qwPositions d cd (some (qwBase p0.2.1)) 1 (192 / d - 1) p0.2.1 p0.2.2
  let r := qwRest d 0 (qwRestN d) p.2.1 p.2.2
  p0.1 ⧺ p.1 ⧺ r.1 ⧺
    [.atom (.assertEq (r.2.2.getD (.n (valf% «decode_query_windows» "squeezed_word"))) (.n (valf% «decode_query_windows» "squeezed_word"))), .ret []]

/-- Program `P` holds a function of the name with the parameters `word`, `queries`, `tabs` and the
body. -/
def QwIsP (P : Program) (name : FnId) (body : List Stmt) : Prop :=
  ∃ fn, P.find? name = some fn ∧
    fn.params = [.n (valf% «decode_query_windows» "squeezed_word"),
      .n (valf% «decode_query_windows» "queries"), .n (valf% «decode_query_windows» "tabs")] ∧
    fn.body = body

/-- The deployed specializations: `(index, depth, cap depth)`. -/
def queryWindowsShapes : List (FnId × ℕ × ℕ) :=
  -- Generated by `scripts/whir-queries/lists.py`; do not edit.
  [(fn_idx% «decode_query_windows__L8_L2», 8, 2),
    (fn_idx% «decode_query_windows__L9_L3», 9, 3),
    (fn_idx% «decode_query_windows__L10_L4», 10, 4),
    (fn_idx% «decode_query_windows__L11_L5», 11, 5),
    (fn_idx% «decode_query_windows__L12_L6», 12, 6),
    (fn_idx% «decode_query_windows__L13_L7», 13, 7),
    (fn_idx% «decode_query_windows__L14_L2», 14, 2),
    (fn_idx% «decode_query_windows__L15_L3», 15, 3),
    (fn_idx% «decode_query_windows__L16_L4», 16, 4),
    (fn_idx% «decode_query_windows__L17_L5», 17, 5),
    (fn_idx% «decode_query_windows__L18_L6», 18, 6),
    (fn_idx% «decode_query_windows__L19_L7», 19, 7),
    (fn_idx% «decode_query_windows__L20_L2», 20, 2),
    (fn_idx% «decode_query_windows__L20_L8», 20, 8),
    (fn_idx% «decode_query_windows__L21_L3», 21, 3),
    (fn_idx% «decode_query_windows__L22_L4», 22, 4),
    (fn_idx% «decode_query_windows__L23_L5», 23, 5),
    (fn_idx% «decode_query_windows__L24_L6», 24, 6),
    (fn_idx% «decode_query_windows__L25_L7», 25, 7),
    (fn_idx% «decode_query_windows__L26_L2», 26, 2),
    (fn_idx% «decode_query_windows__L26_L8», 26, 8),
    (fn_idx% «decode_query_windows__L27_L3», 27, 3),
    (fn_idx% «decode_query_windows__L28_L4», 28, 4),
    (fn_idx% «decode_query_windows__L29_L5», 29, 5),
    (fn_idx% «decode_query_windows__L30_L6», 30, 6)]

end
end LeanVM.Guest.B1
