module

public import X86.Pilot.StackOpenModel
public import X86.Pilot.PolyEval
public import X86.Pilot.F128Inv

/-!
# `constraints::prove`: the Rust as a Lean program of transcript moves

`prove(airs, zeta, ps)` (`crates/stable_prover/lean_vm_core/src/constraints.rs`), the table sumcheck, with what the
binary inlines into it: `Table::message`, `message_joined`'s combine, `Table::bind`, `round_polynomial`,
`shrink_eq_high`, `expand`'s and `fold_state`'s shapes. Its moves are `StackOpenModel`'s (`Mv`, run against `PS` by
`Runs`): per round three sends (`add_round_poly(h, false)`: every coefficient but the linear one, then a grind of
`grinding_bits(3) = 0` bits) and a sample; then each table's column evaluations sent (`add_scalars`).

Values are `E` elements (`V`, high limb then low limb). A joined table's state is its `Form::width` columns of `E`
values, `rows` each (`State`, laid out by vectors of eight rows or one row per vector; the layout is the contract's,
`unpack` does not change the values). The pool's sums (`sum_vectors`, `eq_sums`' `fold_reduce`) are stated as the
field sums they add up to; a product of two `E` values is `field::mul` (`mulE`), a product by a `K` word (`mul_base`
then `reduce`) is `linK`, the binary's limb-wise carry-less products XORed and reduced once.
-/

namespace X86.Pilot.ConstraintsProveModel

open X86.Model X86.Pilot.StackOpenModel

@[expose] public section

/-! ## Forms and tables -/

/-- A linear form, `(column, coefficient)` terms. -/
abbrev Lin := List (Nat × V)

/-- `Form`: `constant + lin(v) + Σ_g v[left_g]·right_g(v)`. -/
structure Form where
  constant : V
  lin : Lin
  groups : List (Nat × Lin)

/-- `Form::width`: the joined state's columns, `[lin, left_0, right_0, …]`. -/
def Form.width (f : Form) : Nat := 1 + 2 * f.groups.length

/-- `Air`: the log-height, the committed columns (`K` words, `2^tau` each), the summand. -/
structure Air where
  tau : Nat
  cols : List (List (BitVec 64))
  form : Form

/-- Word `i` of column `c`, zero past it. -/
def colAt (cols : List (List (BitVec 64))) (c i : Nat) : BitVec 64 := (cols.getD c []).getD i 0

/-- `F128::from` on a `K` word. -/
def ofK (x : BitVec 64) : V := pair 0 x

/-- Limb `h` of an `E` value. -/
def limbOf (x : V) (h : Nat) : BitVec 64 := x.extractLsb' (64 * h) 64

/-- `gf2_64::reduce` of an unreduced product. -/
def redU (u : BitVec 128) : BitVec 64 := ReduceMap.red64 (u.extractLsb' 0 64) (u.extractLsb' 64 64)

/-- **`Σ_terms w·x(c)` by `mul_base_unreduced`, then `reduce`**: per limb of the coefficients, the carry-less products
with the `K` words XORed, reduced once. -/
def linK (L : Lin) (x : Nat → BitVec 64) : V :=
  let acc := fun h => L.foldl (fun a t => a ^^^ BitVec.clmul (limbOf t.2 h) (x t.1)) (0 : BitVec 128)
  pair (redU (acc 1)) (redU (acc 0))

/-- A joined table's state: its columns. -/
abbrev State := List (List V)

/-- Row `i` of column `c`. -/
def stAt (st : State) (c i : Nat) : V := (st.getD c []).getD i 0

/-- **`expand(form, cols, rows)`** (then `unpack` below nine rows): column `c` at row `i`, an odd one `left_{c/2}`
lifted, an even one `lin` (`c = 0`) or `right_{c/2-1}` by `linK`. -/
def expand (f : Form) (cols : List (List (BitVec 64))) (rows : Nat) : State :=
  (List.range f.width).map fun c => (List.range rows).map fun i =>
    if c % 2 = 1 then ofK (colAt cols (f.groups.getD (c / 2) (0, [])).1 i)
    else linK (if c = 0 then f.lin else (f.groups.getD (c / 2 - 1) (0, [])).2) fun col => colAt cols col i

/-- Sum `e`'s row `i` (of the lower rows, the upper ones, or their sum), column `c`. -/
def endRow (st : State) (half e i c : Nat) : V :=
  if e = 0 then stAt st c i else if e = 1 then stAt st c (i + half) else stAt st c i ^^^ stAt st c (i + half)

/-- The summand at a row: its products when `prods`, plus `lin` but for `e = 2` (`add_state_message`). -/
def summand (f : Form) (row : Nat → V) (e : Nat) (prods : Bool) : V :=
  (if prods then sumE ((List.range f.groups.length).map fun g => mulE (row (2 * g + 1)) (row (2 * g + 2))) else 0) ^^^
    (if e = 2 then 0 else row 0)

/-- **`message_joined`** less the constant: per sum `e`, `Σ_i (summand)·eqr[i]` over the `half` rows, the products of
`e < 2` only if `ends[e]`. -/
def messageJ (f : Form) (st : State) (eqr : List V) (half : Nat) (ends : Bool × Bool) : V × V × V :=
  let s := fun (e : Nat) (prods : Bool) =>
    sumE ((List.range half).map fun i => mulE (summand f (endRow st half e i) e prods) (eqr.getD i 0))
  (s 0 ends.1, s 1 ends.2, s 2 true)

/-- `Table`: its air, its weight, its state once joined. -/
structure Tab where
  air : Air
  weight : V
  state : Option State

def Tab.new (a : Air) : Tab := ⟨a, oneE, none⟩

/-- **`Table::message(eqr, m, zeta, u)`**: the state (expanded on the first round), the endpoint (`p(1)` when
`zeta = 0`, else `p(0)`) and the quadratic coefficient; the first round adds `weight·σ` to `u`. -/
def Tab.message (t : Tab) (eqr : List V) (m : Nat) (zeta u : V) : (V × V) × Tab × V :=
  let first := t.state.isNone
  let st := t.state.getD (expand t.air.form t.air.cols (2 * 2 ^ m))
  let c := t.air.form.constant
  let atOne := decide (zeta = 0)
  let r := messageJ t.air.form st eqr (2 ^ m) (first || !atOne, first || atOne)
  let p0 := r.1 ^^^ c
  let p1 := r.2.1 ^^^ c
  let u := if first then u ^^^ mulE t.weight (p0 ^^^ mulE zeta (p0 ^^^ p1)) else u
  ((if atOne then p1 else p0, r.2.2), { t with state := some st }, u)

/-- A column folded by `r`: row `i` becomes `lo + r·(lo + hi)`, the upper half dropped (`fold_state`). -/
def foldCol (r : V) (col : List V) : List V :=
  (List.range (col.length / 2)).map fun i =>
    col.getD i 0 ^^^ mulE r (col.getD i 0 ^^^ col.getD (i + col.length / 2) 0)

/-- **`Table::bind(r, m)`** (the unpack at `m = 3` keeps the values). -/
def Tab.bind (t : Tab) (r : V) : Tab := { t with state := t.state.map fun st => st.map (foldCol r) }

/-! ## A round -/

/-- `shrink_eq_high`: the halves summed. -/
def shrink (t : List V) : List V :=
  (List.range (t.length / 2)).map fun i => t.getD i 0 ^^^ t.getD (i + t.length / 2) 0

/-- `F128::inv`. -/
def invE (x : V) : V :=
  let r := F128Inv.invF128 (FieldPowers.lo x) (FieldPowers.hi x)
  pair r.2 r.1

/-- **`round_polynomial([end, quadratic], zeta, claim, u)`**, constant first. -/
def roundPoly (e q zeta claim u : V) : List V :=
  let eq0 := oneE ^^^ zeta
  let p := if zeta = 0 then (claim ^^^ u, e) else (e, mulE (claim ^^^ u ^^^ mulE eq0 e) (invE zeta))
  let h2 := mulE eq0 q ^^^ p.1 ^^^ p.2 ^^^ q
  [mulE eq0 p.1, claim ^^^ h2 ^^^ q, h2, q]

/-- The joined tables' messages, in order: `p` (the weighted endpoint and quadratic coefficient), the tables, `u`. -/
def msgStep (eqr : List V) (m : Nat) (zm : V) (acc : (V × V) × List Tab × V) (t : Tab) : (V × V) × List Tab × V :=
  if m < t.air.tau then
    let r := t.message eqr m zm acc.2.2
    ((acc.1.1 ^^^ mulE t.weight r.1.1, acc.1.2 ^^^ mulE t.weight r.1.2), acc.2.1 ++ [r.2.1], r.2.2)
  else (acc.1, acc.2.1 ++ [t], acc.2.2)

def msgs (eqr : List V) (m : Nat) (zm : V) (tabs : List Tab) (u : V) : (V × V) × List Tab × V :=
  tabs.foldl (msgStep eqr m zm) ((0, 0), [], u)

/-- A table after the round's challenge `r`: bound if joined, its weight times `1 + zeta_m + r` (joined) or `r`. -/
def bindStep (m : Nat) (zm r : V) (t : Tab) : Tab :=
  let joined := decide (m < t.air.tau)
  let t := if joined then t.bind r else t
  { t with weight := mulE t.weight (if joined then oneE ^^^ zm ^^^ r else r) }

/-- The rounds' state: the tables, the `eq` table over the free variables, `chi`, the claim, `u`. -/
structure RS where
  tabs : List Tab
  eqr : List V
  chi : List V
  claim : V
  u : V

/-- **The round binding variable `m`.** -/
def roundM (zeta : List V) (m : Nat) (s : RS) : Mv RS := do
  let zm := zeta.getD m 0
  let p := msgs s.eqr m zm s.tabs s.u
  let h := roundPoly p.1.1 p.1.2 zm s.claim p.2.2
  Mv.sendAll [h.getD 0 0, h.getD 2 0, h.getD 3 0]
  Mv.grindE 0
  let r ← Mv.sampleE
  pure ⟨p.2.1.map (bindStep m zm r), shrink s.eqr, s.chi.set m r, PolyEval.polyEval gS h r, mulE p.2.2 r⟩

/-- The rounds left, `k` (variables `k - 1` down to `0`). -/
def roundsM (zeta : List V) : Nat → RS → Mv RS
  | 0, s => pure s
  | k + 1, s => (roundM zeta k s).bind (roundsM zeta k)

/-! ## The evaluations -/

/-- `eq_table(r)`: serial below 16 variables, else `high[i >> 10]·low[i % 1024]`, `high` the table of the rest. -/
def eqTabF : Nat → List V → List V
  | 0, r => eqSerial r
  | f + 1, r => if r.length < 16 then eqSerial r else
      let low := eqSerial (r.take 10)
      let high := eqTabF f (r.drop 10)
      (List.range (2 ^ r.length)).map fun i => mulE (high.getD (i / 1024) 0) (low.getD (i % 1024) 0)

def eqTab (r : List V) : List V := eqTabF r.length r

/-- **`eq_sums(point, columns)`**: per column, `Σ_h hi[h]·row_h` over the blocks `h` starting inside it, `row_h` the
`lo` table against the column from `h·2^lo_bits` (`linK`, as long as both last). -/
def eqSums (point : List V) (cols : List (List (BitVec 64))) : List V :=
  let lb := min point.length 10
  let lo := eqTab (point.take lb)
  let hi := eqTab (point.drop lb)
  cols.map fun col => sumE ((List.range hi.length).map fun h =>
    if h * 2 ^ lb < col.length then
      mulE (hi.getD h 0) (linK ((List.range (min lo.length (col.length - h * 2 ^ lb))).map fun l => (l, lo.getD l 0))
        fun l => col.getD (h * 2 ^ lb + l) 0)
    else 0)

/-- Each table's evaluations at `chi`'s prefix, sent in turn. -/
def evalsM (chi : List V) : List Tab → Mv (List V)
  | [] => pure []
  | t :: ts => do
    let e := eqSums (chi.take t.air.tau) t.air.cols
    Mv.sendAll e
    let rest ← evalsM chi ts
    pure (e ++ rest)

/-! ## `prove` -/

/-- `n`, the tallest table's log-height. -/
def maxTau (airs : List Air) : Nat := (airs.map Air.tau).foldl max 0

/-- The rounds' start. -/
def rs0 (airs : List Air) (zeta : List V) : RS :=
  ⟨airs.map Tab.new, eqTab (zeta.take (maxTau airs - 1)), List.replicate (maxTau airs) 0, 0, 0⟩

/-- **`prove(airs, zeta, ps)`**: the rounds, then the evaluations; the result `(chi, evals)`. -/
def proveM (airs : List Air) (zeta : List V) : Mv (List V × List V) := do
  let s ← roundsM zeta (maxTau airs) (rs0 airs zeta)
  let evals ← evalsM s.chi s.tabs
  pure (s.chi, evals)

end

end X86.Pilot.ConstraintsProveModel
