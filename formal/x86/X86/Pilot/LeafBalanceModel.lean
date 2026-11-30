module

public import X86.Pilot.StackOpenModel
public import X86.Pilot.CoordModel
public import X86.Pilot.MsoDefs
public import X86.Pilot.NC18Model

/-!
# `leaf::prove_balance`: the Rust as a Lean program of transcript moves

`prove_balance(blocks, columns, ps)` (`crates/stable_prover/lean_vm_core/src/leaf.rs`) with everything the binary
inlines into it: `build_leaves` with `Formula::leaves` (its pool task's meaning), `gkr::prove_products` with `pad`,
`products`, `Layer::sumcheck` and `Layer::pass` (`gkr.rs`), `claim_boundary` and `prove_bytecode_share`.

The model is a program of transcript moves (`StackOpenModel.Mv`, run by `Runs` against the prover state `PS`). A
failing assertion is `stuck`, a program with no run, so a precondition asking for a run excludes every panic. An `E`
value is `V` (`pair hi lo`), a `K` value a word.

Out-of-line callees with a closed meaning are written here as the Rust states them (`Formula::new`, `eq_table`,
`eq_sums`, `dot`, `mul`, `stack_offsets` as `Mso` models it); `product_sumcheck`, which moves the transcript, enters
through `Callees`. `partition_point` over sorted ranges is the length of the prefix that satisfies the predicate.
-/

namespace X86.Pilot.LeafBalanceModel

open X86.Model X86.Pilot.StackOpenModel X86.Pilot.CoordModel

@[expose] public section

/-! ## Arithmetic -/

/-- `g_pow(k)`: `x^k` in `K` (`F64::G` is `x`). -/
def gPow (k : Nat) : BitVec 64 := Nat.repeat (XmulXAt.mulF64 2) k 1

/-- `w.mul_base(v)`: both limbs times `v`. -/
def mulBase (w : V) (v : BitVec 64) : V :=
  pair (XmulXAt.mulF64 (FieldPowers.hi w) v) (XmulXAt.mulF64 (FieldPowers.lo w) v)

/-- `n.next_multiple_of(b)`. -/
def nextMul (n b : Nat) : Nat := if n % b = 0 then n else n + (b - n % b)

/-- `n.div_ceil(b)`. -/
def cdiv (n b : Nat) : Nat := n / b + if n % b = 0 then 0 else 1

/-- `log2_ceil(n)` (`64 - (n - 1).leading_zeros()`, zero at `n ≤ 1`). -/
def log2Ceil (n : Nat) : Nat := if n ≤ 1 then 0 else Nat.log2 (n - 1) + 1

/-- `verifier::bus_grinding_bits(mu)`: `grinding_bits(1 << mu)`, `log2_ceil` less `128 - SECURITY_BITS`. -/
def busBits (mu : Nat) : Nat := mu - 3

/-- A failing assertion: no run (`Runs.grindN` needs fewer than 64 bits). -/
def stuck {α : Type} (a : α) : Mv α := .grind 64 (.ret a)

def assertM (b : Bool) : Mv Unit := if b then .ret () else stuck ()

/-- A column's value at row `z`, zero past it. -/
def colAt (cols : List (List (BitVec 64))) (i z : Nat) : BitVec 64 := (cols.getD i []).getD z 0

/-! ## Blocks and the input -/

/-- `Block` (`padding` is not read here). -/
structure Blk where
  owner : Option Nat
  coords : List Coord
  kappa : Nat
  rows : Nat

/-- The input: each tree's blocks (push, pull, count), the columns (the committed ones, then `2^BUS_BITS` public). -/
structure In where
  trees : List (List Blk)
  cols : List (List (BitVec 64))

def In.tr (I : In) (t : Nat) : List Blk := I.trees.getD t []
/-- The committed columns' count. -/
def In.nC (I : In) : Nat := I.cols.length - 16
def In.cms (I : In) : List (List (BitVec 64)) := I.cols.take I.nC
def In.pubs (I : In) : List (List (BitVec 64)) := I.cols.drop I.nC

/-! ## `layout` -/

/-- `stack_offsets` over the blocks' `kappa`s (`Mso`). -/
def soOf (bs : List Blk) : Mso.OSt :=
  Mso.stackOffsets (fun j => BitVec.ofNat 64 ((bs.getD j ⟨none, [], 0, 0⟩).kappa)) bs.length

/-- `layout(blocks)`: the offsets and `mu`. -/
structure Lay where
  offsets : List Nat
  mu : Nat

def layoutOf (bs : List Blk) : Lay :=
  ⟨(List.range bs.length).map fun j => ((soOf bs).offs j).toNat, (Mso.log2Ceil (soOf bs).tot).toNat⟩

/-! ## `Formula` -/

/-- `Term`. -/
inductive Tm where
  | col (i : Nat)
  | prod (i j : Nat)
  | index
  deriving DecidableEq, Inhabited

/-- `Formula`. -/
structure Fm where
  terms : List (Tm × V)
  offset : Nat
  size : Nat
  rows : Nat
  constant : V
  deriving Inhabited

/-- A term pushed: onto the last when both are products of one pair. -/
def pushT (t : Tm) (v : V) (ts : List (Tm × V)) : List (Tm × V) :=
  match ts.getLast?, t with
  | some (.prod a b, u), .prod i j => if a = i ∧ b = j then ts.dropLast ++ [(.prod a b, u ^^^ v)] else ts ++ [(t, v)]
  | _, _ => ts ++ [(t, v)]

mutual
/-- `Formula::add(c, w, public, terms, constant)`. -/
def fAdd (pub : Nat) (w : V) : Coord → List (Tm × V) × V → List (Tm × V) × V
  | .const v, (ts, c) => (ts, c ^^^ mulBase w v)
  | .col i, (ts, c) => (pushT (.col i.toNat) (mulBase w (gPow 0)) ts, c)
  | .gcol i k, (ts, c) => (pushT (.col i.toNat) (mulBase w (gPow k.toNat)) ts, c)
  | .prod i j k, (ts, c) => (pushT (.prod i.toNat j.toNat) (mulBase w (gPow k.toNat)) ts, c)
  | .index, (ts, c) => (pushT .index (mulBase w (gPow 0)) ts, c)
  | .pub s, (ts, c) => (pushT (.col (pub + s.toNat)) (mulBase w (gPow 0)) ts, c)
  | .sum cs, acc => fAddL pub w cs acc
/-- A `Sum`'s coordinates, in order. -/
def fAddL (pub : Nat) (w : V) : List Coord → List (Tm × V) × V → List (Tm × V) × V
  | [], acc => acc
  | c :: cs, acc => fAddL pub w cs (fAdd pub w c acc)
end

/-- `Formula::new(block, offset, alpha, beta, public)`. -/
def formulaNew (b : Blk) (offset : Nat) (alpha : List V) (beta : V) (pub : Nat) : Fm :=
  let r := (b.coords.zip alpha).foldl (fun acc cw => fAdd pub cw.2 cw.1 acc) ([], beta)
  ⟨r.1, offset, 2 ^ b.kappa, b.rows, r.2⟩

/-- `Formula::leaves(cols, z)[e]`: the identity from `rows` on, else the constant plus each term's weight times its
value at row `z + e` (`Index` as the binary forms it: `w g^z` times `G_POWERS[e]`). -/
def leafLane (cols : List (List (BitVec 64))) (f : Fm) (z e : Nat) : V :=
  if f.rows ≤ z + e then oneE else
    sumE (f.terms.map fun tw => match tw.1 with
      | .col i => mulBase tw.2 (colAt cols i (z + e))
      | .prod i j => mulBase tw.2 (XmulXAt.mulF64 (colAt cols i (z + e)) (colAt cols j (z + e)))
      | .index => mulBase (mulBase tw.2 (gPow z)) (gPow e)) ^^^ f.constant

/-! ## `build_leaves` -/

/-- Runs of rows known to be the identity: `start..end` as a pair. -/
abbrev Ones := List (Nat × Nat)

/-- The blocks with their offsets in `build_leaves`' order: sizes from the largest down, index order within. -/
def entries (bs : List Blk) (offs : List Nat) : List (Blk × Nat) :=
  let largest := (bs.map (·.kappa)).foldl max 0
  (List.range (largest + 1)).reverse.flatMap fun κ => (bs.zip offs).filter (·.1.kappa = κ)

def formulasOf (bs : List Blk) (offs : List Nat) (alpha : List V) (beta : V) (pub : Nat) : List Fm :=
  (entries bs offs).map fun bo => formulaNew bo.1 bo.2 alpha beta pub

def onesOf (bs : List Blk) (offs : List Nat) : Ones :=
  (entries bs offs).filterMap fun bo =>
    if bo.1.rows < 2 ^ bo.1.kappa then some (bo.2 + bo.1.rows, bo.2 + 2 ^ bo.1.kappa) else none

/-- `at(i)`: `formulas[partition_point(|f| f.offset <= i) - 1]`, the search as `core` runs it (`NC18Model.atF`). -/
def atIdx (fs : List Fm) (i : Nat) : Fm := fs.getD (NC18Model.atF (fun j => (fs.getD j default).offset) fs.length i)
  default

/-- `build_leaves`' leaves: rows of eight up to `len` padded to `BLOCK`; `[ONE]` without formulas. -/
def leavesOf (cols : List (List (BitVec 64))) (fs : List Fm) : List V :=
  if fs = [] then [oneE] else
    let len := (fs.map (·.size)).sum
    (List.range (nextMul len 128 / 8)).flatMap fun k =>
      let f := atIdx fs (8 * k)
      if 8 ≤ f.size then (List.range 8).map (leafLane cols f (8 * k - f.offset))
      else (List.range 8).map fun i =>
        if 8 * k + i < len then leafLane cols (atIdx fs (8 * k + i)) (8 * k + i - (atIdx fs (8 * k + i)).offset) 0
        else oneE

/-! ## `prove_products` -/

/-- `coarsen(ones, by)`. -/
def coarsenR (ones : Ones) (b : Nat) : Ones :=
  ones.filterMap fun r => if cdiv r.1 b < r.2 / b then some (cdiv r.1 b, r.2 / b) else none

/-- `known(ones, first, n)`. -/
def known (ones : Ones) (first n : Nat) : Bool :=
  match ones[(ones.takeWhile (·.2 < first + n)).length]? with
  | some r => decide (r.1 ≤ first)
  | none => false

/-- `pad(values)`. -/
def padL (v : List V) : List V := v ++ List.replicate (nextMul v.length 128 - v.length) oneE

/-- `products(values, ones)`: each row's product of its four children, eight rows at a time. -/
def products (vals : List V) (ones : Ones) : List V :=
  (List.range (nextMul (vals.length / 4) 128 / 8)).flatMap fun k =>
    if vals.length ≤ 32 * k ∨ known ones (8 * k) 8 = true then List.replicate 8 oneE
    else (List.range 8).map fun p =>
      let c := fun j => vals.getD (32 * k + 4 * p + j) 0
      mulE (mulE (c 0) (c 1)) (mulE (c 2) (c 3))

/-- A tree's level `2 l` from its leaves, padded. -/
def lev (leaves : List V) (ones : Ones) : Nat → List V
  | 0 => padL leaves
  | l + 1 => products (lev leaves ones l) (coarsenR ones (4 * 4 ^ l))

/-- A tree's levels `0, 2, ..` up to `mu / 2`, each with its rows known to be the identity. -/
def levelsOf (mu : Nat) (leaves : List V) (ones : Ones) : List (List V × Ones) :=
  (List.range (mu / 2 + 1)).map fun l => (lev leaves ones l, coarsenR ones (4 * 4 ^ l))

/-- The root: the top level's product. -/
def rootOf (top : List V) : V := top.foldl mulE oneE

/-- The levels the GKR starts with: the top popped, pushed back alone when `mu` is odd. -/
def stackOf (mu : Nat) (ls : List (List V × Ones)) : List (List V × Ones) :=
  if mu % 2 = 1 then ls.dropLast ++ [((ls.getLast?.map (·.1)).getD [], [])] else ls.dropLast

/-! ## `Layer::pass` -/

/-- `SplitEq::new(point)`: `eq_table` of the first `min(len, 10)` coordinates and of the rest. -/
structure SEq where
  lo : List V
  hi : List V
  loBits : Nat

def splitEq (p : List V) : SEq := ⟨eqTable (p.take (min p.length 10)), eqTable (p.drop (min p.length 10)),
  min p.length 10⟩

/-- `eq.lanes(k)`'s lane `l`: zero past the hypercube. -/
def eqLane (e : SEq) (k l : Nat) : V :=
  let blk := 8 * k / 2 ^ e.loBits
  let ofs := 8 * k % 2 ^ e.loBits
  if blk < e.hi.length then (if ofs + l < e.lo.length then mulE (e.lo.getD (ofs + l) 0) (e.hi.getD blk 0) else 0)
  else 0

/-- `add_message(group, eq, acc)`'s terms for the pair of rows `2p, 2p + 1` (`g j`: child `j` of the lower row,
`g (4 + j)` of the upper), as the binary forms them. -/
def msgPair (e : V) (g : Nat → V) : List V :=
  let a0 := mulE e (g 0)
  let d0 := mulE e (g 0 ^^^ g 4)
  let left0 := mulE a0 (g 1)
  let left2 := mulE d0 (g 1 ^^^ g 5)
  let left1 := mulE (a0 ^^^ d0) (g 5) ^^^ left0 ^^^ left2
  let right0 := mulE (g 2) (g 3)
  let right2 := mulE (g 2 ^^^ g 6) (g 3 ^^^ g 7)
  let right1 := mulE (g 6) (g 7) ^^^ right0 ^^^ right2
  let c0 := mulE left0 right0
  let c4 := mulE left2 right2
  let middle := mulE left1 right1
  let atOne := mulE (left0 ^^^ left1 ^^^ left2) (right0 ^^^ right1 ^^^ right2)
  let crossEven := mulE (left0 ^^^ left2) (right0 ^^^ right2)
  let crossHigh := mulE (left1 ^^^ left2) (right1 ^^^ right2)
  [c0 ^^^ atOne, crossEven ^^^ c0 ^^^ c4 ^^^ middle, crossHigh ^^^ middle ^^^ c4, c4]

/-- Four messages added. -/
def add4 (a b : List V) : List V := (List.range 4).map fun c => a.getD c 0 ^^^ b.getD c 0

/-- `add_message` of the 64 values from `v[s]` (16 rows) at `eq.lanes(k)`. -/
def msgGroup (v : List V) (s : Nat) (e : SEq) (k : Nat) : List V :=
  (List.range 8).foldl (fun acc p => add4 acc (msgPair (eqLane e k p) fun j => v.getD (s + 8 * p + j) 0))
    [0, 0, 0, 0]

/-- `fold_rows(rows, s, r, out)` for a group: row `i` of the 16 is `interp(row 2i, row 2i + 1, r)`, child by
child. -/
def foldGroup (rows : List V) (s : Nat) (r : V) : List V :=
  (List.range 64).map fun o =>
    let lo := rows.getD (s + 8 * (o / 4) + o % 4) 0
    let hi := rows.getD (s + 8 * (o / 4) + 4 + o % 4) 0
    lo ^^^ mulE r (lo ^^^ hi)

/-- One tree's pass: with `r`, the rows folded (groups past the rows or known the identity) and the messages of the
folded groups at `eq`; without, the messages of the rows' groups not known the identity. -/
def passTree (rows : List V) (ones : Ones) (r : Option V) (eq : Option SEq) : List V × List V :=
  let ng := nextMul (rows.length / 2) 128 / 64
  let skip := fun k => decide (rows.length ≤ 128 * k) || known ones (32 * k) 32
  match r with
  | some rv =>
    let folded := (List.range ng).flatMap fun k =>
      if skip k then List.replicate 64 oneE else foldGroup rows (128 * k) rv
    let ms := match eq with
      | some e => (List.range ng).foldl (fun acc k =>
          if skip k then acc else add4 acc (msgGroup (foldGroup rows (128 * k) rv) 0 e k)) [0, 0, 0, 0]
      | none => [0, 0, 0, 0]
    (folded, ms)
  | none =>
    let ms := match eq with
      | some e => (List.range ng).foldl (fun acc k => if skip k then acc else
          [2 * k, 2 * k + 1].foldl (fun acc k' =>
            if known ones (16 * k') 16 then acc else add4 acc (msgGroup rows (64 * k') e k')) acc) [0, 0, 0, 0]
      | none => [0, 0, 0, 0]
    (rows, ms)

/-- The three trees' held rows and identity runs during a layer's sumcheck. -/
structure LSt where
  rows : List (List V)
  ones : List Ones

/-- `pass(r, eq)`: each tree's pass; with `r`, the rows replaced by the folded ones and the runs coarsened by two. -/
def passAll (L : LSt) (r : Option V) (eq : Option SEq) : LSt × List (List V) :=
  let ps := (List.range 3).map fun t => passTree (L.rows.getD t []) (L.ones.getD t []) r eq
  match r with
  | some _ => (⟨ps.map (·.1), L.ones.map (coarsenR · 2)⟩, ps.map (·.2))
  | none => (L, ps.map (·.2))

/-- The round's coefficients: `Σ_t λ^t message_t` by Horner, then `c1 = (q(0) + q(1)) + c2 + c3 + c4` first. -/
def coeffsOf (lam : V) (ms : List (List V)) : List V :=
  let cs := (List.range 4).map fun c => ms.reverse.foldl (fun acc m => m.getD c 0 ^^^ mulE lam acc) 0
  sumE cs :: cs.drop 1

/-- `eq` for round `j`: `SplitEq::new(&point[j + 1..])` while `j < rounds`. -/
def eqOf (point : List V) (j : Nat) : Option SEq := if j < point.length then some (splitEq (point.drop (j + 1)))
  else none

/-! ## The transcript program -/

open Mv

/-- `Layer::sumcheck`'s rounds from round `j` (fuel `n`), `r` the previous challenge, `chi` the challenges so far:
the challenges and the trees' rows folded to one. -/
def roundsM (point : List V) (lam : V) : Nat → Nat → Option V → LSt → List V → Mv (List V × LSt)
  | n, j, r, L, chi =>
    let pa := passAll L r (eqOf point j)
    if j = point.length then ret (chi, pa.1) else
    match n with
    | 0 => stuck (chi, pa.1)
    | n + 1 => (sendAll (coeffsOf lam pa.2)).bind fun _ => (grindE 0).bind fun _ => sampleE.bind fun x =>
        roundsM point lam n (j + 1) (some x) pa.1 (chi ++ [x])

/-- A GKR layer's end: the children truncated to `2^step` and sent, the grind and `u`; the next point `u ++ chi`. -/
def layerFin (step : Nat) (rc : List V × LSt) : Mv (List V) :=
  (sendAll ((rc.2.rows.getD 0 []).take (2 ^ step))).bind fun _ =>
  (sendAll ((rc.2.rows.getD 1 []).take (2 ^ step))).bind fun _ =>
  (sendAll ((rc.2.rows.getD 2 []).take (2 ^ step))).bind fun _ =>
  (grindE 0).bind fun _ => (sampleN step).bind fun u => ret (u ++ rc.1)

/-- One GKR layer from `point` over the levels popped (`L`): the grind and `λ`, the rounds, then `layerFin`. -/
def layerM (step : Nat) (point : List V) (L : LSt) : Mv (List V) :=
  (grindE 0).bind fun _ => sampleE.bind fun lam => (roundsM point lam (point.length + 1) 0 none L []).bind
    (layerFin step)

/-- The levels' tops popped. -/
def popL (ls : List (List (List V × Ones))) : LSt :=
  ⟨ls.map fun l => ((l.getLast?.map (·.1)).getD []), ls.map fun l => ((l.getLast?.map (·.2)).getD [])⟩

/-- `prove_products`' layer loop (fuel `n`): a layer while push's levels remain; the final point `ζ`. -/
def gkrM (mu : Nat) : Nat → List V → List (List (List V × Ones)) → Mv (List V)
  | n, point, ls =>
    if (ls.getD 0 []).isEmpty then ret point else
    match n with
    | 0 => stuck point
    | n + 1 => (layerM (if point = [] ∧ mu % 2 = 1 then 1 else 2) point (popL ls)).bind fun p =>
        gkrM mu n p (ls.map List.dropLast)

/-- `eq_sums(point, columns)`: per column, `Σ_h hi[h] Σ_i lo[i] c[(h << lo_bits) + i]` over the rows the column
reaches. -/
def eqSumsV (point : List V) (columns : List (List (BitVec 64))) : List V :=
  let e := splitEq point
  columns.map fun c => sumE ((List.range e.hi.length).map fun h =>
    if (h * 2 ^ e.loBits) < c.length then
      mulE (e.hi.getD h 0) (sumE ((List.range e.lo.length).map fun i =>
        if h * 2 ^ e.loBits + i < c.length then mulBase (e.lo.getD i 0) (c.getD (h * 2 ^ e.loBits + i) 0) else 0))
    else 0)

/-- A coordinate's committed column, for `Col` and `GCol`. -/
def colOf : Coord → Option Nat
  | .col i => some i.toNat
  | .gcol i _ => some i.toNat
  | _ => none

/-- A claim: the column, `n_vars`. -/
abbrev Claim := Nat × Nat

/-- A boundary block's new claims and their columns, in coordinate order. -/
def newClaims (b : Blk) (cl : List Claim) : List Claim × List Nat :=
  b.coords.foldl (fun acc c => match colOf c with
    | some i => if acc.1.contains (i, b.kappa) then acc else (acc.1 ++ [(i, b.kappa)], acc.2 ++ [i])
    | none => acc) (cl, [])

/-- `claim_boundary`'s block: a boundary block's new columns' sums at `ζ_lo` sent. -/
def blockM (cms : List (List (BitVec 64))) (zeta : List V) (cl : List Claim) (b : Blk) : Mv (List Claim) :=
  match b.owner with
  | some _ => ret cl
  | none =>
    let nc := newClaims b cl
    (assertM (decide (b.kappa ≤ zeta.length) && nc.2.all (· < cms.length))).bind fun _ =>
    (sendAll (eqSumsV (zeta.take b.kappa) (nc.2.map (cms.getD · [])))).bind fun _ => ret nc.1

/-- `claim_boundary` over a tree's blocks. -/
def treeM (cms : List (List (BitVec 64))) (zeta : List V) (mu : Nat) (bs : List Blk) (cl : List Claim) :
    Mv (List Claim) :=
  (assertM (decide (zeta.length = mu))).bind fun _ => bs.foldlM (blockM cms zeta) cl

/-- What `product_sumcheck` does, given by its contract. -/
structure Callees where
  /-- `product_sumcheck(ps, p, w, 1, ONE)`'s moves and its folded `w` (the result's second vector). -/
  productSumcheck : List V → List V → Mv (List V)

/-- `prove_bytecode_share(public, ζ, α)`. -/
def shareM (C : Callees) (pubs : List (List (BitVec 64))) (zeta alpha : List V) : Mv Unit :=
  let n := (pubs.getD 0 []).length
  (assertM (decide (n ≠ 0 ∧ 2 ^ Nat.log2 n = n ∧ Nat.log2 n ≤ zeta.length))).bind fun _ =>
  let slots := eqSumsV (zeta.take (Nat.log2 n)) pubs
  (sendE (dotE alpha slots)).bind fun _ => (C.productSumcheck alpha slots).bind fun s =>
  (assertM (decide (s ≠ []))).bind fun _ => sendE (s.getD 0 0)

/-- What `prove_balance` returns, beyond what its input fixes: the claims, `ζ`, the fingerprint `(α, β)`. -/
structure Out where
  claims : List Claim
  point : List V
  alpha : List V
  beta : V

/-- The count tree's weights: one in slot 0. -/
def cAlpha : List V := oneE :: List.replicate 15 0

/-- Tree `t`'s weights and `β`. -/
def alphaT (alpha : List V) (t : Nat) : List V := if t < 2 then alpha else cAlpha
def betaT (beta : V) (t : Nat) : V := if t < 2 then beta else 0

/-- Tree `t`'s leaves and identity runs (`build_leaves`). -/
def leavesT (I : In) (alpha : List V) (beta : V) (t : Nat) : List V × Ones :=
  let offs := (layoutOf (I.tr t)).offsets
  (leavesOf I.cols (formulasOf (I.tr t) offs (alphaT alpha t) (betaT beta t) I.nC), onesOf (I.tr t) offs)

/-- `prove_products`' `mu`. -/
def muP (I : In) (alpha : List V) (beta : V) : Nat := log2Ceil (leavesT I alpha beta 0).1.length

/-- Tree `t`'s levels (`prove_products`' first loop). -/
def levelsT (I : In) (alpha : List V) (beta : V) (t : Nat) : List (List V × Ones) :=
  levelsOf (muP I alpha beta) (leavesT I alpha beta t).1 (leavesT I alpha beta t).2

def rootT (I : In) (alpha : List V) (beta : V) (t : Nat) : V :=
  rootOf ((((levelsT I alpha beta t).getLast?).map (·.1)).getD [])

/-- The levels the layers pop. -/
def stacksT (I : In) (alpha : List V) (beta : V) : List (List (List V × Ones)) :=
  (List.range 3).map fun t => stackOf (muP I alpha beta) (levelsT I alpha beta t)

/-- `claim_boundary` over trees `t..3` from the claims `cl`. -/
def treesM (I : In) (zeta : List V) : Nat → Nat → List Claim → Mv (List Claim)
  | 0, _, cl => ret cl
  | n + 1, t, cl => (treeM I.cms zeta (layoutOf (I.tr 0)).mu (I.tr t) cl).bind (treesM I zeta n (t + 1))

/-- From `claim_boundary`'s tree `t` on: the trees left, the bytecode share, the result. -/
def bdryFrom (C : Callees) (I : In) (alpha : List V) (beta : V) (zeta : List V) (t : Nat) (cl : List Claim) :
    Mv Out :=
  (treesM I zeta (3 - t) t cl).bind fun cl' => (shareM C I.pubs zeta alpha).bind fun _ =>
    ret ⟨cl', zeta, alpha, beta⟩

/-- After the layers: `claim_boundary` and the bytecode share. -/
def bdryM (C : Callees) (I : In) (alpha : List V) (beta : V) (zeta : List V) : Mv Out :=
  bdryFrom C I alpha beta zeta 0 []

/-- From the roots on: the roots' check and sends, the layers, `claim_boundary` and the bytecode share. -/
def afterLeaves (C : Callees) (I : In) (alpha : List V) (beta : V) : Mv Out :=
  let mu := muP I alpha beta
  (assertM ((List.range 3).all (fun t => decide ((leavesT I alpha beta t).1 ≠ [] ∧
      (leavesT I alpha beta t).1.length ≤ 2 ^ mu)) &&
    decide (rootT I alpha beta 0 = rootT I alpha beta 1))).bind fun _ =>
  (sendE (rootT I alpha beta 0)).bind fun _ => (sendE (rootT I alpha beta 2)).bind fun _ =>
  (gkrM mu (mu + 1) [] (stacksT I alpha beta)).bind (bdryM C I alpha beta)

/-- **`prove_balance`**: the layouts' checks, the grind, `α` and `β`, then `afterLeaves`. -/
def proveBalance (C : Callees) (I : In) : Mv Out :=
  let mu := (layoutOf (I.tr 0)).mu
  (assertM (decide (16 ≤ I.cols.length ∧ (layoutOf (I.tr 1)).mu = mu ∧ (layoutOf (I.tr 2)).mu ≤ mu))).bind
    fun _ =>
  (grindE (busBits mu)).bind fun _ => (sampleN 16).bind fun alpha => sampleE.bind fun beta =>
  afterLeaves C I alpha beta

end

end X86.Pilot.LeafBalanceModel
