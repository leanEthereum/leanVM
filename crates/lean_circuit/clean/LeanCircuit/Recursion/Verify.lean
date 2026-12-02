/-
  LeanCircuit.Recursion.Verify

  Clean/Lean recursive circuit verifier (`verifyChildWithTx`, `verifyChildAnyRate`,
  `verifyChildFixedRate`, `verifyWhirCore`, `verifyWhir`, `evaluateBasis`, `verifyKeccak`,
  `sumcheck`, and polynomial routines), mirroring `crates/lean_circuit/src/recursion/{arith,verify}.rs`.
-/

module

public import Std.Data.HashMap
public import LeanCircuit.Recursion.Transcript

@[expose] public section

namespace LeanCircuit.Recursion.Verify

open LeanCircuit
open LeanCircuit.Ir
open LeanCircuit.CircuitLayout
open LeanCircuit.Recursion.Builder
open LeanCircuit.Recursion.Transcript

/-! ## Polynomial routines over wires (`arith.rs`) -/

def product (vs : Array Var) : BuildM Var := do
  let mut acc := Var.one
  for v in vs do
    acc ← mul acc v
  return acc

def dotAcc (a c : Array Var) (init : Var) : BuildM Var := do
  let mut acc := init
  for i in [:a.size] do
    acc ← mulAdd a[i]! c[i]! acc
  return acc

def dot (a c : Array Var) : BuildM Var := dotAcc a c Var.zero

def horner (coeffs : Array Var) (x : Var) : BuildM Var := do
  let mut acc := Var.zero
  for i in [:coeffs.size] do
    let c := coeffs[coeffs.size - 1 - i]!
    acc ← mulAdd acc x c
  return acc

def powers (x : Var) (count : Nat) : BuildM (Array Var) := do
  let mut out : Array Var := Array.mkEmpty count
  let mut p := Var.one
  for _ in [:count] do
    out := out.push p
    p ← mul p x
  return out

def eqKernel (point : Array Var) : BuildM (Array Var) := do
  let mut out : Array Var := #[Var.one]
  for r in point do
    let onePlus := r.addConst E.one
    let mut low : Array Var := Array.mkEmpty out.size
    let mut high : Array Var := Array.mkEmpty out.size
    for v in out do
      let l ← mul v onePlus
      let h ← mul v r
      low := low.push l
      high := high.push h
    out := low ++ high
  return out

def eqEval (x y : Array Var) : BuildM Var := do
  let mut factors : Array Var := Array.mkEmpty x.size
  for i in [:x.size] do
    factors := factors.push ((Var.add x[i]! y[i]!).addConst E.one)
  product factors

def eqBits (bits : UInt64) (point : Array Var) : BuildM Var := do
  let mut factors : Array Var := Array.mkEmpty point.size
  for i in [:point.size] do
    let b := 1 ^^^ ((bits >>> i.toUInt64) &&& 1)
    factors := factors.push (point[i]!.addConst (E.ofK b))
  product factors

def mlEval (values point : Array Var) : BuildM Var := do
  let mut cur := values
  for r in point do
    let onePlus := r.addConst E.one
    let half := cur.size / 2
    let mut next : Array Var := Array.mkEmpty half
    for i in [:half] do
      let low ← mul cur[2 * i]! onePlus
      let v ← mulAdd cur[2 * i + 1]! r low
      next := next.push v
    cur := next
  return cur[0]!

/-! ## Full circuit view (user tables + Keccak component table) -/

inductive FullCol where
  | committed (pad : UInt64)
  | structure (s : Ir.Structure)
  | keccakIn (lane : Nat)
  | keccakOut (lane : Nat) (pad : UInt64)
deriving Inhabited

def FullCol.padding : FullCol → UInt64
  | .committed p => p
  | .structure _ => 0
  | .keccakIn _ => 0
  | .keccakOut _ p => p

structure FullTable where
  rows : UInt64
  logHeight : Nat
  columns : Array FullCol
  constraints : Array Ir.Expr
  flushes : Array Ir.Flush
deriving Inhabited

def fullTablesOf (c : Ir.Circuit) : Array FullTable := Id.run do
  let mut out : Array FullTable := Array.mkEmpty (c.tables.size + 1)
  for t in c.tables do
    let cols := t.columns.map fun col => match col.kind with
      | .committed p => FullCol.committed p
      | .structure s => FullCol.structure s
    out := out.push {
      rows := t.rows
      logHeight := t.logHeight
      columns := cols
      constraints := t.constraints
      flushes := t.flushes
    }
  -- Append Keccak component table matching `verifier::circuit::keccak_component`.
  let kLog := max (log2Ceil c.keccakRows) KECCAK_MIN_STEPS_LOG
  let hasPad := c.keccakRows < ((1 : UInt64) <<< kLog.toUInt64)
  let zeroOut := Keccak.keccakF (Array.replicate STATE_LANES 0)
  let mut kCols : Array FullCol := Array.mkEmpty (if hasPad then 54 else 53)
  for l in [:STATE_LANES] do
    kCols := kCols.push (.keccakIn l)
  for l in [:STATE_LANES] do
    kCols := kCols.push (.keccakOut l zeroOut[l]!)
  for _ in [:3] do
    kCols := kCols.push (.committed 0)
  if hasPad then
    kCols := kCols.push (.structure (Ir.Structure.paddingIndicator c.keccakRows kLog))
  let mut kCons : Array Ir.Expr := #[
    Ir.Expr.add (Ir.Expr.mul (Ir.Expr.col 51) (Ir.Expr.col 51) |>.toOption.get!) (Ir.Expr.col 51),
    Ir.Expr.add (Ir.Expr.mul (Ir.Expr.col 52) (Ir.Expr.col 52) |>.toOption.get!) (Ir.Expr.col 52)
  ]
  if hasPad then
    kCons := kCons.push (Ir.Expr.mul (Ir.Expr.col 53) (Ir.Expr.col 51) |>.toOption.get!)
    kCons := kCons.push (Ir.Expr.mul (Ir.Expr.col 53) (Ir.Expr.col 52) |>.toOption.get!)
  let mkKFlush (gate : Option Nat) (ch : UInt64) (lStart lEnd : Nat) : Ir.Flush := Id.run do
    let mut coords : Array Ir.Expr := #[Ir.Expr.const ch, Ir.Expr.col 50]
    for l in [lStart : lEnd] do
      coords := coords.push (Ir.Expr.col l)
    return { direction := .push, gate := gate, label := "", coords := coords }
  let kc := c.keccakChannels
  let kFlushes : Array Ir.Flush := #[
    mkKFlush none kc.in0 0 14,
    mkKFlush none kc.in1 14 25,
    mkKFlush none kc.out0 25 27,
    mkKFlush (some 51) kc.out1 27 41,
    mkKFlush (some 52) kc.out2 41 50
  ]
  out := out.push {
    rows := c.keccakRows
    logHeight := kLog
    columns := kCols
    constraints := kCons
    flushes := kFlushes
  }
  return out

/-! ## Sumcheck & Bus GKR -/

def sumcheck (tx : TxState) (claim0 : Var) (count : Nat) (eqs : Array (Option Var)) :
    BuildM (TxState × Array Var × Var) := do
  let mut tx := tx
  let mut claim := claim0
  let mut point : Array Var := Array.mkEmpty eqs.size
  for eq in eqs do
    let poly ← match eq with
      | none =>
        let (tx1, constant) ← nextScalar tx
        let (tx2, tail) ← nextScalars tx1 (count - 2)
        tx := tx2
        let mut derived := claim
        for t in tail do
          derived := Var.add derived t
        pure (#[constant, derived] ++ tail)
      | some e =>
        let (tx1, tail) ← nextScalars tx (count - 1)
        tx := tx1
        let mut s := Var.zero
        for t in tail do
          s := Var.add s t
        let first ← mulAdd e s claim
        pure (#[first] ++ tail)
    let gNum := count - 1 + (if eq.isSome then 1 else 0)
    tx ← grind tx (grindingBits gNum)
    let (tx', challenge) ← sample tx
    tx := tx'
    claim ← horner poly challenge
    point := point.push challenge
  return (tx, point, claim)

def gkr (tx : TxState) (depth : Nat) : BuildM (TxState × Var × Array Var × Array Var) := do
  let (tx, shared) ← nextScalar tx
  let (tx, count) ← nextScalar tx
  let mut tx := tx
  let mut values : Array Var := #[shared, shared, count]
  let mut point : Array Var := #[]
  let mut layer := depth
  while layer > 0 do
    let step := if layer % 2 == 1 then 1 else 2
    tx ← grind tx (grindingBits (N_TREES - 1))
    let (tx1, combiner) ← sample tx
    tx := tx1
    let claim ← horner values combiner
    let eqs := point.map some
    let (tx2, x, claim') ← sumcheck tx claim ((1 <<< step) + 1) eqs
    tx := tx2
    let mut children : Array (Array Var) := Array.mkEmpty N_TREES
    for _ in [:N_TREES] do
      let (tx3, ch) ← nextScalars tx (1 <<< step)
      tx := tx3
      children := children.push ch
    let mut products : Array Var := Array.mkEmpty N_TREES
    for c in children do
      let p ← product c
      products := products.push p
    let combined ← horner products combiner
    assertEqTx tx claim' combined
    let isLast := layer == step
    tx ← grind tx (grindingBits (step <<< (if isLast then 1 else 0)))
    let (tx4, y) ← samples tx step
    tx := tx4
    let mut nextVals : Array Var := Array.mkEmpty N_TREES
    for c in children do
      let v ← mlEval c y
      nextVals := nextVals.push v
    values := nextVals
    point := y ++ x
    layer := layer - step
  return (tx, count, point, values)

/-! ## Bus blocks, structure MLE, and padding corrections -/

def lexLtNat (a b : List Nat) : Bool :=
  match a, b with
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x != y then x < y else lexLtNat xs ys

def monColumns : Ir.Monomial → Array Nat
  | .one => #[]
  | .linear a => #[a]
  | .quadratic a b => #[a, b]

def paddingPoly (table : FullTable) (e : Ir.Expr) : Array (List Nat × E) := Id.run do
  let mut map : Std.HashMap (List Nat) E := {}
  for (m, c) in e.terms do
    let mut coeff := E.ofK c
    let mut st : Array Nat := #[]
    for col in monColumns m do
      match table.columns[col]! with
      | .structure _ => st := st.push col
      | other => coeff := coeff.mulK other.padding
    let key := (st.qsort (· < ·)).toList
    let prev := map.getD key E.zero
    map := map.insert key (E.add prev coeff)
  let mut out : Array (List Nat × E) := #[]
  for (k, v) in map.toList do
    out := out.push (k, v)
  return out.qsort fun a b => lexLtNat a.1 b.1

def structureMle (s : Ir.Structure) (point : Array Var) : BuildM Var := do
  match s with
  | .registered _ => panic! "registered column should be deferred"
  | .separable terms =>
    let mut total := Var.zero
    for term in terms do
      let mut factors : Array Var := Array.mkEmpty point.size
      for k in [:point.size] do
        let (a, c) := if k < term.factors.size then term.factors[k]! else (1, 1)
        factors := factors.push ((point[k]!.scaleK (a ^^^ c)).addConst (E.ofK a))
      let p ← product factors
      total := Var.add total (p.scaleK term.coeff)
    return total

def structureVanishesFrom (s : Ir.Structure) (n : UInt64) : Bool :=
  match s with
  | .separable terms => terms.isEmpty
  | .registered vals => vals.size.toUInt64 <= n

structure PaddingState where
  tables : Array FullTable
  sums : Std.HashMap (Nat × List Nat) Var
  terms : Std.HashMap (Nat × List (UInt64 × UInt64)) Var
  tails : Std.HashMap Nat (Array (Var × Var))
deriving Inhabited

def PaddingState.init (tables : Array FullTable) : PaddingState :=
  { tables := tables, sums := {}, terms := {}, tails := {} }

def paddingTails (ps : PaddingState) (t : Nat) (point : Array Var) (n : UInt64) :
    BuildM (PaddingState × Array (Var × Var)) := do
  if let some ts := ps.tails[t]? then
    return (ps, ts)
  let len := point.size
  let mut out : Array (Var × Var) := Array.replicate (len + 1) (Var.one, Var.zero)
  for idx in [:len] do
    let k := len - 1 - idx
    let r := point[k]!
    let (c, d) := if ((n >>> k.toUInt64) &&& 1) == 0 then (r.addConst E.one, r) else (r, Var.zero)
    let (alpha, beta) := out[k + 1]!
    let nextAlpha ← mul alpha c
    let nextBeta ← mulAdd alpha d beta
    out := out.set! k (nextAlpha, nextBeta)
  return ({ ps with tails := ps.tails.insert t out }, out)

def paddingTerm (ps : PaddingState) (t : Nat) (factors : Array (UInt64 × UInt64))
    (point : Array Var) (n : UInt64) : BuildM (PaddingState × Var) := do
  let key := (t, factors.toList)
  if let some v := ps.terms[key]? then
    return (ps, v)
  let mut suffix := Var.one
  let mut all := Var.one
  for k in [:factors.size] do
    let (a, c) := factors[k]!
    let r := point[k]!
    let w0 := (r.addConst E.one).scaleK a
    let w1 := r.scaleK c
    if ((n >>> k.toUInt64) &&& 1) == 0 then
      let x ← mul w1 all
      suffix ← mulAdd w0 suffix x
    else
      suffix ← mul w1 suffix
    let both := Var.add w0 w1
    all ← mul all both
  let (ps, tails) ← paddingTails ps t point n
  let (alpha, beta) := tails[factors.size]!
  let atV ← mul alpha suffix
  let v ← mulAdd beta all atV
  return ({ ps with terms := ps.terms.insert key v }, v)

def paddingSum (ps : PaddingState) (t : Nat) (monomial : List Nat) (point : Array Var) :
    BuildM (PaddingState × Var) := do
  if let some v := ps.sums[(t, monomial)]? then
    return (ps, v)
  let table := ps.tables[t]!
  let mut st := Ir.Structure.constant 1
  for c in monomial do
    match table.columns[c]! with
    | .structure s => st := Ir.Structure.times st s
    | _ => panic! "only structure columns stay symbolic"
  let mut ps := ps
  let mut v := Var.zero
  let n := table.rows
  if point.size >= 64 || n < ((1 : UInt64) <<< point.size.toUInt64) then
    match st with
    | .separable terms =>
      for term in terms do
        let mut free : Nat := 0
        for k in [:term.factors.size] do
          if term.factors[k]! != (1, 1) then
            free := k + 1
        let (ps', s) ← paddingTerm ps t (term.factors.extract 0 free) point n
        ps := ps'
        v := Var.add v (s.scaleK term.coeff)
    | .registered _ => panic! "registered column in paddingSum"
  return ({ ps with sums := ps.sums.insert (t, monomial) v }, v)

def paddingCorrection (ps : PaddingState) (t : Nat) (flush : Ir.Flush)
    (weights : Array Var) (beta : Var) (point : Array Var) : BuildM (PaddingState × Var) := do
  let table := ps.tables[t]!
  if let some gate := flush.gate then
    match table.columns[gate]! with
    | .committed _ => return (ps, Var.zero)
    | _ => pure ()
  let vanishes (c : Nat) : Bool :=
    match table.columns[c]! with
    | .structure s => structureVanishesFrom s table.rows
    | _ => false
  let withGate (m : List Nat) : List Nat :=
    match flush.gate with
    | none => m
    | some g => ((m.toArray.push g).qsort (· < ·)).toList
  let mut parts : Array (Var × Array (List Nat × E)) := #[(beta.addConst E.one, #[([], E.one)])]
  for i in [:flush.coords.size] do
    parts := parts.push (weights[i]!, paddingPoly table flush.coords[i]!)
  let mut ps := ps
  let mut total := Var.zero
  for (weight, poly) in parts do
    let mut ti := Var.zero
    for (monomial, c) in poly do
      let m := withGate monomial
      if c == E.zero || m.any vanishes then
        continue
      let (ps', s) ← paddingSum ps t m point
      ps := ps'
      ti := Var.add ti (s.scale c)
    if !ti.isConstant || ti.constant != E.zero then
      total ← mulAdd weight ti total
  return (ps, total)

/-! ## Keccak GKR reduction (`verify_keccak`) -/

def RMFE_EMBED : Array UInt32 := #[
  0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246,
  0x097cdc, 0x109e7e, 0x1f1454, 0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16
]

def RMFE_PROJECT : Array UInt64 := #[
  0x1, 0x7fffffffffff, 0x274e9d3a74e9, 0x1d3a74e9d3a7,
  0x65cb972e5cb9, 0x5cb972e5cb97, 0x6690aec7cd21, 0x5d8f9a42bb1f,
  0x73485763e690, 0x3750967c6ea1, 0x12cf8dd4259f, 0x1ba84b3e3750,
  0x0ad0c9f715a1, 0x064fb8ad0c9f, 0x456864fb8ad0, 0x400000000000
]

def KECCAK_PI : Array Nat :=
  (Array.range STATE_LANES).map fun i => i / 5 + 5 * ((2 * (i % 5) + 3 * (i / 5)) % 5)

inductive Weights where
  | first (u : Array Var)
  | moved (a e p : Array Var)
deriving Inhabited

structure KeccakClaim where
  value : Var
  mu : Array Var
  point : Array Var
  weights : Weights
deriving Inhabited

structure ShiftsState where
  m : Array (Var × Var × Var)
  memo : Std.HashMap (Nat × UInt64) (Var × Var)
deriving Inhabited

def ShiftsState.new (qPoint p : Array Var) : BuildM ShiftsState := do
  let mut m : Array (Var × Var × Var) := Array.mkEmpty qPoint.size
  for i in [:qPoint.size] do
    let q := qPoint[i]!
    let r := p[i]!
    let d01 ← mul (q.addConst E.one) r
    let d10 ← mul q (r.addConst E.one)
    m := m.push (d01, d10, (Var.add q r).addConst E.one)
  return { m := m, memo := {} }

def shiftsStateAt (sh : ShiftsState) (level : Nat) (k : UInt64) : BuildM (ShiftsState × (Var × Var)) := do
  match level with
  | 0 => return (sh, (Var.one, Var.zero))
  | l + 1 =>
    let low := k &&& (((1 : UInt64) <<< (l + 1).toUInt64) - 1)
    if let some s := sh.memo[(l + 1, low)]? then
      return (sh, s)
    let (sh, (a0, a1)) ← shiftsStateAt sh l low
    let (m01, m10, d) := sh.m[l]!
    let next ←
      if ((low >>> l.toUInt64) &&& 1) == 0 then
        let x ← mul a1 m01
        let n0 ← mulAdd a0 d x
        let n1 ← mul a1 m10
        pure (n0, n1)
      else
        let x ← mul a1 d
        let n0 ← mul a0 m01
        let n1 ← mulAdd a0 m10 x
        pure (n0, n1)
    return ({ sh with memo := sh.memo.insert (l + 1, low) next }, next)

def along (lane k : Nat) : Nat :=
  (lane % 5 + k) % 5 + 5 * (lane / 5)

def movedInnerWithShifts (sh : ShiftsState) (a s : Array Var) : BuildM (ShiftsState × Var) := do
  let mut sh := sh
  let mut p : Array Var := Array.mkEmpty STATE_LANES
  for l in [:STATE_LANES] do
    let (sh', (s0, s1)) ← shiftsStateAt sh sh.m.size (Keccak.rho[l]! % 64)
    sh := sh'
    let v ← mul a[KECCAK_PI[l]!]! (Var.add s0 s1)
    p := p.push v
  let mut q : Array Var := Array.mkEmpty STATE_LANES
  for l in [:STATE_LANES] do
    let (sh', (s0, s1)) ← shiftsStateAt sh sh.m.size ((Keccak.rho[l]! + 1) % 64)
    sh := sh'
    let v ← mul a[KECCAK_PI[l]!]! (Var.add s0 s1)
    q := q.push v
  let colSum (v : Array Var) (x : Nat) : Var := Id.run do
    let mut acc := Var.zero
    for y in [:5] do
      acc := Var.add acc v[x + 5 * y]!
    return acc
  let mut total ← dot s p
  for x in [:5] do
    let weight := colSum s x
    let inner := Var.add (colSum p ((x + 1) % 5)) (colSum q ((x + 4) % 5))
    total ← mulAdd weight inner total
  return (sh, total)

def movedInnerWithSlices (a e s slices : Array Var) : BuildM Var := do
  let mut p : Array Var := Array.mkEmpty STATE_LANES
  for l in [:STATE_LANES] do
    let k := Keccak.rho[l]!.toNat
    let shifted := (Array.range 64).map fun z => e[(z + k) % 64]!
    let sh ← dot slices shifted
    let v ← mul a[KECCAK_PI[l]!]! sh
    p := p.push v
  let mut q : Array Var := Array.mkEmpty STATE_LANES
  for l in [:STATE_LANES] do
    let k := Keccak.rho[l]!.toNat + 1
    let shifted := (Array.range 64).map fun z => e[(z + k) % 64]!
    let sh ← dot slices shifted
    let v ← mul a[KECCAK_PI[l]!]! sh
    q := q.push v
  let colSum (v : Array Var) (x : Nat) : Var := Id.run do
    let mut acc := Var.zero
    for y in [:5] do
      acc := Var.add acc v[x + 5 * y]!
    return acc
  let mut total ← dot s p
  for x in [:5] do
    let weight := colSum s x
    let inner := Var.add (colSum p ((x + 1) % 5)) (colSum q ((x + 4) % 5))
    total ← mulAdd weight inner total
  return total

def instanceWeights (s : Var) : BuildM (Array Var) := do
  let pw ← powers s EMBED_BITS
  let mut out : Array Var := Array.mkEmpty PACK
  for emb in RMFE_EMBED do
    let mut acc := Var.zero
    for bit in [:EMBED_BITS] do
      if ((emb >>> bit.toUInt32) &&& 1) == 1 then
        acc := Var.add acc pw[bit]!
    out := out.push acc
  return out

def keccakLayer (tx : TxState) (shape : KeccakShape) (step : Nat) (claim : KeccakClaim) :
    BuildM (TxState × KeccakClaim) := do
  let packBits := shape.logSteps - PACK_BITS
  let (tx, productPoly) ← nextScalars tx PRODUCT_BITS
  let mut functionals : Array Var := Array.mkEmpty PRODUCT_BITS
  for c in [:PRODUCT_BITS] do
    let mut acc := Var.zero
    for i in [:PACK] do
      if ((RMFE_PROJECT[i]! >>> c.toUInt64) &&& 1) == 1 then
        acc := Var.add acc claim.mu[i]!
    functionals := functionals.push acc
  let projected ← dot functionals productPoly
  let segments ← eqKernel (claim.point.extract packBits claim.point.size)
  let iota ← match claim.weights with
    | .first u =>
      let mut mix := Var.zero
      for seg in [:shape.segments] do
        let rc := Keccak.rc[shape.depth * (seg + 1) - step - 1]!
        mix := Var.add mix (segments[seg]!.scaleK rc)
      mul u[0]! mix
    | .moved a e _ =>
      let mut terms : Array (Nat × UInt64) := #[(0, 0)]
      for y in [:5] do terms := terms.push (1 + 5 * y, 0)
      for y in [:5] do terms := terms.push (4 + 5 * y, 1)
      let mut total := Var.zero
      for seg in [:shape.segments] do
        let rc := Keccak.rc[shape.depth * (seg + 1) - step - 1]!
        let mut inner := Var.zero
        for (l, delta) in terms do
          let shift := Keccak.rho[l]! + delta
          let mut sum := Var.zero
          for z in [:64] do
            if ((rc >>> z.toUInt64) &&& 1) == 1 then
              sum := Var.add sum e[((z.toUInt64 + shift) % 64).toNat]!
          inner ← mulAdd a[KECCAK_PI[l]!]! sum inner
        total ← mulAdd segments[seg]! inner total
      pure total
  let mut muSum := Var.zero
  for m in claim.mu do muSum := Var.add muSum m
  let lhs ← mulAdd iota muSum projected
  assertEqTx tx lhs claim.value

  let tx ← grind tx (grindingBits (PRODUCT_BITS - 1))
  let (tx, s) ← sample tx
  let mu ← instanceWeights s
  let mut kappa := Var.zero
  for m in mu do kappa := Var.add kappa m
  let value ← horner productPoly s

  let eqs := claim.point.map some
  let (tx, point, value) ← sumcheck tx value 3 eqs
  let (tx, localPt, value) ← sumcheck tx value 4 (Array.replicate LOCAL_BITS none)
  let (tx, t) ← nextScalars tx 3
  let eqZ ← eqKernel (localPt.extract 0 6)
  let eqLane ← eqKernel (localPt.extract 6 localPt.size)
  let atLocal ← match claim.weights with
    | .first u =>
      let lanes ← dot (eqLane.extract 0 STATE_LANES) u
      let mut factors : Array Var := Array.mkEmpty 6
      for i in [:6] do
        let kConst : UInt64 := 1 ^^^ ((1 : UInt64) <<< ((1 : UInt64) <<< i.toUInt64))
        factors := factors.push ((localPt[i]!.scaleK kConst).addConst E.one)
      let pw ← product factors
      mul lanes pw
    | .moved a _ p =>
      let sh ← ShiftsState.new (localPt.extract 0 6) p
      let (_, res) ← movedInnerWithShifts sh a (eqLane.extract 0 STATE_LANES)
      pure res
  let kT0 ← mul kappa t[0]!
  let mixed ← mulAdd (Var.add kappa t[1]!) t[2]! kT0
  let lhs2 ← mul atLocal mixed
  assertEqTx tx lhs2 value

  let tx ← grind tx (grindingBits 2)
  let (tx, beta) ← sample tx
  let mut a : Array Var := Array.mkEmpty STATE_LANES
  for lane in [:STATE_LANES] do
    let inner ← mulAdd beta eqLane[along lane 3]! eqLane[along lane 4]!
    let v ← mulAdd beta inner eqLane[lane]!
    a := a.push v
  let innerV ← mulAdd beta t[2]! t[1]!
  let nextVal ← mulAdd beta innerV t[0]!
  return (tx, {
    value := nextVal
    mu := mu
    point := point
    weights := .moved a eqZ (localPt.extract 0 6)
  })

def slotWeights (claim : KeccakClaim) (packBits : Nat) (slot : Array Var)
    (first count : Nat) : BuildM (Array Var) := do
  let segments ← eqKernel (claim.point.extract packBits claim.point.size)
  let slots ← eqKernel slot
  let mut out : Array Var := Array.mkEmpty STATE_LANES
  for lane in [:STATE_LANES] do
    let mut total := Var.zero
    for seg in [:count] do
      total ← mulAdd segments[seg]! slots[STATE_LANES * (first + seg) + lane]! total
    out := out.push total
  return out

structure KeccakOpenings where
  outputs : Option (Array Var × Var)
  inputPoint : Array Var
  inputSlices : Array Var
deriving Inhabited

def verifyKeccak (tx : TxState) (shape : KeccakShape) (inst output : Array Var) :
    BuildM (TxState × KeccakOpenings) := do
  let packBits := shape.logSteps - PACK_BITS
  let segBits := log2Ceil shape.segments.toUInt64
  let tx ← grind tx (grindingBits (segBits + LANE_BITS))
  let (tx, segment) ← samples tx segBits
  let point := (inst.extract PACK_BITS inst.size) ++ segment
  let (tx, lanePoint) ← samples tx LANE_BITS
  let lanes ← eqKernel lanePoint
  let lastSeg ← eqBits (shape.segments - 1).toUInt64 segment
  let outputsDot ← dot (lanes.extract 0 STATE_LANES) output
  let last ← mul lastSeg outputsDot
  let (tx, committed) ←
    if shape.segments > 1 then nextScalar tx else pure (tx, Var.zero)
  let mu0 ← eqKernel (inst.extract 0 PACK_BITS)
  let first : KeccakClaim := {
    value := Var.add committed last
    mu := mu0
    point := point
    weights := .first (lanes.extract 0 STATE_LANES)
  }
  let (tx, claim0) ← keccakLayer tx shape 0 first
  let mut tx := tx
  let mut claim := claim0
  for step in [1 : shape.depth] do
    let (tx', cl') ← keccakLayer tx shape step claim
    tx := tx'
    claim := cl'
  let mut outputs : Option (Array Var × Var) := none
  if shape.segments > 1 then
    let (tx', slot, value) ← sumcheck tx committed 3 (Array.replicate shape.slotBits none)
    tx := tx'
    let s ← slotWeights first packBits slot 1 (shape.segments - 1)
    let u := match first.weights with | .first u => u | _ => #[]
    let w0 ← dot s u
    let (tx'', word) ← nextScalar tx
    tx := tx''
    let lhs ← mul w0 word
    assertEqTx tx lhs value
    outputs := some (inst ++ slot, word)
  let (tx1, low, value) ← sumcheck tx claim.value 3 (Array.replicate 4 none)
  let (tx2, slot, value) ← sumcheck tx1 value 3 (Array.replicate shape.slotBits none)
  let s ← slotWeights claim packBits slot 0 shape.segments
  let (tx3, slices) ← nextScalars tx2 K_BITS
  let (a, e) := match claim.weights with | .moved a e _ => (a, e) | _ => (#[], #[])
  let inner ← movedInnerWithSlices a e s slices
  let muAt ← mlEval claim.mu low
  let lhs ← mul muAt inner
  assertEqTx tx3 lhs value
  let inPt := low ++ (claim.point.extract 0 packBits) ++ slot
  return (tx3, { outputs := outputs, inputPoint := inPt, inputSlices := slices })

/-! ## Ring switch & WHIR -/

def RING_MAP_WIDTH : Nat := 8

def frobenius8 (value : Var) (p : Nat) : BuildM Var := do
  let mut v := value
  for _ in [:RING_MAP_WIDTH * p] do
    v ← square v
  return v

def ringSwitch (tx : TxState) (s : Array Var) (batchBits : Nat) :
    BuildM (TxState × Var × Array Var) := do
  let tx ← grind tx batchBits
  let (tx, challenges) ← samples tx (2 * RING_MAP_WIDTH)
  let f := challenges.extract 0 RING_MAP_WIDTH
  let g := challenges.extract RING_MAP_WIDTH (2 * RING_MAP_WIDTH)
  let mut coeffs : Array Var := Array.mkEmpty K_BITS
  let mut gp := g
  for p in [:RING_MAP_WIDTH] do
    if p > 0 then
      let mut nextGp : Array Var := Array.mkEmpty gp.size
      for v in gp do
        let fv ← frobenius8 v 1
        nextGp := nextGp.push fv
      gp := nextGp
    for gb in gp do
      let c ← mul f[p]! gb
      coeffs := coeffs.push c
  let mut images : Array Var := Array.mkEmpty s.size
  for value in s do
    let mut psi := Var.zero
    let mut power := value
    for i in [:g.size] do
      psi ← mulAdd g[i]! power psi
      if i + 1 < g.size then
        power ← square power
    images := images.push psi
  let mut target := Var.zero
  let mut z : E := E.gen
  for idx in [:RING_MAP_WIDTH] do
    let p := RING_MAP_WIDTH - 1 - idx
    for _ in [:RING_MAP_WIDTH] do
      z := z.square
    let mut zj := E.one
    let mut atV := Var.zero
    for img in images do
      atV := Var.add atV (img.scale zj)
      zj := E.mul zj z
    let atW ← toWire atV
    let frob ← frobenius8 atW p
    target ← mulAdd f[p]! frob target
  return (tx, target, coeffs)

def ringWeight (r x coeffs : Array Var) : BuildM Var := do
  let mut total := Var.zero
  let mut frob := r
  for c in [:coeffs.size] do
    let mut factors : Array Var := Array.mkEmpty frob.size
    for i in [:frob.size] do
      factors := factors.push ((Var.add frob[i]! x[i]!).addConst E.one)
    let prod ← product factors
    total ← mulAdd coeffs[c]! prod total
    if c + 1 < coeffs.size then
      let mut nextFrob : Array Var := Array.mkEmpty frob.size
      for v in frob do
        let sq ← square v
        nextFrob := nextFrob.push sq
      frob := nextFrob
  return total

def subspaceAt (roots : Array (UInt64 × UInt64)) (x : Var) : BuildM (Array Var) := do
  let mut basis := x
  let mut vals : Array Var := Array.mkEmpty roots.size
  for i in [:roots.size] do
    let (root, inv) := roots[i]!
    vals := vals.push (basis.scaleK inv)
    if i + 1 < roots.size then
      basis ← squarePlus basis root
  return vals

def novelEval (coeffs what : Array Var) : BuildM Var := do
  let mut basis : Array Var := #[Var.one]
  for value in what do
    if basis.size >= coeffs.size then
      break
    let mut doubled : Array Var := Array.mkEmpty basis.size
    for v in basis do
      let d ← mul v value
      doubled := doubled.push d
    basis := basis ++ doubled
  dot coeffs (basis.extract 0 coeffs.size)

def foldRow (values0 : Array Var) (x : Var) (rounds : Array (Var × Var)) : BuildM Var := do
  let mut values := values0
  for (alpha, beta) in rounds do
    let aff ← mulAdd beta x alpha
    let affine ← toWire aff
    let half := values.size / 2
    let mut next : Array Var := Array.mkEmpty half
    for i in [:half] do
      let v ← mulAdd affine values[2 * i]! values[2 * i + 1]!
      next := next.push v
    values := next
  return values[0]!

inductive Glued where
  | ood (scalar : Var) (start : Nat) (z : Array Var)
  | queries (scalar : Var) (start : Nat) (whats : Array (Array Var)) (weights : Array Var)
deriving Inhabited

inductive StackWeight where
  | column (group : Nat) (point : Array Var) (vars : Nat) (index : UInt64)
  | ring (vars : Nat) (index : UInt64) (r coeffs : Array Var)
  | full (z : Array Var)
deriving Inhabited

def evaluateBasis (claims : Array StackWeight) (scales x : Array Var) : BuildM Var := do
  let n := x.size
  let mut memo : Std.HashMap (Nat × UInt64) Var := {}
  let mut total := Var.zero
  let mut groups : Std.HashMap (Nat × Nat) (Array Var × Var) := {}
  for i in [:claims.size] do
    let scale := scales[i]!
    match claims[i]! with
    | .column group point vars index =>
      let selBits := index >>> vars.toUInt64
      let mut acc := Var.one
      for m in [1 : n - vars + 1] do
        let top := selBits >>> (n - vars - m).toUInt64
        if let some v := memo[(m, top)]? then
          acc := v
        else
          let coord := n - m
          let bit := top &&& 1
          let factor := x[coord]!.addConst (E.ofK (1 ^^^ bit))
          acc ← mul acc factor
          memo := memo.insert (m, top) acc
      let key := (group, vars)
      let (pt, sum) := groups.getD key (point, Var.zero)
      let sum' ← mulAdd scale acc sum
      groups := groups.insert key (pt, sum')
    | .ring vars index r coeffs =>
      let selBits := index >>> vars.toUInt64
      let mut acc := Var.one
      for m in [1 : n - vars + 1] do
        let top := selBits >>> (n - vars - m).toUInt64
        if let some v := memo[(m, top)]? then
          acc := v
        else
          let coord := n - m
          let bit := top &&& 1
          let factor := x[coord]!.addConst (E.ofK (1 ^^^ bit))
          acc ← mul acc factor
          memo := memo.insert (m, top) acc
      let w ← ringWeight r (x.extract 0 vars) coeffs
      let sw ← mul acc w
      total ← mulAdd scale sw total
    | .full z =>
      let w ← eqEval z x
      total ← mulAdd scale w total
  -- Iterate groups in sorted `(group, vars)` order (matching Rust `BTreeMap`).
  let sortedGroups := (groups.toList.toArray).qsort fun a b =>
    if a.1.1 != b.1.1 then a.1.1 < b.1.1 else a.1.2 < b.1.2
  for (_, (point, sum)) in sortedGroups do
    let e ← eqEval point (x.extract 0 point.size)
    total ← mulAdd e sum total
  return total

def verifyWhirCore (tx : TxState) (logN logInvRate : Nat) (target root0 root1 : Var) :
    BuildM (TxState × Array Var × Var × Var × Var) := do
  let config := deriveWhirConfig logN logInvRate
  let levels := config.folds.size
  let mut tx := tx
  let mut claim := target
  let mut alphas : Array Var := #[]
  let mut glued : Array Glued := #[]
  let mut curRoot0 := root0
  let mut curRoot1 := root1
  for level in [:levels] do
    let foldCount := config.folds[level]!
    let levelRate := config.logInvRates[level]!
    let mut rounds : Array (Var × Var) := Array.mkEmpty foldCount
    for _ in [:foldCount] do
      let (tx1, tbl) ← nextScalars tx 4
      tx := tx1
      let (u0, w, c0, c1) := (tbl[0]!, tbl[1]!, tbl[2]!, tbl[3]!)
      tx ← grind tx FOLD_GRINDING_BITS
      let (tx2, alpha) ← sample tx
      let (tx3, beta) ← sample tx2
      tx := tx3
      let bc0 ← mul beta c0
      let bc1 ← mul beta c1
      let aw ← mul alpha w
      let inner := Var.add (Var.add (Var.add (Var.add u0 claim) aw) bc0) bc1
      claim ← mulAdd alpha inner (Var.add u0 bc0)
      alphas := alphas.push alpha
      rounds := rounds.push (alpha, beta)
    let mu := logN - alphas.size
    let isFinal := level == levels - 1
    let roots := (subspaceRoots mu).map fun r => (r, invKWord r)
    let depth := mu + levelRate
    let lanes := 1 <<< foldCount
    let words := if level == 0 then lanes else 2 * lanes
    let lanesOf (row : Array Var) : Array Var :=
      if level == 0 then
        row.reverse
      else
        (Array.range (row.size / 2)).map fun i =>
          Var.add row[2 * i]! (row[2 * i + 1]!.scale E.y)
    if isFinal then
      let (tx1, folded) ← nextScalars tx ((1 <<< mu) + foldCount)
      tx := tx1
      tx ← grind tx QUERY_GRINDING_BITS
      let (tx2, queries) ← sampleQueries tx depth config.queries[level]!
      tx := tx2
      let rows ← merkle tx curRoot0 curRoot1 queries words
      for i in [:queries.size] do
        let what ← subspaceAt roots queries[i]!.position
        let value ← foldRow (lanesOf rows[i]!) queries[i]!.position rounds
        let expected ← novelEval folded what
        assertEqTx tx value expected
      let (tx3, tail, claim') ← sumcheck tx claim 3 (Array.replicate mu none)
      tx := tx3
      let point := alphas ++ tail
      let laneFolds := config.folds[0]!
      let rotated := (point.extract laneFolds point.size) ++ (point.extract 0 laneFolds)
      let mut gluedWeight := Var.zero
      for g in glued do
        match g with
        | .ood scalar start z =>
          let w ← eqEval z (point.extract start point.size)
          gluedWeight ← mulAdd scalar w gluedWeight
        | .queries scalar start whats qWeights =>
          let p := point.extract start point.size
          let mut sum := Var.zero
          for qi in [:whats.size] do
            let what := whats[qi]!
            let mut prod := qWeights[qi]!
            for k in [:p.size] do
              let f ← mulAdd p[k]! what[k]! p[k]!
              prod ← mulAdd prod f prod
            sum := Var.add sum prod
          gluedWeight ← mulAdd scalar sum gluedWeight
      let atV ← mlEval (folded.extract 0 (1 <<< mu)) tail
      return (tx, rotated, gluedWeight, atV, claim')
    let (tx1, halves) ← nextScalars tx 2
    let (tx2, high) ← nextScalars tx1 foldCount
    tx := tx2
    tx ← grind tx OOD_GRINDING_BITS
    let (tx3, z) ← samples tx mu
    let (tx4, oodValue) ← nextScalar tx3
    tx := tx4
    tx ← grind tx QUERY_GRINDING_BITS
    let (tx5, queries) ← sampleQueries tx depth config.queries[level]!
    let (tx6, lambda) ← sample tx5
    tx := tx6
    let qWeights ← powers lambda queries.size
    let rows ← merkle tx curRoot0 curRoot1 queries words
    let mut batched := Var.zero
    let mut whats : Array (Array Var) := Array.mkEmpty queries.size
    for i in [:queries.size] do
      let what ← subspaceAt roots queries[i]!.position
      let highAt ← novelEval high what
      let correction ← mul highAt what[mu]!
      let folded ← foldRow (lanesOf rows[i]!) queries[i]!.position rounds
      batched ← mulAdd qWeights[i]! (Var.add folded correction) batched
      whats := whats.push (what.extract 0 mu)
    claim ← mulAdd lambda oodValue claim
    let lambda2 ← mul lambda lambda
    claim ← mulAdd lambda2 batched claim
    glued := glued.push (.ood lambda alphas.size z)
    glued := glued.push (.queries lambda2 alphas.size whats qWeights)
    curRoot0 := halves[0]!
    curRoot1 := halves[1]!
  unreachable!

def verifyWhir (tx : TxState) (logN logInvRate : Nat) (target root0 root1 : Var)
    (claims : Array StackWeight) (scales : Array Var) : BuildM TxState := do
  let (tx, rotated, gluedWeight, atV, claim) ← verifyWhirCore tx logN logInvRate target root0 root1
  let basis ← evaluateBasis claims scales rotated
  let terminal ← mul (Var.add basis gluedWeight) atV
  assertEqTx tx terminal claim
  return tx

/-! ## Table sumcheck + full child verification -/

def exprAt (e : Ir.Expr) (evals : Array Var) (products : Std.HashMap (Nat × Nat) Var) :
    BuildM (Std.HashMap (Nat × Nat) Var × Var) := do
  let mut prods := products
  let mut out := Var.zero
  for (m, c) in e.terms do
    let v ← match m with
      | .one => pure Var.one
      | .linear a => pure evals[a]!
      | .quadratic x y =>
        let key := (min x y, max x y)
        if let some pv := prods[key]? then
          pure pv
        else
          let pv ← mul evals[x]! evals[y]!
          prods := prods.insert key pv
          pure pv
    out := Var.add out (v.scaleK c)
  return (prods, out)

def stackedClaimsCount (layout : Layout) : Nat := Id.run do
  let mut cols : Nat := 0
  for row in layout.placements do
    for p in row do
      if p.isSome then cols := cols + 1
  return 1 + cols + (if layout.keccakShape.segments > 1 then 1 else 0) + 1

def batchGrindingBits (claims : Nat) : Nat := Id.run do
  let mut bits := BATCH_GRINDING_BITS
  let mut covered : Nat := 512
  while covered < claims do
    covered := covered * 2
    bits := bits + 1
  return bits

structure FreshRegistered where
  tablePoint : Array Var
  evals : Array Var
deriving Inhabited

def verifyPreWhir (c : Ir.Circuit) (layout : Layout) (tx : TxState) (publicLanes : Array Var) :
    BuildM (TxState × FreshRegistered × Var × Var × Var × Array StackWeight × Array Var) := do
  let tables := fullTablesOf c
  let (tx, halves) ← nextScalars tx 2
  let (root0, root1) := (halves[0]!, halves[1]!)
  let tx ← grind tx OOD_GRINDING_BITS
  let (tx, oodPoint) ← samples tx layout.stackLog
  let (tx, oodValue) ← nextScalar tx

  -- 2] Bus GKR
  let mut pushSizes : Array Nat := #[0]
  let mut pullSizes : Array Nat := #[]
  let mut pushSides : Array (Nat × Ir.Flush) := #[]
  let mut pullSides : Array (Nat × Ir.Flush) := #[]
  for t in [:tables.size] do
    let tbl := tables[t]!
    for fl in tbl.flushes do
      match fl.direction with
      | .push =>
        pushSizes := pushSizes.push tbl.logHeight
        pushSides := pushSides.push (t, fl)
      | .pull =>
        pullSizes := pullSizes.push tbl.logHeight
        pullSides := pullSides.push (t, fl)
  let depth := busDepth c
  let tx ← grind tx (busGrindingBits depth)
  let (tx, weights) ← samples tx (1 <<< BUS_BITS)
  let (tx, beta) ← sample tx
  let (tx, countRoot, zeta, treeValues) ← gkr tx depth
  assertNonzeroTx tx countRoot

  let mut ps := PaddingState.init tables
  let sizesArr : Array (Array Nat) := #[pushSizes, pullSizes]
  let sidesArr : Array (Array (Nat × Ir.Flush)) := #[pushSides, pullSides]
  let mut blocks0 : Array (Nat × Ir.Flush × Var) := #[]
  let mut blocks1 : Array (Nat × Ir.Flush × Var) := #[]
  let mut totals : Array Var := Array.mkEmpty N_TREES
  for side in [:2] do
    let sizes := sizesArr[side]!
    let sides := sidesArr[side]!
    let (offsets, _) := stackOffsets sizes
    let mut total := treeValues[side]!.addConst E.one
    let framework := if side == 0 then 1 else 0
    if side == 0 then
      let mut fp := Var.add (weights[0]!.scale (E.ofK c.publicChannel)) (beta.addConst E.one)
      for i in [:4] do
        fp ← mulAdd weights[1 + i]! publicLanes[i]! fp
      let v0 := sizes[0]!
      let sel ← eqBits (offsets[0]! >>> v0.toUInt64) (zeta.extract v0 zeta.size)
      total ← mulAdd sel fp total
    for i in [:sides.size] do
      let (t, fl) := sides[i]!
      let tbl := tables[t]!
      let bIdx := framework + i
      let vb := sizes[bIdx]!
      let sel ← eqBits (offsets[bIdx]! >>> vb.toUInt64) (zeta.extract vb zeta.size)
      let (ps', corr) ← paddingCorrection ps t fl weights beta (zeta.extract 0 tbl.logHeight)
      ps := ps'
      total ← mulAdd sel (corr.addConst E.one) total
      if side == 0 then
        blocks0 := blocks0.push (t, fl, sel)
      else
        blocks1 := blocks1.push (t, fl, sel)
    totals := totals.push total
  totals := totals.push (treeValues[2]!.addConst E.one)

  -- 3] Table sumcheck
  let mut nConstraints : Nat := 0
  for tbl in tables do nConstraints := nConstraints + tbl.constraints.size
  let nPowers := nConstraints + N_TREES
  let tx ← grind tx (grindingBits (nPowers - 1))
  let (tx, xi) ← sample tx
  let xiPowers ← powers xi nPowers
  let constraintPowers := xiPowers.extract 0 nConstraints
  let formPowers := xiPowers.extract nConstraints nPowers
  let heights := tables.map (·.logHeight)
  let nRounds := heights.foldl max 0
  let target ← dot formPowers totals
  let (tx, challenges, claim) ← sumcheck tx target 4 (Array.replicate nRounds none)
  let point := challenges.reverse
  let mut tableWeights : Array Var := Array.mkEmpty heights.size
  for h in heights do
    let mut factors : Array Var := Array.mkEmpty nRounds
    for v in [:nRounds] do
      if h > v then
        factors := factors.push ((Var.add zeta[v]! point[v]!).addConst E.one)
      else
        factors := factors.push point[v]!
    let w ← product factors
    tableWeights := tableWeights.push w

  let mut tx := tx
  let mut evaluations : Array (Array Var) := Array.mkEmpty tables.size
  for tbl in tables do
    let (tx', evs) ← nextScalars tx tbl.columns.size
    tx := tx'
    evaluations := evaluations.push evs

  let mut bw0 : Array Var := Array.mkEmpty blocks0.size
  for (_, _, sel) in blocks0 do
    let w ← mul formPowers[0]! sel
    bw0 := bw0.push w
  let mut bw1 : Array Var := Array.mkEmpty blocks1.size
  for (_, _, sel) in blocks1 do
    let w ← mul formPowers[1]! sel
    bw1 := bw1.push w

  let mut terminal := Var.zero
  let mut freshRegEvals : Array Var := #[]
  let mut cursor : Nat := 0
  for t in [:tables.size] do
    let tbl := tables[t]!
    let evals := evaluations[t]!
    let tablePoint := point.extract 0 tbl.logHeight
    for colIdx in [:tbl.columns.size] do
      match tbl.columns[colIdx]! with
      | .structure s =>
        match s with
        | .registered _ => freshRegEvals := freshRegEvals.push evals[colIdx]!
        | .separable _ =>
          let mle ← structureMle s tablePoint
          assertEqTx tx mle evals[colIdx]!
      | _ => pure ()
    let mut products : Std.HashMap (Nat × Nat) Var := {}
    let mut byMon : Std.HashMap Ir.Monomial Var := {}
    for i in [:tbl.constraints.size] do
      for (m, coeff) in tbl.constraints[i]!.terms do
        let prev := byMon.getD m Var.zero
        byMon := byMon.insert m (Var.add prev (constraintPowers[cursor + i]!.scaleK coeff))
    cursor := cursor + tbl.constraints.size
    let sortedMon := (byMon.toList.toArray).qsort fun a b => Ir.Monomial.ord a.1 b.1 == .lt
    let mut summand := Var.zero
    for (m, coeff) in sortedMon do
      let (prods', val) ← exprAt ⟨#[(m, 1)]⟩ evals products
      products := prods'
      summand ← mulAdd coeff val summand
    for side in [:2] do
      let blks := if side == 0 then blocks0 else blocks1
      let bws := if side == 0 then bw0 else bw1
      for idx in [:blks.size] do
        let (bt, fl, _) := blks[idx]!
        if bt != t then continue
        let mut coords : Array Var := Array.mkEmpty fl.coords.size
        for e in fl.coords do
          let (prods', cv) ← exprAt e evals products
          products := prods'
          coords := coords.push cv
        let fp ← dotAcc (weights.extract 0 coords.size) coords beta
        let leaf ← match fl.gate with
          | none => pure fp
          | some g => mulAdd evals[g]! (fp.addConst E.one) Var.one
        summand ← mulAdd bws[idx]! leaf summand
    terminal ← mulAdd tableWeights[t]! summand terminal
  assertEqTx tx terminal claim

  -- 4] Keccak reduction + ring switch
  let kIdx := c.tables.size
  let kTable := tables[kIdx]!
  let mut output : Array Var := Array.replicate STATE_LANES Var.zero
  let kEvals := evaluations[kIdx]!
  for colIdx in [:kTable.columns.size] do
    match kTable.columns[colIdx]! with
    | .keccakOut l _ => output := output.set! l kEvals[colIdx]!
    | _ => pure ()
  let (tx1, openings) ← verifyKeccak tx layout.keccakShape (point.extract 0 kTable.logHeight) output
  let batchBits := batchGrindingBits (stackedClaimsCount layout)
  let (tx2, ringTarget, coeffs) ← ringSwitch tx1 openings.inputSlices batchBits

  -- 5] Stacked opening claims
  let q := layout.keccakPlacement
  let mut claims : Array StackWeight := #[.ring q.vars q.index openings.inputPoint coeffs]
  let mut values : Array Var := #[ringTarget]
  let tablePoints := tables.map fun tbl => point.extract 0 tbl.logHeight
  for t in [:layout.placements.size] do
    let row := layout.placements[t]!
    let tEvals := evaluations[t]!
    for colIdx in [:row.size] do
      if let some p := row[colIdx]! then
        claims := claims.push (.column t tablePoints[t]! p.vars p.index)
        values := values.push tEvals[colIdx]!
  if let some (pt, word) := openings.outputs then
    claims := claims.push (.column 0xFFFFFFFFFFFFFFFF pt q.vars q.index)
    values := values.push word
  claims := claims.push (.full oodPoint)
  values := values.push oodValue
  let (tx3, batch) ← sample tx2
  let scales ← powers batch claims.size
  let whirTarget ← dot scales values
  return (tx3, { tablePoint := point, evals := freshRegEvals }, root0, root1, whirTarget, claims, scales)

def verifyChildWithTx (c : Ir.Circuit) (logInvRate : Nat) (tx : TxState) (publicLanes : Array Var) :
    BuildM (TxState × FreshRegistered) := do
  let layout := Layout.ofCircuit c
  let (tx, rate) ← nextScalar tx
  assertEqTx tx rate (Var.constantOf (E.ofK logInvRate.toUInt64))
  let (tx, fresh, root0, root1, target, claims, scales) ← verifyPreWhir c layout tx publicLanes
  let tx ← verifyWhir tx layout.stackLog logInvRate target root0 root1 claims scales
  return (tx, fresh)

def verifyChildAnyRate (c : Ir.Circuit) (iv pi publicLanes : Array Var) (active : Var) :
    BuildM FreshRegistered := do
  let layout := Layout.ofCircuit c
  let tx ← fromWires iv pi
  let tx := setActive tx active
  let (tx, rateVar) ← nextScalar tx
  let mut rSel : Array Var := Array.mkEmpty 4
  for _ in [:4] do
    let v ← hint
    assertBool v
    rSel := rSel.push v
  for i in [:4] do
    for j in [i + 1 : 4] do
      assertMulAddZero rSel[i]! rSel[j]! Var.zero
  let sumSel := Var.add (Var.add (Var.add rSel[0]! rSel[1]!) rSel[2]!) rSel[3]!
  assertEq sumSel active
  let expectedRate :=
    Var.add (Var.add (Var.add (rSel[0]!.scale (E.ofK 1)) (rSel[1]!.scale (E.ofK 2)))
      (rSel[2]!.scale (E.ofK 3))) (rSel[3]!.scale (E.ofK 4))
  assertEqIf active rateVar expectedRate
  let (tx, fresh, root0, root1, target, claims, scales) ← verifyPreWhir c layout tx publicLanes
  let forked ← forkCapForRates tx
  let mut muxRotated : Array Var := Array.replicate layout.stackLog Var.zero
  let mut muxGlued := Var.zero
  let mut muxAt := Var.zero
  let mut muxClaim := Var.zero
  for idx in [:4] do
    let rateNum := idx + 1
    let branchTx := resume forked[idx]! (some rSel[idx]!)
    let (_, rotated, gluedWeight, atV, claim) ← verifyWhirCore branchTx layout.stackLog rateNum target root0 root1
    for i in [:layout.stackLog] do
      let prev := muxRotated[i]!
      let next ← mulAdd rSel[idx]! rotated[i]! prev
      muxRotated := muxRotated.set! i next
    muxGlued ← mulAdd rSel[idx]! gluedWeight muxGlued
    muxAt ← mulAdd rSel[idx]! atV muxAt
    muxClaim ← mulAdd rSel[idx]! claim muxClaim
  let basis ← evaluateBasis claims scales muxRotated
  let terminal ← mul (Var.add basis muxGlued) muxAt
  assertEqIf active terminal muxClaim
  return fresh

def verifyChildFixedRate (c : Ir.Circuit) (iv pi publicLanes : Array Var) (active : Var)
    (logInvRate : Nat) : BuildM FreshRegistered := do
  let tx ← fromWires iv pi
  let tx := setActive tx active
  let (_, fresh) ← verifyChildWithTx c logInvRate tx publicLanes
  return fresh

end LeanCircuit.Recursion.Verify
