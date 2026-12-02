/-
  LeanCircuit.CircuitLayout

  Exact Lean mirror of `verifier::circuit::{CircuitLayout, RegisteredStack, bus_depth, fiat_shamir_iv}`,
  `verifier::whir::{derive_config, whir_queries, Subspace}`, and `verifier::keccak::KeccakShape`.
-/

module

public import LeanCircuit.Ir
public import LeanCircuit.Keccak

@[expose] public section

namespace LeanCircuit.CircuitLayout

open LeanCircuit.Ir

def BUS_BITS : Nat := 4
def K_BITS : Nat := 64
def STATE_LANES : Nat := 25
def ROUNDS : Nat := 24
def KECCAK_DEPTH : Nat := 12
def KECCAK_MIN_STEPS_LOG : Nat := 9
def MIN_STACKED_LOG : Nat := 16
def MAX_STACKED_LOG : Nat := 30
def SECURITY_BITS : Nat := 125

def QKECCAK_SLOTS : Nat := STATE_LANES * (ROUNDS / KECCAK_DEPTH)
def QKECCAK_SPARE : Nat := (1 <<< log2Ceil QKECCAK_SLOTS.toUInt64) - QKECCAK_SLOTS

def N_TREES : Nat := 3
def PACK_BITS : Nat := 4
def PACK : Nat := 1 <<< PACK_BITS
def EMBED_BITS : Nat := 24
def PRODUCT_BITS : Nat := 2 * EMBED_BITS - 1
def LOCAL_BITS : Nat := 11
def LANE_BITS : Nat := 5

def MIN_LOG_INV_RATE : Nat := 1
def MAX_LOG_INV_RATE : Nat := 4
def INITIAL_FOLDING_FACTOR : Nat := 6
def SUBSEQUENT_FOLDING_FACTOR : Nat := 4
def RS_DOMAIN_INITIAL_REDUCTION_FACTOR : Nat := 3
def RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR : Nat := 1
def RESIDUAL_MAX_LOG : Nat := 5
def QUERY_GRINDING_BITS : Nat := 17
def FOLD_GRINDING_BITS : Nat := 7
def BATCH_GRINDING_BITS : Nat := 13
def OOD_GRINDING_BITS : Nat := 15

/-- `grinding_bits(numerator)` matching `verifier::transcript::grinding_bits`. -/
def grindingBits (numerator : Nat) : Nat :=
  let log :=
    if numerator <= 1 then 0
    else Nat.log2 (numerator - 1) + 1
  log - (128 - SECURITY_BITS)

def busGrindingBits (mu : Nat) : Nat :=
  grindingBits (1 <<< mu)

/-- `stack_offsets` matching `verifier::multilinear::stack_offsets`: largest first, ties by index. -/
def stackOffsets (sizes : Array Nat) : Array UInt64 × Nat := Id.run do
  let n := sizes.size
  let mut order : Array Nat := Array.range n
  order := order.qsort fun a b =>
    let sa := sizes[a]!
    let sb := sizes[b]!
    if sa != sb then sa > sb else a < b
  let mut offsets : Array UInt64 := Array.replicate n 0
  let mut total : UInt64 := 0
  for idx in order do
    offsets := offsets.set! idx total
    total := total + ((1 : UInt64) <<< sizes[idx]!.toUInt64)
  return (offsets, log2Ceil total)

structure Placement where
  vars : Nat
  index : UInt64
deriving Repr, DecidableEq, Inhabited

structure KeccakShape where
  logSteps : Nat
  depth : Nat
deriving Repr, DecidableEq, Inhabited

def KeccakShape.segments (s : KeccakShape) : Nat := ROUNDS / s.depth
def KeccakShape.slotBits (s : KeccakShape) : Nat := log2Ceil (STATE_LANES * s.segments).toUInt64

structure Layout where
  /-- `placements[t][c]` for every table `t` (including the appended Keccak table at `c.tables.size`). -/
  placements : Array (Array (Option Placement))
  keccakPlacement : Placement
  keccakShape : KeccakShape
  stackLog : Nat
  placedWords : UInt64
deriving Repr, Inhabited

/-- Compute `CircuitLayout::new` on an `Ir.Circuit` (whose Keccak table sits at index `c.tables.size`). -/
def Layout.ofCircuit (c : Ir.Circuit) : Layout := Id.run do
  let kIdx := c.tables.size
  let kLog := max (log2Ceil c.keccakRows) KECCAK_MIN_STEPS_LOG
  let shape : KeccakShape := { logSteps := kLog, depth := KECCAK_DEPTH }
  let mut sizes : Array Nat := #[shape.logSteps + shape.slotBits]
  let mut owners : Array (Nat × Nat) := #[]
  for t in [:c.tables.size] do
    let tbl := c.tables[t]!
    for colIdx in [:tbl.columns.size] do
      match tbl.columns[colIdx]!.kind with
      | .committed _ =>
        sizes := sizes.push tbl.logHeight
        owners := owners.push (t, colIdx)
      | .structure _ => pure ()
  -- The Keccak component table has 3 committed columns (`req`, `wide`, `full`) at columns 50, 51, 52;
  -- since `QKECCAK_SPARE = 14 >= 3`, all 3 ride spare slots of `q_keccak`.
  let spare : Array Nat := #[50, 51, 52]
  let (offsets, totalLog) := stackOffsets sizes
  let stackLog := max totalLog MIN_STACKED_LOG
  let mut placedWords : UInt64 := 0
  for sz in sizes do
    placedWords := placedWords + ((1 : UInt64) <<< sz.toUInt64)
  let mut placements : Array (Array (Option Placement)) := Array.mkEmpty (c.tables.size + 1)
  for tbl in c.tables do
    placements := placements.push (Array.replicate tbl.columns.size none)
  -- Keccak table has 25 KeccakIn + 25 KeccakOut + 3 committed (+ optional padding col if rows < 2^kLog).
  let kRowsFull := c.keccakRows == ((1 : UInt64) <<< kLog.toUInt64)
  let kWidth := if kRowsFull then 53 else 54
  placements := placements.push (Array.replicate kWidth none)
  for i in [:owners.size] do
    let (t, colIdx) := owners[i]!
    let vars := c.tables[t]!.logHeight
    let row := placements[t]!.set! colIdx (some { vars := vars, index := offsets[i + 1]! })
    placements := placements.set! t row
  let q : Placement := { vars := shape.logSteps + shape.slotBits, index := offsets[0]! }
  let slot (s : Nat) : Placement :=
    { vars := shape.logSteps, index := q.index + (s.toUInt64 <<< shape.logSteps.toUInt64) }
  let mut kRow := placements[kIdx]!
  for l in [:STATE_LANES] do
    kRow := kRow.set! l (some (slot l))
  for i in [:spare.size] do
    kRow := kRow.set! spare[i]! (some (slot (QKECCAK_SLOTS + i)))
  placements := placements.set! kIdx kRow
  return {
    placements := placements
    keccakPlacement := q
    keccakShape := shape
    stackLog := stackLog
    placedWords := placedWords
  }

structure RegisteredSlot where
  table : Nat
  column : Nat
  placement : Placement
deriving Repr, DecidableEq, Inhabited

structure RegisteredStack where
  slots : Array RegisteredSlot
  vars : Nat
deriving Repr, DecidableEq, Inhabited

/-- Compute `RegisteredStack::of_circuit` on an `Ir.Circuit`. -/
def RegisteredStack.ofCircuit (c : Ir.Circuit) : RegisteredStack := Id.run do
  let mut refs : Array (Nat × Nat) := #[]
  let mut sizes : Array Nat := #[]
  for t in [:c.tables.size] do
    let tbl := c.tables[t]!
    for colIdx in [:tbl.columns.size] do
      match tbl.columns[colIdx]!.kind with
      | .structure (.registered _) =>
        refs := refs.push (t, colIdx)
        sizes := sizes.push tbl.logHeight
      | _ => pure ()
  if refs.isEmpty then
    return { slots := #[], vars := 0 }
  let (offsets, vars) := stackOffsets sizes
  let mut slots := Array.mkEmpty refs.size
  for i in [:refs.size] do
    let (t, colIdx) := refs[i]!
    slots := slots.push {
      table := t
      column := colIdx
      placement := { vars := sizes[i]!, index := offsets[i]! }
    }
  return { slots, vars }

/-- Number of flushes of `keccak_component` (all 5 are pushes). -/
def busDepth (c : Ir.Circuit) : Nat := Id.run do
  let mut pushSizes : Array Nat := #[0]
  let mut pullSizes : Array Nat := #[]
  for tbl in c.tables do
    for fl in tbl.flushes do
      match fl.direction with
      | .push => pushSizes := pushSizes.push tbl.logHeight
      | .pull => pullSizes := pullSizes.push tbl.logHeight
  let kLog := max (log2Ceil c.keccakRows) KECCAK_MIN_STEPS_LOG
  for _ in [:5] do
    pushSizes := pushSizes.push kLog
  let d0 := (stackOffsets pushSizes).2
  let d1 := (stackOffsets pullSizes).2
  return max d0 d1

/-! ## WHIR configuration table -/

def WHIR_QUERIES : Array (Array (Array Nat)) := #[
  #[ #[230,60,42], #[225,58,38], #[222,57,35], #[220,56,34], #[219,55,33,27], #[218,55,32,25], #[218,55,32,24], #[218,55,32,23], #[218,55,32,23,20], #[218,55,32,23,19], #[218,55,32,23,18], #[218,55,32,23,18], #[218,55,32,23,18,16], #[218,55,32,23,18,15], #[218,55,32,23,18,15] ],
  #[ #[112,47,35], #[111,46,32], #[110,45,31], #[110,45,29], #[109,44,29,24], #[109,44,28,23], #[109,44,28,22], #[109,44,28,21], #[109,44,28,21,18], #[109,44,28,21,17], #[109,44,28,21,17], #[109,44,28,21,17], #[109,44,28,21,17,15], #[109,44,28,21,17,15], #[109,44,28,21,17,15] ],
  #[ #[74,39,30], #[74,38,28], #[73,37,27], #[73,37,26], #[73,37,25,22], #[73,37,25,20], #[73,37,25,20], #[73,37,25,19], #[73,37,25,19,17], #[73,37,25,19,16], #[73,37,25,19,16], #[73,37,25,19,16], #[73,37,25,19,16,15], #[73,37,25,19,16,14], #[73,37,25,19,16,15] ],
  #[ #[56,33,27], #[55,32,25], #[55,32,24], #[55,32,23], #[55,32,23,20], #[55,32,23,19], #[55,32,23,18], #[55,32,23,18], #[55,32,23,18,16], #[55,32,23,18,15], #[55,32,23,18,15], #[55,32,23,18,15], #[55,32,23,18,15,14], #[55,32,23,18,16,14], #[55,32,23,18,16,14] ]
]

structure WhirConfig where
  logInvRates : Array Nat
  folds : Array Nat
  queries : Array Nat
deriving Repr, Inhabited

def deriveWhirConfig (logN logInvRate : Nat) : WhirConfig := Id.run do
  let row := WHIR_QUERIES[logInvRate - MIN_LOG_INV_RATE]!
  let queries := row[logN - MIN_STACKED_LOG]!
  let mut folds : Array Nat := #[INITIAL_FOLDING_FACTOR]
  let mut rates : Array Nat := #[logInvRate]
  let mut remaining := logN - INITIAL_FOLDING_FACTOR
  while remaining > RESIDUAL_MAX_LOG do
    let reduction :=
      if folds.size == 1 then RS_DOMAIN_INITIAL_REDUCTION_FACTOR
      else RS_DOMAIN_SUBSEQUENT_REDUCTION_FACTOR
    rates := rates.push (rates[rates.size - 1]! + folds[folds.size - 1]! - reduction)
    let fold := min SUBSEQUENT_FOLDING_FACTOR remaining
    remaining := remaining - fold
    folds := folds.push fold
  return { logInvRates := rates, folds, queries }

/-- Subspace polynomial roots in `K` (`verifier::whir::subspace_roots`). -/
def subspaceRoots (logN : Nat) : Array UInt64 := Id.run do
  let mut roots : Array UInt64 := #[1]
  let mut layer : Array UInt64 := (Array.range logN).map fun i => (1 : UInt64) <<< (i + 1).toUInt64
  for _ in [:logN] do
    let root := roots[roots.size - 1]!
    layer := layer.map fun v => mulKWord v v ^^^ mulKWord root v
    roots := roots.push layer[0]!
    layer := layer.extract 1 layer.size
  return roots

structure Subspace where
  roots : Array UInt64
  inverses : Array UInt64
deriving Repr, Inhabited

def Subspace.new (mu : Nat) : Subspace :=
  let roots := subspaceRoots mu
  let inverses := roots.map invKWord
  { roots, inverses }

def Subspace.at (s : Subspace) (x : UInt64) : Array UInt64 := Id.run do
  let mut basis := x
  let mut vals := Array.mkEmpty s.roots.size
  for i in [:s.roots.size] do
    let root := s.roots[i]!
    let inv := s.inverses[i]!
    vals := vals.push (mulKWord basis inv)
    basis := mulKWord basis basis ^^^ mulKWord root basis
  return vals

/-! ## Exact `Circuit::fiat_shamir_iv()` -/

def pushStr64 (b : ByteArray) (s : String) : ByteArray :=
  let bytes := s.toUTF8
  (pushU64LE b bytes.size.toUInt64) ++ bytes

def putIvExpr (b : ByteArray) (e : Ir.Expr) : ByteArray := Id.run do
  let mut out := pushU64LE b e.terms.size.toUInt64
  for (m, c) in e.terms do
    let (kind, a, x) : UInt64 × UInt64 × UInt64 := match m with
      | .one => (0, 0, 0)
      | .linear i => (1, i.toUInt64, 0)
      | .quadratic i j => (2, i.toUInt64, j.toUInt64)
    out := pushU64LE out kind
    out := pushU64LE out a
    out := pushU64LE out x
    out := pushU64LE out c
  return out

def registeredDigestBytes (vals : Array UInt64) : ByteArray := Id.run do
  let mut bytes := ByteArray.emptyWithCapacity (vals.size * 8)
  for v in vals do
    bytes := pushU64LE bytes v
  let lanes := Keccak.keccak256Lanes bytes
  Keccak.digestBytes lanes

/-- Hash `keccak_component` in the exact format of `verifier::circuit::Circuit::fiat_shamir_iv`. -/
def putKeccakComponentIv (b : ByteArray) (kc : Ir.KeccakChannels) (rows : UInt64) : ByteArray := Id.run do
  let kLog := max (log2Ceil rows) KECCAK_MIN_STEPS_LOG
  let hasPad := rows < ((1 : UInt64) <<< kLog.toUInt64)
  let nCols : Nat := if hasPad then 54 else 53
  let zeroOut := Keccak.keccakF (Array.replicate STATE_LANES 0)
  let mut out := pushStr64 b "keccak"
  out := pushU64LE out rows
  out := pushU64LE out kLog.toUInt64
  out := pushU64LE out nCols.toUInt64
  -- 25 KeccakIn lanes (padding 0)
  for l in [:STATE_LANES] do
    out := pushU64LE out (2 + 2 * l.toUInt64)
    out := pushU64LE out 0
  -- 25 KeccakOut lanes (padding = keccak_f(0)[l])
  for l in [:STATE_LANES] do
    out := pushU64LE out (3 + 2 * l.toUInt64)
    out := pushU64LE out zeroOut[l]!
  -- 3 committed columns: req (50), wide (51), full (52)
  for _ in [:3] do
    out := pushU64LE out 0
    out := pushU64LE out 0
  -- Optional padding indicator structure column (53)
  if hasPad then
    let padSt := Ir.Structure.paddingIndicator rows kLog
    match padSt with
    | .separable terms =>
      out := pushU64LE out 1
      out := pushU64LE out 0 -- not registered
      out := pushU64LE out terms.size.toUInt64
      for term in terms do
        out := pushU64LE out term.coeff
        out := pushU64LE out term.factors.size.toUInt64
        for (a, x) in term.factors do
          out := pushU64LE out a
          out := pushU64LE out x
    | .registered _ => pure ()
    out := pushU64LE out 0 -- padding = 0
  -- Constraints: wide*(wide+1), full*(full+1), plus pad*wide, pad*full if hasPad
  let mut cons : Array Ir.Expr := #[
    Ir.Expr.add (Ir.Expr.mul (Ir.Expr.col 51) (Ir.Expr.col 51) |>.toOption.get!) (Ir.Expr.col 51),
    Ir.Expr.add (Ir.Expr.mul (Ir.Expr.col 52) (Ir.Expr.col 52) |>.toOption.get!) (Ir.Expr.col 52)
  ]
  if hasPad then
    cons := cons.push (Ir.Expr.mul (Ir.Expr.col 53) (Ir.Expr.col 51) |>.toOption.get!)
    cons := cons.push (Ir.Expr.mul (Ir.Expr.col 53) (Ir.Expr.col 52) |>.toOption.get!)
  out := pushU64LE out cons.size.toUInt64
  for con in cons do
    out := putIvExpr out con
  -- Flushes: 2 inputs + 3 outputs (all pushes)
  out := pushU64LE out 5
  let pushFlush (acc : ByteArray) (gate : Option Nat) (ch : UInt64) (laneStart laneEnd : Nat) : ByteArray := Id.run do
    let mut o := pushU64LE acc 1 -- Push
    o := pushU64LE o (match gate with | none => 0xFFFFFFFFFFFFFFFF | some g => g.toUInt64)
    o := pushU64LE o (2 + (laneEnd - laneStart)).toUInt64
    o := putIvExpr o (Ir.Expr.const ch)
    o := putIvExpr o (Ir.Expr.col 50)
    for l in [laneStart : laneEnd] do
      o := putIvExpr o (Ir.Expr.col l)
    return o
  out := pushFlush out none kc.in0 0 14
  out := pushFlush out none kc.in1 14 25
  out := pushFlush out none kc.out0 25 27
  out := pushFlush out (some 51) kc.out1 27 41
  out := pushFlush out (some 52) kc.out2 41 50
  return out

/-- Compute `Circuit::fiat_shamir_iv()` returning the 4 little-endian `UInt64` words of the digest. -/
def fiatShamirIv (c : Ir.Circuit) : Array UInt64 := Id.run do
  let mut out := "leancircuit-v1".toUTF8
  out := pushStr64 out c.name
  out := pushU64LE out c.tables.size.toUInt64 -- keccak table index = last
  out := pushU64LE out c.publicChannel
  out := pushU64LE out (c.tables.size + 1).toUInt64 -- total tables including keccak
  for t in c.tables do
    out := pushStr64 out t.name
    out := pushU64LE out t.rows
    out := pushU64LE out t.logHeight.toUInt64
    out := pushU64LE out t.columns.size.toUInt64
    for col in t.columns do
      match col.kind with
      | .committed pad =>
        out := pushU64LE out 0
        out := pushU64LE out pad
      | .structure (.separable terms) =>
        out := pushU64LE out 1
        out := pushU64LE out 0
        out := pushU64LE out terms.size.toUInt64
        for term in terms do
          out := pushU64LE out term.coeff
          out := pushU64LE out term.factors.size.toUInt64
          for (a, x) in term.factors do
            out := pushU64LE out a
            out := pushU64LE out x
        out := pushU64LE out 0
      | .structure (.registered vals) =>
        out := pushU64LE out 1
        out := pushU64LE out (1 + vals.size.toUInt64)
        out := out ++ registeredDigestBytes vals
        out := pushU64LE out 0 -- 0 separable terms
        out := pushU64LE out 0
    out := pushU64LE out t.constraints.size.toUInt64
    for con in t.constraints do
      out := putIvExpr out con
    out := pushU64LE out t.flushes.size.toUInt64
    for fl in t.flushes do
      out := pushU64LE out (match fl.direction with | .push => 1 | .pull => 0)
      out := pushU64LE out (match fl.gate with | none => 0xFFFFFFFFFFFFFFFF | some g => g.toUInt64)
      out := pushU64LE out fl.coords.size.toUInt64
      for coord in fl.coords do
        out := putIvExpr out coord
  out := putKeccakComponentIv out c.keccakChannels c.keccakRows
  return Keccak.keccak256Lanes out

#guard grindingBits 1 == 0
#guard grindingBits 8 == 0
#guard grindingBits 9 == 1
#guard grindingBits 48 == 3
#guard busGrindingBits 20 == 17

end LeanCircuit.CircuitLayout
