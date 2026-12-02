/-
  LeanCircuit.Recursion.Builder

  Clean/Lean recursion circuit recorder (`Builder`, `Var`, `Call`, `Kind`, `resolve`, `padAndResolve`,
  `finishPadded`) mirroring `crates/lean_circuit/src/recursion/{tables,builder}.rs` and instantiating
  every recursion table directly from Clean blueprints (`LeanCircuit.Circuits.RecursionTables`).
-/

module

public import Std.Data.HashMap
public import LeanCircuit.CircuitLayout
public import LeanCircuit.Circuits.Common
public import LeanCircuit.Circuits.RecursionTables

@[expose] public section

namespace LeanCircuit.Recursion.Builder

open LeanCircuit
open LeanCircuit.Ir
open LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.RecursionTables

/-! ## Column constants matching `crates/lean_circuit/src/recursion/tables.rs` -/

def MUL_ID : Nat := 0
def MUL_GATE : Nat := 3
def MULZ_CONST : Nat := 4
def LIN_ID : Nat := 0
def LIN_GATE : Nat := 4
def LIN_COEFF : Nat := 8
def LIN_CONST : Nat := 16
def DUP_IN : Nat := 0
def DUP_GATE : Nat := 1

def SP_REQ : Nat := 0
def SP_PREV : Nat := 1
def SP_USED : Nat := 2
def SP_TAG : Nat := 6
def SP_PUSH : Nat := 10
def SP_PUSH_OUT : Nat := 14
def GR_MASK : Nat := 15
def GR_ACT_ID : Nat := GR_MASK + 64

def IN_REQ : Nat := 0
def IN_STMT : Nat := 1
def IN_IV : Nat := 2
def IN_PUSH : Nat := 6

def IW_REQ : Nat := 0
def IW_ID : Nat := 1

def LF_REQ : Nat := 0
def LF_PREV : Nat := 1
def LF_HAS_PREV : Nat := 2
def LF_PUSH : Nat := 3
def LF_IS_PAD : Nat := LF_PUSH + Compile.RATE_LANES
def LF_PAD : Nat := LF_IS_PAD + Compile.RATE_LANES

def MK_REQ : Nat := 0
def MK_CHILD : Nat := 1
def MK_BIT : Nat := 2

def MR_CHILD : Nat := 0
def MR_ID : Nat := 1
def MR_PUSH : Nat := 1

def CD_PREV : Nat := 0
def CD_OUT : Nat := 1

def SB_START_CH : Nat := 0
def SB_DONE_CH : Nat := 1
def SB_STREAM : Nat := 2
def SB_SCHEME : Nat := 3
def SB_IS_PARENT : Nat := 4
def SB_EMIT_ID : Nat := 5
def SB_PUSH : Nat := 6

def BT_ID : Nat := 0
def BT_CHUNK : Nat := 1

def ST_REQ : Nat := 0
def ST_LIST : Nat := 1
def ST_PARTS : Nat := 2

def CC_CHAN : Nat := 0
def CC_ID : Nat := 1
def CC_MID : Nat := 2
def CC_MCHAN : Nat := 3

def KIND_SPACING : UInt64 := (1 : UInt64) <<< 40

/-! ## Fast `g^e` lookup table (`id`) for `e < 2^48` -/

def idTables : Array (Array UInt64) := Id.run do
  let mut lvls : Array (Array UInt64) := Array.mkEmpty 4
  for level in [:4] do
    let step := gpowWord ((1 : UInt64) <<< (12 * level).toUInt64)
    let mut tbl : Array UInt64 := Array.replicate 4096 1
    for i in [1 : 4096] do
      tbl := tbl.set! i (mulKWord tbl[i - 1]! step)
    lvls := lvls.push tbl
  return lvls

/-- `g^e` in `K` for `e < 2^48` using four 4096-entry tables (matching `builder::id`). -/
def idWord (e : UInt64) : UInt64 :=
  let t0 := idTables[0]!
  let t1 := idTables[1]!
  let t2 := idTables[2]!
  let t3 := idTables[3]!
  let p0 := t0[(e &&& 4095).toNat]!
  let p1 := t1[((e >>> 12) &&& 4095).toNat]!
  let p2 := t2[((e >>> 24) &&& 4095).toNat]!
  let p3 := t3[((e >>> 36) &&& 4095).toNat]!
  mulKWord (mulKWord (mulKWord p0 p1) p2) p3

/-! ## Table `Kind` -/

inductive Kind where
  | mul
  | sqr
  | mulZ
  | lin
  | linZ
  | dup
  | hint
  | init
  | initWire
  | sponge
  | grind
  | grindGated
  | leaf
  | merkle
  | root
  | rootGated
  | capDup
  | streamBridge
  | bits (depth : Nat)
  | stmt
  | claims
deriving Repr, DecidableEq, Inhabited

def Kind.name : Kind → String
  | .mul => "mul"
  | .sqr => "sqr"
  | .mulZ => "mulz"
  | .lin => "lin"
  | .linZ => "linz"
  | .dup => "dup"
  | .hint => "hint"
  | .init => "init"
  | .initWire => "init_wire"
  | .sponge => "sponge"
  | .grind => "grind"
  | .grindGated => "grind_gated"
  | .leaf => "leaf"
  | .merkle => "merkle"
  | .root => "root"
  | .rootGated => "root_gated"
  | .capDup => "cap_dup"
  | .streamBridge => "stream_bridge"
  | .bits d => s!"bits {d}"
  | .stmt => "stmt"
  | .claims => "claims"

def Kind.widths : Kind → Nat × Nat
  | .mul => (6, 4)
  | .sqr => (2, 2)
  | .mulZ => (6, 6)
  | .lin | .linZ => (8, 18)
  | .dup => (2, 5)
  | .hint => (2, 0)
  | .init => (18, 10)
  | .initWire => (10, 5)
  | .sponge => (19, 15)
  | .grind => (97, 79)
  | .grindGated => (99, 80)
  | .leaf => (42, 54)
  | .merkle => (21, 3)
  | .root => (16, 3)
  | .rootGated => (16, 5)
  | .capDup => (9, 5)
  | .streamBridge => (5, 10)
  | .bits d => (128, 1 + 128 / d + 128)
  | .stmt => (16, 10)
  | .claims => (8, 4)

def Kind.slots : Kind → UInt64
  | .mul | .sqr | .lin | .hint => 1
  | .init | .dup | .rootGated | .streamBridge => 4
  | .sponge | .grind | .grindGated => 5
  | .leaf => 17
  | .bits d => (128 / d + 128).toUInt64
  | _ => 0

/-! ## Wires, `Var`, and `Builder` state -/

structure Endpoint where
  kind : Nat
  row : Nat
  column : Nat
deriving Repr, DecidableEq, Inhabited

structure WireInfo where
  exponent : UInt64
  gate : Option Endpoint
deriving Repr, Inhabited

structure Var where
  terms : Array (E × Nat)
  constant : E
deriving Repr, Inhabited

namespace Var

def constantOf (c : E) : Var := { terms := #[], constant := c }
def zero : Var := constantOf E.zero
def one : Var := constantOf E.one
def wire (w : Nat) : Var := { terms := #[(E.one, w)], constant := E.zero }

def isConstant (v : Var) : Bool := v.terms.isEmpty

def asConstant (v : Var) : Option E :=
  if v.terms.isEmpty then some v.constant else none

def asWire (v : Var) : Option Nat :=
  if v.terms.size == 1 && v.terms[0]!.1 == E.one && v.constant == E.zero then
    some v.terms[0]!.2
  else
    none

def scale (v : Var) (c : E) : Var :=
  if c == E.zero then Var.zero
  else {
    terms := v.terms.map fun (k, w) => (E.mul k c, w)
    constant := E.mul v.constant c
  }

def scaleK (v : Var) (k : UInt64) : Var :=
  v.scale (E.ofK k)

def add (a b : Var) : Var :=
  { terms := a.terms ++ b.terms, constant := E.add a.constant b.constant }

def addConst (a : Var) (c : E) : Var :=
  { terms := a.terms, constant := E.add a.constant c }

/-- Deduplicate wire terms preserving first-appearance order and dropping zero coefficients. -/
def normalizedTerms (v : Var) : Array (E × Nat) := Id.run do
  if v.terms.size <= 32 then
    let mut map : Array (Nat × E) := Array.mkEmpty v.terms.size
    for (c, w) in v.terms do
      let mut found : Option Nat := none
      for i in [:map.size] do
        if map[i]!.1 == w then
          found := some i
          break
      match found with
      | some i =>
        let (ww, old) := map[i]!
        map := map.set! i (ww, E.add old c)
      | none =>
        map := map.push (w, c)
    let mut out : Array (E × Nat) := Array.mkEmpty map.size
    for (w, c) in map do
      if c != E.zero then
        out := out.push (c, w)
    return out
  else
    let mut map : Array (Nat × E) := Array.mkEmpty v.terms.size
    let mut index : Std.HashMap Nat Nat := {}
    for (c, w) in v.terms do
      match index[w]? with
      | some i =>
        let (ww, old) := map[i]!
        map := map.set! i (ww, E.add old c)
      | none =>
        index := index.insert w map.size
        map := map.push (w, c)
    let mut out : Array (E × Nat) := Array.mkEmpty map.size
    for (w, c) in map do
      if c != E.zero then
        out := out.push (c, w)
    return out

end Var

instance : Add Var := ⟨Var.add⟩

structure Rec where
  registered : Array UInt64 := #[]
  rows : Nat := 0
deriving Inhabited

structure Call where
  exponent : UInt64
deriving Repr, DecidableEq, Inhabited

abbrev CombKey := List (UInt64 × UInt64 × Nat) × UInt64 × UInt64

structure BuilderState where
  wires : Array WireInfo
  reads : Array (Nat × Endpoint)
  kinds : Array Kind
  recs : Array Rec
  keccakCalls : Nat
  requests : Requests
  channels : Ir.Channels
  wire : UInt64
  shared : SharedChannels
  made : Std.HashMap CombKey Nat
deriving Inhabited

abbrev BuildM := StateM BuilderState

def BuilderState.init : BuilderState :=
  let ch : Ir.Channels := {}
  let (shared, ch) := SharedChannels.fresh ch
  let (wire, ch) := ch.fresh
  {
    wires := #[]
    reads := #[]
    kinds := #[]
    recs := #[]
    keccakCalls := 0
    requests := {}
    channels := ch
    wire := wire
    shared := shared
    made := {}
  }

def idBase (k : Nat) : UInt64 :=
  (k.toUInt64 + 1) * KIND_SPACING

def kindIdx (kind : Kind) : BuildM Nat :=
  modifyGet fun s => Id.run do
    for i in [:s.kinds.size] do
      if s.kinds[i]! == kind then
        return (i, s)
    let idx := s.kinds.size
    return (idx, { s with kinds := s.kinds.push kind, recs := s.recs.push {} })

def allocRow (k : Nat) : BuildM Nat :=
  modifyGet fun s =>
    let (_, nReg) := s.kinds[k]!.widths
    let row := s.recs[k]!.rows
    let recs := s.recs.modify k fun rc => Id.run do
      let mut reg := rc.registered
      for _ in [:nReg] do
        reg := reg.push 0
      return { registered := reg, rows := rc.rows + 1 }
    (row, { s with recs := recs })

def setReg (k row col : Nat) (val : UInt64) : BuildM Unit :=
  modify fun s =>
    let (_, nReg) := s.kinds[k]!.widths
    let idx := row * nReg + col
    { s with recs := s.recs.modify k fun rc => { rc with registered := rc.registered.set! idx val } }

def produce (k row : Nat) (slot : UInt64) (gate : Option Nat) : BuildM Var :=
  modifyGet fun s =>
    let slots := s.kinds[k]!.slots
    let exponent := (k.toUInt64 + 1) * KIND_SPACING + slots * row.toUInt64 + slot
    let w := s.wires.size
    let info : WireInfo := {
      exponent := exponent
      gate := gate.map fun col => { kind := k, row := row, column := col }
    }
    (Var.wire w, { s with wires := s.wires.push info })

def unbound : BuildM Var :=
  modifyGet fun s =>
    let w := s.wires.size
    (Var.wire w, { s with wires := s.wires.push { exponent := 0xFFFFFFFFFFFFFFFF, gate := none } })

def bindWire (v : Var) (k row : Nat) (slot : UInt64) (gate : Option Nat) : BuildM Unit :=
  let w := v.asWire.get!
  modify fun s =>
    let slots := s.kinds[k]!.slots
    let exponent := (k.toUInt64 + 1) * KIND_SPACING + slots * row.toUInt64 + slot
    let info : WireInfo := {
      exponent := exponent
      gate := gate.map fun col => { kind := k, row := row, column := col }
    }
    { s with wires := s.wires.set! w info }

def readWire (w k row col : Nat) : BuildM Unit :=
  modify fun s => { s with reads := s.reads.push (w, { kind := k, row := row, column := col }) }

def hint : BuildM Var := do
  let k ← kindIdx .hint
  let row ← allocRow k
  produce k row 0 none

def linear (terms : Array (E × Nat)) (constant : E) (isAssert : Bool) : BuildM (Option Nat) := do
  let mut pendingPos : Nat := 0
  let mut carry : Option Nat := none
  repeat do
    let room := if carry.isSome then 3 else 4
    let rem := terms.size - pendingPos
    let last := rem <= room
    let takeN := min rem room
    let mut slots : Array (E × Nat) := Array.mkEmpty 4
    if let some cw := carry then
      slots := slots.push (E.one, cw)
    for j in [:takeN] do
      slots := slots.push terms[pendingPos + j]!
    pendingPos := pendingPos + takeN
    let kind := if last && isAssert then Kind.linZ else Kind.lin
    let k ← kindIdx kind
    let row ← allocRow k
    let offset := if last then constant else E.zero
    for i in [:slots.size] do
      let (c, w) := slots[i]!
      readWire w k row (LIN_ID + i)
      setReg k row (LIN_GATE + i) 1
      setReg k row (LIN_COEFF + 2 * i) c.c0
      setReg k row (LIN_COEFF + 2 * i + 1) c.c1
    setReg k row LIN_CONST offset.c0
    setReg k row (LIN_CONST + 1) offset.c1
    if last && isAssert then
      return none
    let out ← produce k row 0 none
    let w := out.asWire.get!
    if last then
      return some w
    carry := some w
  return none

def lookupMade (key : CombKey) : BuildM (Option Nat) :=
  modifyGet fun s => (s.made[key]?, s)

def materialize (v : Var) : BuildM Nat := do
  if let some w := v.asWire then
    return w
  let terms := v.normalizedTerms
  if terms.size == 1 && terms[0]!.1 == E.one && v.constant == E.zero then
    return terms[0]!.2
  let key : CombKey := (terms.toList.map fun (c, w) => (c.c0, c.c1, w), v.constant.c0, v.constant.c1)
  if let some w ← lookupMade key then
    return w
  let some w ← linear terms v.constant false | unreachable!
  modify fun st => { st with made := st.made.insert key w }
  return w

def wireOf (v : Var) : BuildM Nat := materialize v

def toWire (v : Var) : BuildM Var := do
  let w ← materialize v
  return Var.wire w

def operand (v : Var) : BuildM (E × Nat × E) := do
  let terms := v.normalizedTerms
  if terms.size == 1 then
    let (alpha, w) := terms[0]!
    return (alpha, w, v.constant)
  let w ← materialize { terms := terms, constant := E.zero }
  return (E.one, w, v.constant)

def splitAddend (c : Var) : Option Nat × Var := Id.run do
  let terms := c.normalizedTerms
  let mut found : Option Nat := none
  for i in [:terms.size] do
    if terms[i]!.1 == E.one then
      found := some i
      break
  match found with
  | none => return (none, c)
  | some i =>
    let w := terms[i]!.2
    let mut rest : Array (E × Nat) := Array.mkEmpty (terms.size - 1)
    for j in [:terms.size] do
      if j != i then
        rest := rest.push terms[j]!
    return (some w, { terms := rest, constant := c.constant })

def mulRow (k row a b : Nat) (c : Option Nat) : BuildM Unit := do
  readWire a k row MUL_ID
  readWire b k row (MUL_ID + 1)
  if let some cw := c then
    readWire cw k row (MUL_ID + 2)
    setReg k row MUL_GATE 1

def mulAdd (a b c : Var) : BuildM Var := do
  if let some k := a.asConstant then
    return Var.add (b.scale k) c
  if let some k := b.asConstant then
    return Var.add (a.scale k) c
  let (alpha, wa, ka) ← operand a
  let (beta, wb, kb) ← operand b
  let lin := Var.addConst (Var.add ((Var.wire wa).scale (E.mul alpha kb)) ((Var.wire wb).scale (E.mul beta ka))) (E.mul ka kb)
  let addend := Var.add lin c
  let k ← kindIdx .mul
  let row ← allocRow k
  let ab := E.mul alpha beta
  if ab == E.one then
    let (slot, rest) := splitAddend addend
    mulRow k row wa wb slot
    let out ← produce k row 0 none
    return Var.add out rest
  else
    mulRow k row wa wb none
    let out ← produce k row 0 none
    return Var.add (out.scale ab) addend

def mul (a b : Var) : BuildM Var := mulAdd a b Var.zero

def assertZero (v : Var) : BuildM Unit := do
  let terms := v.normalizedTerms
  if terms.isEmpty then
    return
  let _ ← linear terms v.constant true

def assertEq (a b : Var) : BuildM Unit := assertZero (Var.add a b)

def assertMulAddZero (a b c : Var) : BuildM Unit := do
  if a.isConstant || b.isConstant then
    let v ← mulAdd a b c
    assertZero v
    return
  let (alpha, wa, ka) ← operand a
  let (beta, wb, kb) ← operand b
  let scale := (E.mul alpha beta).inv
  let lin := Var.addConst (Var.add ((Var.wire wa).scale (E.mul alpha kb)) ((Var.wire wb).scale (E.mul beta ka))) (E.mul ka kb)
  let addend := (Var.add lin c).scale scale
  let wires : Var := { terms := addend.terms, constant := E.zero }
  let slot ← if !wires.isConstant then some <$> materialize wires else pure none
  let k ← kindIdx .mulZ
  let row ← allocRow k
  mulRow k row wa wb slot
  setReg k row MULZ_CONST addend.constant.c0
  setReg k row (MULZ_CONST + 1) addend.constant.c1

def assertEqIf (active a b : Var) : BuildM Unit :=
  assertMulAddZero active (Var.add a b) Var.zero

def assertBool (v : Var) : BuildM Unit :=
  assertMulAddZero v v v

def assertNonzeroIf (active v : Var) : BuildM Unit := do
  let inv ← hint
  let prod ← mul v inv
  assertMulAddZero active (prod.addConst E.one) Var.zero

def assertNonzero (v : Var) : BuildM Unit := do
  let inv ← hint
  assertMulAddZero v inv Var.one

def squarePlus (a : Var) (kappa : UInt64) : BuildM Var := do
  if let some k := a.asConstant then
    return Var.constantOf (E.add k.square (k.mulK kappa))
  let (alpha, w, k0) ← operand a
  let k ← kindIdx .sqr
  let row ← allocRow k
  readWire w k row 0
  if alpha == E.one && k0 == E.zero then
    setReg k row 1 kappa
    return ← produce k row 0 none
  let sq ← produce k row 0 none
  return Var.add (Var.add (sq.scale alpha.square) (Var.constantOf k0.square)) (a.scaleK kappa)

def square (a : Var) : BuildM Var := squarePlus a 0

def keccakCall : BuildM Call :=
  modifyGet fun s =>
    let (exp, reqs) := s.requests.take 1
    ({ exponent := exp }, { s with requests := reqs, keccakCalls := s.keccakCalls + 1 })

def takeRequests (count : UInt64) : BuildM UInt64 :=
  modifyGet fun s =>
    let (base, reqs) := s.requests.take count
    (base, { s with requests := reqs })

def recordExtraKeccakCalls (n : Nat) : BuildM Unit :=
  modify fun s => { s with keccakCalls := s.keccakCalls + n }

def freshChannel : BuildM UInt64 :=
  modifyGet fun s =>
    let (c, ch) := s.channels.fresh
    (c, { s with channels := ch })

def getShared : BuildM SharedChannels :=
  modifyGet fun s => (s.shared, s)

/-! ## Wire resolution, padding, piece splitting, and Clean table instantiation -/

/-- Snapshot wires and build the counting-sorted reader lists without holding `BuilderState` live. -/
def prepareResolve : BuildM (Array WireInfo × Array Nat × Array Endpoint) :=
  modifyGet fun s => Id.run do
    let wires := s.wires
    let nWires := wires.size
    let nReads := s.reads.size
    let mut starts : Array Nat := Array.replicate (nWires + 1) 0
    for (w, _) in s.reads do
      starts := starts.set! (w + 1) (starts[w + 1]! + 1)
    for i in [:nWires] do
      starts := starts.set! (i + 1) (starts[i + 1]! + starts[i]!)
    let mut grouped : Array Endpoint := Array.replicate nReads default
    let mut next := starts
    for (w, ep) in s.reads do
      let pos := next[w]!
      grouped := grouped.set! pos ep
      next := next.set! w (pos + 1)
    return ((wires, starts, grouped), { s with reads := #[] })

def resolve : BuildM Unit := do
  let dup ← kindIdx .dup
  let (wires, starts, grouped) ← prepareResolve
  let nWires := wires.size
  for w in [:nWires] do
    let info := wires[w]!
    let lo := starts[w]!
    let hi := starts[w + 1]!
    let count := hi - lo
    if count == 0 then
      if info.gate.isNone then
        let row ← allocRow dup
        setReg dup row DUP_IN (idWord info.exponent)
      continue
    if let some g := info.gate then
      setReg g.kind g.row g.column 1
    let mut source := info.exponent
    let mut pos := lo
    repeat do
      let rem := hi - pos
      if rem == 1 then
        let e := grouped[pos]!
        setReg e.kind e.row e.column (idWord source)
        break
      let row ← allocRow dup
      setReg dup row DUP_IN (idWord source)
      let serve := if rem <= 4 then rem else 3
      let outBase := idBase dup + 4 * row.toUInt64
      for slot in [:serve] do
        let e := grouped[pos + slot]!
        setReg e.kind e.row e.column (idWord (outBase + slot.toUInt64))
        setReg dup row (DUP_GATE + slot) 1
      pos := pos + serve
      if pos >= hi then
        break
      setReg dup row (DUP_GATE + 3) 1
      source := outBase + 3

def findDupSink (dupK padDupWire : Nat) : BuildM (Nat × Nat) :=
  modifyGet fun s => Id.run do
    let curDup := s.recs[dupK]!.rows
    let seedId := idWord s.wires[padDupWire]!.exponent
    let nReg := Kind.dup.widths.2
    let rc := s.recs[dupK]!
    let mut sinkRow : Nat := 0
    for r in [:curDup] do
      if rc.registered[r * nReg + DUP_IN]! == seedId then
        sinkRow := r
        break
    return ((curDup, sinkRow), s)

def padAndResolve (targets : Array (Kind × Nat)) : BuildM (Array (Kind × Nat)) := do
  let padZero ← hint
  let padDupSeed ← hint
  let padDupWire := padDupSeed.asWire.get!

  let targetOf (kind : Kind) : Option Nat := Id.run do
    for (k, n) in targets do
      if k == kind then return some n
    return none

  let currentOf (kind : Kind) : BuildM Nat :=
    modifyGet fun s => Id.run do
      for i in [:s.kinds.size] do
        if s.kinds[i]! == kind then
          return (s.recs[i]!.rows, s)
      return (0, s)

  for kind in #[Kind.mul, .sqr, .mulZ, .lin, .linZ, .hint] do
    if let some target := targetOf kind then
      let cur ← currentOf kind
      for _ in [cur : target] do
        match kind with
        | .mul => let _ ← mul padZero padZero
        | .sqr => let _ ← square padZero
        | .mulZ => assertMulAddZero padZero padZero Var.zero
        | .lin => let _ ← linear #[] E.zero false
        | .linZ => let _ ← linear #[] E.zero true
        | .hint => let _ ← hint
        | _ => pure ()

  resolve

  if let some targetDup := targetOf .dup then
    let dupK ← kindIdx .dup
    let (curDup, sinkRow) ← findDupSink dupK padDupWire
    if curDup < targetDup then
      let mut prevRow := sinkRow
      for _ in [curDup : targetDup] do
        setReg dupK prevRow DUP_GATE 1
        let nextExp := idBase dupK + 4 * prevRow.toUInt64
        let newRow ← allocRow dupK
        setReg dupK newRow DUP_IN (idWord nextExp)
        prevRow := newRow

  modifyGet fun sEnd => Id.run do
    let mut counts : Array (Kind × Nat) := Array.mkEmpty sEnd.kinds.size
    for i in [:sEnd.kinds.size] do
      counts := counts.push (sEnd.kinds[i]!, sEnd.recs[i]!.rows)
    return (counts, sEnd)

/-- Cut `rows` into power-of-two pieces matching `builder::pieces`. -/
def pieces (rows : Nat) : Array (Nat × Nat × Nat) := Id.run do
  let mut out : Array (Nat × Nat × Nat) := #[]
  let mut start : Nat := 0
  let mut rest : Nat := rows
  while rest > 0 do
    let log := log2Ceil rest.toUInt64
    if rest <= (1 <<< 10) || 4 * rest > (3 <<< log) then
      out := out.push (start, rest, log)
      break
    let piece := 1 <<< (log - 1)
    out := out.push (start, piece, log - 1)
    start := start + piece
    rest := rest - piece
  return out

/-- Map from Clean blueprint name to compiled `Ir.TableBlueprint`. -/
def recursionBlueprintMap : Std.HashMap String Ir.TableBlueprint := Id.run do
  let bundle := buildRecursionBlueprints.toOption.get!
  let mut m : Std.HashMap String Ir.TableBlueprint := {}
  for bp in bundle.tables do
    m := m.insert bp.name bp
  return m

/-- Resolve a Clean `BlueprintFlush` into a concrete `Ir.Flush`. -/
def instantiateFlush (fl : Ir.BlueprintFlush) (resolveChan : Ir.ChannelTag → UInt64) : Ir.Flush :=
  let coords := match fl.channel with
    | .raw => fl.coords
    | tag => #[Ir.Expr.const (resolveChan tag)] ++ fl.coords
  { direction := fl.direction, gate := fl.gate, label := fl.label, coords := coords }

/-- Build one `Ir.Table` piece from a recorded `Kind` using its Clean blueprint. -/
def buildKindPieceTable
    (kind : Kind)
    (kIdx : Nat)
    (rec : Rec)
    (pieceName : String)
    (start len log : Nat)
    (wireChan : UInt64)
    (keccak : Ir.KeccakChannels) : Ir.Table := Id.run do
  let (nComm, nReg) := kind.widths
  let slots := kind.slots.toNat
  let bp := recursionBlueprintMap[kind.name]!
  let mut cols : Array Ir.Column := Array.mkEmpty (nComm + nReg + slots + 1)
  for c in [:nComm] do
    cols := cols.push { name := s!"c{c}", kind := .committed 0 }
  for r in [:nReg] do
    let mut vals : Array UInt64 := Array.mkEmpty len
    for row in [start : start + len] do
      vals := vals.push rec.registered[row * nReg + r]!
    cols := cols.push { name := s!"r{r}", kind := .structure (.registered vals) }
  let base := idBase kIdx + slots.toUInt64 * start.toUInt64
  for s in [:slots] do
    cols := cols.push {
      name := s!"id{s}"
      kind := .structure (Ir.Structure.gpowIndex (base + s.toUInt64) slots.toUInt64 log)
    }
  let resolveChan : Ir.ChannelTag → UInt64
    | .wire => wireChan
    | .keccakIn0 => keccak.in0
    | .keccakIn1 => keccak.in1
    | .keccakOut0 => keccak.out0
    | .keccakOut1 => keccak.out1
    | .keccakOut2 => keccak.out2
    | _ => 0
  let flushes := bp.flushes.map fun fl => instantiateFlush fl resolveChan
  let mut constraints := bp.constraints
  -- Match `TableBuilder::build`: pin committed flush gates to zero on padding rows when `len < 2^log`.
  let mut commGates : Array Nat := #[]
  for fl in flushes do
    if let some g := fl.gate then
      if g < nComm && !commGates.contains g then
        commGates := commGates.push g
  let sortedGates := commGates.qsort (· < ·)
  if !sortedGates.isEmpty && len < (1 <<< log) then
    let padIdx := cols.size
    cols := cols.push { name := "padding row", kind := .structure (Ir.Structure.paddingIndicator len.toUInt64 log) }
    for g in sortedGates do
      let prod := (Ir.Expr.mul (Ir.Expr.col padIdx) (Ir.Expr.col g)).toOption.get!
      if !prod.terms.isEmpty then
        constraints := constraints.push prod
  return {
    name := pieceName
    rows := len.toUInt64
    logHeight := log
    columns := cols
    constraints := constraints
    flushes := flushes
  }

/-- Finish building all tables (kind pieces + `extra` tables) with fixed row targets. -/
def finishPadded (extra : Array Ir.Table) (targets : Array (Kind × Nat))
    (circuitName : String) : BuildM (Ir.Circuit × Array (Kind × Nat)) := do
  let counts ← padAndResolve targets
  let s ← get
  let mut tables : Array Ir.Table := #[]
  for k in [:s.kinds.size] do
    let rc := s.recs[k]!
    if rc.rows == 0 then
      continue
    let kind := s.kinds[k]!
    let parts := pieces rc.rows
    for i in [:parts.size] do
      let (start, len, log) := parts[i]!
      let name := if parts.size == 1 then kind.name else s!"{kind.name} {i}"
      tables := tables.push (buildKindPieceTable kind k rc name start len log s.wire s.shared.keccak)
  for t in extra do
    tables := tables.push t
  let circuit : Ir.Circuit := {
    name := circuitName
    publicChannel := s.shared.publicId
    keccakChannels := s.shared.keccak
    keccakRows := s.keccakCalls.toUInt64
    tables := tables
  }
  return (circuit, counts)

end LeanCircuit.Recursion.Builder
