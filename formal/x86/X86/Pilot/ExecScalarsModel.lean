module

public import X86.Pilot.GPowMap
public import X86.Pilot.LanesOfCells
public import X86.Model.Keccak

/-!
# `cpu::execute::execute_scalars`: the model

The executor (`crates/stable_prover/lean_vm_core/src/cpu/execute.rs`) as the binary runs it, word by word, shaped as
the Rust and as `formal/`'s `Statement/Prover/Execute.lean` (`Exec.St`, `Exec.step`, `Exec.loop`), which the bridge
equates with this model (obligation 8). The memory `MemW` is the Rust's `Mem` decoded (`ExecScalarsDec.memOf`): a
cell's word, access count and state (`0` unwritten, `1` linked, `2` written), `used`, `counts`, the links (`links`,
a `WordMap` as `GPowX.St`; `chains` and `edges`, `u32` pairs, as functions and lengths) and `unwritten_reads`; its
operations are the Rust's (`read`, `put` with its propagation over the chains, `link`, `bump_access_counts`). A
`put`'s propagation pops at most one cell per edge and walks each chain once, so `ned + 1` turns of each loop bound
it (`spread`, `walkChain`). The binary traps on a chain or edge index past its vector and loops on a cyclic chain; the
steps run `putS`, which stops there with `FaultW.panic` (`putO`: the propagation with those stops, as `none`), so a run
that succeeds never reaches them; likewise `linkS` where `link`'s indices leave their vectors or its `u32`s would wrap.

What other contracts model enters as a semantics `Sem`: the `GPow` (its decoded state `G`, `GPow::new`, `pow`,
`grow_to`, `note`, `log_below`), `field::g_pow`, the inline `K` product, `crate::mul`, `F128::inv`, `apply_hint` (one
hint at its `RHint`'s address). The instantiation names those contracts' models (`GPowExtDefs`, `LogBelowDefs`,
`FieldMul`, `F128Inv`, `ApplyHintSpec`). The `KECCAK` arm (`keccakW`) is concrete: `lanes_of_cells`' table
(`LanesOfCells.laneSrc`), Keccak-f[1600] (`keccakF1600`), `cells_of_state` over the same table.

`loopW` is the Rust's loop with the step budget as fuel (`MAX_STEPS - steps`); `iter` one turn: the hints at `pc`
(`hintsW`), `grow_to(max(pc + 2, fp))`, then `stepW` (`step`: the bytecode count, the opcode's arm, the row).
-/

namespace X86.Pilot.ExecScalarsModel

open X86.Pilot.GetOrInsert X86.Pilot.GPowX

@[expose] public section

/-- A word (`F128`): its limbs `c0`, `c1`. -/
abbrev W2 := BitVec 64 × BitVec 64

/-- `MAX_CELLS`. -/
def maxCells : Nat := 2 ^ 28
/-- `MAX_STEPS`: `2^30 / 7`. -/
def maxSteps : Nat := 153391689
/-- `NO_EDGE`. -/
def noEdge : Nat := 2 ^ 32 - 1

/-- `f` with `i ↦ x`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

/-- A cell (`Cell`): its word, its access count, its state. -/
structure CellW where
  w : W2
  count : Nat
  st : Nat

/-- `Cell::UNWRITTEN`. -/
def CellW.unw : CellW := ⟨(0, 0), 0, 0⟩

/-- The executor's memory (`Mem`). -/
structure MemW where
  cell : Nat → CellW
  used : Nat
  counts : Nat
  links : St
  chains : Nat → Nat × Nat
  nch : Nat
  edges : Nat → Nat × Nat
  ned : Nat
  unread : List Nat

/-- A fault (`Fault`), `what` as the index of its message among the binary's. -/
inductive FaultW where
  | conflict (cell : Nat) (had new : W2)
  | wildPointer (v : W2)
  | notInK (what : Nat) (v : W2)
  | notAGPower (what : Nat) (v : BitVec 64)
  | backSolve
  | witness
  | outOfMemory
  | haltOutsideMain (fp : Nat)
  | stepLimit
  /-- Not a `Fault`: an index out of range or a propagation that does not end, where the binary traps or loops; the
  model's bound on the unwritten reads (`MemW.readS`). -/
  | panic

/-- `WordMap::get`: none on an empty table. -/
def mget (s : St) (key : BitVec 64) : Option Nat :=
  if s.2.1 = 0 then none else
    match s.1 (slotT s.1 s.2.1 key) with
    | some (_, v) => some v.toNat
    | none => none

/-- `WordMap::get_or_insert(key, v)`: the value and the map after. -/
def mgoi (s : St) (key : BitVec 64) (v : Nat) : Nat × St :=
  ((valOut s.1 s.2.1 s.2.2 key (BitVec.ofNat 64 v)).toNat, stepM s key (BitVec.ofNat 64 v))

namespace MemW

/-- `Mem::ensure` (the pages are below the model). -/
def ensure (m : MemW) (c : Nat) : MemW := { m with used := max m.used (c + 1) }

def setCell (m : MemW) (c : Nat) (x : CellW) : MemW := { m with cell := upd m.cell c x }

/-- `Mem::written`. -/
def written (m : MemW) (c : Nat) : Bool := (m.cell c).st == 2

/-- `Mem::get`. -/
def get (m : MemW) (c : Nat) : W2 := (m.cell c).w

/-- `Mem::read`: an unwritten cell reads its word, is marked written and recorded. -/
def read (m : MemW) (c : Nat) : W2 × MemW :=
  let m := m.ensure c
  let x := m.cell c
  if x.st = 2 then (x.w, m) else (x.w, { m.setCell c { x with st := 2 } with unread := m.unread ++ [c] })

/-- `read` within the model's bound on the unwritten reads, `2^32` (so `Mem::read`'s growth stays within its layout
bound); past it `panic`. An honest run records a cell at most once. -/
def readS (m : MemW) (c : Nat) : Except FaultW (W2 × MemW) :=
  if m.unread.length < 2 ^ 32 then .ok (m.read c) else .error .panic

/-- `Mem::store`: whether the cell was linked. -/
def store (m : MemW) (c : Nat) (v : W2) : Except FaultW (Bool × MemW) :=
  let m := m.ensure c
  let x := m.cell c
  if x.st = 2 ∧ x.w ≠ v then .error (.conflict c x.w v)
  else .ok (decide (x.st = 1), m.setCell c { x with w := v, st := 2 })

/-- A chain from edge `e`: `store` each edge's cell, the linked ones pushed on `todo`. -/
def walkChain (v : W2) : Nat → Nat → List Nat → MemW → Except FaultW (List Nat × MemW)
  | 0, _, todo, m => .ok (todo, m)
  | f + 1, e, todo, m => do
    if e = noEdge then return (todo, m)
    let (p, nx) := m.edges e
    let (lk, m) ← m.store p v
    walkChain v f nx (if lk then p :: todo else todo) m

/-- `put`'s propagation: pop a cell, empty its chain, walk it. -/
def spread (v : W2) : Nat → List Nat → MemW → Except FaultW MemW
  | 0, _, m => .ok m
  | _ + 1, [], m => .ok m
  | f + 1, c :: todo, m =>
    match mget m.links (BitVec.ofNat 64 c) with
    | none => spread v f todo m
    | some i => do
      let e := (m.chains i).1
      let m := { m with chains := upd m.chains i (noEdge, noEdge) }
      let (todo, m) ← walkChain v (m.ned + 1) e todo m
      spread v f todo m

/-- `Mem::put`: write once, carried to every linked cell. -/
def put (m : MemW) (c : Nat) (v : W2) : Except FaultW MemW := do
  let (lk, m) ← m.store c v
  if lk then spread v (m.ned + 1) [c] m else return m

/-- `walkChain` with the binary's stops: `none` on an edge past `ned`, or the fuel spent before the chain's end. -/
def walkO (v : W2) : Nat → Nat → List Nat → MemW → Option (Except FaultW (List Nat × MemW))
  | f, e, todo, m =>
    if e = noEdge then some (.ok (todo, m)) else
    match f with
    | 0 => none
    | f + 1 =>
      if m.ned ≤ e then none else
      match m.store (m.edges e).1 v with
      | .error x => some (.error x)
      | .ok (lk, m') => walkO v f (m.edges e).2 (if lk then (m.edges e).1 :: todo else todo) m'

/-- `spread` with the binary's stops: `none` on a chain index past `nch`, or the fuel spent with cells left. -/
def spreadO (v : W2) : Nat → List Nat → MemW → Option (Except FaultW MemW)
  | _, [], m => some (.ok m)
  | 0, _ :: _, _ => none
  | f + 1, c :: todo, m =>
    match mget m.links (BitVec.ofNat 64 c) with
    | none => spreadO v f todo m
    | some i =>
      if m.nch ≤ i then none else
      match walkO v (m.ned + 1) (m.chains i).1 todo { m with chains := upd m.chains i (noEdge, noEdge) } with
      | none => none
      | some (.error x) => some (.error x)
      | some (.ok (todo', m')) => spreadO v f todo' m'

/-- `put` with the binary's stops. -/
def putO (m : MemW) (c : Nat) (v : W2) : Option (Except FaultW MemW) :=
  match m.store c v with
  | .error x => some (.error x)
  | .ok (lk, m') => if lk then spreadO v (m'.ned + 1) [c] m' else some (.ok m')

/-- **`Mem::put` as the steps run it**: `put`, or `panic` where the binary traps or loops. -/
def putS (m : MemW) (c : Nat) (v : W2) : Except FaultW MemW := (putO m c v).getD (.error .panic)

/-- One direction of `Mem::link`: `x`'s chain gets an edge to `y`. -/
def link1 (m : MemW) (x y : Nat) : MemW :=
  let m := m.ensure x
  let cx := m.cell x
  let m := if cx.st = 0 then m.setCell x { cx with st := 1 } else m
  let n := m.nch
  let (i, links) := mgoi m.links (BitVec.ofNat 64 x) n
  let m := { m with links }
  let m := if i = n then { m with chains := upd m.chains n (noEdge, noEdge), nch := n + 1 } else m
  let e := m.ned
  let m := { m with edges := upd m.edges e (y, noEdge), ned := e + 1 }
  let ch := m.chains i
  let m := if ch.2 = noEdge then { m with chains := upd m.chains i (e, ch.2) }
    else { m with edges := upd m.edges ch.2 ((m.edges ch.2).1, e) }
  { m with chains := upd m.chains i ((m.chains i).1, e) }

/-- `Mem::link`. -/
def link (m : MemW) (a b : Nat) : MemW := (m.link1 a b).link1 b a

/-- Where `link1` runs as the binary does: the lengths `u32`s with room for one more, the links' length within
`get_or_insert`'s bound and zero while the map has no slots, the chain index at most the chains' length and its last
edge below the edges'. -/
def link1Ok (m : MemW) (x : Nat) : Prop :=
  m.nch + 1 < 2 ^ 32 ∧ m.ned + 1 < 2 ^ 32 ∧ m.links.2.2 < 2 ^ 37 ∧ (m.links.2.1 = 0 → m.links.2.2 = 0) ∧
    let i := (mgoi m.links (BitVec.ofNat 64 x) m.nch).1
    i ≤ m.nch ∧ (i < m.nch → (m.chains i).2 = noEdge ∨ (m.chains i).2 < m.ned)

instance (m : MemW) (x : Nat) : Decidable (m.link1Ok x) := by unfold link1Ok; infer_instance

/-- **`Mem::link` as the steps run it**: `link`, or `panic` where the binary traps or its `u32`s would wrap. -/
def linkS (m : MemW) (a b : Nat) : Except FaultW MemW :=
  if m.link1Ok a ∧ (m.link1 a b).link1Ok b then .ok (m.link a b) else .error .panic

/-- `Mem::bump_access_counts`: each cell's count before its bump, in order. The counts are `u32`s and wrap as the
binary's do (an honest run stays far below `2^32`). -/
def bump : List Nat → MemW → List Nat × MemW
  | [], m => ([], m)
  | c :: cs, m =>
    let m := m.ensure c
    let x := m.cell c
    let m := { m.setCell c { x with count := (x.count + 1) % 2 ^ 32 } with
      counts := max m.counts ((x.count + 1) % 2 ^ 32) }
    let (r, m) := bump cs m
    (x.count :: r, m)

/-- `Mem::default`. -/
def empty : MemW := ⟨fun _ => .unw, 0, 0, (fun _ => none, 0, 0), fun _ => (0, 0), 0, fun _ => (0, 0), 0, []⟩

end MemW

/-- What the hints keep (`Advice`): the next free cell and each stream's next entry. -/
structure AdvW where
  nextFree : Nat
  next : Nat → Nat

/-- The trace (`Trace`): each table's rows as `u32`s, the bytecode counts. -/
structure TrW where
  rows : Nat → List Nat
  bc : Nat → Nat

/-- A `KECCAK` (`KeccakOp`): its eight offset operands in the order of their bytecode slots, its layout flags' bytes
(`in_odd`, `out_odd`) and its output cells' byte (`OutCells`). -/
structure KOp where
  off : Nat → Nat
  inOdd : Nat
  outOdd : Nat
  oc : Nat

namespace KOp

/-- `KECCAK_CELLS[c]`: the operand cell `c` follows and how far. -/
def cellOp (c : Nat) : Nat × Nat :=
  if c < 4 then (c, 0) else if c < 8 then (4, c - 4) else if c = 8 then (5, 0) else if c < 13 then (6, c - 9)
  else (7, c - 13)

/-- `OutCells::cells`. -/
def outN (k : KOp) : Nat := if k.oc = 0 then 1 else if k.oc = 1 then 2 else 13

/-- The cells accessed: the thirteen read, then the outputs written. -/
def written (k : KOp) : Nat := 13 + k.outN

/-- Cell `c` at frame `fp`. -/
def cell (k : KOp) (fp c : Nat) : Nat := fp + k.off (cellOp c).1 + (cellOp c).2

/-- `cell_at(cell_at(fp, offset)?, step)?` succeeds. -/
def cellOk (k : KOp) (fp c : Nat) : Prop := fp + k.off (cellOp c).1 < maxCells ∧ k.cell fp c < maxCells

instance (k : KOp) (fp c : Nat) : Decidable (k.cellOk fp c) := by unfold cellOk; infer_instance

/-- The cells accessed, in flush order. -/
def cells (k : KOp) (fp : Nat) : List Nat := (List.range k.written).map (k.cell fp)

end KOp

/-- Reads in order: the words and the memory after. -/
def readsW : List Nat → MemW → List W2 × MemW
  | [], m => ([], m)
  | c :: cs, m =>
    let (v, m) := m.read c
    let (vs, m) := readsW cs m
    (v :: vs, m)

/-- Each read within the model's bound on the unwritten reads (`MemW.readS`). -/
def readsOk : List Nat → MemW → Bool
  | [], _ => true
  | c :: cs, m => decide (m.unread.length < 2 ^ 32) && readsOk cs (m.read c).2

/-- `put`s in order. -/
def putsW : List (Nat × W2) → MemW → Except FaultW MemW
  | [], m => .ok m
  | p :: ps, m => do putsW ps (← m.putS p.1 p.2)

/-- Lane `l` of the cells' words in a layout (`lanes_of_cells`): the limb the layout places it in, else zero. -/
def laneOf (odd : Bool) (vs : List W2) (l : Nat) : BitVec 64 :=
  match LanesOfCells.laneSrc odd l with
  | some o => if o % 16 = 0 then (vs.getD (o / 16) (0, 0)).1 else (vs.getD (o / 16) (0, 0)).2
  | none => 0

/-- The state the cells' words hold in a layout. -/
def stateOf (odd : Bool) (vs : List W2) : X86.Model.Keccak.KeccakState :=
  Vector.ofFn fun l => UInt64.ofBitVec (laneOf odd vs l)

/-- `cells_of_state`: the thirteen cells holding the lanes in a layout, a free limb zero. -/
def cellsOfSt (s : X86.Model.Keccak.KeccakState) (odd : Bool) : List W2 :=
  (LanesOfCells.cellLanes odd).map fun p =>
    ((p.1.map fun l => (X86.Model.Keccak.lane s l).toBitVec).getD 0,
      (p.2.map fun l => (X86.Model.Keccak.lane s l).toBitVec).getD 0)

/-- **The `KECCAK` arm**: the cells' addresses (`OutOfMemory` past `MAX_CELLS`), the thirteen reads, Keccak-f of
their lanes, the outputs `put`, the counts bumped; the row's 26 counts, those past the cells accessed zero. -/
def keccakW (k : KOp) (fp : Nat) (m : MemW) : Except FaultW (List Nat × MemW) :=
  if ∀ c < k.written, k.cellOk fp c then
    if readsOk ((k.cells fp).take 13) m then
      let (vs, m) := readsW ((k.cells fp).take 13) m
      let out := cellsOfSt (X86.Model.Keccak.keccakF1600 (stateOf (k.inOdd == 1) vs)) (k.outOdd == 1)
      do
        let m ← putsW (((k.cells fp).drop 13).zip out) m
        let (r, m) := MemW.bump (k.cells fp) m
        return (r ++ List.replicate (26 - k.written) 0, m)
    else .error .panic
  else .error .outOfMemory

/-- An instruction (`Op`), its fields as the binary reads them. -/
inductive OpW where
  | xor (a b c : Nat)
  | mul (a b c : Nat)
  | set (o : Nat) (k : W2)
  | deref (o1 o2 o3 mode : Nat)
  | jump (c d f : Nat)
  | keccak (k : KOp)

/-- The program as the loop reads it: its length, its instructions, each `pc`'s hints (their addresses), `main`'s
frame. -/
structure Ctx where
  nops : Nat
  op : Nat → OpW
  hints : Nat → List (BitVec 64)
  mainFrame : Nat

/-- The semantics other contracts model (see the module doc). -/
structure Sem where
  G : Type
  gnew : Nat → G
  pow : G → Nat → BitVec 64
  grow : G → Nat → G
  note : G → Nat → G
  logBelow : G → BitVec 64 → Nat → Option Nat × G
  gpow : Nat → BitVec 64
  mulK : BitVec 64 → BitVec 64 → BitVec 64
  mulE : W2 → W2 → W2
  invE : W2 → W2
  hint : BitVec 64 → Nat → MemW → G → AdvW → Except FaultW (MemW × G × AdvW)

/-- The state between two turns of the loop. -/
structure StW (G : Type) where
  mem : MemW
  g : G
  adv : AdvW
  tr : TrW
  pc : Nat
  fp : Nat
  steps : Nat

/-- `cell_at`. -/
def cellAt (b o : Nat) : Except FaultW Nat := if b + o < maxCells then .ok (b + o) else .error .outOfMemory

/-- `as_base`: the low limb of a `K`-valued word. -/
def inK (v : W2) : Option (BitVec 64) := if v.2 = 0 then some v.1 else none

/-- A `K` element as a word. -/
def wOfK (x : BitVec 64) : W2 := (x, 0)

variable (S : Sem)

/-- A `DEREF`'s cell when the pointer's log is out of range: the product's log, or `WildPointer`. -/
def derefSlow (g : S.G) (pa : BitVec 64) (o2 : Nat) (p : W2) : Except FaultW (Nat × S.G) :=
  match S.logBelow g (S.mulK pa (S.gpow o2)) maxCells with
  | (some c, g) => .ok (c, g)
  | (none, _) => .error (.wildPointer p)

/-- A `DEREF`'s cell `a2` through the pointer `pa` at offset `o2`. -/
def derefAddr (g : S.G) (pa : BitVec 64) (o2 : Nat) (p : W2) : Except FaultW (Nat × S.G) :=
  match S.logBelow g pa maxCells with
  | (some b, g) => if b + o2 < maxCells then .ok (b + o2, g) else derefSlow S g pa o2 p
  | (none, g) => derefSlow S g pa o2 p

/-- A `DEREF`'s write by its mode (`Cell` 0, `Pc` 1, `Fp` 2), dispatched as the binary does (a byte past the enum's
reads as `Cell`). -/
def derefMode (pc fp a2 a3 mode : Nat) (m : MemW) (g : S.G) : Except FaultW (MemW × S.G) :=
  if mode = 2 then
    let g := S.note g fp
    (·, g) <$> m.putS a2 (wOfK (S.pow g fp))
  else if mode = 1 then
    let g := S.note g (pc + 2)
    (·, g) <$> m.putS a2 (wOfK (S.pow g (pc + 2)))
  else
    if m.written a2 then (·, g) <$> m.putS a3 (m.get a2)
    else if m.written a3 then (·, g) <$> m.putS a2 (m.get a3)
    else (·, g) <$> m.linkS a2 a3

/-- The result of an opcode's arm: its table, its row's access counts, the memory and `GPow` after, the next
`(pc, fp)`. -/
abbrev ArmR := Nat × List Nat × MemW × S.G × Nat × Nat

/-- A `MUL`'s back-solve: with its result written and exactly one operand, the other is `c / known`. -/
def backSolve (ca cb cc : Nat) (m : MemW) : Except FaultW MemW :=
  if m.written cc && (m.written ca != m.written cb) then
    let ha := m.written ca
    let known := m.get (if ha then ca else cb)
    if known = (0, 0) then .error .backSolve
    else m.putS (if ha then cb else ca) (S.mulE (m.get cc) (S.invE known))
  else .ok m

/-- An opcode's arm (`step`'s `match op`). -/
def opStep (C : Ctx) (pc fp : Nat) (m : MemW) (g : S.G) : OpW → Except FaultW (ArmR S)
  | .xor a b c => do
    let ca ← cellAt fp a
    let cb ← cellAt fp b
    let cc ← cellAt fp c
    let (va, m) ← m.readS ca
    let (vb, m) ← m.readS cb
    let m ← m.putS cc (va.1 ^^^ vb.1, va.2 ^^^ vb.2)
    let (r, m) := MemW.bump [ca, cb, cc] m
    return (0, r, m, g, pc + 1, fp)
  | .mul a b c => do
    let ca ← cellAt fp a
    let cb ← cellAt fp b
    let cc ← cellAt fp c
    let m ← backSolve S ca cb cc m
    let (va, m) ← m.readS ca
    let (vb, m) ← m.readS cb
    let m ← m.putS cc (S.mulE va vb)
    let (r, m) := MemW.bump [ca, cb, cc] m
    return (1, r, m, g, pc + 1, fp)
  | .set o k => do
    let c ← cellAt fp o
    let m ← m.putS c k
    let (r, m) := MemW.bump [c] m
    return (2, r, m, g, pc + 1, fp)
  | .deref o1 o2 o3 mode => do
    let a1 ← cellAt fp o1
    let (p, m) ← m.readS a1
    let some pa := inK p | throw (.wildPointer p)
    let (a2, g) ← derefAddr S g pa o2 p
    let a3 ← cellAt fp o3
    let (m, g) ← derefMode S pc fp a2 a3 mode m g
    let (r, m) := MemW.bump [a1, a2, a3] m
    return (3, r, m, g, pc + 1, fp)
  | .jump oc od ofs => do
    let ac ← cellAt fp oc
    let ad ← cellAt fp od
    let af ← cellAt fp ofs
    let (vc, m) ← m.readS ac
    let some c := inK vc | throw (.notInK 0 vc)
    let (vd, m) ← m.readS ad
    let some d := inK vd | throw (.notInK 1 vd)
    let (vf, m) ← m.readS af
    let some f := inK vf | throw (.notInK 2 vf)
    let (r, m) := MemW.bump [ac, ad, af] m
    if c = 0 then return (4, r, m, g, pc + 1, fp)
    let (lp, g) := S.logBelow g d C.nops
    let some npc := lp | throw (.notAGPower 1 d)
    let (lf, g) := S.logBelow g f maxCells
    let some nfp := lf | throw (.notAGPower 2 f)
    return (4, r, m, g, npc, nfp)
  | .keccak k => do
    let (r, m) ← keccakW k fp m
    return (5, r, m, g, pc + 1, fp)

/-- `step`: the bytecode count, the arm, the row `[pc, fp, counts.., bytecode_read]` appended to its table. -/
def stepW (C : Ctx) (s : StW S.G) : Except FaultW (StW S.G) := do
  let br := s.tr.bc s.pc
  let bc := upd s.tr.bc s.pc (br + 1)
  let (t, r, m, g, pc', fp') ← opStep S C s.pc s.fp s.mem s.g (C.op s.pc)
  let row := [s.pc, s.fp] ++ r ++ [br]
  return { s with mem := m, g, tr := ⟨upd s.tr.rows t (s.tr.rows t ++ row), bc⟩, pc := pc', fp := fp' }

/-- `apply_hints`. -/
def hintsW (fp : Nat) : List (BitVec 64) → MemW → S.G → AdvW → Except FaultW (MemW × S.G × AdvW)
  | [], m, g, a => .ok (m, g, a)
  | h :: hs, m, g, a => do
    let (m, g, a) ← S.hint h fp m g a
    hintsW fp hs m g a

/-- One turn: the hints at `pc`, `grow_to(max(pc + 2, fp))`, the step; a fault at `pc`. -/
def iter (C : Ctx) (s : StW S.G) : Except (Nat × FaultW) (StW S.G) := do
  let (m, g, a) ← (hintsW S s.fp (C.hints s.pc) s.mem s.g s.adv).mapError (s.pc, ·)
  let s' ← (stepW S C { s with mem := m, g := S.grow g (max (s.pc + 2) s.fp), adv := a }).mapError (s.pc, ·)
  return { s' with steps := s.steps + 1 }

/-- Whether the machine halts: `pc` the last slot, `fp = 0`. -/
def halts (C : Ctx) (s : StW S.G) : Prop := s.pc = C.nops - 1 ∧ s.fp = 0

instance (C : Ctx) (s : StW S.G) : Decidable (halts S C s) := by unfold halts; infer_instance

/-- The loop, `n` more turns at most. -/
def loopW (C : Ctx) : Nat → StW S.G → Except (Nat × FaultW) (StW S.G)
  | n, s =>
    if halts S C s then .ok s
    else if C.nops - 1 < s.pc then .error (C.nops - 1, .haltOutsideMain s.fp)
    else match n with
      | 0 => .error (s.pc, .stepLimit)
      | n + 1 => do loopW C n (← iter S C s)

/-- The state the loop starts from: the public input in cells 0 and 1, `GPow::new(max(B + 2, main_frame))`. A main
frame of `MAX_CELLS` cells or more is `OutOfMemory` at `pc` 0; an empty program panics (the hints table's index at the
first step). -/
def initW (C : Ctx) (pi : W2 × W2) : Except (Nat × FaultW) (StW S.G) :=
  if maxCells ≤ C.mainFrame then .error (0, .outOfMemory) else if C.nops = 0 then .error (0, .panic) else do
  let m := MemW.empty.ensure (max C.mainFrame 2 - 1)
  let m ← (m.putS 0 pi.1).mapError (0, ·)
  let m ← (m.putS 1 pi.2).mapError (0, ·)
  return ⟨m, S.gnew (max (C.nops + 2) C.mainFrame), ⟨C.mainFrame, fun _ => 0⟩, ⟨fun _ => [], fun _ => 0⟩,
    0, 0, 0⟩

/-- **The run** (`execute_scalars`, past its two entry checks): the final state. -/
def runW (C : Ctx) (pi : W2 × W2) : Except (Nat × FaultW) (StW S.G) := do
  loopW S C maxSteps (← initW S C pi)

/-- The largest of the first `n` bytecode counts. -/
def maxBc (bc : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxBc bc n) (bc n)

/-- `Trace::counts` at the end: one more than every access count reached. -/
def countsOf (C : Ctx) (s : StW S.G) : Nat := max (maxBc s.tr.bc C.nops) s.mem.counts + 1

/-- The loop with more fuel: a run that ends ends the same. -/
theorem loopW_succ (C : Ctx) (n : Nat) (s : StW S.G) (h : ¬halts S C s) (h' : ¬C.nops - 1 < s.pc) :
    loopW S C (n + 1) s = (do loopW S C n (← iter S C s)) := by
  rw [loopW]
  simp only [h, h', ↓reduceIte]

end

end X86.Pilot.ExecScalarsModel
