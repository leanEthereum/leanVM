import ProverAsm.Model.Bus.Balance.Model
import Fast.FieldCopy
import Fast.Copy

/-!
# The bus balance on concrete inputs

`proveBalance` on the layout of a small run (`buildLayout`, less the `KECCAK` table's blocks), its blocks and owners as `layout_of`
and `block_owners` build them, its leaves the specification's, against `busFast`: both run against
one fixed challenge stream, and their messages agree. The claims the model returns are the
framework's five, at the GKR point's low coordinates.
-/

fast_copy_modules_complete Spec.Prover ProverAsm.Model.Bus.Balance

namespace ProverAsm.Model.Bus.Balance.Check

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

/-- The messages of a script answered by the challenges `ch i, ch (i + 1), …`, and its result. -/
def run {α : Type} (ch : Nat → E) : Nat → Script α → List E × Option α
  | _, .ret a => ([], some a)
  | i, .send x k => let r := run ch i k; (x :: r.1, r.2)
  | i, .sample k => run ch (i + 1) (k (ch i))
  | _, _ => ([], none)

def ch (i : Nat) : E := E.ofLimbs (K.ofBits (i * 0x9e3779b97f4a7c15 + 3)) (K.ofBits (i + 7)) (K.ofBits (i ^ 3))

def logMem : Nat := 4
def logBc : Nat := 2

/-- A stacked bytecode of `2^logBc` instructions, its first three slots zero. -/
def bytecode : List K :=
  (List.range (2 ^ logBc * 2 ^ busBits)).map fun i ↦
    if i < 3 * 2 ^ logBc then 0 else K.ofBits (i * 31 + 1)

/-- The layout of a small run, less the `KECCAK` table's blocks, which its floor of `2^9` rows makes
the largest. -/
def layout? : Option Layout :=
  (buildLayout bytecode logMem [5, 3, 2, 1, 4, 7]).map fun l ↦
    let small := List.filter fun (b : BusBlock) ↦ b.owner != opKeccak
    { l with push := small l.push, pull := small l.pull, count := small l.count }

/-- Every global column, `2^logMem` words, but the bytecode's final counts, `2^logBc`. -/
def cols (width : Nat) : Array (Array K) :=
  Array.ofFn (n := width) fun c ↦
    Array.ofFn (n := if c.1 = bytecodeFinalCounters then 2 ^ logBc else 2 ^ logMem) fun x ↦
      K.ofBits (c.1 * 0x1000193 + x.1 * 0x9e37 + 1)

def width : Nat := globalColumnBases.getLast?.getD 0 + tableWidths.getLast?.getD 0

def model (layout : Layout) : Script BusProof :=
  proveBalance (frameworkPush layout.logMemory layout.logBytecode ++ layout.push.map tableBlock)
    (frameworkPull layout.logMemory layout.logBytecode ++ layout.pull.map tableBlock)
    (layout.count.map tableBlock) (cols width) layout.bytecode.toArray
    [ownersOf 3 layout.push, ownersOf 3 layout.pull, ownersOf 0 layout.count] tableSpans
    (specLeaves layout (cols width))

def runs : Option ((List E × Option BusProof) × (List E × Option Unit)) :=
  layout?.map fun layout ↦ (run ch 0 (model layout), run ch 0 (busFast layout (cols width)))

-- The messages agree, and the claims are the memory's three limbs and its final counts at
-- `ζ[..logMem]` and the bytecode's final counts at `ζ[..logBc]`, each its column's extension there.
#guard match runs with
  | some ((m, some p), (s, some ())) =>
    m == s && m.length > 20 &&
      p.claims.map (·.column) == [memory0, memory1, memory2, memoryFinalCounters,
        bytecodeFinalCounters] &&
      p.claims.all fun c ↦ c.value == mleK ((cols width).getD c.column #[]) c.point &&
        c.point == p.point.take (if c.column = bytecodeFinalCounters then logBc else logMem)
  | _ => false

end ProverAsm.Model.Bus.Balance.Check
