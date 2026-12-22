module

public import Spec.Prover.Prove
public import ProverAsm.Script.Basic

/-!
# The orchestration of the prover, as the Rust runs it

A model of `lean_vm_core`'s orchestration: `cpu::prove` (`prove`), `cpu::prove_execution`
(`proveExecution`, its transcript part `proveScript`) and the helpers of `cpu/mod.rs`
(`announce_public`, `block_owners`, `bus_wiring`, `table_spans`, `table_inputs`,
`keccak_output_claim`, `finish_claims`, `bind_pi_claim`, `slot_claims`), `pcs.rs` (`commit`,
`open`), `keccak.rs` (`Reduction::prove`, `Blocks::place`, `shape`) and `prover.rs`
(`BaseProver::prove`).

The prover's transcript (`fiat_shamir_prover::ProverState`) is the monad: each `add_scalar` is a
`Script.send`, each `sample` a `Script.sample`, `add_root` a `Script.commit` of the committed
matrix, and the openings `Script.query`. `runScript` runs a script against the verifier's program
from the seed `ProverState::new` takes; the bytes `into_proof` returns are its result.

The stages the orchestration calls are abstract (`Callees`): the executor, the witness build, the
WHIR commitment and its out-of-domain sample, the bus GKR, the table sumcheck, the Keccak
reduction and the stacked opening. Their contracts against the specification's phases are
`ProverAsm.Model.Orch.Equiv`'s. The Rust's types that only those stages read (the program, the
memory, the trace, a bus block, the Keccak witness) are abstract too (`Types`); every type the
orchestration builds or reads is a structure here, field for field.

The model elides what the Rust only checks: the `assert!`s and `expect`s of `pcs::commit`,
`pcs::open` and `Blocks::place`, which a valid run never fails; `tracing`'s spans; and the
`drop`s, which free memory only.
-/

namespace ProverAsm.Model.Orch

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

@[expose] public section

/-! ## The Rust's types -/

/-- The Rust types the orchestration passes on without reading them. -/
structure Types where
  /-- `isa::Program`. -/
  Program : Type
  /-- The hint streams `cpu::prove` takes: `&[(String, Vec<Vec<F192>>)]`. -/
  Hints : Type
  /-- `cpu::ExecError`. -/
  ExecError : Type
  /-- `cpu::Memory`. -/
  Memory : Type
  /-- `cpu::Trace`. -/
  Trace : Type
  /-- `leaf::Block`, a bus block. -/
  Block : Type
  /-- `keccak_gkr::Witness`, every round's state of every step. -/
  KeccakWitness : Type

variable (T : Types)

/-- `cpu::Execution`: a run. -/
structure Execution where
  mem : T.Memory
  /-- The instructions the run executed. -/
  cycles : Nat
  /-- The cells the run touched. -/
  memUsed : Nat
  /-- The cells read before anything wrote them. -/
  unconstrainedReads : List Nat
  trace : T.Trace

/-- `cpu::ProveError`: why `prove` made no proof. -/
inductive ProveError where
  | invalidRate (logInvRate : Nat)
  | execution (e : T.ExecError)
  | unconstrainedReads (cells : List Nat)
  | witnessOutOfRange (logCommitted : Nat)
  | grindFailed

/-- `isa::Stats`: the run's statistics `prove` returns beside the proof. -/
structure Stats where
  cycles : Nat
  tableHeights : List Nat
  totalCommitted : Nat
  memoryUsed : Nat

/-- `witness::StackShape`: the stack's `2^mu` words and the lanes the prover commits. -/
structure StackShape where
  mu : Nat
  nLanes : Nat

/-- `cpu::Layout`: the bus blocks, every column's placement in the stack, the stack's shape, the
tables' log-heights `taus` and their rows. -/
structure Layout where
  push : List T.Block
  pull : List T.Block
  count : List T.Block
  placements : List (Option Placement)
  shape : StackShape
  taus : List Nat
  rows : List Nat

variable {T}

/-- `Layout::window`: the column's offset in the stack and its variables. -/
def Layout.window (l : Layout T) (col : Nat) : Nat × Nat :=
  let p := (l.placements.getD col none).getD default
  (p.index, p.variableCount)

/-- `keccak_gkr::Shape`: `log2` of the instances and the rounds between two committed states. -/
structure Shape where
  nLog : Nat
  depth : Nat

/-- **`keccak::shape`** (`Shape::new(n_steps, KECCAK_DEPTH)`): the steps rounded up to a block of
`2^keccakMinStepsLog`, then to a power of two. -/
def shape (nSteps : Nat) : Shape := ⟨max (LeanVM.log2Ceil nSteps) keccakMinStepsLog, keccakDepth⟩

/-- `keccak::Reduction`: what the Keccak reduction needs beside the committed column. -/
structure Reduction where
  shape : Shape
  steps : Nat

/-- `keccak::Blocks`: the lanes each `KECCAK` step read, in step order. -/
structure Blocks where
  lanes : List KeccakState

variable (T)

/-- `cpu::layout::Witness`: the stack `q`, the `KECCAK` virtual columns (output words, input
words), the layout, the memory's log-size and the Keccak reduction's data. -/
structure Witness where
  q : Array K
  virt : List (Array K) × List (Array K)
  layout : Layout T
  logMem : Nat
  keccakReduction : Reduction

/-- `leaf::ColumnClaim`: column `col`'s multilinear at `point` is `value`. -/
structure ColumnClaim where
  col : Nat
  point : List E
  value : E
  deriving Inhabited

/-- `leaf::BusForm`: a degree-2 form over a table's columns, its linear coefficients, its products
`(a, b, coefficient)` and its constant. -/
structure BusForm where
  coeffs : List E
  prods : List (Nat × Nat × E)
  constant : E
  deriving Inhabited

/-- `leaf::BusProof`: the framework blocks' column claims, the GKR point `ζ` and the tables'
forms, `forms[tree][table]`. -/
structure BusProof where
  claims : List ColumnClaim
  point : List E
  forms : List (List BusForm)

/-- `table_sumcheck::Claims`: a table's point and its columns' evaluations there. -/
structure TableClaims where
  chi : List E
  evals : List E
  deriving Inhabited

/-- `table_sumcheck::TableInput`: a table's log-height, its committed columns and its summand. -/
structure TableInput where
  tau : Nat
  cols : List (Array K)
  form : BusForm

/-- `keccak_gkr::OutputClaim`: the `KECCAK` table's point, the weights on the output's bits and
the claimed value, and the weights on the committed block. -/
structure OutputClaim where
  inst : List E
  weights : List E
  value : E
  blockWeights : Array E

/-- `keccak_gkr::Opening`: the committed block's `64` bit slices at `point`. -/
structure Opening where
  point : List E
  slices : List E

/-- `pcs::StackClaim::Point`: the stack's multilinear on the aligned block from `offset`, at
`lowPoint`, is `value`. -/
structure StackClaim where
  offset : Nat
  lowPoint : List E
  value : E

/-- `pcs::RingSwitchClaim`: a ring-switched claim on `q_keccak`, its point and its slices. -/
structure RingSwitchClaim where
  suffixPoint : List E
  sHatV : Option (List E)

/-- `pcs::RingSwitchOpen`: `q_keccak`'s offset in the stack and its ring-switched claims. -/
structure RingSwitchOpen where
  offset : Nat
  claims : List RingSwitchClaim

/-- `pcs::Committed`: the stack's log-size, the rate and the out-of-domain claim. The codeword
and the Merkle tree (`prover_data`) are the committed matrix's, which the run keeps
(`runFrom`'s trees). -/
structure Committed where
  mu : Nat
  logInvRate : Nat
  ood : StackClaim

/-- `fiat_shamir_prover::ProverState`: the duplex sponge, the proof's bytes so far and the
openings, in protocol order. -/
structure ProverState where
  fs : Sponge
  proof : Bytes
  openings : List Bytes

/-- `verifier::layout::KeccakColumn`: a `KECCAK` column with no block of its own, a column on a
slot of `q_keccak` or a virtual one. -/
inductive KeccakColumn where
  | slot (s : Nat)
  | virtual
  deriving DecidableEq

/-! ## The callees -/

/-- The functions the orchestration calls and does not own, each as its Rust signature reads,
a transcript argument a script. -/
structure Callees where
  /-- `log2_strict_usize(program.prog.len())`. -/
  logBytecode : T.Program → Nat
  /-- `log2_strict_usize(exec.mem.len())`. -/
  logMemLen : T.Memory → Nat
  /-- `Trace::row_counts`. -/
  rowCounts : T.Trace → List Nat
  /-- `execute::execute_with`: the run, and the lanes its `KECCAK` steps read. -/
  executeWith : T.Program → T.Hints → E × E → Except T.ExecError (Execution T) × Blocks
  /-- `layout::layout_of`. -/
  layoutOf : Nat → Nat → List Nat → Layout T
  /-- `cpu::build`, the witness. -/
  build : T.Program → Execution T → Layout T → Blocks → Witness T
  /-- `Witness::committed_size`. -/
  committedSize : Witness T → Nat
  /-- `Witness::columns`: every column, by global column number. -/
  columns : Witness T → List (Array K)
  /-- `whir::commit`'s codeword, as the matrix whose root `add_root` sends. -/
  whirCommit : Array K → Nat → Nat → Word
  /-- `pcs::ood::ood_sample`. -/
  oodSample : Array K → Nat → Script StackClaim
  /-- `leaf::prove_balance`. -/
  proveBalance : List T.Block → List T.Block → List T.Block → List (Array K) → T.Program →
    List (List (Option (Nat × Nat))) → List (Nat × Nat) → Script (BusProof)
  /-- `table_sumcheck::prove`. -/
  tableSumcheck : List TableInput → List E → Script (List TableClaims)
  /-- `verifier::keccak::input_weights`: the weights per slot of `q_keccak` and bit,
  `64·slot + z`. -/
  inputWeights : List E → Array E
  /-- `keccak_gkr::Witness::from_committed`. -/
  fromCommitted : Shape → Nat → Array K → T.KeccakWitness
  /-- `keccak_gkr::Witness::prove`. -/
  witnessProve : T.KeccakWitness → Array K → OutputClaim → Script Opening
  /-- `keccak_gkr::Witness::write_committed`: the committed states of the steps. -/
  writeCommitted : Shape → List KeccakState → Array K
  /-- `verifier::derive_config` and `stack_open::open_batch_mixed_whir_stacked` at the stack's
  log-size and the rate: the opening of the stack at the claims and the ring-switched claims. -/
  openBatch : Nat → Nat → Array K → List StackClaim → RingSwitchOpen → Script Unit
  /-- The message `ProveError`'s `Display` writes. -/
  errorString : ProveError T → String

variable {T} (C : Callees T)

/-! ## `pcs.rs` -/

/-- **`pcs::commit`**: commit the stack of `2^mu` words, its root sent (`add_root`), then take its
out-of-domain sample. -/
def commit (q : Array K) (shape : StackShape) (logInvRate : Nat) : Script Committed :=
  let mu := shape.mu
  (Script.commitS (C.whirCommit q mu logInvRate)).bind fun _ ↦
  (C.oodSample q mu).map fun ood ↦ ⟨mu, logInvRate, ood⟩

/-- **`pcs::open`**: open the stack at the point claims, the out-of-domain claim last, and the
ring-switched claims, in one stacked opening. -/
def pcsOpen (c : Committed) (q : Array K) (points : List StackClaim) (ring : RingSwitchOpen) :
    Script Unit :=
  C.openBatch c.mu c.logInvRate q (points ++ [c.ood]) ring

/-! ## `keccak.rs` -/

/-- **`Reduction::prove`**: the reduction's witness rebuilt from `q_keccak`, then its proof. -/
def Reduction.prove (r : Reduction) (qKeccak : Array K) (output : OutputClaim) : Script Opening :=
  C.witnessProve (C.fromCommitted r.shape r.steps qKeccak) qKeccak output

/-- **`Blocks::place`**: the committed states of the steps, and the reduction's data. -/
def Blocks.place (b : Blocks) (steps : Nat) : Array K × Reduction :=
  (C.writeCommitted (shape steps) b.lanes, ⟨shape steps, steps⟩)

/-- **`Opening::into_pcs_claims`**: the opening as a ring-switched claim on the block at
`offset`. -/
def Opening.intoPcsClaims (o : Opening) (offset : Nat) : RingSwitchOpen :=
  ⟨offset, [⟨o.point, some o.slices⟩]⟩

/-! ## `cpu/mod.rs` -/

/-- `F192::new(n as u64, 0, 0)`. -/
def scalarOfNat (n : Nat) : E := E.ofLimbs (K.ofBits n) 0 0

/-- **`announce_public`**: the memory's log-size, every table's rows and the rate, as scalars. -/
def announcePublic (logMem : Nat) (rows : List Nat) (logInvRate : Nat) : Script Unit :=
  (Script.sendE (scalarOfNat logMem)).bind fun _ ↦
  (Script.sendList (rows.map scalarOfNat)).bind fun _ ↦
  Script.sendE (scalarOfNat logInvRate)

/-- `verifier::layout::block_kappa_sources`: each bus block's source (`0` the boundary, `1` the
memory, `2 + t` table `t`) and its log-size offset, the push side's, then the pull side's, then
the count side's. -/
def blockKappaSources (logBytecode : Nat) : List (Nat × Nat) :=
  let front := [(0, 0), (1, 0), (0, logBytecode)]
  let push := front ++ tables.flatMap fun t ↦ List.replicate t.flushes.push.length (2 + t.opcode, 0)
  let pull := front ++ tables.flatMap fun t ↦ List.replicate t.flushes.pull.length (2 + t.opcode, 0)
  let count := tables.flatMap fun t ↦ List.replicate t.countColumns.length (2 + t.opcode, 0)
  push ++ pull ++ count

/-- The successive runs of `sides[s]` entries of `it`. -/
def takeRuns {α : Type} : List α → List Nat → List (List α)
  | _, [] => []
  | it, n :: ns => it.take n :: takeRuns (it.drop n) ns

/-- **`block_owners`**: per side, the table owning each block and its column base. -/
def blockOwners (logBytecode : Nat) (sides : List Nat) : List (List (Option (Nat × Nat))) :=
  let it := (blockKappaSources logBytecode).map fun (source, _) ↦
    if 2 ≤ source then some (source - 2, globalColumnBases.getD (source - 2) 0) else none
  takeRuns it sides

/-- **`table_spans`**: each table's column base and committed columns. -/
def tableSpans : List (Nat × Nat) := globalColumnBases.zip tableWidths

/-- **`bus_wiring`**: the block owners of the three sides, and the tables' spans. -/
def busWiring (logBytecode : Nat) (l : Layout T) :
    List (List (Option (Nat × Nat))) × List (Nat × Nat) :=
  (blockOwners logBytecode [l.push.length, l.pull.length, l.count.length], tableSpans)

/-- **`BusForm::scaled`**. -/
def BusForm.scaled (f : BusForm) (w : E) : BusForm :=
  ⟨f.coeffs.map (· * w), f.prods.map fun (a, b, c) ↦ (a, b, c * w), f.constant * w⟩

/-- **`BusForm::sum`**: the pointwise sum, the products listed together; `default` for no form,
where the Rust panics. -/
def BusForm.sum : List BusForm → BusForm
  | [] => default
  | f :: fs => fs.foldl (fun out g ↦
      ⟨List.zipWith (· + ·) out.coeffs g.coeffs, out.prods ++ g.prods, out.constant + g.constant⟩) f

/-- **`table_inputs`**: each table's log-height, its columns, and its forms of every tree, each
weighted by its power of `ξ`, summed. -/
def tableInputs (taus : List Nat) (bus : BusProof) (cols : List (Array K))
    (spans : List (Nat × Nat)) (xi : E) : List TableInput :=
  let pows := powers xi nTrees
  ((taus.zip spans).zipIdx).map fun ((tau, start, n), t) ↦
    ⟨tau, (cols.drop start).take n, BusForm.sum ((List.range nTrees).map fun s ↦
      ((bus.forms.getD s []).getD t default).scaled (pows.getD s 0))⟩

/-- **`keccak_column`**: a column on a slot of `q_keccak` (`qkeccak_slot`), a virtual one (an
output or input word of `KECCAK`), or `none`. -/
def keccakColumn (column : Nat) : Option KeccakColumn :=
  match keccakSlot column with
  | some s => some (.slot s)
  | none =>
    let base := globalColumnBases.getD opKeccak 0
    if base ≤ column ∧ keccakOut ≤ column - base ∧ column - base < keccakCnt then some .virtual
    else none

/-- `KeccakColumn::is_virtual` of `keccak_column`. -/
def isVirtualColumn (column : Nat) : Bool := keccakColumn column == some .virtual

/-- `primitives::multilinear::interp_k`: the line through `lo` and `hi` at `t`. -/
def interpK (lo hi : K) (t : E) : E := ofK lo + t * ofK (lo + hi)

/-- **`bind_pi_claim`**: the three memory limbs' claims at `(r, 0, …, 0)`, each the line
through that limb of the public input's two halves. -/
def bindPiClaim (r : E) (publicInput : E × E) (l : Layout T) : List ColumnClaim :=
  let (a, b) := publicInput
  let limbs := [(a.c0, b.c0), (a.c1, b.c1), (a.c2, b.c2)]
  let point := (List.replicate (l.window memory0).2 0).set 0 r
  [memory0, memory1, memory2].map fun col ↦
    let (x, y) := limbs.getD (col - memory0) (0, 0)
    ⟨col, point, interpK x y r⟩

/-- **`slot_claims`**: each claim on its block of the stack; a claim on a slot column on its slot
of `q_keccak`. -/
def slotClaim (l : Layout T) (c : ColumnClaim) : StackClaim :=
  match keccakColumn c.col with
  | some (.slot s) => ⟨(l.window qkeccak).1 + (s <<< c.point.length), c.point, c.value⟩
  | _ => ⟨(l.window c.col).1, c.point, c.value⟩

/-- **`slot_claims`**. -/
def slotClaims (l : Layout T) (claims : List ColumnClaim) : List StackClaim :=
  claims.map (slotClaim l)

/-- The table sumcheck's claims on the committed columns of every table, the virtual columns
left out: `finish_claims`' loop. -/
def tableColumnClaimsOf (tableClaims : List TableClaims) : List ColumnClaim :=
  (List.range tables.length).flatMap fun t ↦
    ((List.range (tableWidths.getD t 0)).filter fun c ↦
        !isVirtualColumn (globalColumnBases.getD t 0 + c)).map fun c ↦
      ⟨globalColumnBases.getD t 0 + c, (tableClaims.getD t default).chi,
        (tableClaims.getD t default).evals.getD c 0⟩

/-- **`finish_claims`**: the bus's claims, the tables' (less the virtual columns'), the public
input's, each on its block of the stack. -/
def finishClaims (l : Layout T) (busClaims : List ColumnClaim) (tableClaims : List TableClaims)
    (rPi : E) (publicInput : E × E) : List StackClaim :=
  slotClaims l (busClaims ++ tableColumnClaimsOf tableClaims ++ bindPiClaim rPi publicInput l)

/-- `keccak_output_claim` after its samples `zs`: the `eq` table of `zs` weighs the output words
and the input words of the `KECCAK` table's claims. -/
def outputClaimOf (zs : List E) (tableClaims : List TableClaims) : OutputClaim :=
  let claims := tableClaims.getD opKeccak default
  let weights := (eqTable zs).toList
  let out := weights.take keccakOutputWords
  let input := (weights.drop keccakInputBase).take keccakInputWords
  let outEvals := (claims.evals.drop keccakOut).take keccakOutputWords
  ⟨claims.chi, keccakOutputWeights out,
    (List.zipWith (· * ·) out outEvals).foldl (· + ·) 0, C.inputWeights input⟩

/-- **`keccak_output_claim`**: `KECCAK_WORD_BITS` challenges, then the claim. -/
def keccakOutputClaim (tableClaims : List TableClaims) : Script OutputClaim :=
  (Script.sampleN keccakWordBits).map fun zs ↦ outputClaimOf C zs tableClaims

/-- `q_keccak`, the stack's block from `q_keccak`'s offset: `&w.q[offset..][..1 << n_vars]`. -/
def qKeccakOf (w : Witness T) : Array K :=
  let (offset, nVars) := w.layout.window qkeccak
  w.q.extract offset (offset + 2 ^ nVars)

/-- **`prove_execution`'s transcript**, from the witness `w` on: the sizes announced, the stack
committed and its out-of-domain sample, the bus, `ξ` and the table sumcheck, the public input's
challenge, the `KECCAK` table's claims, the Keccak reduction, and the stacked opening of every
claim. -/
def proveScript (logBytecode : Nat) (program : T.Program) (w : Witness T) (publicInput : E × E)
    (logInvRate : Nat) : Script Unit :=
  let l := w.layout
  (announcePublic w.logMem l.rows logInvRate).bind fun _ ↦
  (commit C w.q l.shape logInvRate).bind fun committed ↦
  let (owners, spans) := busWiring logBytecode l
  let cols := C.columns w
  (C.proveBalance l.push l.pull l.count cols program owners spans).bind fun bus ↦
  Script.sampleE.bind fun xi ↦
  (C.tableSumcheck (tableInputs l.taus bus cols spans xi) bus.point).bind fun tableClaims ↦
  Script.sampleE.bind fun rPi ↦
  (keccakOutputClaim C tableClaims).bind fun output ↦
  let slots := finishClaims l bus.claims tableClaims rPi publicInput
  (w.keccakReduction.prove C (qKeccakOf w) output).bind fun opening ↦
  pcsOpen C committed w.q slots (opening.intoPcsClaims (l.window qkeccak).1)

/-- **`prove_execution`**: refuse a run with unconstrained reads or a stack past
`2^maxLogStack` words; otherwise the transcript of the proof and the run's statistics. The bytes
are the transcript run from `ProverState::new` of the program's Fiat-Shamir IV and the public
input, `grindFailed` if a grind finds no nonce. -/
def proveExecution (program : T.Program) (exec : Execution T) (keccakBlocks : Blocks)
    (publicInput : E × E) (logInvRate : Nat) : Except (ProveError T) (Script Unit × Stats) :=
  if !exec.unconstrainedReads.isEmpty then .error (.unconstrainedReads exec.unconstrainedReads)
  else
    let layout := C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem)
      (C.rowCounts exec.trace)
    if Whir.maxLogStack < layout.shape.mu then .error (.witnessOutOfRange layout.shape.mu)
    else
      let w := C.build program exec layout keccakBlocks
      .ok (proveScript C (C.logBytecode program) program w publicInput logInvRate,
        ⟨exec.cycles, w.layout.rows, C.committedSize w, exec.memUsed⟩)

/-- **`cpu::prove`**: refuse a rate outside `1..=4`, run the program, then `prove_execution`. -/
def prove (program : T.Program) (hints : T.Hints) (publicInput : E × E) (logInvRate : Nat) :
    Except (ProveError T) (Script Unit × Stats) :=
  if ¬(1 ≤ logInvRate ∧ logInvRate ≤ 4) then .error (.invalidRate logInvRate)
  else
    let (exec, keccakBlocks) := C.executeWith program hints publicInput
    match exec with
    | .error e => .error (.execution e)
    | .ok exec => proveExecution C program exec keccakBlocks publicInput logInvRate

/-- **`BaseProver::prove`** (`prover.rs`): `cpu::prove`, its error as its message. The hints'
and the public input's scalars convert by `from_scalar`, which keeps the limbs. -/
def baseProve (program : T.Program) (hints : T.Hints) (publicInput : E × E) (logInvRate : Nat) :
    Except String (Script Unit × Stats) :=
  (prove C program hints publicInput logInvRate).mapError C.errorString

end

end ProverAsm.Model.Orch
