/-
  LeanVM.Arithmetization.Completeness.Skeletons

  The skeletons of a run: one per step, the state stepped from and the instruction fetched there,
  and the number of rows each table gets from them.
-/

module

public import LeanVM.Semantics.Lemmas
import Mathlib.Data.Nat.Notation

@[expose] public section

/-!
# The skeletons of a run

A row of an arithmetization table is a state and the instruction fetched at it. `Skel` is that pair,
before any column is built from it: the witness of `Completeness.Witness` builds each table's rows
from the skeletons of its opcode. The skeletons of a run are its states stepped from, the final
state dropped (`Execution.runSkels`), and a table's rows are those of its opcode (`Skel.count`,
`Execution.runRows`). The witness has no other rows: the rows of a table past its count are the
protocol's padding rows, which are not on the bus (`doc/leanvm` §`sec:e2e-pad`).
-/

namespace LeanVM.Semantics

open LeanVM.Parameters

/-- The skeleton of a table row: the program counter and frame pointer it is stepped from, the
instruction fetched there, and for a `KECCAK` its position in the `KECCAK` table, the state the
row before it leaves and its hinted value (`keccakRow?`); the last three are read by no other
row. -/
structure Skel where
  /-- The program counter of the state. -/
  pc : K
  /-- The frame pointer of the state. -/
  fp : K
  /-- The instruction fetched at `pc`. -/
  ins : LeanIsaInstruction
  /-- A `KECCAK`'s position in the `KECCAK` table. -/
  pos : ℕ := 0
  /-- The state the row before a `KECCAK`'s leaves. -/
  prev : KeccakState := zeroState
  /-- A `KECCAK`'s hinted value. -/
  hint : Vector UInt8 18 := Vector.replicate 18 0

/-- The state a skeleton is stepped from. -/
def Skel.regs (s : Skel) : Registers K := ⟨s.pc, s.fp⟩

/-- The outputs of the `KECCAK` rows `rows`, from position `p` on, the first after `prev`, as
`KeccakRowsHold` checks them, up to the first row that fails. -/
noncomputable def keccakOutputs (prog : LeanIsaProgram) (read : K → Option E) :
    ℕ → KeccakState → List (Registers K × Vector UInt8 18) → List KeccakState
  | _, _, [] => []
  | p, prev, (r, v) :: rows =>
    match keccakRow? prog read p prev v r with
    | some out => out :: keccakOutputs prog read (p + 1) out rows
    | none => []

/-- The state the row before position `p` of the `KECCAK` table leaves: the zero state at `0`. -/
noncomputable def Execution.keccakPrev {prog : LeanIsaProgram} (t : Execution prog) (p : ℕ) :
    KeccakState :=
  (zeroState :: keccakOutputs prog t.memory.read 0 zeroState t.keccakRows).getD p zeroState

/-- The hinted value of position `p` of the `KECCAK` table, zero past it. -/
def Execution.keccakHintAt {prog : LeanIsaProgram} (t : Execution prog) (p : ℕ) :
    Vector UInt8 18 :=
  ((t.keccakRows[p]?).map (·.2)).getD (Vector.replicate 18 0)

/-- The skeleton of the state `r` with the instruction `ins` fetched there: a `KECCAK`'s position is
the index of `r` among the `KECCAK` table's registers, and its previous state and hinted value the
table's. -/
noncomputable def Execution.skelOf {prog : LeanIsaProgram} (t : Execution prog) (r : Registers K)
    (ins : LeanIsaInstruction) : Skel :=
  let p := (t.keccakRows.map (·.1)).idxOf r
  ⟨r.pc, r.fp, ins, p, t.keccakPrev p, t.keccakHintAt p⟩

/-- The skeletons of the run: the states stepped from, the final state dropped, each with the
instruction fetched there. -/
noncomputable def Execution.runSkels {prog : LeanIsaProgram} (t : Execution prog) : List Skel :=
  t.regs.dropLast.filterMap fun r ↦ (prog.fetch r.pc).map (t.skelOf r)

/-- The rows of table `op` among the skeletons: those whose instruction has its opcode. -/
def Skel.onTable (op : Opcode) (l : List Skel) : List Skel :=
  l.filter fun s ↦ s.ins.opcode = op

/-- The number of rows of table `op` among the skeletons. -/
def Skel.count (op : Opcode) (l : List Skel) : ℕ := (Skel.onTable op l).length

/-- The rows of opcode `op` in the run of `t`: the states stepped from, whose fetched instruction
has that opcode. The final state is not stepped from, so it is dropped. -/
noncomputable def Execution.runRows {prog : LeanIsaProgram} (t : Execution prog) (op :
    Opcode) : ℕ :=
  (t.regs.dropLast.filter fun r ↦ (prog.fetch r.pc).map LeanIsaInstruction.opcode = some op).length

/-- The run's skeletons on a table are the run's rows of it. -/
theorem Execution.count_runSkels {prog : LeanIsaProgram} (t : Execution prog) (op : Opcode) :
    Skel.count op t.runSkels = t.runRows op := by
  unfold Skel.count Skel.onTable Execution.runSkels Execution.runRows
  generalize t.regs.dropLast = l
  induction l with
  | nil => rfl
  | cons r l ih =>
    cases hf : prog.fetch r.pc with
    | none => simpa [List.filterMap_cons, List.filter_cons, hf] using ih
    | some ins =>
      by_cases ho : ins.opcode = op <;> simp [hf, ho, ih, Execution.skelOf]

/-- No table has more rows than the run has steps. -/
theorem Execution.runRows_le_steps {prog : LeanIsaProgram} {t : Execution prog} {rf : Registers K}
    (h : run prog t.memory t.stepCount Registers.initial = some rf) (op : Opcode) :
    t.runRows op ≤ t.stepCount := by
  unfold Execution.runRows
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_dropLast, Execution.regs_length h]
  simp

/-- Along a run that succeeds, `opcodeCountInRun` counts the states stepped from whose fetched instruction
has opcode `op`. -/
theorem runCount_eq_length {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} (op : Opcode) {n : ℕ}
    {r rf : Registers K} (h : run prog L n r = some rf) :
    opcodeCountInRun prog L op n r = (((List.range n).filterMap fun m ↦ run prog L m r).filter
      fun r₁ ↦ (prog.fetch r₁.pc).map LeanIsaInstruction.opcode = some op).length := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have hne := ne_final_of_run_succ h
    rw [run_succ_of_ne_final hne] at h
    obtain ⟨r', hs, hr'⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ins, hf⟩ : ∃ ins, prog.fetch r.pc = some ins := by
      cases hf : prog.fetch r.pc with
      | none => rw [step_eq_none_of_fetch_eq_none hf] at hs; exact absurd hs (by simp)
      | some ins => exact ⟨ins, rfl⟩
    have htail : ((List.range n).map Nat.succ).filterMap (fun m ↦ run prog L m r) =
        (List.range n).filterMap fun m ↦ run prog L m r' := by
      rw [List.filterMap_map]
      congr 1
      funext m
      simp only [Function.comp, run_succ_of_ne_final hne, hs, Option.bind_eq_bind, Option.bind_some]
    rw [List.range_succ_eq_map, List.filterMap_cons, run_zero, htail]
    simp only [opcodeCountInRun, hf, hs, ih hr']
    by_cases ho : ins.opcode = op <;> simp [hf, ho, Nat.add_comm]

/-- The instructions of an opcode an execution executes are the rows of its table. -/
theorem Execution.count_eq_runRows {prog : LeanIsaProgram} {t : Execution prog} {rf : Registers K}
    (h : run prog t.memory t.stepCount Registers.initial = some rf) (op : Opcode) :
    t.opcodeCount op = t.runRows op := by
  unfold Execution.opcodeCount Execution.runRows Execution.regs
  rw [List.range_succ, List.filterMap_append]
  simp only [List.filterMap_cons, List.filterMap_nil, h, List.dropLast_concat]
  exact runCount_eq_length op h

end LeanVM.Semantics

namespace LeanVM.Arithmetization

open LeanVM.Parameters

/-- The six opcode tables in the ensemble's order, the order of their bus codes. -/
def tableOpcodes : List Opcode := [.xor, .mulNative, .setConstant, .deref, .jump, .keccak]

/-- Every opcode has a table. -/
theorem mem_tableOpcodes (o : Opcode) : o ∈ tableOpcodes := by
  cases o <;> decide

/-- The opcode of table `j`, in the ensemble's order. -/
def tableOpcode (j : Fin 6) : Opcode := tableOpcodes.getD j .xor

end LeanVM.Arithmetization
