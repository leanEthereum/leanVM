module

public import ProverAsm.Model.Orch.UpTo
public import ProverAsm.Model.Layout.LayoutOf
public import ProverAsm.Model.Bus.Balance.Bytecode

/-!
# The witness build's layout contracts, from `layout_of`'s model

The orchestration's contracts on the witness build's layout (`Stages.logMem`, `rows`,
`placements`, `mu`), from lane A's model of `cpu::layout::layout_of` (`Layout.layoutOf`,
`Layout.layoutOf_eq`).

The glue: the orchestration's `Callees.layoutOf` is `layoutOfA`, `layout_of`'s model with its
`[usize; 6]` of rows read from the row counts (`rowsVec`) and its layout as the orchestration's
(`layoutOfRs`), each bus block through a map `blk` to the orchestration's block type; and
`cpu::build` keeps the layout it is given and sets `log_mem` to the memory's log-size
(`BuildKeepsLayout`, `cpu/layout.rs`'s `build`, which the witness build's model proves).

`layout_of` places the columns on a slot of `q_keccak` nowhere, where the specification's
`placementsOf` places them on their slot of `q_keccak`'s block (`placements_masked`); the two
agree on every other column (`PlacementsAgree`, `layout_contracts`).
-/

namespace ProverAsm.Model.OrchA

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol.Verifier
open LeanVM.Extraction ProverAsm.Model.Orch

@[expose] public section

variable {T : Types}

/-! ## The glue -/

/-- The row counts as `layout_of`'s `[usize; 6]`: the first six, zero past the end. -/
def rowsVec (rows : List Nat) : Vector Nat 6 := Vector.ofFn fun t ↦ rows.getD t 0

/-- `cpu::layout::Layout` of lane A's model as the orchestration's, each bus block through
`blk`. -/
def layoutOfRs (blk : Layout.Block → T.Block) (R : Layout.LayoutRs) : Orch.Layout T :=
  ⟨R.push.map blk, R.pull.map blk, R.count.map blk, R.placements, ⟨R.shape.mu, R.shape.nLanes⟩,
    R.taus.toList, R.rows.toList⟩

/-- **`layout_of` as the orchestration calls it** (`Callees.layoutOf`): lane A's model at the
bytecode's and the memory's log-sizes and the row counts. -/
def layoutOfA (blk : Layout.Block → T.Block) (logBytecode logMem : Nat) (rows : List Nat) :
    Orch.Layout T :=
  layoutOfRs blk (Layout.layoutOf logBytecode logMem (rowsVec rows))

/-- **`cpu::build` keeps the layout it is given**, and its `log_mem` is the memory's log-size
(`Callees.logMemLen`). -/
def BuildKeepsLayout (C : Callees T) : Prop :=
  ∀ program exec l blocks,
    (C.build program exec l blocks).layout = l ∧
      (C.build program exec l blocks).logMem = C.logMemLen exec.mem

theorem toList_rowsVec {rows : List Nat} (h : rows.length = 6) : (rowsVec rows).toList = rows := by
  apply List.ext_getElem (by simp [rowsVec, h])
  intro i h1 h2
  simp [rowsVec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-! ## The witness's layout -/

/-- **A witness's layout is `buildLayout`'s** of the program's bytecode, the run's memory
log-size and the witness's row counts. -/
theorem buildLayout_of_witness {prog : LeanIsaProgram} {input : PublicInput}
    {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness} (h : witness? prog input t = some W) :
    buildLayout (bytecodeWords prog) t.logMemorySize W.rows = some W.layout := by
  unfold witness? at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · obtain ⟨layout, hl, rfl⟩ := Option.map_eq_some_iff.1 h
        exact hl
      · cases h
    · cases h
  · cases h

/-! ## The layout's contracts -/

/-- A column off `q_keccak`'s slots keeps its placement through the mask of `layoutOf_eq`. -/
theorem getD_masked (ps : List (Option Placement)) {c : Nat} (hc : keccakSlot c = none) :
    (ps.zipIdx.map fun (p, c) ↦ if (keccakSlot c).isSome then none else p).getD c none =
      ps.getD c none := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  cases ps[c]? <;> simp [hc]

/-- **`layout_of`'s layout against `buildLayout`'s**: the memory's log-size, the row counts, the
placements but for `q_keccak`'s slot columns, which `layout_of` places nowhere, and the stack's
log-size. -/
theorem layoutOfA_spec (blk : Layout.Block → T.Block) {bytecode : List K} {logMemory : Nat}
    {rows : List Nat} {L : LeanVM.Protocol.Verifier.Layout}
    (h : buildLayout bytecode logMemory rows = some L) :
    let l := layoutOfA blk L.logBytecode logMemory rows
    L.logMemory = logMemory ∧ l.rows = rows ∧
      l.placements =
        L.placements.zipIdx.map (fun (p, c) ↦ if (keccakSlot c).isSome then none else p) ∧
      l.shape.mu = L.stackLog := by
  obtain ⟨hlen, hm, -⟩ := Layout.buildLayout_some h
  have hrows : (rowsVec rows).toList = rows := toList_rowsVec hlen
  rw [← hrows] at h
  obtain ⟨-, -, -, -, hp, hs⟩ := Layout.layoutOf_eq h
  refine ⟨hm, hrows, hp, ?_⟩
  show (Layout.layoutOf L.logBytecode logMemory (rowsVec rows)).shape.mu = L.stackLog
  rw [hs]

/-- **The layout contracts** (`Stages.logMem`, `rows`, `placements`, `mu`) of the witness `w`
that `cpu::build` returns on `layout_of`'s layout, against the witness `W` of the execution `t`:
given that the orchestration's `layout_of` is lane A's model (`hlayout`), that `cpu::build` keeps
the layout (`hbuild`), and that the program's bytecode log-size, the memory's log-size and the
trace's row counts are the specification's (`hlb`, `hlm`, `hrows`, the executor's facts). -/
theorem layout_contracts (C : Callees T) (blk : Layout.Block → T.Block)
    (hlayout : C.layoutOf = layoutOfA blk) (hbuild : BuildKeepsLayout C)
    {prog : LeanIsaProgram} {input : PublicInput} {t : LeanVM.Semantics.Execution prog}
    {W : LeanVM.Prover.Witness}
    (hW : witness? prog input t = some W) {program : T.Program} {exec : Orch.Execution T}
    {blocks : Blocks} (hlb : C.logBytecode program = prog.logSize)
    (hlm : C.logMemLen exec.mem = t.logMemorySize) (hrows : C.rowCounts exec.trace = W.rows) :
    let w := C.build program exec (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem)
      (C.rowCounts exec.trace)) blocks
    w.logMem = W.layout.logMemory ∧ w.layout.rows = W.rows ∧
      PlacementsAgree w.layout W.layout ∧
      w.layout.shape.mu = W.layout.stackLog := by
  have hL := buildLayout_of_witness hW
  obtain ⟨hm, hr, hp, hs⟩ := layoutOfA_spec blk hL
  obtain ⟨hl, hlog⟩ := hbuild program exec
    (C.layoutOf (C.logBytecode program) (C.logMemLen exec.mem) (C.rowCounts exec.trace)) blocks
  have hlb' : C.logBytecode program = W.layout.logBytecode := by
    rw [hlb, (Bus.Balance.witness_layout hW).2]
  dsimp only
  rw [hl, hlog, hlayout, hlb', hlm, hrows]
  exact ⟨hm.symm, hr, fun c hc ↦ by rw [hp, getD_masked _ hc], hs⟩

end

end ProverAsm.Model.OrchA
