/-
  Rv64mcFaithful.ProofF.Bus.TableSumcheck.Defs

  **The contract of `table_sumcheck`** (wave B2, frozen for B3), `tableSumcheckRust` (legacy
  `Spec/Bus/TableSumcheck.lean`), `-> Result<Vec<(Vec<E>, Vec<E>)>, VerifierError>`. Its arguments, fifteen words: the
  result's slot (`a0`, 24 bytes, `GenF.Layouts.ResultTableEvaluations`), the slices `tables` (`a1`, `a2`),
  `table_log_heights` (`a3`, `a4`), `bus_forms` (`a5`, `a6`), `constraint_powers` (`a7`, `t3`), `form_powers`
  (`t4`, `t5`) and `equality_point`'s pointer (`t6`); on the stack at entry, `equality_point`'s length (word 0),
  `target`'s limbs (words 1, 2) and the transcript's address (word 3). It allocates `vec![None; n]` (`n` the largest
  height), runs `sumcheck` (T's `SumcheckC`), reverses the challenges into a new buffer, builds the tables'
  weights (`16` bytes a table), then the rows (`Vec::with_capacity(tables.len())`; per table a copy of the point's
  prefix and `next_scalars(width)`, T's `NextScalarsC`); where `checked`, the terminal over `Table::constraints`,
  `Form::evaluate` (B1's `ConstraintsC`, `FormEvalC`) and `dot` (F's `DotC`). An `Err` of a callee, or a terminal
  differing from the claim, frees everything and returns `Err`.

  **Its panics** (`TableSumcheckFail`): `sumcheck`'s (`sumcheckFail`), a row's `next_scalars`' (`nextScalarsFail`),
  and in the terminal, for some table it reaches: `Table::constraints`' column index (`JUMP` with at most 13 columns),
  `dot`'s length assertion on the forms' values against the form powers (where the Model's `dotRust` fails; the
  constraints' against their `n_constraints` powers cannot fail, `TableRust.constraints` giving that many) and
  `Form::evaluate`'s column index (`FormFail`, where the Model's `getD` falls back). Each is reached only where every
  step before it succeeds; the stop is `ContractXTH`'s. The other bounds checks are excluded by `Pre` (each is a
  fact of the layout `walk` passes): `equality_point[variable]` (`n ≤ |equality_point|`), `weights[index]` (no more
  heights than tables), `N_CONSTRAINTS[opcode]` and `TABLE_WIDTHS[opcode]` (every opcode below `6`, where the
  Model's `getD` falls back), `constraint_powers[cursor..]` (the tables' constraints at most the powers),
  `vec![None; n]`'s `capacity_overflow`.

  **`Pre`.** Nothing owned. The transcript `t` at word 3, owning `bs`, and the slot (24 bytes, written on every
  exit), as a heap-using transcript method asks (T's `TranscSlotPre`, as `SumcheckC` and `NextScalarsC` ask it of
  the same transcript): the transcript and its `Proof` off the free heap, the slot writable, 8-aligned, off the free
  heap and apart from both and from the proof's blocks. Every input slice kept by the call (`KeptH`: each lies
  inside a `Layout` buffer or a caller's vector, blocks in use): the tables' opcode words, the heights
  (`UsizeSliceH`), the bus forms (`FormsAtH`, L's, each block in use and 8-aligned), the three `E` slices
  (`ESliceH`). The tables and the bus forms also readable where they are placed (`ReadAtH`: on the caller's stack or
  inside one block in use; review R1-1, `KeptH` alone places no byte in a window), and the four stack words below
  the stack's top. Each input slice, each bus form's blocks, and the four stack words apart from the transcript
  (`Apart`, as `BusR`'s): `sumcheck` and `next_scalars` write it, and the code reads the inputs again after them.

  **`Post`.** No panic; where `tableSumcheckRust` gives `(rows, t')`, `Ok` with a `Vec<(Vec<E>, Vec<E>)>` of `rows`
  (`RowsAtH`) owning new blocks, the live set those blocks and the entry's, the transcript `t'` at the same address
  with the same proof; where it is `none`, `Err` (the niche word, its payload a `VerifierError` variant,
  `ErrWordOk`) and the live set as it was.

  ## Main definitions

  * `arg`, `trAddr`, `maxHeight`, `RowAtH`, `RowsAtH`, `rowStep`, `rowsFail`, `termsFail`, `TableSumcheckFail`
  * `tableSumcheckP`, `TableSumcheckPre`, `TableSumcheckPost`, `TableSumcheckOut`, `TableSumcheckC`
-/

import Rv64mcFaithful.ProofF.Bus.Pending
import Rv64mcFaithful.ProofF.Shared.Repr.Bus
import Rv64mcFaithful.ProofF.Shared.Repr.Result
import Rv64mc.Model.Bus

namespace Rv64mc.ProofF.Bus.TableSumcheck

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Shared Rv64mc.ProofF.Bus.Pending
open Rv64mc.ProofF.Shared.Contracts (ESliceH)
open Rv64mc.Spec.Transcript (Apart)
open LeanVM.Parameters LeanVM.Protocol.Verifier

/-- The stack word `k` at entry: the arguments past the registers. -/
def arg (regs : Reg → Word) (m : MachineState) (k : Nat) : Word := m.getMem (regs .x2 + BitVec.ofNat 64 (8 * k))

/-- The transcript's address, stack word 3. -/
def trAddr (regs : Reg → Word) (m : MachineState) : Word := arg regs m 3

/-- `n_rounds`: the largest height, `0` for none. -/
def maxHeight (heights : List Nat) : Nat := heights.foldl max 0

/-- **A `(Vec<E>, Vec<E>)` at `a`**, owning the point's blocks then the evaluations'. -/
def RowAtH (M : MachineState) (a : Word) (r : List E × List E) (bs : List Hole) : Prop :=
  ∃ b1 b2, EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0) (r.1.map Model.limbs) b1 ∧
    EVecAtH M (a + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1) (r.2.map Model.limbs) b2 ∧ bs = b1 ++ b2

/-- **A `Vec<(Vec<E>, Vec<E>)>` at `a`**, owning `bs`. -/
def RowsAtH (M : MachineState) (a : Word) (rows : List (List E × List E)) (bs : List Hole) : Prop :=
  VecAtH GenF.Layouts.VecEVecE.byteSize RowAtH M a rows bs

/-- One row of `tableSumcheckRust`, for the reversed challenges `point`. -/
def rowStep (point : List E) (x : Model.TableRust × Nat) : Model.TM (List E × List E) := do
  let evaluations ← Model.TM.nextScalars x.1.width
  Pure.pure (point.take x.2, evaluations)

/-- **The rows' panic**: some table's `next_scalars(width)` fails at `absorb`'s assertion, every row before it
succeeding. -/
def rowsFail : List Model.TableRust → Model.TState → Prop
  | [], _ => False
  | tb :: rest, t => nextScalarsFail tb.width t ∨
      ∃ vs t', (Model.TM.nextScalars tb.width).run t = some (vs, t') ∧ rowsFail rest t'

/-- **The terminal's panic**, for some table the terminal's loop reaches (`tables`, `rows` and `bus_forms` zipped;
the weights are as many as the tables): `JUMP`'s column index, a form's column index (`FormFail`), the forms' `dot`
(their count against the form powers). -/
def termsFail (tables : List Model.TableRust) (rows : List (List E × List E)) (busForms : List (List Form))
    (fps : List E) : Prop :=
  ∃ x ∈ (tables.zip rows).zip busForms,
    (x.1.1.opcode = 4 ∧ x.1.2.2.length ≤ 13) ∨
      (∃ f ∈ x.2, ∃ tm ∈ f.terms, ∃ i ∈ tm.1, x.1.2.2.length ≤ i) ∨ fps.length ≠ x.2.length

/-- **`table_sumcheck`'s panic**: `sumcheck`'s; else a row's; else, where checked, the terminal's. -/
def TableSumcheckFail (tables : List Model.TableRust) (heights : List Nat) (busForms : List (List Form))
    (fps : List E) (target : E) (t : Model.TState) : Prop :=
  sumcheckFail 4 (List.replicate (maxHeight heights) none) ([], target) t ∨
    ∃ ch c t₁, (Model.TM.sumcheck target 4 (List.replicate (maxHeight heights) none)).run t = some ((ch, c), t₁) ∧
      (rowsFail ((tables.zip heights).map (·.1)) t₁ ∨
        ∃ rows t₂, ((tables.zip heights).mapM (rowStep ch.reverse)).run t₁ = some (rows, t₂) ∧
          t₂.checked = true ∧ termsFail tables rows busForms fps)

/-- **The peak and drift** (an upper bound: every allocation's aligned size, the transients included):
`vec![None; n]`, `sumcheck`'s peak, the reversed point, the weights, the rows' buffer, each row's prefix and
evaluations (`collectP`), and in the terminal each table's constraints and form values. -/
def tableSumcheckP (tables : List Model.TableRust) (heights : List Nat) (busForms : List (List Form)) : Nat :=
  allocP (GenF.Layouts.OptionE.byteSize * maxHeight heights) + sumcheckP 4 (maxHeight heights) +
    allocP (GenF.Layouts.E.byteSize * maxHeight heights) + allocP (GenF.Layouts.E.byteSize * tables.length) +
    allocP (GenF.Layouts.VecEVecE.byteSize * tables.length) +
    ((tables.zip heights).map fun x => allocP (GenF.Layouts.E.byteSize * x.2) + collectP x.1.width).sum +
    ((tables.zip busForms).map fun x =>
      (if x.1.opcode = 4 then alignSize (2 * GenF.Layouts.E.byteSize) else 0) +
        allocP (GenF.Layouts.E.byteSize * x.2.length)).sum

/-- **The precondition** (see the module docstring). -/
def TableSumcheckPre (env : EnvH) (tables : List Model.TableRust) (heights : List Nat) (busForms : List (List Form))
    (cps fps eqp : List E) (target : E) (t : Model.TState) (bs : List Hole) (live own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) : Prop :=
  own = [] ∧
    -- the four stack words, read after the transcript and the slot are written
    (regs .x2).toNat + 32 ≤ 0xc0000000 ∧
    -- the slot and the transcript
    TranscSlotPre env live bs (regs .x2) (trAddr regs m) (regs .x10) GenF.Layouts.ResultTableEvaluations.byteSize t m ∧
    -- the tables' opcodes
    regs .x12 = BitVec.ofNat 64 tables.length ∧
    (regs .x11).toNat + GenF.Layouts.Table.byteSize * tables.length < 2 ^ 64 ∧
    (tables = [] ∨ (regs .x11).toNat % 8 = 0 ∧
      KeptH env live [] (regs .x2) (regs .x11) (GenF.Layouts.Table.byteSize * tables.length)) ∧
    (tables = [] ∨ ReadAtH live (regs .x2) (regs .x11) (GenF.Layouts.Table.byteSize * tables.length)) ∧
    (∀ k (h : k < tables.length), tables[k].opcode < 6 ∧
      m.getMem (regs .x11 + BitVec.ofNat 64 (GenF.Layouts.Table.byteSize * k + GenF.Layouts.Table.opcode)) =
        BitVec.ofNat 64 tables[k].opcode) ∧
    -- the heights
    UsizeSliceH env (regs .x2) (regs .x13) (regs .x14) heights m ∧
    KeptH env live [] (regs .x2) (regs .x13) (usizeBytes * heights.length) ∧
    -- the bus forms
    regs .x16 = BitVec.ofNat 64 busForms.length ∧
    (regs .x15).toNat + GenF.Layouts.Vec.byteSize * busForms.length < 2 ^ 64 ∧
    (busForms = [] ∨ (regs .x15).toNat % 8 = 0 ∧
      KeptH env live [] (regs .x2) (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length)) ∧
    (busForms = [] ∨ ReadAtH live (regs .x2) (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length)) ∧
    (∀ k (h : k < busForms.length), ∃ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk ∧
        ∀ b ∈ bk, b ∈ live ∧ b.addr % 8 = 0) ∧
    -- the three `E` slices and the target
    ESliceH env (regs .x2) (regs .x17) (regs .x28) cps m ∧
    KeptH env live [] (regs .x2) (regs .x17) (GenF.Layouts.E.byteSize * cps.length) ∧
    ESliceH env (regs .x2) (regs .x29) (regs .x30) fps m ∧
    KeptH env live [] (regs .x2) (regs .x29) (GenF.Layouts.E.byteSize * fps.length) ∧
    ESliceH env (regs .x2) (regs .x31) (arg regs m 0) eqp m ∧
    KeptH env live [] (regs .x2) (regs .x31) (GenF.Layouts.E.byteSize * eqp.length) ∧
    (arg regs m 1, arg regs m 2) = Model.limbs target ∧
    -- the bounds the layout gives
    heights.length ≤ tables.length ∧ maxHeight heights ≤ eqp.length ∧
    (tables.map (·.nConstraints)).sum ≤ cps.length ∧
    GenF.Layouts.OptionE.byteSize * maxHeight heights ≤ 2 ^ 63 - 1 ∧
    -- every input apart from the transcript, which `sumcheck` and `next_scalars` write before the inputs are read
    -- again (`BusR`'s apartness; the slot is written after the last read)
    Apart (regs .x2) 32 (trAddr regs m) GenF.Layouts.Transcript.byteSize ∧
    (tables = [] ∨ Apart (regs .x11) (GenF.Layouts.Table.byteSize * tables.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize) ∧
    (heights = [] ∨ Apart (regs .x13) (usizeBytes * heights.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize) ∧
    (busForms = [] ∨ Apart (regs .x15) (GenF.Layouts.Vec.byteSize * busForms.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize) ∧
    (∀ k (h : k < busForms.length), ∀ bk,
      FormsAtH m (regs .x15 + BitVec.ofNat 64 (GenF.Layouts.Vec.byteSize * k)) busForms[k] bk →
        ∀ b ∈ bk, Apart (BitVec.ofNat 64 b.addr) b.size (trAddr regs m) GenF.Layouts.Transcript.byteSize) ∧
    (cps = [] ∨ Apart (regs .x17) (GenF.Layouts.E.byteSize * cps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize) ∧
    (fps = [] ∨ Apart (regs .x29) (GenF.Layouts.E.byteSize * fps.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize) ∧
    (eqp = [] ∨ Apart (regs .x31) (GenF.Layouts.E.byteSize * eqp.length) (trAddr regs m)
      GenF.Layouts.Transcript.byteSize)

/-- **The postcondition**: no panic; the Model's rows at the slot (new blocks) and its transcript, or `Err` and the
live set as it was. -/
def TableSumcheckPost (env : EnvH) (tables : List Model.TableRust) (heights : List Nat) (busForms : List (List Form))
    (cps fps eqp : List E) (target : E) (t : Model.TState) (bs : List Hole) (live _own : List Hole) (_τ : Nat)
    (regs : Reg → Word) (m : MachineState) (_r' : Reg → Word) (m' : MachineState) (live' : List Hole) : Prop :=
  ¬ TableSumcheckFail tables heights busForms fps target t ∧
    match (Model.tableSumcheckRust tables heights busForms cps fps eqp target).run t with
    | some (rows, t') => ∃ bufs, live'.Perm (bufs ++ live) ∧ (∀ b ∈ bufs, b ∉ live) ∧
        RowsAtH m' (regs .x10) rows bufs ∧
        m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 tables.length ∧
        (∀ k (h : k < rows.length), m'.getMem (m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
          BitVec.ofNat 64 (GenF.Layouts.VecEVecE.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f0 +
          BitVec.ofNat 64 GenF.Layouts.Vec.cap) =
            BitVec.ofNat 64 rows[k].1.length) ∧
        -- the evaluations' capacity, `NextScalarsC`'s (`4cffacd71e`)
        (∀ k (h : k < rows.length), m'.getMem (m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.Vec.ptr) +
          BitVec.ofNat 64 (GenF.Layouts.VecEVecE.byteSize * k) + BitVec.ofNat 64 GenF.Layouts.VecEVecE.f1 +
          BitVec.ofNat 64 GenF.Layouts.Vec.cap) = BitVec.ofNat 64 (collectCap rows[k].2.length)) ∧
        TranscriptAtH env m' (trAddr regs m) t' bs ∧
        proofAddr m' (trAddr regs m) = proofAddr m (trAddr regs m)
    | none => live'.Perm live ∧
        m'.getMem (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.tagOffset) =
          BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.Err.tag ∧
        ErrWordOk m' (regs .x10 + BitVec.ofNat 64 GenF.Layouts.ResultTableEvaluations.Err.f0)

/-- **What it writes besides its stack and the heap's free bytes**: the slot and the transcript. -/
def TableSumcheckOut (regs : Reg → Word) (m : MachineState) (a : Word) : Prop :=
  ((regs .x10).toNat ≤ a.toNat ∧ a.toNat < (regs .x10).toNat + GenF.Layouts.ResultTableEvaluations.byteSize) ∨
    ((trAddr regs m).toNat ≤ a.toNat ∧ a.toNat < (trAddr regs m).toNat + GenF.Layouts.Transcript.byteSize)

/-- **The exact-stop contract of `table_sumcheck`** (owner B2/B3). -/
def TableSumcheckC (env : EnvH) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  ∀ tables heights busForms cps fps eqp target t bs, ContractXTH env p i need
    (TableSumcheckPre env tables heights busForms cps fps eqp target t bs)
    (TableSumcheckPost env tables heights busForms cps fps eqp target t bs) TableSumcheckOut
    (fun _ _ => tableSumcheckP tables heights busForms) (fun _ _ => tableSumcheckP tables heights busForms)
    (fun _ _ _ _ _ => TableSumcheckFail tables heights busForms fps target t)

end Rv64mc.ProofF.Bus.TableSumcheck
