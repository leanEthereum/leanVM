/-
  LeanVM.Guest.LogicKeccak

  The `KECCAK` table in the program logic: a valid execution's own table (`KeccakTable`) and its
  reader (`KeccakTable.tableReader`), each `KECCAK` step of the run a row of it, a row's meaning in
  offset form with its hinted value (`KeccakHoldsWith`).
-/

module

public import LeanVM.Guest.Logic
public import LeanVM.Guest.Core
public import LeanVM.Protocol.Extraction.Fast.Address
import LeanVM.Protocol.Extraction.Run
import LeanVM.Parameters.Generator
import LeanVM.Semantics.Lemmas
import LeanVM.Guest.Code
import Mathlib.Tactic

/-!
# The `KECCAK` table

A `KECCAK`'s meaning depends on its position in the `KECCAK` table
(`Statement/LeanIsa.lean`, `keccakRow?`, `KeccakRowsHold`); in the run it only falls through
(`Holds`). `KeccakTable prog L rows`: the rows `rows` are a valid execution's table on `L`, as
`ValidExecution` gives its own (`KeccakTable.ofValid`). The program logic reads them through
`KeccakTable.tableReader prog L rows`: the memory, the rows, each row's output after the one before
it (`rowOuts`).

A `KECCAK` step on the run from `(g^0, 1)` that halts is a row (`KeccakTable.exists_row_of_reached`),
and every row at a fetched offset-form `KECCAK`'s registers holds with its own hinted value
(`KeccakTable.holdsWith_of_row`, `KeccakTable.keccakAt_row` on the atom's words). A linked or `more`
`KECCAK` is at most one row (`KeccakTable.pos_unique`): its token pins its position. Any other may
be several rows, each holding with its own hinted value, none read from a previous state
(`keccakInput_unlinked`).
-/

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-! ## A row in offset form -/

/-- `readMessage`'s fold over a list of cells reads each cell of the list but those `skip` names,
which are zero, as is every cell off the list. -/
theorem readMessageFold_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 9 → K)
    (skip : Fin 9 → Bool) (l : List (Fin 9)) (f : Fin 9 → E) :
    l.foldr (fun (c : Fin 9) (acc : Option (Fin 9 → E)) ↦ do
        let v ← if skip c then pure 0 else read (fp * offset c)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ 0) = some f ↔
      (∀ c ∈ l, if skip c then f c = 0 else read (fp * offset c) = some (f c)) ∧
        ∀ c ∉ l, f c = 0 := by
  induction l generalizing f with
  | nil =>
    simp only [List.foldr_nil, Option.some.injEq, List.not_mem_nil, false_imp_iff, implies_true,
      not_false_eq_true, forall_const, true_and]
    exact ⟨fun h c ↦ by rw [← h], fun h ↦ funext fun c ↦ (h c).symm⟩
  | cons c l ih =>
    have hhead : ∀ (k : E → Option (Fin 9 → E)) (x : Fin 9 → E),
        (if skip c = true then (some 0).bind k else (read (fp * offset c)).bind k) = some x ↔
          ∃ v, (if skip c then v = 0 else read (fp * offset c) = some v) ∧ k v = some x := by
      intro k x; cases skip c <;> simp [Option.bind_eq_some_iff]
    simp only [List.foldr_cons, Option.bind_eq_bind, Option.pure_def]
    rw [hhead]
    simp only [Option.bind_eq_some_iff, Option.some.injEq, List.mem_cons, forall_eq_or_imp,
      not_or, and_imp]
    constructor
    · rintro ⟨v, hv, rest, hrest, rfl⟩
      obtain ⟨hl, hz⟩ := (ih rest).mp hrest
      refine ⟨⟨by simpa using hv, fun c' hc' ↦ ?_⟩, fun c' hne hc' ↦ ?_⟩
      · by_cases h : c' = c
        · subst h; simpa using hv
        · simpa [h] using hl c' hc'
      · simp [hne, hz c' hc']
    · rintro ⟨⟨hc, hl⟩, hz⟩
      refine ⟨f c, hc, fun c' ↦ if c' ∈ l then f c' else 0, (ih _).mpr ⟨fun c' hc' ↦ ?_,
        fun c' hc' ↦ by simp [hc']⟩, funext fun c' ↦ ?_⟩
      · simpa [hc'] using hl c' hc'
      · by_cases h : c' = c
        · subst h; simp
        · by_cases hm : c' ∈ l
          · simp [h, hm]
          · simp [h, hm, hz c' h hm]

/-- `readMessage` reads every message cell `skip` does not name; the others are zero. -/
theorem readMessage_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 9 → K)
    (skip : Fin 9 → Bool) (f : Fin 9 → E) :
    readMessage read fp offset skip = some f ↔
      ∀ c, if skip c then f c = 0 else read (fp * offset c) = some (f c) := by
  unfold readMessage
  exact (readMessageFold_eq_some_iff read fp offset skip _ f).trans (by simp)

/-- **A `KECCAK` at position `p` with the hinted value `v`, in offset form**, at frame `fp`: its
message cells hold `cells`, those its flags skip zero; its output is Keccak-f[1600] of the input
they form with `imm`, `prev` and `v` (`keccakInput`); a linked one reads the token `g^p` at
`fp[tok]`; a stream write reads cell `0`'s low limb zero and the output's value at its byte in
`fp[out]` and `fp[out + 1]`, otherwise it writes its first output cell under `w0` and its second
under `w1`; the token `g^(p + 1)` at `fp[out + 2]` under `more`. -/
def KeccakHoldsWith {κ : ℕ} (L : MemoryImage κ) (fp : K) (m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ)
    (flags : KeccakFlags) (p : ℕ) (prev : KeccakState) (v : Vector UInt8 18) (output : KeccakState) :
    Prop :=
  ∃ cells : Fin 9 → E,
    (∀ c : Fin 9, if flags.skips c then cells c = 0 else
      L.read (fp * addressOfIndex (keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c)) = some (cells c)) ∧
    (∃ input, keccakInput flags cells (K.ofBits imm) prev v.toList = some input ∧
      output = keccakF1600 input) ∧
    (flags.linked = true → L.read (fp * addressOfIndex tok) = some (ofK (addressOfIndex p))) ∧
    (match flags.sw with
      | some c => (cells 0).limb 0 = 0 ∧ ∃ a b, L.read (fp * addressOfIndex out) = some a ∧
          L.read (fp * addressOfIndex (out + 1)) = some b ∧ streamWindow c a b = outputValue output
      | none => (flags.w0 = true → L.read (fp * addressOfIndex out) = some (firstOutputCell output)) ∧
          (flags.w1 = true → L.read (fp * addressOfIndex (out + 1)) =
            some (secondOutputCell flags.trunc output))) ∧
    (flags.more = true → L.read (fp * addressOfIndex (out + 2)) = some (ofK (addressOfIndex (p + 1))))

/-- **A `KECCAK` at position `p`, in offset form**: it holds with some hinted value
(`KeccakHoldsWith`). -/
def KeccakHolds {κ : ℕ} (L : MemoryImage κ) (fp : K) (m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ)
    (flags : KeccakFlags) (p : ℕ) (prev output : KeccakState) : Prop :=
  ∃ v, KeccakHoldsWith L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags p prev v output

/-- **A `KECCAK` holds at some row of a table** read by `rd` (its rows and their outputs): at a
position `p` below its row count, after `rd.prev p`, with output `rd.out p`. -/
def KeccakRowHolds {κ : ℕ} (L : MemoryImage κ) (rd : Core.Reader) (fp : K)
    (m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ) (flags : KeccakFlags) : Prop :=
  ∃ p, p < rd.rows ∧ KeccakHolds L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags p (rd.prev p)
    (rd.out p)

/-- **What an instruction the run passes establishes**, of the memory and the `KECCAK` table `rd`
reads: a `KECCAK` holds at a row (`KeccakRowHolds`), any other instruction `Holds`. -/
def InstrHolds {κ : ℕ} (L : MemoryImage κ) (rd : Core.Reader) (pc : ℕ) (fp : K) :
    OffsetInstruction → Prop
  | .keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags =>
    KeccakRowHolds L rd fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags
  | ins => Holds L pc fp ins

/-- A fetched offset-form `KECCAK`'s row with the hinted value `v` holds exactly when
`KeccakHoldsWith`. -/
theorem keccakRow?_eq_some_iff {κ : ℕ} (prog : LeanIsaProgram) (L : MemoryImage κ) {pc : ℕ} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags}
    (hf : prog.fetch (addressOfIndex pc) =
      some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction)
    (p : ℕ) (prev : KeccakState) (v : Vector UInt8 18) (output : KeccakState) :
    keccakRow? prog L.read p prev v ⟨addressOfIndex pc, fp⟩ = some output ↔
      KeccakHoldsWith L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags p prev v output := by
  rw [keccakRow?]
  simp only [hf, OffsetInstruction.toLeanIsaInstruction]
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, readMessage_eq_some_iff,
    keccakMessageOffset_gpow, ← gpow_succ, keccakOutOffset_gpow]
  unfold KeccakHoldsWith
  refine exists_congr fun cells ↦ and_congr_right fun _ ↦ ?_
  cases hI : keccakInput flags cells (K.ofBits imm) prev v.toList with
  | none => simp
  | some I =>
    simp only [Option.some.injEq, exists_eq_left']
    generalize keccakF1600 I = O
    by_cases hO : output = O
    · subst hO
      cases flags.linked <;> cases flags.sw <;> cases flags.w0 <;> cases flags.w1 <;>
        cases flags.more <;> simp [Option.bind_eq_some_iff] <;> aesop
    · cases flags.linked <;> cases flags.sw <;> cases flags.w0 <;> cases flags.w1 <;>
        cases flags.more <;> simp [Option.bind_eq_some_iff, hO, Ne.symm hO]

/-! ## The run's `KECCAK` steps -/

section

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}

/-- A run halts after one number of steps only: the final state steps nowhere. -/
theorem run_final_unique {a b : ℕ} {s : Registers K}
    (ha : run prog L a s = some (Registers.final prog))
    (hb : run prog L b s = some (Registers.final prog)) : a = b := by
  have key : ∀ {a b : ℕ}, run prog L a s = some (Registers.final prog) →
      run prog L b s = some (Registers.final prog) → a ≤ b := by
    intro a b ha hb
    by_contra h
    obtain ⟨d, rfl⟩ : ∃ d, a = b + (d + 1) := ⟨a - b - 1, by omega⟩
    rw [run_add, hb] at ha
    simp [run_succ_of_eq rfl] at ha
  exact le_antisymm (key ha hb) (key hb ha)

/-- A `KECCAK` that steps is a `KECCAK` step of the run from it. -/
theorem mem_keccakStepsInRun {n : ℕ} {r r' : Registers K} {ins : LeanIsaInstruction}
    (hf : prog.fetch r.pc = some ins) (hk : ins.opcode = .keccak) (hs : step prog L r = some r') :
    r ∈ keccakStepsInRun prog L (n + 1) r := by
  simp [keccakStepsInRun, hf, hs, hk]


end

/-! ## The table -/

/-- A `KECCAK` table's rows: each row's registers and hinted value (`Execution.keccakRows`). -/
abbrev KeccakRows := List (Registers K × Vector UInt8 18)

/-- `KeccakRowsHold` from position `p` after `prev`, as the rows' outputs. -/
theorem keccakRowsHold_iff (prog : LeanIsaProgram) (read : K → Option E) :
    ∀ (rows : KeccakRows) (p : ℕ) (prev : KeccakState),
      KeccakRowsHold prog read p prev rows ↔
        ∃ outs : List KeccakState, outs.length = rows.length ∧ ∀ i (h : i < rows.length),
          keccakRow? prog read (p + i) (if i = 0 then prev else outs.getD (i - 1) zeroState)
            rows[i].2 rows[i].1 = some (outs.getD i zeroState)
  | [], p, prev => by simp [KeccakRowsHold]
  | (r, v) :: rows, p, prev => by
    simp only [KeccakRowsHold]
    cases h0 : keccakRow? prog read p prev v r with
    | none =>
      simp only [false_iff, not_exists, not_and]
      intro outs _ h
      have := h 0 (by simp)
      simp [h0] at this
    | some o =>
      simp only
      rw [keccakRowsHold_iff prog read rows (p + 1) o]
      constructor
      · rintro ⟨outs, hlen, h⟩
        refine ⟨o :: outs, by simp [hlen], fun i hi ↦ ?_⟩
        cases i with
        | zero => simpa using h0
        | succ i =>
          have := h i (by simpa using hi)
          rw [show p + 1 + i = p + (i + 1) by omega] at this
          cases i <;> simpa using this
      · rintro ⟨outs, hlen, h⟩
        obtain ⟨o', outs', rfl⟩ : ∃ o' outs', outs = o' :: outs' := by
          cases outs with
          | nil => simp at hlen
          | cons o' outs' => exact ⟨o', outs', rfl⟩
        have h00 := h 0 (by simp)
        simp only [Nat.add_zero, ↓reduceIte, List.getD_cons_zero, List.getElem_cons_zero] at h00
        obtain rfl : o = o' := Option.some.inj (h0.symm.trans h00)
        refine ⟨outs', by simpa using hlen, fun i hi ↦ ?_⟩
        have := h (i + 1) (by simpa using hi)
        rw [show p + (i + 1) = p + 1 + i by omega] at this
        cases i <;> simpa using this

/-- The instruction at `pc`, its index found by binary search in the table of the bytecode's
addresses (`Extraction.Fast.gLogTable`). -/
def fetchTable (prog : LeanIsaProgram) (pc : K) : Option LeanIsaInstruction :=
  (Extraction.Fast.gLogTable (Extraction.Fast.powTable prog.logSize) prog.logSize pc).map
    prog.instructions

theorem fetchTable_eq (prog : LeanIsaProgram) : fetchTable prog = prog.fetch := by
  funext pc
  have h := Protocol.Halting.logSize_lt prog
  rw [fetchTable, Extraction.Fast.gLogTable_eq h, Protocol.Halting.gLogIn_powIndex h]
  rfl

/-- `keccakRow?`, the instruction at `r.pc` read by `fetch`. -/
def keccakRowWith (fetch : K → Option LeanIsaInstruction) (read : K → Option E) (p : Nat)
    (prev : KeccakState) (v : Vector UInt8 18) (r : Registers K) : Option KeccakState :=
  match fetch r.pc with
  | some (.keccak om orun ob8 otok oout imm f) => do
    let cells ← readMessage read r.fp (keccakMessageOffset om orun ob8) f.skips
    let input ← keccakInput f cells imm prev v.toList
    let output := keccakF1600 input
    if f.linked then
      guard (read (r.fp * otok) = some (ofK (addressOfIndex p)))
    match f.sw with
    | some c =>
      guard ((cells 0).limb 0 = 0)
      let a ← read (r.fp * oout)
      let b ← read (r.fp * (g * oout))
      guard (streamWindow c a b = outputValue output)
    | none =>
      if f.w0 then
        guard (read (r.fp * oout) = some (firstOutputCell output))
      if f.w1 then
        guard (read (r.fp * (g * oout)) = some (secondOutputCell f.trunc output))
    if f.more then
      guard (read (r.fp * (g ^ 2 * oout)) = some (ofK (addressOfIndex (p + 1))))
    pure output
  | _ => none

/-- Through the address table, the row is `keccakRow?`. -/
theorem keccakRowWith_fetchTable (prog : LeanIsaProgram) (read : K → Option E) (p : Nat)
    (prev : KeccakState) (v : Vector UInt8 18) (r : Registers K) :
    keccakRowWith (fetchTable prog) read p prev v r = keccakRow? prog read p prev v r := by
  rw [fetchTable_eq]
  rfl

/-- The outputs of the rows from position `p` after `prev`, each row after the one before it
(`keccakRow?`, read through the address table, zero where it fails, which no row of a table that
holds does). -/
def rowOuts (prog : LeanIsaProgram) (read : K → Option E) :
    ℕ → KeccakState → KeccakRows → List KeccakState
  | _, _, [] => []
  | p, prev, (r, v) :: rows =>
    (keccakRowWith (fetchTable prog) read p prev v r).getD zeroState ::
      rowOuts prog read (p + 1) ((keccakRowWith (fetchTable prog) read p prev v r).getD zeroState)
        rows

/-- **Each row of a table that holds**, after the one before it, outputs its `rowOuts` entry. -/
theorem keccakRowsHold_row {prog : LeanIsaProgram} {read : K → Option E} :
    ∀ {rows : KeccakRows} {p : ℕ} {prev : KeccakState}, KeccakRowsHold prog read p prev rows →
      ∀ i (h : i < rows.length), keccakRow? prog read (p + i)
          (if i = 0 then prev else (rowOuts prog read p prev rows).getD (i - 1) zeroState)
          rows[i].2 rows[i].1 = some ((rowOuts prog read p prev rows).getD i zeroState)
  | [], _, _, _, i, h => absurd h (Nat.not_lt_zero i)
  | (r, v) :: rows, p, prev, hh, i, hi => by
    simp only [KeccakRowsHold] at hh
    cases h0 : keccakRow? prog read p prev v r with
    | none => simp [h0] at hh
    | some o =>
      simp only [h0] at hh
      cases i with
      | zero => simp [rowOuts, keccakRowWith_fetchTable, h0]
      | succ i =>
        have := keccakRowsHold_row hh i (by simpa using hi)
        rw [show p + 1 + i = p + (i + 1) by omega] at this
        cases i <;> simpa [rowOuts, keccakRowWith_fetchTable, h0] using this

/-- **The reader of the `KECCAK` table `rows`** of `prog` on the memory `L`: the memory, the rows
(at most `2^30`), each row's output after the one before it (`rowOuts`). Not free. -/
noncomputable def KeccakTable.tableReader (prog : LeanIsaProgram) {κ : ℕ} (L : MemoryImage κ)
    (rows : KeccakRows) : Core.Reader where
  read := L.read
  rows := min rows.length (2 ^ 30)
  out p := (rowOuts prog L.read 0 zeroState rows).getD p zeroState

/-- **A valid execution's `KECCAK` table** `rows` of `prog` on `L` (`ValidExecution`): at most
`2^30` rows, each holding after the one before it, the first after the zero state, and the
`KECCAK` steps of a run from the initial state that halts among the rows' registers. -/
structure KeccakTable (prog : LeanIsaProgram) {κ : ℕ} (L : MemoryImage κ) (rows : KeccakRows) :
    Prop where
  length_le : rows.length ≤ 2 ^ 30
  holds : KeccakRowsHold prog L.read 0 zeroState rows
  steps : ∃ n, run prog L n Registers.initial = some (Registers.final prog) ∧
    ∃ others, (keccakStepsInRun prog L n Registers.initial ++ others).Perm (rows.map (·.1))

namespace KeccakTable

variable {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ} {rows : KeccakRows}

/-- **The table of a valid execution**: its own rows. -/
theorem ofValid {input : PublicInput} {t : Execution prog} (h : ValidExecution prog input t) :
    KeccakTable prog t.memory t.keccakRows :=
  ⟨h.2.2.2.1, h.2.2.2.2, t.stepCount, h.2.1, h.2.2.1⟩

/-- The table's reader (`tableReader`). -/
noncomputable abbrev reader (_ : KeccakTable prog L rows) : Core.Reader := tableReader prog L rows

/-- The table reader is not free. -/
theorem tableReader_free (prog : LeanIsaProgram) (L : MemoryImage κ) (rows : KeccakRows) :
    (tableReader prog L rows).free = false := rfl

/-- The table reader has at most `2^30` rows. -/
theorem tableReader_rows (prog : LeanIsaProgram) (L : MemoryImage κ) (rows : KeccakRows) :
    (tableReader prog L rows).rows ≤ 2 ^ 30 := Nat.min_le_right _ _

/-- A table's reader has its rows. -/
theorem rows_eq (T : KeccakTable prog L rows) : (tableReader prog L rows).rows = rows.length :=
  Nat.min_eq_left T.length_le

/-- **Row `p` holds** after the state the reader gives it, with the reader's output. -/
theorem row (T : KeccakTable prog L rows) (p : ℕ) (hp : p < rows.length) :
    keccakRow? prog L.read p ((tableReader prog L rows).prev p) rows[p].2 rows[p].1 =
      some ((tableReader prog L rows).out p) := by
  have := keccakRowsHold_row T.holds p hp
  rw [Nat.zero_add] at this
  simpa [Core.Reader.prev, tableReader] using this

/-- **A `KECCAK` step on the run from the initial state that halts is a row.** -/
theorem mem (T : KeccakTable prog L rows) {m k : ℕ} {r : Registers K}
    (hm : run prog L m Registers.initial = some r) (hs : Safe prog L (k + 1) r)
    {ins : LeanIsaInstruction} (hf : prog.fetch r.pc = some ins) (hk : ins.opcode = .keccak) :
    r ∈ rows.map (·.1) := by
  obtain ⟨-, r', hstep, -⟩ := safe_succ_iff.mp hs
  have hrun : run prog L (m + (k + 1)) Registers.initial = some (Registers.final prog) := by
    rw [run_add, hm]; exact hs
  obtain ⟨n, hn, others, hp⟩ := T.steps
  rw [run_final_unique hn hrun, keccakStepsInRun_add hm] at hp
  exact hp.subset (List.mem_append_left _ (List.mem_append_right _
    (mem_keccakStepsInRun hf hk hstep)))

/-- A row is at a position below the table's length. -/
theorem exists_pos (_ : KeccakTable prog L rows) {r : Registers K} (h : r ∈ rows.map (·.1)) :
    ∃ p, ∃ hp : p < rows.length, rows[p].1 = r := by
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem h
  exact ⟨p, by simpa using hp, by simp⟩

/-- **A row at a `KECCAK`'s registers holds with its own hinted value**, in offset form, after the
reader's state, with the reader's output. -/
theorem holdsWith_of_row (T : KeccakTable prog L rows) {pc : ℕ} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags}
    (hf : prog.fetch (addressOfIndex pc) =
      some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction)
    {q : ℕ} (hq : q < rows.length) (hr : rows[q].1 = ⟨addressOfIndex pc, fp⟩) :
    KeccakHoldsWith L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags q
      ((tableReader prog L rows).prev q) rows[q].2 ((tableReader prog L rows).out q) := by
  have := T.row q hq
  rw [hr] at this
  exact (keccakRow?_eq_some_iff prog L hf q _ _ _).mp this

/-- **An executed `KECCAK` is a row**: a `KECCAK` at `pc` that the run from `(g^0, 1)` passes at
frame `fp` and that halts is a row `q` of the table with these registers. -/
theorem exists_row_of_reached (T : KeccakTable prog L rows) {pc k : ℕ} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags}
    (hf : prog.fetch (addressOfIndex pc) =
      some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction)
    (h : SafeReached prog L (k + 1) ⟨addressOfIndex pc, fp⟩) :
    ∃ q, ∃ hq : q < rows.length, rows[q].1 = ⟨addressOfIndex pc, fp⟩ := by
  obtain ⟨n, hn⟩ := h.2
  have hinit : (⟨addressOfIndex 0, 1⟩ : Registers K) = Registers.initial := by
    rw [addressOfIndex, pow_zero]; rfl
  rw [hinit] at hn
  exact T.exists_pos (T.mem hn h.1 hf rfl)

/-- **A `KECCAK` step on the run from `(g^0, 1)` that halts holds at some row**, with the row's
hinted value. -/
theorem holds_of_reached (T : KeccakTable prog L rows) {pc k : ℕ} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags}
    (hf : prog.fetch (addressOfIndex pc) =
      some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction)
    (h : SafeReached prog L (k + 1) ⟨addressOfIndex pc, fp⟩) :
    ∃ p, ∃ hp : p < rows.length, rows[p].1 = ⟨addressOfIndex pc, fp⟩ ∧
      KeccakHoldsWith L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags p
        ((tableReader prog L rows).prev p) rows[p].2 ((tableReader prog L rows).out p) := by
  obtain ⟨p, hp, hrow⟩ := T.exists_row_of_reached hf h
  exact ⟨p, hp, hrow, T.holdsWith_of_row hf hp hrow⟩

/-- Two positions of a table whose tokens are equal are equal. -/
theorem pos_eq_of_token (T : KeccakTable prog L rows) {p q : ℕ} (hp : p ≤ rows.length)
    (hq : q ≤ rows.length) (h : ofK (addressOfIndex p) = ofK (addressOfIndex q)) : p = q := by
  have hl := T.length_le
  exact LeanVM.Parameters.gpow_injOn (by simp only [Set.mem_Iio]; omega)
    (by simp only [Set.mem_Iio]; omega) (congrArg E.c0 h)

/-- **A linked or `more` `KECCAK` is at most one row**: two rows at its registers read the same
token cell, `g^q`, or write the same one, `g^(q + 1)`, so they are at the same position. -/
theorem pos_unique (T : KeccakTable prog L rows) {pc : ℕ} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags}
    (hf : prog.fetch (addressOfIndex pc) =
      some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction)
    (hlm : flags.linked = true ∨ flags.more = true) {p q : ℕ} (hp : p < rows.length)
    (hq : q < rows.length) (hrp : rows[p].1 = ⟨addressOfIndex pc, fp⟩)
    (hrq : rows[q].1 = ⟨addressOfIndex pc, fp⟩) : p = q := by
  obtain ⟨-, -, -, hlp, -, hmp⟩ := T.holdsWith_of_row hf hp hrp
  obtain ⟨-, -, -, hlq, -, hmq⟩ := T.holdsWith_of_row hf hq hrq
  rcases hlm with hl | hm
  · exact T.pos_eq_of_token hp.le hq.le (Option.some.inj ((hlp hl).symm.trans (hlq hl)))
  · have := T.pos_eq_of_token (p := p + 1) (q := q + 1) (by have := T.length_le; omega)
      (by have := T.length_le; omega) (Option.some.inj ((hmp hm).symm.trans (hmq hm)))
    omega

/-- A row's facts as `KeccakRowHolds` of the table's reader. -/
theorem keccakRowHolds (T : KeccakTable prog L rows) {p : ℕ} (hp : p < rows.length) {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags} {v : Vector UInt8 18}
    (h : KeccakHoldsWith L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags p
      ((tableReader prog L rows).prev p) v ((tableReader prog L rows).out p)) :
    KeccakRowHolds L T.reader fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags :=
  ⟨p, by rw [T.rows_eq]; exact hp, v, h⟩

end KeccakTable

/-- **A row's facts with the hinted value `v` give its atom's relation, `v` fitting it**, on words
each cell it reads or writes holds if it holds one: the message's cells but those the flags skip,
the token's when linked, and each output cell it writes. -/
theorem keccakAt_of_holdsWith {κ : ℕ} {L : MemoryImage κ} {rd : Core.Reader} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm p : ℕ} {flags : KeccakFlags} {v : Vector UInt8 18}
    {msgs outs : List E} {tokw : E}
    (h : KeccakHoldsWith L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags p (rd.prev p) v (rd.out p))
    (hmsg : ∀ c : Fin 9, flags.skips c = false → ∀ w,
      L.read (fp * addressOfIndex (keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c)) = some w →
        w = Core.cells9 msgs c)
    (htok : flags.linked = true → ∀ w, L.read (fp * addressOfIndex tok) = some w → w = tokw)
    (h0 : (flags.sw.isSome || flags.w0) = true → ∀ w, L.read (fp * addressOfIndex out) = some w →
      w = outs.getD 0 0)
    (h1 : (flags.sw.isSome || flags.w1) = true → ∀ w,
      L.read (fp * addressOfIndex (out + 1)) = some w → w = outs.getD 1 0)
    (h2 : flags.more = true → ∀ w, L.read (fp * addressOfIndex (out + 2)) = some w →
      w = outs.getD 2 0) :
    Core.KeccakAt rd p msgs tokw outs imm flags ∧
      ∃ input, keccakInput flags (Core.cellsOf flags msgs) (K.ofBits imm) (rd.prev p) v.toList =
        some input ∧ rd.out p = keccakF1600 input := by
  obtain ⟨cells, hc, ⟨I, hI, hO⟩, hl, hsw, hm⟩ := h
  have hcells : cells = Core.cellsOf flags msgs := funext fun c ↦ by
    have := hc c
    unfold Core.cellsOf
    cases hs : flags.skips c <;> simp only [hs, ↓reduceIte, Bool.false_eq_true] at this ⊢
    · exact hmsg c hs _ this
    · exact this
  subst hcells
  refine ⟨⟨⟨v, I, hI, hO⟩, fun hlk ↦ (htok hlk _ (hl hlk)).symm, ?_,
    fun hm' ↦ (h2 hm' _ (hm hm')).symm⟩, I, hI, hO⟩
  cases hs : flags.sw with
  | some c =>
    simp only [hs] at hsw ⊢
    obtain ⟨hz, a, b, ha, hb, hw⟩ := hsw
    rw [← h0 (by simp [hs]) _ ha, ← h1 (by simp [hs]) _ hb]
    exact ⟨hz, hw⟩
  | none =>
    simp only [hs] at hsw ⊢
    exact ⟨fun hw ↦ (h0 (by simp [hw]) _ (hsw.1 hw)).symm, fun hw ↦ (h1 (by simp [hw]) _ (hsw.2 hw)).symm⟩

/-- **A row's facts give its atom's relation** (`keccakAt_of_holdsWith`). -/
theorem keccakAt_of_holds {κ : ℕ} {L : MemoryImage κ} {rd : Core.Reader} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm p : ℕ} {flags : KeccakFlags} {msgs outs : List E}
    {tokw : E}
    (h : KeccakHolds L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags p (rd.prev p) (rd.out p))
    (hmsg : ∀ c : Fin 9, flags.skips c = false → ∀ w,
      L.read (fp * addressOfIndex (keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c)) = some w →
        w = Core.cells9 msgs c)
    (htok : flags.linked = true → ∀ w, L.read (fp * addressOfIndex tok) = some w → w = tokw)
    (h0 : (flags.sw.isSome || flags.w0) = true → ∀ w, L.read (fp * addressOfIndex out) = some w →
      w = outs.getD 0 0)
    (h1 : (flags.sw.isSome || flags.w1) = true → ∀ w,
      L.read (fp * addressOfIndex (out + 1)) = some w → w = outs.getD 1 0)
    (h2 : flags.more = true → ∀ w, L.read (fp * addressOfIndex (out + 2)) = some w →
      w = outs.getD 2 0) :
    Core.KeccakAt rd p msgs tokw outs imm flags :=
  let ⟨_, h⟩ := h
  (keccakAt_of_holdsWith h hmsg htok h0 h1 h2).1

/-- **A row at a `KECCAK`'s registers gives its atom's relation on the table's reader, the row's
hinted value fitting it**, on words each cell it reads or writes holds if it holds one
(`keccakAt_of_holdsWith`). With `exists_row_of_reached`, an executed `KECCAK` atom at registers
`(g^pc, fp)` is such a row. -/
theorem KeccakTable.keccakAt_row {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {rows : KeccakRows} (T : KeccakTable prog L rows) {pc : ℕ} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags}
    (hf : prog.fetch (addressOfIndex pc) =
      some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction)
    {q : ℕ} (hq : q < rows.length) (hr : rows[q].1 = ⟨addressOfIndex pc, fp⟩)
    {msgs outs : List E} {tokw : E}
    (hmsg : ∀ c : Fin 9, flags.skips c = false → ∀ w,
      L.read (fp * addressOfIndex (keccakMsgOff m0 m1 m2 m3 m4 m5 run b8 c)) = some w →
        w = Core.cells9 msgs c)
    (htok : flags.linked = true → ∀ w, L.read (fp * addressOfIndex tok) = some w → w = tokw)
    (h0 : (flags.sw.isSome || flags.w0) = true → ∀ w, L.read (fp * addressOfIndex out) = some w →
      w = outs.getD 0 0)
    (h1 : (flags.sw.isSome || flags.w1) = true → ∀ w,
      L.read (fp * addressOfIndex (out + 1)) = some w → w = outs.getD 1 0)
    (h2 : flags.more = true → ∀ w, L.read (fp * addressOfIndex (out + 2)) = some w →
      w = outs.getD 2 0) :
    Core.KeccakAt (KeccakTable.tableReader prog L rows) q msgs tokw outs imm flags ∧
      ∃ input, keccakInput flags (Core.cellsOf flags msgs) (K.ofBits imm)
          ((KeccakTable.tableReader prog L rows).prev q) rows[q].2.toList = some input ∧
        (KeccakTable.tableReader prog L rows).out q = keccakF1600 input :=
  keccakAt_of_holdsWith (T.holdsWith_of_row hf hq hr) hmsg htok h0 h1 h2

/-- An unlinked `KECCAK` reads no previous state. -/
theorem keccakInput_unlinked {f : KeccakFlags} (hl : f.linked = false) (cells : Fin 9 → E) (imm : K)
    (prev prev' : KeccakState) (v : List UInt8) :
    keccakInput f cells imm prev v = keccakInput f cells imm prev' v := by
  simp only [KeccakFlagBits.linked, Bool.or_eq_false_iff] at hl
  obtain ⟨⟨⟨hc, hch⟩, hnl⟩, hnr⟩ := hl
  simp [keccakInput, hc, hch, hnl, hnr]

/-- **Through a `KECCAK`** on the run from `(g^0, 1)`: it holds at some position of the table, and
the run goes on at the next pc. -/
theorem SafeReached.keccak {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {rows : KeccakRows} (T : KeccakTable prog L rows) {pc k : ℕ} {fp : K}
    {m0 m1 m2 m3 m4 m5 run b8 tok out imm : ℕ} {flags : KeccakFlags}
    (hf : prog.fetch (addressOfIndex pc) =
      some (OffsetInstruction.keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags).toLeanIsaInstruction)
    (hpc : pc < 2 ^ prog.logSize - 1) (h : SafeReached prog L k ⟨addressOfIndex pc, fp⟩) :
    ∃ k', k = k' + 1 ∧ (∃ p, ∃ hp : p < rows.length, rows[p].1 = ⟨addressOfIndex pc, fp⟩ ∧
      KeccakHoldsWith L fp m0 m1 m2 m3 m4 m5 run b8 tok out imm flags p
        ((KeccakTable.tableReader prog L rows).prev p) rows[p].2
        ((KeccakTable.tableReader prog L rows).out p)) ∧
      SafeReached prog L k' ⟨addressOfIndex (pc + 1), fp⟩ := by
  obtain ⟨k', rfl, -, hs⟩ := h.fallThrough hf hpc rfl
  exact ⟨k', rfl, T.holds_of_reached hf h, hs⟩

/-- **Through a plain instruction** on the run from `(g^0, 1)`: it holds (`InstrHolds`, a
`KECCAK` at some row of the table), and the run goes on at the next pc. -/
theorem SafeReached.plain {κ : ℕ} {prog : LeanIsaProgram} {L : MemoryImage κ}
    {rows : KeccakRows} (T : KeccakTable prog L rows) {pc k : ℕ} {fp : K} {ins : OffsetInstruction}
    (hf : prog.fetch (addressOfIndex pc) = some ins.toLeanIsaInstruction)
    (hpc : pc < 2 ^ prog.logSize - 1) (hj : ins.isJump = false)
    (h : SafeReached prog L k ⟨addressOfIndex pc, fp⟩) :
    ∃ k', k = k' + 1 ∧ InstrHolds L T.reader pc fp ins ∧
      SafeReached prog L k' ⟨addressOfIndex (pc + 1), fp⟩ := by
  cases ins with
  | keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags =>
    obtain ⟨k', rfl, ⟨p, hp, -, hh⟩, hs⟩ := SafeReached.keccak T hf hpc h
    exact ⟨k', rfl, T.keccakRowHolds hp hh, hs⟩
  | jump => simp [OffsetInstruction.isJump] at hj
  | _ =>
    obtain ⟨k', rfl, hh, hs⟩ := h.fallThrough hf hpc hj
    exact ⟨k', rfl, hh, hs⟩

/-- What an instruction holds of the table gives what it `Holds` of the memory: a `KECCAK`
`Holds` of any memory. -/
theorem holds_of_instrHolds {κ : ℕ} {L : MemoryImage κ} {rd : Core.Reader} {pc : ℕ} {fp : K}
    {ins : OffsetInstruction} (h : InstrHolds L rd pc fp ins) : Holds L pc fp ins := by
  cases ins with
  | keccak => trivial
  | _ => exact h

/-- A plain instruction other than a `KECCAK` holds of the table as it `Holds`. -/
theorem instrHolds_of_holds {κ : ℕ} {L : MemoryImage κ} {rd : Core.Reader} {pc : ℕ} {fp : K}
    {ins : OffsetInstruction} (hk : ∀ m0 m1 m2 m3 m4 m5 run b8 tok out imm flags,
      ins ≠ .keccak m0 m1 m2 m3 m4 m5 run b8 tok out imm flags) (h : Holds L pc fp ins) :
    InstrHolds L rd pc fp ins := by
  cases ins with
  | keccak => exact absurd rfl (hk _ _ _ _ _ _ _ _ _ _ _ _)
  | _ => exact h

end

end LeanVM.Guest
