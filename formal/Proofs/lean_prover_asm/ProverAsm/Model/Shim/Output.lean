module

public import Bridge.ProverAsm.Statement.Prove
public import ProverAsm.Model.Orch.Model
public import ProverAsm.Model.Execute.ErrSim

/-!
# A model of the pinned shim's output: the entries' statuses and written words

The pinned shim's `leanvm_prover_prove` (`formal/Bridge/rustc_prover/shim/src/lib.rs`), past
`start` (which zeroes the output's `length` and `fault_pc` and decodes the input) and the rate's
decode, checks the output's buffer, calls `cpu::prove` and maps its result to a status, the
output's two written words and the bytes it copies into the buffer (`proveWrites`):

* a `ProveError` to its status (`INVALID_RATE`, a `FAULT_*` by `fault_status` with the error's `pc`
  in `fault_pc`, `UNCONSTRAINED_READS`, `WITNESS_OUT_OF_RANGE`, `GRIND_FAILED`), `length` `0`;
* a proof to `length` its byte count, then `BUFFER_TOO_SMALL` past the capacity, else `OK` with
  the bytes copied.

`fault_status` is the executor model's `Fault.code`, and on the statement's faults `specCode` is the
end statement's `faultStatus` (`specCode_eq_faultStatus`), so the executor's fault matching
(`ProverAsm.Model.Execute.executeOnce_simE`) is the statement's.

`proveWrites_outcome`: where `cpu::prove`'s result meets `ProveSpec`, the statement's account of
it, the shim's writes are one of `ProveOutcome`'s (`ProverAsm.Statement`), given that the memory
holds them (`OutputWritten`, `BytesAt`). `ProveSpec`'s execution clauses are the conclusions of
`ProverAsm.Model.ExecOrch.prove_outcome_seg`; its clauses on the proof's bytes (`ok`, `outOfRange`,
`grind`) are the transcript's: that the bytes are `Input.proof`'s, which the orchestration's
`specProve_eq_runScript` gives through its stages' contracts.

`leanvm_prover_execute` (`executeWrites`), past `start`, checks the buffer, calls `cpu::execute`
and writes a fault's status and `pc`, or the execution's words (`executionWordsOf`: the step count,
the cell count, the unconstrained reads' count, the cells' limbs, the reads) against the capacity.
`executeWrites_vals` and `executeOutcome_of_vals`: where `cpu::execute`'s result meets
`ExecuteSpec`, the writes are one of `ExecuteOutcome`'s; `executeSpec_of_executeOnce`: the
executor model's serial run meets it (`executeOnce_simE`), its execution's words the statement's
`executionWords` (`executionWordsOf_eq`).
-/

namespace ProverAsm.Model.Shim

open LeanVM LeanVM.Prover ProverAsm.Statement ProverAsm.Model.Orch
open NativeRustcX64

@[expose] public section

/-! ## The statuses -/

/-- `status::OK`. -/
def statusOk : Nat := 0
/-- `status::BUFFER_TOO_SMALL`. -/
def statusBufferTooSmall : Nat := 3
/-- `status::BAD_INPUT`. -/
def statusBadInput : Nat := 1
/-- `status::INVALID_RATE`. -/
def statusInvalidRate : Nat := 16
/-- `status::UNCONSTRAINED_READS`. -/
def statusUnconstrainedReads : Nat := 17
/-- `status::WITNESS_OUT_OF_RANGE`. -/
def statusWitnessOutOfRange : Nat := 18
/-- `status::GRIND_FAILED`. -/
def statusGrindFailed : Nat := 19

/-- **`fault_status`**: a fault's status, `FAULT_*` in the enum's order. -/
def faultStatusOf : Execute.Fault → Nat
  | .conflict .. => 32
  | .wildPointer .. => 33
  | .notInK .. => 34
  | .notAGPower .. => 35
  | .backSolveThroughZero => 36
  | .witness .. => 37
  | .outOfMemory => 38
  | .haltOutsideMain .. => 39
  | .stepLimit => 40
  | .keccakInput => 41

/-- `fault_status` is the executor model's `Fault.code`. -/
theorem faultStatusOf_eq_code (f : Execute.Fault) : faultStatusOf f = f.code := by
  cases f <;> rfl

/-- A fault's status lies in `FAULT_*`'s range. -/
theorem faultStatusOf_mem (f : Execute.Fault) : 32 ≤ faultStatusOf f ∧ faultStatusOf f ≤ 41 := by
  cases f <;> simp [faultStatusOf]

/-- **The executor model's codes of the statement's faults are the end statement's statuses.** -/
theorem specCode_eq_faultStatus (f : Exec.Fault) : Execute.specCode f = faultStatus f := by
  cases f <;> rfl

/-! ## The writes -/

/-- What `leanvm_prover_prove` returns and writes: the status, the output's `length` and
`fault_pc`, and the bytes it copies into the buffer, if any. -/
structure Written where
  status : Nat
  length : Nat
  faultPc : Nat
  bytes : Option (List UInt8)

variable {T : Types}

/-- **`leanvm_prover_prove` past `start` and the rate**: the buffer's check, then `cpu::prove`'s
result `r` (its error, or the proof's bytes) against the buffer's capacity `cap`; `pcOf` and
`faultOf` read `cpu::ExecError`'s `pc` and fault. The fields `start` zeroed stay `0` unless
written. -/
def proveWrites (pcOf : T.ExecError → Nat) (faultOf : T.ExecError → Execute.Fault)
    (buffer cap : Nat) (r : Except (ProveError T) (List UInt8)) : Written :=
  if cap ≠ 0 ∧ buffer = 0 then ⟨statusBadInput, 0, 0, none⟩
  else
    match r with
    | .error (.invalidRate _) => ⟨statusInvalidRate, 0, 0, none⟩
    | .error (.execution e) => ⟨faultStatusOf (faultOf e), 0, pcOf e, none⟩
    | .error (.unconstrainedReads _) => ⟨statusUnconstrainedReads, 0, 0, none⟩
    | .error (.witnessOutOfRange _) => ⟨statusWitnessOutOfRange, 0, 0, none⟩
    | .error .grindFailed => ⟨statusGrindFailed, 0, 0, none⟩
    | .ok proof =>
      if cap < proof.length then ⟨statusBufferTooSmall, proof.length, 0, none⟩
      else ⟨statusOk, proof.length, 0, some proof⟩

/-! ## The statement's account of `cpu::prove`'s result -/

/-- **What the statement says of `cpu::prove`'s result `r` on the input `x`**: an invalid rate
exactly at a rate outside `1..=4`; unconstrained reads or a fault only where `Exec.execute` fails,
the fault at its `pc` with its code or past an unwritten read (`ExecOrch.prove_outcome_seg`'s
conclusions); a proof only of `Input.proof`'s bytes, and `WitnessOutOfRange` or `GrindFailed` only
where `Exec.execute` gives an execution of which the statement's prover makes no proof (the
transcript's). -/
structure ProveSpec (pcOf : T.ExecError → Nat) (faultOf : T.ExecError → Execute.Fault)
    (x : Input) (r : Except (ProveError T) (List UInt8)) : Prop where
  invalidRate : ∀ ρ, r = .error (.invalidRate ρ) → ¬ x.RateOk
  rate : ∀ e, r = .error e → (∀ ρ, e ≠ .invalidRate ρ) → x.RateOk
  unconstrained : ∀ cells, r = .error (.unconstrainedReads cells) → x.ReadsUnwritten
  execution : ∀ err, r = .error (.execution err) →
    (∃ f, x.execution = .error (pcOf err, f) ∧ Execute.specCode f = some (faultOf err).code) ∨
      x.ReadsUnwritten
  outOfRange : ∀ mu, r = .error (.witnessOutOfRange mu) →
    (∃ t, x.execution = .ok t) ∧ x.proof = none
  grind : r = .error .grindFailed → (∃ t, x.execution = .ok t) ∧ x.proof = none
  ok : ∀ bytes, r = .ok bytes → x.proof = some bytes

/-- **The statuses' values**: `ProveOutcome` on the shim's writes, the memory aside. -/
def ProveVals (x : Input) (cap : Nat) (w : Written) : Prop :=
  (w.status = 0 ∧ ∃ bytes, x.proof = some bytes ∧ w.length = bytes.length ∧ w.faultPc = 0 ∧
    w.bytes = some bytes) ∨
  (w.status = 3 ∧ ∃ bytes, x.proof = some bytes ∧ cap < bytes.length ∧
    w.length = bytes.length ∧ w.faultPc = 0) ∨
  (w.status = 16 ∧ ¬ x.RateOk ∧ w.length = 0 ∧ w.faultPc = 0) ∨
  (w.status = 17 ∧ x.RateOk ∧ x.ReadsUnwritten ∧ w.length = 0 ∧ w.faultPc = 0) ∨
  ((w.status = 18 ∨ w.status = 19) ∧ x.RateOk ∧ (∃ t, x.execution = .ok t) ∧ x.proof = none ∧
    w.length = 0 ∧ w.faultPc = 0) ∨
  (x.RateOk ∧ x.FaultsWith w.status w.faultPc ∧ w.length = 0)

/-- **The shim's writes are one of `ProveOutcome`'s**, the memory aside: on an output whose buffer
of nonzero capacity is nonzero, where `cpu::prove`'s result meets `ProveSpec`. -/
theorem proveWrites_vals {pcOf : T.ExecError → Nat} {faultOf : T.ExecError → Execute.Fault}
    {x : Input} {r : Except (ProveError T) (List UInt8)} (h : ProveSpec pcOf faultOf x r) {buffer cap : Nat}
    (hbuf : cap ≠ 0 → buffer ≠ 0) : ProveVals x cap (proveWrites pcOf faultOf buffer cap r) := by
  have hb : ¬ (cap ≠ 0 ∧ buffer = 0) := fun ⟨h1, h2⟩ ↦ hbuf h1 h2
  unfold proveWrites
  simp only [hb, ↓reduceIte]
  unfold ProveVals
  rcases r with e | proof
  · have hok : (∀ ρ, e ≠ .invalidRate ρ) → x.RateOk := h.rate e rfl
    cases e with
    | invalidRate ρ =>
      exact .inr (.inr (.inl ⟨rfl, h.invalidRate ρ rfl, rfl, rfl⟩))
    | execution err =>
      have hr : x.RateOk := hok fun _ h ↦ by cases h
      dsimp only
      refine .inr (.inr (.inr (.inr (.inr ⟨hr, ⟨(faultStatusOf_mem _).1, (faultStatusOf_mem _).2,
        ?_⟩, rfl⟩))))
      rcases h.execution err rfl with ⟨f, hf, hc⟩ | hu
      · refine .inl ⟨pcOf err, f, hf, ?_, rfl⟩
        rw [← specCode_eq_faultStatus, hc, faultStatusOf_eq_code]
      · exact .inr hu
    | unconstrainedReads cells =>
      have hr : x.RateOk := hok fun _ h ↦ by cases h
      exact .inr (.inr (.inr (.inl ⟨rfl, hr, h.unconstrained cells rfl, rfl, rfl⟩)))
    | witnessOutOfRange mu =>
      have hr : x.RateOk := hok fun _ h ↦ by cases h
      obtain ⟨ht, hp⟩ := h.outOfRange mu rfl
      exact .inr (.inr (.inr (.inr (.inl ⟨.inl rfl, hr, ht, hp, rfl, rfl⟩))))
    | grindFailed =>
      have hr : x.RateOk := hok fun _ h ↦ by cases h
      obtain ⟨ht, hp⟩ := h.grind rfl
      exact .inr (.inr (.inr (.inr (.inl ⟨.inr rfl, hr, ht, hp, rfl, rfl⟩))))
  · have hp := h.ok proof rfl
    dsimp only
    split_ifs with hc
    · exact .inr (.inl ⟨rfl, proof, hp, hc, rfl, rfl⟩)
    · exact .inl ⟨rfl, proof, hp, rfl, rfl, rfl⟩

/-- **The shim's writes, held in memory, are one of `ProveOutcome`'s.** Where the memory `d` after
the call holds the written `length` and `fault_pc` at the output's struct `outp` and, under `OK`,
the copied bytes at the buffer `buf`, the status is one `ProveOutcome` allows. -/
theorem proveOutcome_of_vals {x : Input} {cap : Nat} {w : Written} (hv : ProveVals x cap w)
    {d : DataMem} {outp buf : BitVec 64} (hw : OutputWritten d outp w.length w.faultPc)
    (hbytes : ∀ bs, w.bytes = some bs → BytesAt d buf bs) :
    ProveOutcome x outp buf cap d w.status := by
  unfold ProveOutcome
  rcases hv with ⟨hs, bs, hp, hl, hf, hb⟩ | ⟨hs, bs, hp, hc, hl, hf⟩ | ⟨hs, hr, hl, hf⟩ |
    ⟨hs, hr, hu, hl, hf⟩ | ⟨hs, hr, ht, hp, hl, hf⟩ | ⟨hr, hF, hl⟩
  · rw [hl, hf] at hw
    exact .inl ⟨hs, bs, hp, hw, hbytes bs hb⟩
  · rw [hl, hf] at hw
    exact .inr (.inl ⟨hs, bs, hp, hc, hw⟩)
  · rw [hl, hf] at hw
    exact .inr (.inr (.inr (.inl ⟨hs, hr, hw⟩)))
  · rw [hl, hf] at hw
    exact .inr (.inr (.inr (.inr (.inl ⟨hs, hr, hu, hw⟩))))
  · rw [hl, hf] at hw
    exact .inr (.inr (.inr (.inr (.inr (.inl ⟨hs, hr, ht, hp, hw⟩)))))
  · rw [hl] at hw
    exact .inr (.inr (.inr (.inr (.inr (.inr ⟨hr, w.faultPc, hF, hw⟩)))))

/-- **`leanvm_prover_prove`'s status is one `ProveOutcome` allows**, past `start` and the rate: on
an output whose buffer of nonzero capacity is nonzero (`OutputAt`), where `cpu::prove`'s result
meets `ProveSpec` and the memory holds the shim's writes. -/
theorem proveWrites_outcome {pcOf : T.ExecError → Nat} {faultOf : T.ExecError → Execute.Fault}
    {x : Input} {r : Except (ProveError T) (List UInt8)} (h : ProveSpec pcOf faultOf x r) {cap : Nat}
    {d : DataMem} {outp buf : BitVec 64} (hbuf : cap ≠ 0 → buf ≠ 0)
    (hw : OutputWritten d outp (proveWrites pcOf faultOf buf.toNat cap r).length
      (proveWrites pcOf faultOf buf.toNat cap r).faultPc)
    (hbytes : ∀ bs, (proveWrites pcOf faultOf buf.toNat cap r).bytes = some bs → BytesAt d buf bs) :
    ProveOutcome x outp buf cap d (proveWrites pcOf faultOf buf.toNat cap r).status :=
  proveOutcome_of_vals (proveWrites_vals h fun hc hz ↦ hbuf hc (BitVec.eq_of_toNat_eq hz)) hw
    hbytes


/-! ## `leanvm_prover_execute` -/

/-- **The words `leanvm_prover_execute` writes** of an execution: the step count, the memory's
cell count, the unconstrained reads' count, each cell's three words (`to_limbs`), then the
unconstrained reads' cells. -/
def executionWordsOf (x : Execute.Execution) : List Nat :=
  [x.cycles, x.mem.len, x.unconstrainedReads.size] ++
    (List.range x.mem.len).flatMap (fun i ↦ limbWords (x.mem.word i)) ++
    x.unconstrainedReads.toList

/-- What `leanvm_prover_execute` returns and writes: the status, the output's `length` and
`fault_pc`, and the words it writes into the buffer, if any. -/
structure WrittenWords where
  status : Nat
  length : Nat
  faultPc : Nat
  words : Option (List Nat)

/-- **`leanvm_prover_execute` past `start`**: the buffer's check (a capacity below `2^32`, a buffer
of nonzero capacity nonzero and aligned), then `cpu::execute`'s result `r` against the capacity
`cap`, in words. -/
def executeWrites (buffer cap : Nat) (r : Except Execute.ExecError Execute.Execution) :
    WrittenWords :=
  if cap / 2 ^ 32 ≠ 0 ∨ (cap ≠ 0 ∧ (buffer = 0 ∨ buffer % 8 ≠ 0)) then ⟨statusBadInput, 0, 0, none⟩
  else
    match r with
    | .error e => ⟨faultStatusOf e.fault, 0, e.pc, none⟩
    | .ok x =>
      let ws := executionWordsOf x
      if cap < ws.length then ⟨statusBufferTooSmall, ws.length, 0, none⟩
      else ⟨statusOk, ws.length, 0, some ws⟩

/-- An execution with no unconstrained read, the statement's step count and memory image, is
written as the statement's `executionWords`. -/
theorem executionWordsOf_eq {prog : LeanVM.Semantics.LeanIsaProgram} {x : Execute.Execution}
    {t : LeanVM.Semantics.Execution prog} (hr : x.unconstrainedReads = #[])
    (hc : x.cycles = t.stepCount) (hl : x.mem.len = 2 ^ t.logMemorySize)
    (hw : ∀ i : Fin (2 ^ t.logMemorySize), x.mem.word i = t.memory i) :
    executionWordsOf x = executionWords t := by
  unfold executionWordsOf executionWords
  rw [hr, hc, hl]
  simp only [Array.size_empty, List.append_nil]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  congr 1
  funext i
  rw [hw i]

/-- **What the statement says of `cpu::execute`'s result `r` on `x`**: where it is an execution,
`Exec.execute` gives one it carries, or read an unwritten cell, which the execution records; where
it is an error, `Exec.execute` fails at its `pc` with a fault of its code, or on an unwritten
cell (`ProverAsm.Model.Execute.executeOnce_simE`). -/
def ExecuteSpec (x : Input) (r : Except Execute.ExecError Execute.Execution) : Prop :=
  match r with
  | .ok e =>
    (∃ t, x.execution = .ok t ∧ e.unconstrainedReads = #[] ∧ e.cycles = t.stepCount ∧
      e.mem.len = 2 ^ t.logMemorySize ∧ ∀ i : Fin (2 ^ t.logMemorySize), e.mem.word i = t.memory i) ∨
      (x.ReadsUnwritten ∧ e.unconstrainedReads ≠ #[])
  | .error err =>
    (∃ f, x.execution = .error (err.pc, f) ∧ Execute.specCode f = some err.fault.code) ∨
      x.ReadsUnwritten

/-- **The execution entry's status and words**: `ExecuteOutcome`'s, the memory aside. -/
def ExecuteVals (x : Input) (cap : Nat) (w : WrittenWords) : Prop :=
  (w.status = 0 ∧ ∃ ws, w.words = some ws ∧ w.length = ws.length ∧ w.faultPc = 0 ∧
    ((∃ t, x.execution = .ok t ∧ ws = executionWords t) ∨ (x.ReadsUnwritten ∧ ws.getD 2 0 ≠ 0))) ∨
  (w.status = 3 ∧ cap < w.length ∧ w.faultPc = 0 ∧
    ((∃ t, x.execution = .ok t ∧ w.length = (executionWords t).length) ∨ x.ReadsUnwritten)) ∨
  (x.FaultsWith w.status w.faultPc ∧ w.length = 0)

/-- **The execution entry's writes are one of `ExecuteOutcome`'s**, the memory aside: on a buffer
below `2^32` words, of nonzero capacity nonzero and aligned. -/
theorem executeWrites_vals {x : Input} {r : Except Execute.ExecError Execute.Execution}
    (h : ExecuteSpec x r) {buffer cap : Nat} (hcap : cap < 2 ^ 32)
    (hbuf : cap ≠ 0 → buffer ≠ 0 ∧ buffer % 8 = 0) :
    ExecuteVals x cap (executeWrites buffer cap r) := by
  have hb : ¬ (cap / 2 ^ 32 ≠ 0 ∨ (cap ≠ 0 ∧ (buffer = 0 ∨ buffer % 8 ≠ 0))) := by
    rintro (h1 | ⟨h1, h2 | h2⟩)
    · exact h1 (Nat.div_eq_of_lt hcap)
    · exact (hbuf h1).1 h2
    · exact h2 (hbuf h1).2
  unfold executeWrites
  simp only [hb, ↓reduceIte]
  unfold ExecuteVals
  rcases r with err | e
  · dsimp only
    refine .inr (.inr ⟨⟨(faultStatusOf_mem _).1, (faultStatusOf_mem _).2, ?_⟩, rfl⟩)
    rcases h with ⟨f, hf, hc⟩ | hu
    · refine .inl ⟨err.pc, f, hf, ?_, rfl⟩
      rw [← specCode_eq_faultStatus, hc, faultStatusOf_eq_code]
    · exact .inr hu
  · dsimp only
    rcases h with ⟨t, ht, hr, hc, hl, hw⟩ | ⟨hu, hne⟩
    · have hws := executionWordsOf_eq hr hc hl hw
      split_ifs with hcap'
      · exact .inr (.inl ⟨rfl, hcap', rfl, .inl ⟨t, ht, by rw [hws]⟩⟩)
      · exact .inl ⟨rfl, _, rfl, rfl, rfl, .inl ⟨t, ht, hws⟩⟩
    · split_ifs with hcap'
      · exact .inr (.inl ⟨rfl, hcap', rfl, .inr hu⟩)
      · refine .inl ⟨rfl, _, rfl, rfl, rfl, .inr ⟨hu, ?_⟩⟩
        show e.unconstrainedReads.size ≠ 0
        exact fun h0 ↦ hne (Array.eq_empty_of_size_eq_zero h0)

/-- **The execution entry's writes, held in memory, are one of `ExecuteOutcome`'s.** -/
theorem executeOutcome_of_vals {x : Input} {cap : Nat} {w : WrittenWords} (hv : ExecuteVals x cap w)
    {d : DataMem} {outp buf : BitVec 64} (hw : OutputWritten d outp w.length w.faultPc)
    (hwords : ∀ ws, w.words = some ws → WordsAt (fun _ ↦ True) d buf ws) :
    ExecuteOutcome x outp buf cap d w.status := by
  unfold ExecuteOutcome
  rcases hv with ⟨hs, ws, hws, hl, hf, h⟩ | ⟨hs, hc, hf, h⟩ | ⟨hF, hl⟩
  · rw [hl, hf] at hw
    exact .inl ⟨hs, ws, hw, hwords ws hws, h⟩
  · rw [hf] at hw
    refine .inr (.inl ⟨hs, w.length, hc, hw, ?_⟩)
    rcases h with ⟨t, ht, hl⟩ | hu
    · exact .inl ⟨t, ht, hl⟩
    · exact .inr hu
  · rw [hl] at hw
    exact .inr (.inr (.inr ⟨w.faultPc, hF, hw⟩))

/-- **`cpu::execute`'s serial run meets `ExecuteSpec`**: on a program of fewer than `2^30`
instructions with streams of distinct names, from a plan of its tabulated program, the executor
model's `execute_once` (`executeOnce_simE`). -/
theorem executeSpec_of_executeOnce {G : Type} [Execute.GPowTable G] [Execute.LawfulGPowTable G]
    {x : Input} (hlog : x.prog.logSize < 30) {C : Exec.Ctx} (hC : Exec.Ctx.of x.prog x.adv = .ok C)
    {names : Array String} {plan : Execute.Plan} (hP : Execute.PlanRel names plan C)
    (hstr : Execute.StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = x.adv.mainFrame)
    {witness : List (String × List (List LeanVM.Parameters.E))} (hw : (witness.map (·.1)).Nodup) :
    ExecuteSpec x (Execute.executeOnce G plan witness (x.input.word0, x.input.word1)) := by
  have h := Execute.executeOnce_simE (T := G) (pi := x.input) hlog hC hP hstr hmf hw
  unfold ExecuteSpec
  simp only [Input.execution]
  revert h
  generalize Execute.executeOnce G plan witness (x.input.word0, x.input.word1) = r
  intro h
  cases hS : Exec.execute x.prog x.input x.adv with
  | ok t =>
    rw [hS] at h
    obtain ⟨e, rfl, hr, hc, hl, hw'⟩ := h
    exact .inl ⟨t, rfl, hr, hc, hl, hw'⟩
  | error pf =>
    rw [hS] at h
    obtain ⟨p, f⟩ := pf
    have hu : ∀ c, f = .unwrittenRead c → x.ReadsUnwritten := fun c hc ↦
      ⟨p, c, by unfold Input.execution; rw [hS, hc]⟩
    rcases h with ⟨err, rfl, ⟨c, hc⟩ | ⟨hp, hcode⟩⟩ | ⟨⟨c, hc⟩, e, rfl, hb⟩
    · exact .inr (hu c hc)
    · exact .inl ⟨f, by rw [hp], hcode⟩
    · exact .inr ⟨hu c hc, hb⟩

end

end ProverAsm.Model.Shim
