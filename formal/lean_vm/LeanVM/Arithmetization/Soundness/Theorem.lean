/-
  LeanVM.Arithmetization.Soundness.Theorem

  Constraint soundness: a witness satisfying the constraint statement of well-formed bytecode
  represents a valid execution.

  The state channel of a satisfying witness: every row of the six tables is a step of the program
  over the committed image, and the balanced state pair contains a run from the initial to the
  final registers.

  The walk decomposition of a balanced state channel: edges that are steps, whose pushed and
  pulled states balance against a start and the final registers, contain a run from the start to
  the final registers, each of whose steps is an edge.
-/

module

import LeanVM.Arithmetization.Completeness.Theorem
public import LeanVM.Arithmetization.Statement
import LeanVM.Arithmetization.Soundness.MemChannel
public import LeanVM.Arithmetization.Soundness.Bus
import LeanVM.Arithmetization.Soundness.BytecodeChannel
public import Statement.LeanIsa
public import LeanVM.Facts.IsaWith
import Mathlib.Data.Nat.Init

@[expose] public section

/-!
# The walk decomposition of the state channel

At leanVM main `40f877dc2c858f013c5974ab71ca594b31a7aec9`. Specification Proposition 6.1
(`doc/leanvm/body/06-bus-interactions.tex`, §6.1), stated over an abstract list of edges so that
`Soundness.Theorem` applies it to the rows of the six tables. It uses only the semantics'
`run`, nothing about the witness.

**The statement.** Each edge `e` of a list `E` is a step of the machine,
`step prog L (src e) = some (dst e)`. If the start `s` together with
the edges' targets is a permutation of the final registers together with the edges' sources (the
state pair balances, the verifier pushing `s = (1, 1)` and pulling `(g^(N_prog - 1), 1)`), then
`run` reaches the final registers from `s`, and each of its steps is an edge.

**The proof** follows the walk from `s` and cuts it at its first visit of the final registers
(the Proposition's `push(r_i) ≠ final` for `i < L`): if `s` is final the run is empty; otherwise
`s` must be pulled by an edge `e`, whose removal leaves the same balance with start `dst e` and
one edge fewer, and `run` steps from `s`, which is not the final state, along `e`. The edges never
used are closed walks, about which nothing is claimed; what follows the first visit of the final
registers is one of them.

**Under any semantics of `KECCAK`** (`exists_runB_of_perm`): the same, for the steps and runs
of a semantics `S` (`Statement.LeanIsa`: `stepB S`, `runB S`), the deployed one or the
reduction-blind `keccakFree`.

## Wrong readings excluded

* The run stops at the first visit of the final registers: a walk that passes through
  `(g^(N_prog - 1), 1)` and continues is not a `run`, which halts there; the cut makes it one.
* A visit of the last slot with another frame pointer is not a visit of the final registers: the
  run steps from there like from any other slot, and so may an edge.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics

/-- Away from the final state, a run under the semantics `S` takes a step. -/
theorem runB_succ_of_ne (S : KeccakSem) {prog : LeanIsaProgram} {κ : ℕ} {L : MemoryImage κ} {r : Registers K}
    (h : r ≠ Registers.final prog) (n : ℕ) :
    runB S prog L (n + 1) r = stepB S prog L r >>= runB S prog L n := by
  rw [runB, ite_eq_right h]

/-- **Specification Proposition 6.1, the walk decomposition**, under any semantics `S` of
`KECCAK`: edges that are steps, balanced against a start `s` and the final registers, contain a
run from `s` to the final registers, the walk from `s` cut at its first visit of them; each step
of the run is an edge. -/
theorem exists_runB_of_perm (S : KeccakSem) {α : Type*} {prog : LeanIsaProgram} {κ : ℕ} {L :
    MemoryImage κ}
    (src dst : α → Registers K) (E : List α)
    (hE : ∀ e ∈ E, stepB S prog L (src e) = some (dst e))
    (s : Registers K) (hbal : (s :: E.map dst).Perm (Registers.final prog :: E.map src)) :
    ∃ n, runB S prog L n s = some (Registers.final prog) ∧
      ∀ k < n, ∃ e ∈ E, runB S prog L k s = some (src e) ∧
        runB S prog L (k + 1) s = some (dst e) := by
  induction hlen : E.length using Nat.strong_induction_on generalizing E s with
  | _ len ih =>
    by_cases hs : s = Registers.final prog
    · exact ⟨0, by rw [hs]; rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero k)⟩
    have hmem : s ∈ E.map src := by
      have := hbal.subset List.mem_cons_self
      rcases List.mem_cons.mp this with h | h
      · exact absurd h hs
      · exact h
    obtain ⟨e, he, hse⟩ := List.mem_map.mp hmem
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem he
    have hbal' : (dst e :: (l₁ ++ l₂).map dst).Perm (Registers.final prog :: (l₁ ++ l₂).map src) := by
      have h1 : (s :: (l₁ ++ e :: l₂).map dst).Perm (s :: dst e :: (l₁ ++ l₂).map dst) := by
        refine List.Perm.cons _ ?_
        rw [List.map_append, List.map_cons, List.map_append]
        exact List.perm_middle
      have h2 : (Registers.final prog :: (l₁ ++ e :: l₂).map src).Perm
          (s :: Registers.final prog :: (l₁ ++ l₂).map src) := by
        rw [List.map_append, List.map_cons, hse, List.map_append]
        exact (List.Perm.cons _ List.perm_middle).trans (List.Perm.swap _ _ _)
      exact (h1.symm.trans (hbal.trans h2)).cons_inv
    have hE' : ∀ e' ∈ l₁ ++ l₂, stepB S prog L (src e') = some (dst e') :=
      fun e' he' ↦ hE e' (by
        rcases List.mem_append.mp he' with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    obtain ⟨n, hn, hsteps⟩ := ih (l₁ ++ l₂).length (by simp at hlen ⊢; omega) (l₁ ++ l₂) hE'
      (dst e) hbal' rfl
    have hstep := hE e he
    rw [hse] at hstep
    have hrun : ∀ k, runB S prog L (k + 1) s = runB S prog L k (dst e) := fun k ↦ by
      rw [runB_succ_of_ne S hs, hstep]; rfl
    refine ⟨n + 1, by rw [hrun]; exact hn, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · exact ⟨e, he, by rw [hse]; rfl, by rw [hrun]; rfl⟩
    · obtain ⟨e', he', h1, h2⟩ := hsteps k (by omega)
      refine ⟨e', ?_, by rw [hrun]; exact h1, by rw [hrun]; exact h2⟩
      rcases List.mem_append.mp he' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

end LeanVM.Arithmetization

@[expose] public section

/-!
# The state channel

At leanVM main `40f877dc2c858f013c5974ab71ca594b31a7aec9` and Clean pin `b41c196b`. Specification
Proposition 6.1 (`doc/leanvm/body/06-bus-interactions.tex`, §6.1), as `exists_run_of_balanced`. It
assumes the constraint statement `SatisfiedBy` alone, nothing of the program, and serves
`constraintSoundness`.

**The rows are steps** (`opRecs_step`). For a row of the six tables, the table's `Assumptions`
are `SatisfiedBy.keccak_valid` (`assumptions_of_keccakRowsValid`), its constraints are
`SatisfiedBy.constraints`, and the guarantees of its pulls are the two lookup theorems
(`mem_channel_sound`, `bytecode_guarantee`; every interaction is on one of the six channels,
`ChannelOk`). The table's soundness (`Soundness.Rows`) makes the row execute an instruction encoded
by its bytecode read, which `opRecs_bc_sound` makes the program's at the row's counter: the row is
`step prog L` from its pulled state to its pushed state, `L` the image the data names.

**The run** (`exists_run_of_balanced`, Proposition 6.1). The state pair pushes `(1, 1)` (the
verifier) and the rows' successors, and pulls `(g^(N_prog - 1), 1)` (the verifier) and the rows'
states; its balance is the hypothesis of `exists_runB_of_perm` (`Soundness.Theorem`) over the rows,
which yields a run from `Registers.initial` to `Registers.final prog`, the walk from the initial state cut at
its first visit of the final state, each of whose steps is a row (`exists_walk`, which
`Soundness.Theorem` uses for `AssignmentRepresents`). Every state before the cut is not the final
state, so `run`, which halts in the final state only, steps from it; a row at the last slot in
another frame is a step like any other.

**Under any semantics** (`RowsStep`, `exists_walkB`): the same, for
rows that are steps of a semantics `S` of `KECCAK`, such as the deployed one under the `KECCAK`
validity (`rowsStep_deployed`).

## Wrong readings excluded

* The state pull carries no guarantee: nothing is claimed of a pulled state
  except through the walk; the rows not on the run are closed walks.
* No row is excluded at the last slot: the machine halts in the final state, `(g^(N_prog - 1), 1)`,
  and a row at the last slot in another frame is a step of the program, which a valid execution
  may take (leanVM's `halts_in_the_final_state`, `crates/lean_vm_core/src/cpu/mod.rs`).
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics
open Air.Flat (Component EnsembleWitness)

variable {prog : LeanIsaProgram} {κ : ℕ} {input : PublicInput} {w : EnsembleWitness (leanIsaEnsemble prog κ)}

/-! ## The rows are steps -/

/-- The interactions of a row of a witness's table are interactions of the witness. -/
theorem eval_mem_interactions {t : Air.Flat.Table K} (ht : t ∈ w.tables) {row : Array K}
    (hrow : row ∈ t.table) {a : AbstractInteraction K}
    (ha : a ∈ t.component.operations.interactions) :
    a.eval (t.environment row) ∈ w.interactions := by
  unfold EnsembleWitness.interactions
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, ht, ?_⟩)
  unfold Air.Flat.Table.interactions
  exact List.mem_flatMap.mpr ⟨row, hrow, List.mem_map_of_mem ha⟩

/-- The pulls of a row of the six tables have their guarantees: the memory reads are the image's
words (`mem_channel_sound`) and the bytecode entry decodes (`bytecode_guarantee`). -/
theorem opRecs_guarantees (h : SatisfiedByB prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) {p : Air.Flat.Table K × Array K} (hp : p ∈ opPairs w) :
    p.1.component.operations.FullGuarantees (p.1.environment p.2) := by
  obtain ⟨ht, hrow⟩ := mem_opPairs hp
  have ht' := List.mem_of_mem_take ht
  have hdata := environment_data ht' p.2
  intro a ha
  have hmem := eval_mem_interactions ht' hrow ha
  rcases (hf p hp).2.2.2.2.1 a ha with hc | hc | hc
  · obtain ⟨ch, mult, msg, ag⟩ := a
    dsimp only at hc
    subst hc
    intro _ hmult
    rw [hdata]
    exact mem_channel_sound h _ hmem rfl hmult _
      (by rw [ProvableType.toElements_fromElements]; rfl)
  · obtain ⟨ch, mult, msg, ag⟩ := a
    dsimp only at hc
    subst hc
    intro _ _
    rw [hdata]
    exact bytecode_guarantee h _ hmem rfl _
      (by rw [ProvableType.toElements_fromElements]; rfl)
  · exact fun _ ↦ hc _ _ _

/-- **Every row of the six tables is a step of the program** over the image the data names, from
its pulled state to its pushed state; its counter is a slot `g^k` of the program, and unless the
program holds a `JUMP` there the successor is the fall-through. -/
theorem opRecs_step (h : SatisfiedBy prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) {p : Air.Flat.Table K × Array K} (hp : p ∈ opPairs w) :
    step prog (imageOf w.data).2 (f p).src = some (f p).next ∧
      ∃ k : Fin (2 ^ prog.logSize), (f p).pc = addressOfIndex k ∧
        ((prog.instructions k).opcode ≠ .jump → (f p).next = ⟨g * (f p).pc, (f p).fp⟩) := by
  obtain ⟨ht, hrow⟩ := mem_opPairs hp
  have ht' := List.mem_of_mem_take ht
  have ha := p.1.circuitAssumptions_of_assumptions
    (assumptions_of_keccakRowsValid h.keccak_valid p.1 ht') p.2 hrow
  have hc := h.constraints p.1 ht' p.2 hrow
  obtain ⟨ins, he, hexec, hnj⟩ := (hf p hp).2.2.2.2.2.1 ha hc (opRecs_guarantees h.toB hf hp)
  obtain ⟨k, hpc, hek⟩ := opRecs_bc_sound h.toB hf hp
  have hins : prog.instructions k = ins := entry_injective (hek.symm.trans he)
  refine ⟨?_, k, hpc, fun hj ↦ hnj (hins ▸ hj)⟩
  have hfetch : prog.fetch (f p).src.pc = some ins := by
    rw [show (f p).src.pc = (f p).pc from rfl, hpc, LeanIsaProgram.fetch_gpow, hins]
  rw [step_of_fetch_eq_some hfetch]
  exact hexec

/-- **Every row of the six tables is a step under the semantics `S`**, from its pulled state to
its pushed state; its counter is a slot of the program, and the successor is the fall-through
unless the program holds a `JUMP` there. -/
def RowsStep (S : KeccakSem) (w : EnsembleWitness (leanIsaEnsemble prog κ))
    (f : Air.Flat.Table K × Array K → RowRec) : Prop :=
  ∀ p ∈ opPairs w, stepB S prog (imageOf w.data).2 (f p).src = some (f p).next ∧
    ∃ k : Fin (2 ^ prog.logSize), (f p).pc = addressOfIndex k ∧
      ((prog.instructions k).opcode ≠ .jump → (f p).next = ⟨g * (f p).pc, (f p).fp⟩)

/-- The rows are steps of the deployed semantics. -/
theorem rowsStep_deployed (h : SatisfiedBy prog input w)
    {f : Air.Flat.Table K × Array K → RowRec} (hf : OpRecs w f) : RowsStep keccakDeployed w f :=
  fun _ hp ↦ by
    rw [stepB_deployed]
    exact opRecs_step h hf hp

/-! ## The state pair -/

/-- A state message as an array. -/
def regsArr (r : Registers K) : Array K := #[r.pc, r.fp]

/-- The state of a state message, `0` for a missing coordinate. -/
def arrRegs (a : Array K) : Registers K := ⟨a.getD 0 0, a.getD 1 0⟩

/-- Reading a state message back gives the state. -/
theorem arrRegs_regsArr (r : Registers K) : arrRegs (regsArr r) = r := rfl

/-- **The states a satisfying witness pushes**: the verifier's `(1, 1)` and the rows'
successors. -/
theorem statePush_eq (h : SatisfiedByB prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) :
    messagesOn w StatePush.toRaw =
      regsArr Registers.initial :: (opPairs w).map fun p ↦ regsArr (f p).next := by
  obtain ⟨mfin, bfin, hall⟩ := allSends_eq h hf
  rw [messagesOn_eq_chanOf, chanOf_allSends _ hall]
  simp only [Channel.toRaw_name]
  rw [chanOf_verifier_statePush,
    chanOf_memSeed_eq_nil _ _ (by simp [StatePush, MemPull]) (by simp [StatePush, MemPush]),
    chanOf_bcSeed_eq_nil _ (by simp [StatePush, BytecodePull]) (by simp [StatePush, BytecodePush])]
  have hrow : ∀ p, chanOf StatePush.name (f p).sends = [regsArr (f p).next] := fun p ↦ by
    rw [RowRec.chanOf_sends_of_ne _ (by simp [StatePush, MemPull]) (by simp [StatePush, MemPush])]
    exact sendsOf_statePush _ _ _ _ _ _
  simp only [hrow, List.append_nil, flatMap_singleton_eq_map']
  rfl

/-- **The states a satisfying witness pulls**: the verifier's final registers and the rows'
states. -/
theorem statePull_eq (h : SatisfiedByB prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) :
    messagesOn w StatePull.toRaw =
      regsArr (Registers.final prog) :: (opPairs w).map fun p ↦ regsArr (f p).src := by
  obtain ⟨mfin, bfin, hall⟩ := allSends_eq h hf
  rw [messagesOn_eq_chanOf, chanOf_allSends _ hall]
  simp only [Channel.toRaw_name]
  rw [chanOf_verifier_statePull,
    chanOf_memSeed_eq_nil _ _ (by simp [StatePull, MemPull]) (by simp [StatePull, MemPush]),
    chanOf_bcSeed_eq_nil _ (by simp [StatePull, BytecodePull]) (by simp [StatePull, BytecodePush])]
  have hrow : ∀ p, chanOf StatePull.name (f p).sends = [regsArr (f p).src] := fun p ↦ by
    rw [RowRec.chanOf_sends_of_ne _ (by simp [StatePull, MemPull]) (by simp [StatePull, MemPush])]
    exact sendsOf_statePull _ _ _ _ _ _
  simp only [hrow, List.append_nil, flatMap_singleton_eq_map']
  rfl

/-! ## The run -/

/-- **The walk of a witness**, under any semantics `S` its rows are steps of: records for its
rows and a run under `S` from the initial to the final registers over the image the data names,
each of whose steps is a row. -/
theorem exists_walkB (S : KeccakSem) (h : SatisfiedByB prog input w)
    (hS : ∀ f, OpRecs w f → RowsStep S w f) :
    ∃ f, OpRecs w f ∧ ∃ n, runB S prog (imageOf w.data).2 n Registers.initial = some (Registers.final prog) ∧
      ∀ k < n, ∃ p ∈ opPairs w, runB S prog (imageOf w.data).2 k Registers.initial = some (f p).src ∧
        runB S prog (imageOf w.data).2 (k + 1) Registers.initial = some (f p).next := by
  obtain ⟨f, hf⟩ := exists_opRecs w
  refine ⟨f, hf, ?_⟩
  have hb := h.state_balanced
  unfold BalancedPair at hb
  rw [statePush_eq h hf, statePull_eq h hf] at hb
  have hperm := hb.map arrRegs
  simp only [List.map_cons, List.map_map, Function.comp_def, arrRegs_regsArr] at hperm
  exact exists_runB_of_perm S (fun p ↦ (f p).src) (fun p ↦ (f p).next) (opPairs w)
    (fun p hp ↦ (hS f hf p hp).1) Registers.initial hperm

/-- **The walk of a satisfying witness**: records for its rows and a run from the initial to the
final registers over the image the data names, each of whose steps is a row. -/
theorem exists_walk (h : SatisfiedBy prog input w) :
    ∃ f, OpRecs w f ∧ ∃ n, run prog (imageOf w.data).2 n Registers.initial = some (Registers.final prog) ∧
      ∀ k < n, ∃ p ∈ opPairs w, run prog (imageOf w.data).2 k Registers.initial = some (f p).src ∧
        run prog (imageOf w.data).2 (k + 1) Registers.initial = some (f p).next := by
  simpa only [runB_deployed] using
    exists_walkB keccakDeployed h.toB fun _ hf ↦ rowsStep_deployed h hf

/-- **Specification Proposition 6.1**: a balanced state channel over rows that are steps contains a
run from `(1, 1)` to `(g^(N_prog - 1), 1)`, cut at its first visit of the final state; the remaining
rows are closed walks. -/
theorem exists_run_of_balanced (h : SatisfiedBy prog input w) :
    ∃ n, run prog (imageOf w.data).2 n Registers.initial = some (Registers.final prog) := by
  obtain ⟨-, -, n, hn, -⟩ := exists_walk h
  exact ⟨n, hn⟩

end LeanVM.Arithmetization

@[expose] public section

/-!
# Constraint soundness

At leanVM main `40f877dc2c858f013c5974ab71ca594b31a7aec9` and Clean pin `b41c196b`. The soundness
direction for the proof system's constraint statement (`SatisfiedBy`), `constraintSoundness`.
It assumes that statement, whose `KECCAK` validity is a conjunct (the blocks' rows are the
witness's fixed columns and derived data, theorems of `Statement`), and nothing of the program: the machine halts in the final state
`(g^(N_prog - 1), 1)`, so the walk the state channel contains, cut at its first visit of that
state, is a run.

**The trace.** The witness names its trace: the image the prover data names (`imageOf`), and as
step count the length of the run `Soundness.Theorem` extracts from the balanced state channel
(`exists_walk`, specification Proposition 6.1). It is a valid execution: the memory window is
`Caps`', the two public words are `SatisfiedBy.word0_eq` and `word1_eq` (§8.2), and the run is
that one. The witness represents it: the image is the trace's by construction, and every step of
the run is a row of one of the six tables (the walk is made of rows), whose state pull and push are
the step's two states.

**Composition.** Per-table soundness is Clean's instantiated soundness theorem of each of the opcode
tables (`Component.weakSoundness`, in `Soundness.Rows`), applied directly to the witness's rows with
the tables' `Assumptions` from `assumptions_of_keccakRowsValid h.keccak_valid`, the constraints
from `h.constraints`, and the pull guarantees from the two lookup theorems
(`mem_channel_sound`, `bytecode_channel_sound`); never through Clean's `TableSoundness`, which
takes the field-sum `BalancedChannels` (unsound in characteristic two), nor through
`soundness_of_tableSoundness_and_specConsistency`, whose `AssumptionsConsistency` sources the
tables' `Assumptions` from the public input alone.

## Wrong readings excluded

* The trace is not the witness's rows: rows off the run (the closed walks of the fill, §8.3) are
  in no step of the trace, and a row may serve several steps (`AssignmentRepresents` is
  occurrence, not injection).
* The run is extracted, not assumed: no hypothesis names a run, a step count or a reachable state.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics
open Air.Flat (Component EnsembleWitness)

/-- **Constraint soundness**. A witness satisfying the
constraint statement of well-formed bytecode on `input` represents a valid execution of the
program on `input`: the trace is the image the data names and the run the state channel's balance
contains, each of whose steps is a row of the witness. -/
theorem constraintSoundness {prog : LeanIsaProgram} {input : PublicInput} {κ : ℕ}
    {w : EnsembleWitness (leanIsaEnsemble prog κ)} (h : SatisfiedBy prog input w) :
    ∃ t, AssignmentRepresents w t ∧ ValidExecution prog input t := by
  obtain ⟨f, hf, n, hn, hsteps⟩ := exists_walk h
  let t : Execution prog := ⟨(imageOf w.data).1, (imageOf w.data).2, n⟩
  have hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog) := hn
  refine ⟨t, ⟨rfl, fun _ _ ↦ rfl, ?_⟩,
    ⟨h.caps.minLogMem_le, h.caps.le_maxLogMem, h.word0_eq, h.word1_eq⟩, hn⟩
  intro k hk
  have hlen : t.regs.length = n + 1 := Execution.regs_length hv
  have e : ∀ j (hj : j < t.regs.length), t.regs[j] = stateAt t j := fun j hj ↦ by
    rw [List.getElem_of_eq (regs_eq_map hv) hj]
    simp
  obtain ⟨p, hp, h1, h2⟩ := hsteps k (by omega)
  have s1 : stateAt t k = (f p).src := by simp only [stateAt, t, h1, Option.getD_some]
  have s2 : stateAt t (k + 1) = (f p).next := by simp only [stateAt, t, h2, Option.getD_some]
  rw [e k (by omega), e (k + 1) hk, s1, s2]
  obtain ⟨ht, hrow⟩ := mem_opPairs hp
  refine ⟨p.1, List.mem_of_mem_take ht, p.2, hrow, ?_, ?_⟩
  · rw [rowMessagesOn_eq_rowSends, (hf p hp).1, Channel.toRaw_name]
    exact (RowRec.chanOf_sends_of_ne _ (by simp [StatePull, MemPull])
      (by simp [StatePull, MemPush])).trans (sendsOf_statePull _ _ _ _ _ _)
  · rw [rowMessagesOn_eq_rowSends, (hf p hp).1, Channel.toRaw_name]
    exact (RowRec.chanOf_sends_of_ne _ (by simp [StatePush, MemPull])
      (by simp [StatePush, MemPush])).trans (sendsOf_statePush _ _ _ _ _ _)

end LeanVM.Arithmetization
