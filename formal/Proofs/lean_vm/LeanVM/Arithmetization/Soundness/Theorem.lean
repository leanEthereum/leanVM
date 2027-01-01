/-
  LeanVM.Arithmetization.Soundness.Theorem

  Constraint soundness: a witness satisfying the constraint statement represents a valid execution.
-/

module

public import LeanVM.Arithmetization.Soundness.Bus
import LeanVM.Arithmetization.Soundness.MemChannel
import LeanVM.Arithmetization.Soundness.BytecodeChannel
public import LeanVM.Arithmetization.Runs
import LeanVM.Parameters.Field
import Mathlib.Data.Nat.Init
public import Security.LeanVmSoundness

@[expose] public section

/-!
# Constraint soundness

Specification Proposition `prop:walk` and the soundness direction of the constraint statement
(`SatisfiedBy`), `constraintSoundness`.

**The walk decomposition** (`exists_run_of_perm`). Edges that are steps of the machine, balanced
against a start and the final registers on the state pair, contain a run from the start to the
final registers, the walk from the start cut at its first visit of them; each of its steps is an
edge. The edges never used are closed walks, about which nothing is claimed.

**The rows are steps** (`opRecs_step`). For a row of the six tables, its constraints are
`SatisfiedBy.constraints`, its assumptions the `KECCAK` validity's (`assumptions_of_keccakValid`),
and the guarantees of its pulls the two lookup theorems (`mem_channel_sound`,
`bytecode_guarantee`): Clean's instantiated soundness theorem (`Soundness.Rows`) makes the row
execute an instruction its bytecode read encodes, the program's at the row's counter
(`opRecs_bc_sound`). A `KECCAK` row is a step as any other: its input is a function of the cells it
reads and of its flags (`executeWith_keccak_of_row`).

## Wrong readings excluded

* The run is extracted, not assumed: no hypothesis names a run, a step count or a reachable state.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open Air.Flat (Component EnsembleWitness)

/-- **Specification Proposition `prop:walk`, the walk decomposition**: edges that are steps, balanced against a start `s` and the final registers, contain a
run from `s` to the final registers, the walk from `s` cut at its first visit of them; each step
of the run is an edge. -/
theorem exists_run_of_perm {α : Type*} {prog : LeanIsaProgram} {κ : ℕ} {L :
    MemoryImage κ}
    (src dst : α → Registers K) (E : List α)
    (hE : ∀ e ∈ E, step prog L (src e) = some (dst e))
    (s : Registers K) (hbal : (s :: E.map dst).Perm (Registers.final prog :: E.map src)) :
    ∃ n, run prog L n s = some (Registers.final prog) ∧
      ∀ k < n, ∃ e ∈ E, run prog L k s = some (src e) ∧
        run prog L (k + 1) s = some (dst e) := by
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
    have hE' : ∀ e' ∈ l₁ ++ l₂, step prog L (src e') = some (dst e') :=
      fun e' he' ↦ hE e' (by
        rcases List.mem_append.mp he' with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    obtain ⟨n, hn, hsteps⟩ := ih (l₁ ++ l₂).length (by simp at hlen ⊢; omega) (l₁ ++ l₂) hE'
      (dst e) hbal' rfl
    have hstep := hE e he
    rw [hse] at hstep
    have hrun : ∀ k, run prog L (k + 1) s = run prog L k (dst e) := fun k ↦ by
      rw [run_succ_of_ne_final hs, hstep]; rfl
    refine ⟨n + 1, by rw [hrun]; exact hn, fun k hk ↦ ?_⟩
    rcases k with _ | k
    · exact ⟨e, he, by rw [hse]; rfl, by rw [hrun]; rfl⟩
    · obtain ⟨e', he', h1, h2⟩ := hsteps k (by omega)
      refine ⟨e', ?_, by rw [hrun]; exact h1, by rw [hrun]; exact h2⟩
      rcases List.mem_append.mp he' with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

variable {prog : LeanIsaProgram} {κ : ℕ} {input : PublicInput}
  {w : EnsembleWitness (leanIsaEnsemble prog κ)}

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
words and the bytecode entry decodes. -/
theorem opRecs_guarantees (h : SatisfiedByB prog input w) (hA : w.Assumptions)
    {f : Air.Flat.Table K × Array K → RowRec}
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
    exact mem_channel_sound h hA _ hmem rfl hmult _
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
theorem opRecs_step (h : SatisfiedByB prog input w) (hA : w.Assumptions)
    {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) {p : Air.Flat.Table K × Array K} (hp : p ∈ opPairs w) :
    ∃ k : Fin (2 ^ prog.logSize), (f p).pc = addressOfIndex k ∧
      step prog (imageOf w.data).2 (f p).src = some (f p).next ∧
      ((prog.instructions k).opcode ≠ .jump → (f p).next = ⟨g * (f p).pc, (f p).fp⟩) := by
  obtain ⟨ht, hrow⟩ := mem_opPairs hp
  have ht' := List.mem_of_mem_take ht
  have ha := p.1.circuitAssumptions_of_assumptions (hA p.1 ht') p.2 hrow
  have hc := h.constraints p.1 ht' p.2 hrow
  obtain ⟨ins, he, hexec, hnj⟩ := (hf p hp).2.2.2.2.2 ha hc (opRecs_guarantees h hA hf hp)
  obtain ⟨k, hpc, hek⟩ := opRecs_bc_sound h hf hp
  have hins : prog.instructions k = ins := entry_injective (hek.symm.trans he)
  refine ⟨k, hpc, ?_, fun hj ↦ hnj (hins ▸ hj)⟩
  have hfetch : prog.fetch (f p).src.pc = some ins := by
    rw [show (f p).src.pc = (f p).pc from rfl, hpc, LeanIsaProgram.fetch_gpow, hins]
  rw [step_of_fetch_eq_some hfetch]
  exact hexec

/-! ## The state pair -/

/-- A state message as an array. -/
def regsArr (r : Registers K) : Array K := #[r.pc, r.fp]

/-- The state of a state message, `0` for a missing coordinate. -/
def arrRegs (a : Array K) : Registers K := ⟨a.getD 0 0, a.getD 1 0⟩

/-- Reading a state message back gives the state. -/
theorem arrRegs_regsArr (r : Registers K) : arrRegs (regsArr r) = r := rfl

/-- A row's state pull. -/
theorem RowRec.chanOf_statePull (x : RowRec) : chanOf StatePull.name x.sends = [regsArr x.src] :=
  (RowRec.chanOf_sends_of_ne _ (by simp [StatePull, MemPull]) (by simp [StatePull, MemPush])).trans
    (sendsOf_statePull _ _ _ _ _ _)

/-- A row's state push. -/
theorem RowRec.chanOf_statePush (x : RowRec) : chanOf StatePush.name x.sends = [regsArr x.next] :=
  (RowRec.chanOf_sends_of_ne _ (by simp [StatePush, MemPull]) (by simp [StatePush, MemPush])).trans
    (sendsOf_statePush _ _ _ _ _ _)

/-- **The states a satisfying witness pushes**: the verifier's `(1, 1)` and the rows'
successors. -/
theorem statePush_eq (h : SatisfiedByB prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) :
    messagesOn w StatePush.toRaw =
      regsArr Registers.initial :: (opPairs w).map fun p ↦ regsArr (f p).next := by
  obtain ⟨mfin, bfin, hall⟩ := allSends_eq h hf
  rw [messagesOn_eq_chanOf, hall]
  simp only [Channel.toRaw_name]
  rw [chanOf_verifier_statePush,
    chanOf_memSeed_eq_nil _ _ (by simp [StatePush, MemPull]) (by simp [StatePush, MemPush]),
    chanOf_bcSeed_eq_nil _ (by simp [StatePush, BytecodePull]) (by simp [StatePush, BytecodePush])]
  simp only [RowRec.chanOf_statePush, List.append_nil, flatMap_singleton_eq_map']
  rfl

/-- **The states a satisfying witness pulls**: the verifier's final registers and the rows'
states. -/
theorem statePull_eq (h : SatisfiedByB prog input w) {f : Air.Flat.Table K × Array K → RowRec}
    (hf : OpRecs w f) :
    messagesOn w StatePull.toRaw =
      regsArr (Registers.final prog) :: (opPairs w).map fun p ↦ regsArr (f p).src := by
  obtain ⟨mfin, bfin, hall⟩ := allSends_eq h hf
  rw [messagesOn_eq_chanOf, hall]
  simp only [Channel.toRaw_name]
  rw [chanOf_verifier_statePull,
    chanOf_memSeed_eq_nil _ _ (by simp [StatePull, MemPull]) (by simp [StatePull, MemPush]),
    chanOf_bcSeed_eq_nil _ (by simp [StatePull, BytecodePull]) (by simp [StatePull, BytecodePush])]
  simp only [RowRec.chanOf_statePull, List.append_nil, flatMap_singleton_eq_map']
  rfl

/-! ## The run -/

/-- **The walk of a satisfying witness**: records for its rows and a run from the initial to the
final registers over the image the data names, each of whose steps is a row. -/
theorem exists_walk (h : SatisfiedByB prog input w) (hA : w.Assumptions) :
    ∃ f, OpRecs w f ∧ ∃ n, run prog (imageOf w.data).2 n Registers.initial =
        some (Registers.final prog) ∧
      ∀ k < n, ∃ p ∈ opPairs w, run prog (imageOf w.data).2 k Registers.initial = some (f p).src ∧
        run prog (imageOf w.data).2 (k + 1) Registers.initial = some (f p).next := by
  obtain ⟨f, hf⟩ := exists_opRecs w
  refine ⟨f, hf, ?_⟩
  have hb := h.state_balanced
  unfold BalancedPair at hb
  rw [statePush_eq h hf, statePull_eq h hf] at hb
  have hperm := hb.map arrRegs
  simp only [List.map_cons, List.map_map, Function.comp_def, arrRegs_regsArr] at hperm
  exact exists_run_of_perm (fun p ↦ (f p).src) (fun p ↦ (f p).next) (opPairs w)
    (fun p hp ↦ (opRecs_step h hA hf hp).choose_spec.2.1) Registers.initial hperm

/-- **Specification Proposition `prop:walk`**: a balanced state channel over rows that are steps contains a
run from `(1, 1)` to `(g^(N_prog - 1), 1)`, cut at its first visit of the final state; the remaining
rows are closed walks. -/
theorem exists_run_of_balanced (h : SatisfiedBy prog input w) :
    ∃ n, run prog (imageOf w.data).2 n Registers.initial = some (Registers.final prog) := by
  obtain ⟨-, -, n, hn, -⟩ := exists_walk h.toB (assumptions_of_keccakValid h.keccak_valid)
  exact ⟨n, hn⟩

/-! ## Constraint soundness -/

/-- **Constraint soundness**. A witness satisfying the constraint statement on `input` represents a
valid execution of the program on `input`: the trace is the image the data names, the run the
state channel's balance contains, each of whose steps is a row of the witness. -/
theorem constraintSoundness (h : SatisfiedBy prog input w) :
    ∃ t, AssignmentRepresents w t ∧ ValidExecution prog input t := by
  have hA := assumptions_of_keccakValid h.keccak_valid
  obtain ⟨f, hf, n, hn, hsteps⟩ := exists_walk h.toB hA
  let t : Execution prog := ⟨(imageOf w.data).1, (imageOf w.data).2, n⟩
  have hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog) := hn
  have h0 : (imageOf w.data).2.read (addressOfIndex 0) = some input.word0 := by
    have := input_reads_sound h.toB hA 0
    rw [h.public_input_eq] at this
    exact this
  have h1 : (imageOf w.data).2.read (addressOfIndex 1) = some input.word1 := by
    have := input_reads_sound h.toB hA 1
    rw [h.public_input_eq] at this
    exact this
  refine ⟨t, ⟨rfl, fun _ _ ↦ rfl, ?_⟩,
    ⟨h.caps.minLogMem_le, h.caps.le_maxLogMem, h0, h1⟩, hn⟩
  intro k hk
  have hlen' : t.regs.length = n + 1 := Execution.regs_length hv
  have e : ∀ j (hj : j < t.regs.length), t.regs[j] = stateAt t j := fun j hj ↦ by
    rw [List.getElem_of_eq (regs_eq_map hv) hj]
    simp
  obtain ⟨p, hp, h1, h2⟩ := hsteps k (by omega)
  have s1 : stateAt t k = (f p).src := by
    rw [stateAt, show t.memory = (imageOf w.data).2 from rfl, h1, Option.getD_some]
  have s2 : stateAt t (k + 1) = (f p).next := by
    rw [stateAt, show t.memory = (imageOf w.data).2 from rfl, h2, Option.getD_some]
  rw [e k (by omega), e (k + 1) hk, s1, s2]
  obtain ⟨ht, hrow⟩ := mem_opPairs hp
  refine ⟨p.1, List.mem_of_mem_take ht, p.2, hrow, ?_, ?_⟩
  · rw [rowMessagesOn_eq_rowSends, Channel.toRaw_name]
    exact ((hf p hp).1 StatePull.name).trans (RowRec.chanOf_statePull _)
  · rw [rowMessagesOn_eq_rowSends, Channel.toRaw_name]
    exact ((hf p hp).1 StatePush.name).trans (RowRec.chanOf_statePush _)

end LeanVM.Arithmetization

end
