/-
  LeanVM.Arithmetization.Completeness.Theorem

  Constraint completeness: a valid execution whose tables fit the row cap has a witness that
  satisfies the constraint statement and represents it.
-/

module

import LeanVM.Arithmetization.Completeness.Satisfied
public import LeanVM.Arithmetization.Runs
public import LeanVM.Arithmetization.Completeness.Witness

@[expose] public section

/-!
# Constraint completeness

The completeness direction for the proof system's constraint statement (`SatisfiedBy`).
`constraintCompleteness`: a valid execution of at most `2^30` steps has a witness of the ensemble at
its memory log-size, satisfying `SatisfiedBy prog input` and representing it.

**The witness.** The skeletons are the run's (`Execution.runSkels`: the states stepped from, the
instructions fetched there and the trace's hinted values, `Execution.skelOf`), and nothing else: a
table holds exactly its run rows, in run order, any number of them, and the protocol pads it to a
power of two with public padding rows that are not on the bus (`doc/leanvm` §`sec:e2e-pad`).
`skelWitness` (`Completeness.Witness`) writes one row per skeleton in the table of its opcode, the
image as the memory block and the program as the bytecode block, with the read counts that make the
three channel pairs balance. `skelWitness_satisfiedBy` (`Completeness.Satisfied`) reduces
`SatisfiedBy` to facts about the skeletons and the image, which this file proves:

* the skeletons are sound: the run's from the valid run, each step executing with the trace's
  hinted value at its registers (`skAt_ok`);
* the state pair balances: the run's pushes and pulls rotate with the boundary's initial push and
  final pull (`runSkels_state_perm`, from `shift_perm`);
* every table is within the row cap (`Execution.count_runSkels`);
* the memory window and the two public words, from `ValidExecution`.

The `KECCAK` table's validity holds row by row (`skelWitness_keccakTableValid`).
`AssignmentRepresents` follows from `skelWitness_rowSteps`: every skeleton is a row whose state pull
is its state and push its successor, and the run's register sequence is the run's skeletons.

## Wrong readings excluded

* The row cap is not part of validity: a valid execution with more than `2^30` rows of one opcode
  has no witness at all (`Caps`), which is why the theorem takes `hrows`.
* A `KECCAK` row needs only its own step: its hinted value is the trace's at its registers, the one
  its step executes with, whatever the trace's other entries.
* The witness represents `t` itself, over its own image: no row reads or writes a cell the run
  does not, and the memory is not grown.
-/

open scoped List

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics
open Air.Flat (Component EnsembleWitness)

/-! ## The run's skeletons -/

section Run

variable {prog : LeanIsaProgram}

/-- The skeleton stepped from at step `k`: the state, the instruction fetched there and the trace's
hinted value there (`Execution.skelOf`). -/
noncomputable def skAt (t : Execution prog) (k : ℕ) : Skel :=
  t.skelOf (stateAt t k) ((prog.fetch (stateAt t k).pc).getD (.setConstant 0 0))

variable {t : Execution prog}

/-- The instruction of a skeleton of the run is the one fetched. -/
theorem skAt_ins {k : ℕ} {ins : LeanIsaInstruction} (hf : prog.fetch (stateAt t k).pc = some ins) :
    (skAt t k).ins = ins := by
  simp only [skAt, Execution.skelOf, hf, Option.getD_some]

/-- The state of a skeleton of the run. -/
theorem skAt_regs (k : ℕ) : (skAt t k).regs = stateAt t k := rfl

/-- The hinted value of a skeleton of the run is the trace's at its state. -/
theorem skAt_hint (k : ℕ) : (skAt t k).hint = t.keccakFreeAt (stateAt t k) := rfl

/-- The skeletons of a valid run are those stepped from, one per step. -/
theorem runSkels_eq (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
    some (Registers.final prog)) : t.runSkels = (List.range t.stepCount).map (skAt t) := by
  unfold Execution.runSkels
  rw [regs_eq_map hv, List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat,
    List.filterMap_map]
  refine filterMap_eq_map_of _ _ _ fun k hk ↦ ?_
  obtain ⟨ins, hf, -⟩ := stateAt_exec hv (List.mem_range.mp hk)
  simp only [Function.comp_apply, hf, Option.map_some, skAt, Option.getD_some]

/-- A step of the run executes with the hinted value of its state, as with the trace's. -/
theorem skAt_exec (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
    some (Registers.final prog)) {k : ℕ} (hk : k < t.stepCount) :
    execute t.memory (fun _ ↦ (skAt t k).hint) (skAt t k).regs (skAt t k).ins =
      some (stateAt t (k + 1)) := by
  obtain ⟨ins, hf, hex⟩ := stateAt_exec hv hk
  rw [skAt_ins hf, skAt_regs, skAt_hint]
  exact (executeWith_eq_const _ _ _ _).symm.trans hex

/-- **Every skeleton of a valid run is sound** over the run's image: it fetches and executes with
its hinted value. -/
theorem skAt_ok (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
    some (Registers.final prog)) {k : ℕ} (hk : k < t.stepCount) :
    SkelOk prog t.memory (skAt t k) := by
  obtain ⟨ins, hf, -⟩ := stateAt_exec hv hk
  refine ⟨?_, stateAt t (k + 1), skAt_exec hv hk⟩
  rw [skAt_ins hf]
  exact hf

/-- The successor of a skeleton of the run is the next state. -/
theorem nextOf_skAt (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
    some (Registers.final prog)) {k : ℕ} (hk : k < t.stepCount) :
    nextOf t.memory (skAt t k) = stateAt t (k + 1) := by
  rw [nextOf, skAt_exec hv hk]
  rfl

/-- **The run's state pulls and pushes balance with the boundary**: the initial state is pushed,
the final one pulled, and each state stepped to is stepped from. -/
theorem runSkels_state_perm (hv : run prog t.memory t.keccakFreeAt t.stepCount Registers.initial =
    some (Registers.final prog)) :
    (#[1, 1] :: t.runSkels.map fun sk ↦ #[(nextOf t.memory sk).pc, (nextOf t.memory sk).fp]).Perm
      (#[prog.pcFinal, 1] :: t.runSkels.map fun sk ↦ #[sk.pc, sk.fp]) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Array K, f = fun k ↦ #[(stateAt t k).pc, (stateAt t k).fp] :=
    ⟨_, rfl⟩
  have hlast : stateAt t t.stepCount = Registers.final prog := by
    have := run_stateAt hv le_rfl
    rw [hv] at this
    exact (Option.some.inj this).symm
  have h0 : f 0 = #[1, 1] := by rw [hf]; rfl
  have hn : f t.stepCount = #[prog.pcFinal, 1] := by
    rw [hf]
    show #[(stateAt t t.stepCount).pc, (stateAt t t.stepCount).fp] = _
    rw [hlast]
    rfl
  have hstate : (List.range t.stepCount).map (fun k ↦ #[(skAt t k).pc, (skAt t k).fp]) =
      (List.range t.stepCount).map f := by rw [hf]; rfl
  have hnext : (List.range t.stepCount).map
      (fun k ↦ #[(nextOf t.memory (skAt t k)).pc, (nextOf t.memory (skAt t k)).fp]) =
      (List.range t.stepCount).map fun k ↦ f (k + 1) :=
    List.map_congr_left fun k hk ↦ by rw [nextOf_skAt hv (List.mem_range.mp hk), hf]
  rw [runSkels_eq hv, List.map_map, List.map_map]
  simp only [Function.comp_def]
  rw [hstate, hnext, ← h0, ← hn]
  exact shift_perm f t.stepCount

end Run

/-! ## The witness represents the trace -/

/-- **A skeleton's row steps.** Every skeleton of the list the witness is built from is a row
whose one state pull is its state and one state push its successor. -/
theorem skelWitness_rowSteps (prog : LeanIsaProgram) (input : PublicInput) {κ : ℕ}
    (img : MemoryImage κ) (S : List Skel) (hκ : κ ≤ maxLogMem)
    (hrows : ∀ op, Skel.count op S ≤ 2 ^ maxLogRows)
    (hS : ∀ sk ∈ S, SkelOk prog img sk) {sk : Skel}
    (hsk : sk ∈ S) : RowSteps (skelWitness prog input img S hκ hrows) sk.regs (nextOf img sk) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r ∈ skelRows img S, r.sk = sk := by
    have h := hsk
    rw [← mkRows_sk img (fun _ ↦ 0) (fun _ ↦ 0) S] at h
    obtain ⟨r, hr, h⟩ := List.mem_map.mp h
    exact ⟨r, hr, h⟩
  have hok : SkelOk prog img r.sk := hS _ (mem_mkRows_sk hr)
  -- The witness's table of the row's opcode: the opcode's table, but for its data.
  have hT : ∃ t ∈ (skelWitness prog input img S hκ hrows).tables,
      t.component = opComponent r.sk.ins.opcode ∧
        t.table = opRows img (skelRows img S) r.sk.ins.opcode := by
    have hm : (opComponent r.sk.ins.opcode, opRows img (skelRows img S) r.sk.ins.opcode) ∈
        (skelTables prog img S hκ hrows).map fun t ↦ (t.component, t.table) := by
      cases h : r.sk.ins.opcode <;> simp [skelTables, opTable, ownTable]
    rw [← skelWitnessTables_map, List.mem_map] at hm
    obtain ⟨t, ht, he⟩ := hm
    exact ⟨t, ht, congrArg Prod.fst he, congrArg Prod.snd he⟩
  obtain ⟨t, ht, hc, htab⟩ := hT
  have hrow : PRow.raw img r ∈ t.table := by
    rw [htab, opRows]
    exact List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, by simp⟩, rfl⟩
  have hsends := PRow.rowSends_raw hok t.data
  refine ⟨t, ht, PRow.raw img r, hrow, ?_, ?_⟩
  · rw [rowMessagesOn_eq_rowSends, Air.Flat.Table.environment, hc, Channel.toRaw_name]
    have hp := hsends StatePull.name
    have e : chanOf StatePull.name (r.sends img) = [#[r.sk.pc, r.sk.fp]] := by
      rw [chanOf, PRow.sends_filter_of_ne img r (by simp [StatePull, MemPull])
        (by simp [StatePull, MemPush])]
      exact sendsOf_statePull _ _ _ _ _ _
    rw [e] at hp
    exact List.perm_singleton.mp hp
  · rw [rowMessagesOn_eq_rowSends, Air.Flat.Table.environment, hc, Channel.toRaw_name]
    have hp := hsends StatePush.name
    have e : chanOf StatePush.name (r.sends img) =
        [#[(nextOf img r.sk).pc, (nextOf img r.sk).fp]] := by
      rw [chanOf, PRow.sends_filter_of_ne img r (by simp [StatePush, MemPull])
        (by simp [StatePush, MemPush])]
      exact sendsOf_statePush _ _ _ _ _ _
    rw [e] at hp
    exact List.perm_singleton.mp hp

/-- **The witness of a run represents its trace**: the image the data names is the trace's, and
every step of the trace's register sequence is a row. -/
theorem skelWitness_represents (prog : LeanIsaProgram) (input : PublicInput) {T : Execution prog}
    (hκ : T.logMemorySize ≤ maxLogMem)
    (hv : run prog T.memory T.keccakFreeAt T.stepCount Registers.initial =
      some (Registers.final prog))
    (hrows : ∀ op, Skel.count op T.runSkels ≤ 2 ^ maxLogRows) :
    AssignmentRepresents (skelWitness prog input T.memory T.runSkels hκ hrows) T where
  κ_eq := imageOf_fst_of_memRows (memRows_skelWitness prog input T.memory T.runSkels hκ hrows) hκ
  image_eq := fun i hi ↦
    imageOf_apply_of_memRows (memRows_skelWitness prog input T.memory T.runSkels hκ hrows) hκ i hi
  regs_embed := by
    intro k hk
    have hlen : T.regs.length = T.stepCount + 1 := Execution.regs_length hv
    have e : ∀ j (hj : j < T.regs.length), T.regs[j] = stateAt T j := fun j hj ↦ by
      rw [List.getElem_of_eq (regs_eq_map hv) hj]
      simp
    have hk' : k < T.stepCount := by omega
    rw [e k (by omega), e (k + 1) hk]
    have hS : ∀ sk ∈ T.runSkels, SkelOk prog T.memory sk := by
      intro sk hsk
      rw [runSkels_eq hv] at hsk
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hsk
      exact skAt_ok hv (List.mem_range.mp hj)
    have hmem : skAt T k ∈ T.runSkels := by
      rw [runSkels_eq hv]; exact List.mem_map_of_mem (List.mem_range.mpr hk')
    have := skelWitness_rowSteps prog input T.memory T.runSkels hκ hrows hS hmem
    rwa [nextOf_skAt hv hk'] at this

/-! ## The theorem -/

/-- **Constraint completeness, with the row counts.** A valid execution whose run has at most
`2^maxLogRows` rows of every opcode has a witness, at the trace's memory log-size, satisfying the
constraint statement and representing it, whose six opcode tables, in the ensemble's order, hold
exactly the run's rows. -/
theorem constraintCompleteness_rows {prog : LeanIsaProgram} {input : PublicInput} {t :
    Execution prog}
    (h : ValidExecution prog input t) (hrows : ∀ op, t.runRows op ≤ 2 ^ maxLogRows) :
    ∃ w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize),
      SatisfiedBy prog input w ∧ AssignmentRepresents w t ∧
        ∀ j : Fin 6, (tableAt w ⟨j, by omega⟩).table.length = t.runRows (tableOpcode j) := by
  obtain ⟨⟨hmin, hcap, hw0, hw1⟩, hrun, -⟩ := h
  have hS : ∀ sk ∈ t.runSkels, SkelOk prog t.memory sk := by
    intro sk hsk
    rw [runSkels_eq hrun] at hsk
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsk
    exact skAt_ok hrun (List.mem_range.mp hk)
  have hcount : ∀ op, Skel.count op t.runSkels ≤ 2 ^ maxLogRows :=
    fun op ↦ (t.count_runSkels op).trans_le (hrows op)
  have hlen : ∀ op, (opRows t.memory (skelRows t.memory t.runSkels) op).length = t.runRows op := by
    intro op
    rw [opRows, List.length_map, skelRows, length_filter_mkRows, Execution.count_runSkels]
  refine ⟨skelWitness prog input t.memory t.runSkels hcap hcount, ?_, ?_, ?_⟩
  · exact skelWitness_satisfiedBy prog input t.memory _ hmin hcap hS (runSkels_state_perm hrun)
      hcount hw0 hw1
  · exact skelWitness_represents prog input hcap hrun hcount
  · intro j
    rw [skelWitness_tableAt_table]
    fin_cases j
    exacts [hlen .xor, hlen .mulNative, hlen .setConstant, hlen .deref, hlen .jump, hlen .keccak]

/-- **Constraint completeness**. A valid execution of at most `2^maxLogRows` steps has a witness,
at the trace's memory log-size, satisfying the constraint statement and representing it: the rows
of the run in the six tables, in run order, each `KECCAK` row with the trace's hinted value at its
registers, the image as the memory block and the program as the bytecode block, with the counts
that balance the buses (`constraintCompleteness_rows`, which also gives the tables' row counts). -/
theorem constraintCompleteness {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (h : ValidExecution prog input t) (hsteps : t.stepCount ≤ 2 ^ maxLogRows) :
    ∃ w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize),
      SatisfiedBy prog input w ∧ AssignmentRepresents w t := by
  obtain ⟨w, hw, hrep, -⟩ := constraintCompleteness_rows h
    fun op ↦ (t.runRows_le_steps h.2.1 op).trans hsteps
  exact ⟨w, hw, hrep⟩

end LeanVM.Arithmetization
