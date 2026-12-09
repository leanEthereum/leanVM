/-
  LeanVM.Arithmetization.Completeness.Theorem

  Constraint completeness: a valid execution whose `KECCAK` table is exactly its run's steps, its
  tables within the row cap, has a witness that satisfies the constraint statement and represents
  it.
-/

module

import LeanVM.Arithmetization.Completeness.Satisfied
import Mathlib.Data.List.Sort
public import LeanVM.Arithmetization.Runs
public import LeanVM.Arithmetization.Completeness.Witness

@[expose] public section

/-!
# Constraint completeness

The completeness direction for the proof system's constraint statement (`SatisfiedBy`).
`constraintCompleteness`: a valid execution of at most `2^30` steps whose `KECCAK` table holds
exactly the run's `KECCAK` steps (`Execution.KeccakRowsExact`) has a witness of the ensemble at its
memory log-size, satisfying `SatisfiedBy prog input` and representing it.

**The witness.** The skeletons are the run's (`Execution.runSkels`: the states stepped from, the
instructions fetched there, and for a `KECCAK` its position in the trace's `KECCAK` table, the
state the row before it leaves and its hinted value, `Execution.skelOf`), and nothing else: a table holds exactly its
run rows, any number of them, and the protocol pads it to a power of two with public padding rows
that are not on the bus (`doc/leanvm` §`sec:e2e-pad`). `skelWitness` (`Completeness.Witness`) writes
one row per skeleton in the table of its opcode, the `KECCAK` table's by position, the image as the
memory block, the program as the bytecode block, with the read counts that make the three channel
pairs balance. `skelWitness_satisfiedBy` (`Completeness.Satisfied`) reduces
`SatisfiedBy` to facts about the skeletons and the image, which this file proves:

* the skeletons are sound: the run's from the valid run, a `KECCAK` holding at its position because
  the trace's table holds (`skAt_ok`, `keccakRowsHold_get`);
* the state pair balances: the run's pushes and pulls rotate with the boundary's initial push and
  final pull (`runSkels_state_perm`, from `shift_perm`);
* the `KECCAK` table is valid (`skelWitness_keccakTableValid`): its rows sorted by position are at
  positions `0, 1, …`, since the run's `KECCAK` steps are the trace's table, each once
  (`keccakPositions_eq_range`), so a row's index is `g^p` and its previous words the output words
  of the row before it;
* every table is within the row cap (`Execution.count_runSkels`);
* the memory window and the two public words, from `ValidExecution`.

`AssignmentRepresents` follows from `skelWitness_rowSteps` (every skeleton is a row whose state pull
is its state and push its successor) and from the sorted `KECCAK` rows' registers being the trace's
table (`skelWitness_keccakRows`).

## Wrong readings excluded

* The row cap is not part of validity: a valid execution with more than `2^30` rows of one opcode
  has no witness at all (`Caps`), which is why the theorem takes `hrows`.
* `KeccakRowsExact` is needed: a valid execution whose `KECCAK` table holds rows the run does not
  take (`ValidExecution`'s `others`) has no witness of this shape, the state channel balancing the
  run's steps alone.
* The witness represents `t` itself, over its own image: no row reads or writes a cell the run
  does not, and the memory is not grown.
-/

open scoped List

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier
open Air.Flat (Component EnsembleWitness)

/-! ## The `KECCAK` table's outputs -/

/-- **A table that holds, row by row**: from position `q` after `prev`, row `p` holds at position
`q + p` after the state the row before it leaves (`prev` for the first), with the output
`keccakOutputs` lists. -/
theorem keccakRowsHold_get {prog : LeanIsaProgram} {read : K → Option E} :
    ∀ {rows : List (Registers K × Vector UInt8 18)} {q : ℕ} {prev : KeccakState},
      KeccakRowsHold prog read q prev rows → ∀ p (hp : p < rows.length),
        keccakRow? prog read (q + p) ((prev :: keccakOutputs prog read q prev rows).getD p zeroState)
          rows[p].2 rows[p].1 = some ((keccakOutputs prog read q prev rows).getD p zeroState)
  | [], _, _, _, p, hp => absurd hp (Nat.not_lt_zero _)
  | (r, v) :: rows, q, prev, h, p, hp => by
    unfold KeccakRowsHold at h
    cases hr : keccakRow? prog read q prev v r with
    | none => rw [hr] at h; exact absurd h id
    | some out =>
      rw [hr] at h
      have hout : keccakOutputs prog read q prev ((r, v) :: rows) =
          out :: keccakOutputs prog read (q + 1) out rows := by
        simp only [keccakOutputs, hr]
      rw [hout]
      cases p with
      | zero => simpa using hr
      | succ p =>
        have := keccakRowsHold_get h p (by simpa using hp)
        simpa [Nat.add_assoc, Nat.add_comm 1 p] using this

/-! ## The run's `KECCAK` steps -/

section Steps

variable {prog : LeanIsaProgram}

/-- The `KECCAK` steps of a run that halts are the states it steps from whose fetched instruction
is a `KECCAK`, in run order. -/
theorem keccakStepsInRun_eq_filter {κ : ℕ} {L : MemoryImage κ} {n : ℕ} {r rf : Registers K}
    (h : run prog L n r = some rf) :
    keccakStepsInRun prog L n r = ((List.range n).filterMap fun m ↦ run prog L m r).filter
      fun r₁ ↦ (prog.fetch r₁.pc).map LeanIsaInstruction.opcode = some .keccak := by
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
    rw [List.range_succ_eq_map, List.filterMap_cons, run_zero, htail, List.filter_cons]
    simp only [keccakStepsInRun, hf, hs, ih hr']
    by_cases ho : ins.opcode = .keccak <;> simp [ho]

variable {t : Execution prog}

/-- The `KECCAK` steps of a valid run, by step. -/
theorem keccakSteps_eq (hv : run prog t.memory t.stepCount Registers.initial =
    some (Registers.final prog)) :
    keccakStepsInRun prog t.memory t.stepCount Registers.initial =
      ((List.range t.stepCount).map (stateAt t)).filter fun r ↦
        (prog.fetch r.pc).map LeanIsaInstruction.opcode = some .keccak := by
  rw [keccakStepsInRun_eq_filter hv]
  congr 1
  exact filterMap_eq_map_of _ _ _ fun k hk ↦ run_stateAt hv (Nat.le_of_lt (List.mem_range.mp hk))

/-- A state the run steps from at a `KECCAK` is one of the run's `KECCAK` steps. -/
theorem mem_keccakSteps (hv : run prog t.memory t.stepCount Registers.initial =
    some (Registers.final prog)) {k : ℕ} (hk : k < t.stepCount)
    (hf : (prog.fetch (stateAt t k).pc).map LeanIsaInstruction.opcode = some .keccak) :
    stateAt t k ∈ keccakStepsInRun prog t.memory t.stepCount Registers.initial := by
  rw [keccakSteps_eq hv]
  exact List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr hk), by simpa using hf⟩

end Steps

/-! ## The run's skeletons -/

section Run

variable {prog : LeanIsaProgram} {input : PublicInput}

/-- The skeleton stepped from at step `k`: the state, the instruction fetched there, and for a
`KECCAK` its position, previous state and hinted value (`Execution.skelOf`). -/
noncomputable def skAt (t : Execution prog) (k : ℕ) : Skel :=
  t.skelOf (stateAt t k) ((prog.fetch (stateAt t k).pc).getD (.setConstant 0 0))

variable {t : Execution prog}

/-- The instruction of a skeleton of the run is the one fetched. -/
theorem skAt_ins {k : ℕ} {ins : LeanIsaInstruction} (hf : prog.fetch (stateAt t k).pc = some ins) :
    (skAt t k).ins = ins := by
  simp only [skAt, Execution.skelOf, hf, Option.getD_some]

/-- The state of a skeleton of the run. -/
theorem skAt_regs (k : ℕ) : (skAt t k).regs = stateAt t k := rfl

/-- A skeleton of the run is at the position of its state in the trace's `KECCAK` table. -/
theorem skAt_pos (k : ℕ) : (skAt t k).pos = (t.keccakRows.map (·.1)).idxOf (stateAt t k) := rfl

/-- A skeleton of the run follows the state its position's previous row leaves. -/
theorem skAt_prev (k : ℕ) : (skAt t k).prev = t.keccakPrev (skAt t k).pos := rfl

/-- A skeleton of the run takes its position's hinted value. -/
theorem skAt_hint (k : ℕ) : (skAt t k).hint = t.keccakHintAt (skAt t k).pos := rfl

/-- The hinted value at a position of the table is its row's. -/
theorem keccakHintAt_eq {p : ℕ} (hp : p < t.keccakRows.length) :
    t.keccakHintAt p = t.keccakRows[p].2 := by
  simp [Execution.keccakHintAt, List.getElem?_eq_getElem hp]

/-- The skeletons of a valid run are those stepped from, one per step. -/
theorem runSkels_eq (hv : run prog t.memory t.stepCount Registers.initial =
    some (Registers.final prog)) : t.runSkels = (List.range t.stepCount).map (skAt t) := by
  unfold Execution.runSkels
  rw [regs_eq_map hv, List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat,
    List.filterMap_map]
  refine filterMap_eq_map_of _ _ _ fun k hk ↦ ?_
  obtain ⟨ins, hf, -⟩ := stateAt_exec hv (List.mem_range.mp hk)
  simp only [Function.comp_apply, hf, Option.map_some, skAt, Option.getD_some]

/-- **Every skeleton of a valid run is sound** over the run's image: it fetches and executes, and a
`KECCAK` holds at its position after its previous state, the trace's `KECCAK` table holding the
run's steps. -/
theorem skAt_ok (h : ValidExecution prog input t) {k : ℕ} (hk : k < t.stepCount) :
    SkelOk prog t.memory (skAt t k) := by
  obtain ⟨-, hv, ⟨others, hperm⟩, -, hhold⟩ := h
  obtain ⟨ins, hf, hex⟩ := stateAt_exec hv hk
  refine ⟨?_, ⟨stateAt t (k + 1), ?_⟩, fun hop ↦ ?_⟩
  · rw [skAt_ins hf]; exact hf
  · show execute t.memory (stateAt t k) (skAt t k).ins = _
    rw [skAt_ins hf]; exact hex
  · rw [skAt_ins hf] at hop
    have hmem : stateAt t k ∈ t.keccakRows.map (·.1) :=
      hperm.mem_iff.mp (List.mem_append_left _ (mem_keccakSteps hv hk (by simp [hf, hop])))
    have hidx := List.idxOf_lt_length_of_mem hmem
    have hidx' : (skAt t k).pos < t.keccakRows.length := by simpa [skAt_pos] using hidx
    have := keccakRowsHold_get hhold _ hidx'
    have hr : t.keccakRows[(skAt t k).pos].1 = stateAt t k := by
      have := List.getElem_idxOf hidx
      rw [List.getElem_map] at this
      exact this
    rw [hr, Nat.zero_add, ← keccakHintAt_eq hidx'] at this
    exact ⟨_, this⟩

/-- The successor of a skeleton of the run is the next state. -/
theorem nextOf_skAt (hv : run prog t.memory t.stepCount Registers.initial = some
    (Registers.final prog))
    {k : ℕ} (hk : k < t.stepCount) : nextOf t.memory (skAt t k) = stateAt t (k + 1) := by
  obtain ⟨ins, hf, hex⟩ := stateAt_exec hv hk
  show (execute t.memory (stateAt t k) (skAt t k).ins).getD (stateAt t k) = _
  rw [skAt_ins hf, hex]
  rfl

/-- **The run's state pulls and pushes balance with the boundary**: the initial state is pushed,
the final one pulled, and each state stepped to is stepped from. -/
theorem runSkels_state_perm (hv : run prog t.memory t.stepCount Registers.initial =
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

/-- The run's `KECCAK` skeletons, their states in run order, are the run's `KECCAK` steps. -/
theorem keccakSkels_regs (hv : run prog t.memory t.stepCount Registers.initial =
    some (Registers.final prog)) :
    ((t.runSkels.filter fun sk ↦ sk.ins.opcode = .keccak).map Skel.regs) =
      keccakStepsInRun prog t.memory t.stepCount Registers.initial := by
  rw [runSkels_eq hv, keccakSteps_eq hv, List.filter_map, List.filter_map, List.map_map]
  have hc : ∀ k ∈ List.range t.stepCount,
      ((fun sk : Skel ↦ decide (sk.ins.opcode = .keccak)) ∘ skAt t) k =
        ((fun r : Registers K ↦ decide ((prog.fetch r.pc).map LeanIsaInstruction.opcode =
          some .keccak)) ∘ stateAt t) k := by
    intro k hk
    obtain ⟨ins, hf, -⟩ := stateAt_exec hv (List.mem_range.mp hk)
    simp [skAt_ins hf, hf]
  rw [List.filter_congr hc]
  rfl

/-- The positions of the run's `KECCAK` skeletons are their states' indices in the trace's
table. -/
theorem keccakSkels_pos (hv : run prog t.memory t.stepCount Registers.initial =
    some (Registers.final prog)) :
    ((t.runSkels.filter fun sk ↦ sk.ins.opcode = .keccak).map Skel.pos) =
      (keccakStepsInRun prog t.memory t.stepCount Registers.initial).map
        ((t.keccakRows.map (·.1)).idxOf ·) := by
  rw [← keccakSkels_regs hv, List.map_map]
  refine List.map_congr_left fun sk hsk ↦ ?_
  have hm := (List.mem_filter.mp hsk).1
  rw [runSkels_eq hv] at hm
  obtain ⟨k, -, rfl⟩ := List.mem_map.mp hm
  rfl

end Run

/-! ## The `KECCAK` table of the witness -/

section Keccak

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-- A list without duplicates maps by its own indices to `0, 1, …`. -/
theorem map_idxOf_eq_range {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) :
    l.map (l.idxOf ·) = List.range l.length := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hl.idxOf_getElem i (by simpa using h₁)

/-- The witness's `KECCAK` rows before their raw form: the rows of the run's `KECCAK` skeletons,
sorted by position. -/
noncomputable def keccakPRows (t : Execution prog) : List PRow :=
  opPRows (skelRows t.memory t.runSkels) .keccak

/-- A `KECCAK` row of the witness is a row of a `KECCAK` skeleton of the run. -/
theorem mem_keccakPRows {r : PRow} (hr : r ∈ keccakPRows t) :
    r.sk ∈ t.runSkels ∧ r.sk.ins.opcode = .keccak := by
  unfold keccakPRows opPRows at hr
  have h := (List.mem_filter.mp ((opOrder_perm .keccak _).mem_iff.mp hr))
  exact ⟨mem_mkRows_sk h.1, by simpa using h.2⟩

/-- **The sorted `KECCAK` rows are at positions `0, 1, …`**: the run's `KECCAK` steps are the
trace's table, each once, so their positions are a permutation of the table's indices. -/
theorem keccakPositions_eq_range (h : ValidExecution prog input t) (hex : t.KeccakRowsExact) :
    (keccakPRows t).map (·.sk.pos) = List.range t.keccakRows.length := by
  obtain ⟨-, hv, -, -, -⟩ := h
  have hnd : (t.keccakRows.map (·.1)).Nodup :=
    hex.nodup_iff.mp (keccakStepsInRun_facts _ _ hv).1
  have hperm : ((keccakPRows t).map (·.sk.pos)).Perm (List.range t.keccakRows.length) := by
    have h1 : ((keccakPRows t).map (·.sk)).Perm
        (t.runSkels.filter fun sk ↦ sk.ins.opcode = .keccak) := by
      unfold keccakPRows opPRows
      refine ((opOrder_perm .keccak _).map _).trans ?_
      have e : (((skelRows t.memory t.runSkels).filter fun r ↦ r.sk.ins.opcode = .keccak).map
          (·.sk)) = ((skelRows t.memory t.runSkels).map (·.sk)).filter
            fun sk ↦ sk.ins.opcode = .keccak := by
        rw [List.filter_map]; rfl
      rw [e, skelRows, mkRows_sk]
    have h2 := h1.map Skel.pos
    rw [List.map_map, keccakSkels_pos hv] at h2
    exact h2.trans ((hex.map _).trans (by rw [map_idxOf_eq_range hnd, List.length_map]))
  refine hperm.eq_of_pairwise' ?_ (List.pairwise_lt_range.imp Nat.le_of_lt)
  have hs := List.pairwise_mergeSort (le := fun a b : PRow ↦ decide (a.sk.pos ≤ b.sk.pos))
    (fun a b c hab hbc ↦ by simp at hab hbc ⊢; omega) (fun a b ↦ by simp; omega)
    ((skelRows t.memory t.runSkels).filter fun r ↦ r.sk.ins.opcode = .keccak)
  unfold keccakPRows opPRows
  exact List.pairwise_map.mpr (hs.imp fun h ↦ by simpa using h)

/-- The witness's `KECCAK` table holds as many rows as the trace's. -/
theorem keccakPRows_length (h : ValidExecution prog input t) (hex : t.KeccakRowsExact) :
    (keccakPRows t).length = t.keccakRows.length := by
  simpa using congrArg List.length (keccakPositions_eq_range h hex)

/-- **Row `p` of the witness's `KECCAK` table**: the skeleton of a run step `k` at a fetched
`KECCAK`, at position `p`, whose state is row `p` of the trace's table. -/
theorem keccakPRows_get (h : ValidExecution prog input t) (hex : t.KeccakRowsExact) {p : ℕ}
    (hp : p < (keccakPRows t).length) :
    ∃ k < t.stepCount, (keccakPRows t)[p].sk = skAt t k ∧ (skAt t k).pos = p ∧
      ∃ hpr : p < t.keccakRows.length, t.keccakRows[p].1 = stateAt t k ∧
        ∃ om orun ob8 otok oout imm f,
          prog.fetch (stateAt t k).pc = some (.keccak om orun ob8 otok oout imm f) := by
  obtain ⟨hsk, hop⟩ := mem_keccakPRows (List.getElem_mem hp)
  have hv := h.2.1
  rw [runSkels_eq hv] at hsk
  obtain ⟨k, hk, hkk⟩ := List.mem_map.mp hsk
  have hk' := List.mem_range.mp hk
  have hpos : (keccakPRows t)[p].sk.pos = p := by
    have := List.getElem_of_eq (keccakPositions_eq_range h hex) (by simpa using hp)
    simpa using this
  obtain ⟨ins, hf, -⟩ := stateAt_exec hv hk'
  have hins : ins.opcode = .keccak := by rw [← skAt_ins hf, hkk]; exact hop
  have hpr : p < t.keccakRows.length := by rw [← keccakPRows_length h hex]; exact hp
  refine ⟨k, hk', hkk.symm, by rw [hkk]; exact hpos, hpr, ?_, ?_⟩
  · obtain ⟨-, -, ⟨others, hperm⟩, -, -⟩ := h
    have hmem : stateAt t k ∈ t.keccakRows.map (·.1) :=
      hperm.mem_iff.mp (List.mem_append_left _ (mem_keccakSteps hv hk' (by simp [hf, hins])))
    have hidx := List.idxOf_lt_length_of_mem hmem
    have hp' : (t.keccakRows.map (·.1)).idxOf (stateAt t k) = p := by
      rw [← skAt_pos, hkk]; exact hpos
    have := List.getElem_idxOf hidx
    simp only [hp', List.getElem_map] at this
    exact this
  · cases ins with
    | keccak om orun ob8 otok oout imm f => exact ⟨om, orun, ob8, otok, oout, imm, f, hf⟩
    | _ => simp [LeanIsaInstruction.opcode] at hins

/-- The `KECCAK` row a skeleton of the run at a fetched `KECCAK` writes, read back. -/
theorem keccakRowAt_raw {κ κ' : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))
    (img : MemoryImage κ') (r : PRow) {om : Vector K 6} {orun ob8 otok oout imm : K}
    {f : KeccakFlags} (hins : r.sk.ins = .keccak om orun ob8 otok oout imm f) :
    keccakRowAt w (r.raw img) =
      keccakRowOf img r.sk.pc r.sk.fp om orun ob8 otok oout imm f r.sk.pos r.sk.prev r.sk.hint
        (keccakCnt f r.cnt) (g ^ r.bc) := by
  unfold keccakRowAt PRow.raw
  simp only [rowOf, hins]
  exact rowAt_toElements _ _

/-- The previous state of position `p + 1` of a table that holds is row `p`'s output, the
permutation of its input. -/
theorem keccakPrev_succ (h : ValidExecution prog input t) {p : ℕ} (hp : p + 1 < t.keccakRows.length)
    {om : Vector K 6} {orun ob8 otok oout imm : K} {f : KeccakFlags}
    (hf : prog.fetch t.keccakRows[p].1.pc = some (.keccak om orun ob8 otok oout imm f)) :
    t.keccakPrev (p + 1) = keccakF1600 (keccakInputAt t.memory t.keccakRows[p].1.fp om orun ob8
      imm f (t.keccakPrev p) t.keccakRows[p].2) := by
  obtain ⟨-, -, -, -, hhold⟩ := h
  have hg := keccakRowsHold_get hhold p (by omega)
  rw [Nat.zero_add] at hg
  have hreg : t.keccakRows[p].1 = ⟨t.keccakRows[p].1.pc, t.keccakRows[p].1.fp⟩ := rfl
  rw [hreg] at hg
  rw [show t.keccakPrev p = (zeroState :: keccakOutputs prog t.memory.read 0 zeroState
    t.keccakRows).getD p zeroState from rfl, (keccakRowOf_bound hf hg 0 0).2]
  show (zeroState :: _).getD (p + 1) zeroState = _
  rw [List.getD_cons_succ]

end Keccak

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
    refine List.mem_map.mpr ⟨r, (opOrder_perm _ _).mem_iff.mpr ?_, rfl⟩
    exact List.mem_filter.mpr ⟨hr, by simp⟩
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

/-- A word of no windows' bits is zero. -/
theorem wordOf_zero (ws : List Window) : wordOf ws (fun _ ↦ 0) = 0 := by
  unfold wordOf
  exact List.foldl_fixed' (fun w ↦ by split <;> simp) ws

/-- The zero state's output words are zero: the previous words of position `0`. -/
theorem outputWordK_zeroState (w : ℕ) : outputWordK zeroState w = 0 := by
  have hl : Keccak.lane zeroState = fun _ ↦ 0 := by
    funext l
    simp only [Keccak.lane, zeroState, Vector.toArray_replicate, Array.getD_eq_getD_getElem?,
      Array.getElem?_replicate]
    split <;> rfl
  unfold outputWordK outputWords
  rw [hl]
  simp only [wordOf_zero, List.map_const']
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- The previous words a row reads are output words. -/
theorem keccakPrevWords_getD_lt (j : ℕ) : keccakPrevWords.getD j 0 < 35 := by
  have h : ∀ x ∈ keccakPrevWords, x < 35 := by decide
  rw [List.getD_eq_getElem?_getD]
  cases hj : keccakPrevWords[j]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hj)

/-- The `KECCAK` table's validity, read off any list the witness's rows equal. -/
theorem keccakTableValid_of {prog : LeanIsaProgram} {κ : ℕ}
    {w : EnsembleWitness (leanIsaEnsemble prog κ)} {L : List (Array K)} (hL : keccakRows w = L)
    (h : ∀ p (hp : p < L.length), KeccakRowValid (keccakRowAt w L[p]) ∧
      (keccakRowAt w L[p]).idx = addressOfIndex p ∧ ∀ j : Fin 29, (keccakRowAt w L[p]).prev[j] =
        if h : p = 0 then 0 else
          (keccakRowAt w (L[p - 1]'(by omega))).outCol (keccakPrevWords.getD j 0)) :
    KeccakTableValid w := by
  intro p hp
  have e : ∀ i (hi : i < (keccakRows w).length), (keccakRows w)[i] = L[i]'(hL ▸ hi) :=
    fun i hi ↦ List.getElem_of_eq hL hi
  obtain ⟨h1, h2, h3⟩ := h p (hL ▸ hp)
  refine ⟨by rw [e p hp]; exact h1, by rw [e p hp]; exact h2, fun j ↦ ?_⟩
  rw [e p hp, h3 j]
  split
  · rfl
  · rw [e (p - 1) (by omega)]

/-- The witness's `KECCAK` table is the opcode's table of the run's rows. -/
theorem skelWitness_keccakRows (prog : LeanIsaProgram) (input : PublicInput) {t : Execution prog}
    (hκ : t.logMemorySize ≤ maxLogMem) (hrows : ∀ op, Skel.count op t.runSkels ≤ 2 ^ maxLogRows) :
    keccakRows (skelWitness prog input t.memory t.runSkels hκ hrows) =
      (keccakPRows t).map (PRow.raw t.memory) := by
  rw [keccakRows, skelWitness_tableAt_table prog input t.memory t.runSkels hκ hrows 5]
  simp only [skelTables]
  rfl

/-- **The witness's `KECCAK` table is valid**: row `p` is at position `p`, its words are its lanes',
its index `g^p`, its previous words the output words of the row before it. -/
theorem skelWitness_keccakTableValid {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} (h : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hκ : t.logMemorySize ≤ maxLogMem) (hrows : ∀ op, Skel.count op t.runSkels ≤ 2 ^ maxLogRows) :
    KeccakTableValid (skelWitness prog input t.memory t.runSkels hκ hrows) := by
  generalize hw : skelWitness prog input t.memory t.runSkels hκ hrows = w
  have hkr : keccakRows w = (keccakPRows t).map (PRow.raw t.memory) := by
    rw [← hw]; exact skelWitness_keccakRows prog input hκ hrows
  -- Row `p` of the witness's `KECCAK` table, read back.
  have hrow : ∀ p (hp : p < (keccakPRows t).length), ∃ k < t.stepCount,
      ∃ hpr : p < t.keccakRows.length, t.keccakRows[p].1 = stateAt t k ∧
        ∃ om orun ob8 otok oout imm f,
          prog.fetch (stateAt t k).pc = some (.keccak om orun ob8 otok oout imm f) ∧
          keccakRowAt w (PRow.raw t.memory (keccakPRows t)[p]) =
            keccakRowOf t.memory (stateAt t k).pc (stateAt t k).fp om orun ob8 otok oout imm f p
              (t.keccakPrev p) t.keccakRows[p].2 (keccakCnt f (keccakPRows t)[p].cnt)
              (g ^ (keccakPRows t)[p].bc) := by
    intro p hp
    obtain ⟨k, hk, hsk, hpos, hpr, hrk, om, orun, ob8, otok, oout, imm, f, hf⟩ :=
      keccakPRows_get h hex hp
    refine ⟨k, hk, hpr, hrk, om, orun, ob8, otok, oout, imm, f, hf, ?_⟩
    have hins : (keccakPRows t)[p].sk.ins = .keccak om orun ob8 otok oout imm f := by
      rw [hsk, skAt_ins hf]
    rw [keccakRowAt_raw w t.memory _ hins, hsk, skAt_hint, skAt_prev, hpos,
      keccakHintAt_eq hpr]
    rfl
  refine keccakTableValid_of hkr fun p hp ↦ ?_
  have hp' : p < (keccakPRows t).length := by rwa [List.length_map] at hp
  simp only [List.getElem_map]
  obtain ⟨k, -, hpr, hrk, om, orun, ob8, otok, oout, imm, f, hf, hat⟩ := hrow p hp'
  refine ⟨by rw [hat]; exact keccakRowOf_valid .., by rw [hat]; rfl, fun j ↦ ?_⟩
  rw [show (keccakRowAt w (PRow.raw t.memory (keccakPRows t)[p])).prev[j] =
    prevWordK (t.keccakPrev p) j by rw [hat]; simp [keccakRowOf]]
  split
  · subst_vars
    exact outputWordK_zeroState _
  · rename_i hp0
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have hq' : q < (keccakPRows t).length := by omega
    obtain ⟨k', -, hpr', hrk', om', orun', ob8', otok', oout', imm', f', hf', hat'⟩ := hrow q hq'
    simp only [Nat.add_sub_cancel]
    rw [hat', keccakRowOf_outCol _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (keccakPrevWords_getD_lt _)]
    have hf'' : prog.fetch t.keccakRows[q].1.pc =
        some (.keccak om' orun' ob8' otok' oout' imm' f') := by
      rw [hrk']; exact hf'
    rw [prevWordK, keccakPrev_succ h (by omega) hf'', hrk']

/-- **The witness of a run represents its trace**: the image the data names is the trace's, every
step of the trace's register sequence is a row, and the `KECCAK` table's rows are the trace's. -/
theorem skelWitness_represents (prog : LeanIsaProgram) (input : PublicInput) {T : Execution prog}
    (h : ValidExecution prog input T) (hex : T.KeccakRowsExact) (hκ : T.logMemorySize ≤ maxLogMem)
    (hrows : ∀ op, Skel.count op T.runSkels ≤ 2 ^ maxLogRows)
    (hS : ∀ sk ∈ T.runSkels, SkelOk prog T.memory sk) :
    AssignmentRepresents (skelWitness prog input T.memory T.runSkels hκ hrows) T where
  κ_eq := imageOf_fst_of_memRows (memRows_skelWitness prog input T.memory T.runSkels hκ hrows) hκ
  image_eq := fun i hi ↦
    imageOf_apply_of_memRows (memRows_skelWitness prog input T.memory T.runSkels hκ hrows) hκ i hi
  regs_embed := by
    have hv := h.2.1
    intro k hk
    have hlen : T.regs.length = T.stepCount + 1 := Execution.regs_length hv
    have e : ∀ j (hj : j < T.regs.length), T.regs[j] = stateAt T j := fun j hj ↦ by
      rw [List.getElem_of_eq (regs_eq_map hv) hj]
      simp
    have hk' : k < T.stepCount := by omega
    rw [e k (by omega), e (k + 1) hk]
    have hmem : skAt T k ∈ T.runSkels := by
      rw [runSkels_eq hv]; exact List.mem_map_of_mem (List.mem_range.mpr hk')
    have := skelWitness_rowSteps prog input T.memory T.runSkels hκ hrows hS hmem
    rwa [nextOf_skAt hv hk'] at this
  keccakRows_eq := by
    rw [skelWitness_keccakRows prog input hκ hrows, List.map_map]
    refine List.ext_getElem (by simp [keccakPRows_length h hex]) fun p h₁ h₂ ↦ ?_
    have hp : p < (keccakPRows T).length := by simpa using h₂
    obtain ⟨k, -, hsk, -, hpr, hrk, om, orun, ob8, otok, oout, imm, f, hf⟩ :=
      keccakPRows_get h hex hp
    have hins : (keccakPRows T)[p].sk.ins = .keccak om orun ob8 otok oout imm f := by
      rw [hsk, skAt_ins hf]
    simp only [List.getElem_map, Function.comp_apply]
    rw [keccakRowAt_raw _ T.memory _ hins, hsk, hrk]
    rfl

/-! ## The theorem -/

/-- **Constraint completeness, with the row counts.** A valid execution whose `KECCAK` table is the
run's steps, each once, and whose run has at most `2^maxLogRows` rows of every opcode has a witness,
at the trace's memory log-size, satisfying the constraint statement and representing it, whose
six opcode tables, in the ensemble's order, hold exactly the run's rows. -/
theorem constraintCompleteness_rows {prog : LeanIsaProgram} {input : PublicInput} {t :
    Execution prog}
    (h : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hrows : ∀ op, t.runRows op ≤ 2 ^ maxLogRows) :
    ∃ w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize),
      SatisfiedBy prog input w ∧ AssignmentRepresents w t ∧
        ∀ j : Fin 6, (tableAt w ⟨j, by omega⟩).table.length = t.runRows (tableOpcode j) := by
  have hrun := h.2.1
  obtain ⟨hmin, hcap, hw0, hw1⟩ := h.1
  have hS : ∀ sk ∈ t.runSkels, SkelOk prog t.memory sk := by
    intro sk hsk
    rw [runSkels_eq hrun] at hsk
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsk
    exact skAt_ok h (List.mem_range.mp hk)
  have hcount : ∀ op, Skel.count op t.runSkels ≤ 2 ^ maxLogRows :=
    fun op ↦ (t.count_runSkels op).trans_le (hrows op)
  have hlen : ∀ op, (opRows t.memory (skelRows t.memory t.runSkels) op).length = t.runRows op := by
    intro op
    rw [opRows, List.length_map, opPRows, (opOrder_perm op _).length_eq, skelRows,
      length_filter_mkRows, Execution.count_runSkels]
  refine ⟨skelWitness prog input t.memory t.runSkels hcap hcount, ?_, ?_, ?_⟩
  · exact skelWitness_satisfiedBy prog input t.memory _ hmin hcap hS (runSkels_state_perm hrun)
      hcount hw0 hw1 (skelWitness_keccakTableValid h hex hcap hcount)
  · exact skelWitness_represents prog input h hex hcap hcount hS
  · intro j
    rw [skelWitness_tableAt_table]
    fin_cases j
    exacts [hlen .xor, hlen .mulNative, hlen .setConstant, hlen .deref, hlen .jump, hlen .keccak]

/-- **Constraint completeness**. A valid execution of at most `2^maxLogRows` steps whose `KECCAK`
table is the run's steps, each once, has a witness, at the trace's memory log-size, satisfying the
constraint statement and representing it: the rows of the run in the six tables, the `KECCAK`
table's by position, the image as the memory block, the program as the bytecode block, with the
counts that balance the buses (`constraintCompleteness_rows`, which also gives the tables' row
counts). -/
theorem constraintCompleteness {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}
    (h : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hsteps : t.stepCount ≤ 2 ^ maxLogRows) :
    ∃ w : EnsembleWitness (leanIsaEnsemble prog t.logMemorySize),
      SatisfiedBy prog input w ∧ AssignmentRepresents w t := by
  obtain ⟨w, hw, hrep, -⟩ := constraintCompleteness_rows h hex
    fun op ↦ (t.runRows_le_steps h.2.1 op).trans hsteps
  exact ⟨w, hw, hrep⟩

end LeanVM.Arithmetization
