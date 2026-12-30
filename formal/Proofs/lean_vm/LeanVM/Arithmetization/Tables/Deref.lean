/-
  LeanVM.Arithmetization.Tables.Deref

  The `DEREF` table: one Clean component per row, sound and complete for the relation the row
  refines, its bindings to an image together with `execute` of the instruction it
  names.
-/

module

public import LeanVM.Arithmetization.Tables.Basic
public import Clean.Circuit.Formal
public import Clean.Utils.Tactics.CircuitProofStart
public import LeanVM.Arithmetization.Channels
public import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Field

@[expose] public section

/-!
# The `DEREF` table

At Clean pin `b41c196b`. The columns
are `crates/lean_vm_core/src/tables.rs` (`mod deref`, in that order) and the flushes
`tables.rs` (`DerefTable::flushes`), matching specification §7.4
(`doc/leanvm/body/07-instruction-tables.tex`). There is no constraint: the bus balance is the
assertion that the cells `[o₁]·o₂` and `[o₃]` hold one word.

**The row** `DerefRow` is the column list: `pc, fp`; the operands `o₁, o₂, o₃`; the pointer `p`,
a single `K` limb; the local word `v₃` as three limbs; the memory counts `r₁, r₂, r₃`; the
bytecode count `r_bc`. The target word is never a column: the target read carries the local
word's limbs.

**The relation.** `DerefBindings mem r` binds the row to an image: the pointer cell `fp·o₁`
holds `p` in `K` (`ptr_eq`), and the local cell `fp·o₃` holds the row's word (`local_eq`).
`DerefRefines mem r next` is the bindings together with `exec_eq`, `execute` of the
instruction the row names, `DEREF o₁ o₂ o₃`, from the row's registers to `next`;
`deref_refines_iff` expands it: the target cell `p·o₂` holds the local word, and the successor
is `(g·pc, fp)`. `DerefSpec r next data` adapts the relation to Clean's prover data and is the
table's `Spec`; `ProverAssumptions r data _ := ∃ next, DerefSpec r next data` is the honest
prover's row (see `LeanVM.Arithmetization.Tables.Xor` for the template), proved of the row of
any valid execution by `derefRowOf_refines`. The table is program-free, as leanVM's is
(`Arithmetization.Channels`).

**The component** `derefTable` pulls the state `(pc, fp)`, pushes and returns `(g·pc, fp)`,
reads the bytecode entry `(DRF, o₁, o₂, o₃, 0, 0, 0, 0)` at `pc`, reads the pointer cell
`fp·o₁` as `(p, 0)`, the target cell `p·o₂` and the local cell `fp·o₃`, both carrying `v₃`, in
the order of §7.4; `Spec` is `DerefSpec`. Completeness discharges the four pulls from the
semantic premise through `deref_refines_iff`, the tuple `main` emits decoding to the
instruction the row names (`decode_entry`).

**Rows from executions.** `derefRowOf mem pc fp o₁ o₂ o₃ r₁ r₂ r₃ rbc` is the row of an
execution of `DEREF o₁ o₂ o₃` over the image `mem`: the pointer's low limb and the local word
read back from the image (`MemoryImage.limbsAt`); `derefRowOf_refines` proves it refines the
relation, and `deref_exec_complete` its acceptance by `main` over the prover data, from the
execution alone.

## Wrong readings excluded

* The pointer read carries literal zeros above its low limb (`memory_k`, `tables.rs`),
  so a pointer word outside `K` cannot balance the bus; `step` asserts `IsInK p` the same way.
* The target and the local reads carry the same three columns: a row whose target cell holds
  any other word than its local cell's fails `DerefRefines`.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics

/-! ## The row -/

/-- The `DEREF` columns, in the order of `tables.rs`. -/
structure DerefRow (F : Type) where
  /-- The program counter. -/
  pc : F
  /-- The frame pointer. -/
  fp : F
  /-- The operand `o₁`, naming the pointer cell. -/
  o1 : F
  /-- The operand `o₂`, the pointer-relative offset of the target. -/
  o2 : F
  /-- The operand `o₃`, naming the local cell. -/
  o3 : F
  /-- The pointer `p`, the low limb of the word at `fp · o₁`. -/
  p : F
  /-- The local word at `fp · o₃`, as limbs. -/
  v3 : Vector F 3
  /-- The read count of the pointer cell. -/
  r1 : F
  /-- The read count of the target cell. -/
  r2 : F
  /-- The read count of the local cell. -/
  r3 : F
  /-- The read count of the bytecode entry at `pc`. -/
  rbc : F
  deriving ProvableStruct

/-! ## The relation -/

/-- The row's bindings to an image: the pointer cell holds `p` in `K`, and the local cell holds
the row's word. -/
structure DerefBindings {κ : ℕ} (mem : MemoryImage κ) (r : DerefRow K) : Prop where
  /-- The pointer cell `fp · o₁` holds `p`, a word in `K`. -/
  ptr_eq : mem.read (r.fp * r.o1) = some (E.ofLimbs r.p 0 0)
  /-- The local cell `fp · o₃` holds the row's word `v₃`. -/
  local_eq : mem.read (r.fp * r.o3) = some (E.ofLimbs r.v3[0] r.v3[1] r.v3[2])

/-- The relation a `DEREF` row refines: it is bound to the image, and from its registers the
machine executes the instruction it names, `DEREF o₁ o₂ o₃`, to `next` (`execute`). -/
structure DerefRefines {κ : ℕ} (mem : MemoryImage κ) (r : DerefRow K) (next : Registers K) :
    Prop where
  /-- The row is bound to the image. -/
  bindings : DerefBindings mem r
  /-- From the row's registers the machine executes `DEREF o₁ o₂ o₃` to `next`. -/
  exec_eq : execute mem ⟨r.pc, r.fp⟩ (.deref r.o1 r.o2 r.o3) = some next

/-- `DerefRefines`, expanded: the bindings, the target cell `p·o₂` holds the local word, and
the successor is the fall-through `(g·pc, fp)`. -/
theorem deref_refines_iff {κ : ℕ} (mem : MemoryImage κ) (r : DerefRow K) (next : Registers K) :
    DerefRefines mem r next ↔
      DerefBindings mem r ∧
        mem.read (r.p * r.o2) = some (E.ofLimbs r.v3[0] r.v3[1] r.v3[2]) ∧
        next = Registers.next ⟨r.pc, r.fp⟩ := by
  constructor
  · rintro ⟨⟨h1, h3⟩, hexec⟩
    refine ⟨⟨h1, h3⟩, ?_⟩
    simp only [execute, executeWith, h1, h3, Option.bind_eq_bind, Option.bind_some, guard_bind_eq_some_iff,
      isInK_ofLimbs, true_and, limb_ofLimbs, Matrix.cons_val_zero] at hexec
    cases hc : mem.read (r.p * r.o2) with
    | none => rw [hc] at hexec; exact absurd hexec (by simp)
    | some c =>
      rw [hc, Option.bind_some, guard_bind_eq_some_iff] at hexec
      obtain ⟨rfl, h⟩ := hexec
      simp only [Option.pure_def, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩
  · rintro ⟨⟨h1, h3⟩, h2, rfl⟩
    refine ⟨⟨h1, h3⟩, ?_⟩
    simp only [execute, executeWith, h1, h3, h2, Option.bind_eq_bind, Option.bind_some,
      guard_bind_eq_some_iff, isInK_ofLimbs, true_and, limb_ofLimbs, Matrix.cons_val_zero,
      Option.pure_def]

/-! ## The adapter to the prover data -/

/-- The table's `Spec`: the row refines `DerefRefines` over the image the prover data names. No
program: the table is program-free (the module docstring). -/
def DerefSpec (r : DerefRow K) (next : Registers K) (data : ProverData K) : Prop :=
  DerefRefines (imageOf data).2 r next

/-- The bytecode tuple of a row is `entry` of the instruction it names, by definition; spelled
once, so that the unifier need not see it through `decode`. -/
private theorem deref_entry (o1 o2 o3 : K) :
    #v[Opcode.deref.busCode] ++ #v[o1, o2, o3, 0, 0, 0, 0, 0, 0, 0, 0, 0] =
      busEntry (.deref o1 o2 o3) :=
  Vector.toArray_inj.mp (List.append_toArray _ _)

/-! ## The table -/

/-- The `DEREF` table (specification §7.4; `tables.rs`): state step, bytecode read of
`(DRF, o₁, o₂, o₃, 0, 0, 0, 0)`, the pointer read `(p, 0)` at `fp·o₁`, and the target read at
`p·o₂` and the local read at `fp·o₃`, both carrying `v₃`, in the order of `tables.rs` and of
`flushes_deref` (`crates/verifier/src/layout.rs`), which fixes the order of the bus blocks.
Returns the pushed successor `(g·pc, fp)`. -/
def derefTable : GeneralFormalCircuit K DerefRow Registers where
  -- The table's name in leanVM (`TABLES`, `cpu/mod.rs`), unique in the ensemble (Clean keys
  -- the prover data by it).
  name := "DEREF"
  main r := do
    let next : Var Registers K := ⟨Expression.const g * r.pc, r.fp⟩
    StatePull.pull ⟨r.pc, r.fp⟩
    StatePush.push next
    bytecodeRead r.pc r.rbc (Expression.const Opcode.deref.busCode)
      #v[r.o1, r.o2, r.o3, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    memRead (r.fp * r.o1) r.r1 #v[r.p, 0, 0]
    memRead (r.p * r.o2) r.r2 r.v3
    memRead (r.fp * r.o3) r.r3 r.v3
    pure next
  -- The push channels: their requirements are vacuous, the obligation is `Spec`.
  channelsWithRequirements := [StatePush.toRaw, MemPush.toRaw, BytecodePush.toRaw]
  requirementsChannelsLawful input offset := by
    -- Without core's `BitVec.reduceNeg` simproc, which misreads `-1 : K` (the field's `-1` is `1`).
    simp only [circuit_norm, memRead, bytecodeRead, -BitVec.reduceNeg]
    tauto
  -- The row refines the relation over the data's image, to the pushed successor.
  Spec := DerefSpec
  -- The honest prover's row: written from a valid step, it is bound and executes its
  -- instruction. Proved of the row built from any valid execution by `derefRowOf_refines`.
  ProverAssumptions r data _ := ∃ next, DerefSpec r next data
  soundness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, bytecodeRead]
    -- The bytecode guarantee, that the tuple decodes, is unused (see `XOR`).
    obtain ⟨-, h1, h2, h3⟩ := h_holds
    obtain ⟨_, _, _, _, _, _, hv3, _, _, _, _⟩ := h_input
    subst hv3
    refine (deref_refines_iff _ _ _).mpr ⟨⟨h1, ?_⟩, ?_, rfl⟩
    · simpa only [Vector.getElem_map] using h3
    · simpa only [Vector.getElem_map] using h2
  completeness := by
    circuit_proof_start [StatePull, StatePush, MemPull, MemPush, BytecodePull, BytecodePush,
      memRead, bytecodeRead]
    -- The four pull guarantees, from the semantic premise: the tuple `main` emits decodes
    -- (`decode_entry`).
    obtain ⟨next, h⟩ := h_assumptions
    obtain ⟨⟨h1, h3⟩, h2, -⟩ := (deref_refines_iff _ _ _).mp h
    obtain ⟨_, _, _, _, _, _, hv3, _, _, _, _⟩ := h_input
    subst hv3
    simp only [Vector.getElem_map] at h3 h2 ⊢
    exact ⟨⟨_, by rw [deref_entry]; exact decode_entry _⟩, h1, h2, h3⟩

/-! ## Rows from executions -/

/-- The row of an execution of `DEREF o₁ o₂ o₃` from `(pc, fp)` over the image `mem`: the
registers, the operands, the pointer's low limb and the local word read back from the image,
and the counts as parameters. Noncomputable: it reads the image. -/
noncomputable def derefRowOf {κ : ℕ} (mem : MemoryImage κ) (pc fp o1 o2 o3 r1 r2 r3 rbc : K) :
    DerefRow K :=
  ⟨pc, fp, o1, o2, o3, (mem.limbsAt (fp * o1))[0], mem.limbsAt (fp * o3), r1, r2, r3, rbc⟩

/-- A valid execution of `DEREF o₁ o₂ o₃` is represented by `derefRowOf`, with any counts: the
honest prover's row refines the relation, which is `ProverAssumptions` over the data. -/
theorem derefRowOf_refines {κ : ℕ} {mem : MemoryImage κ} {pc fp o1 o2 o3 : K}
    {next : Registers K} (hexec : execute mem ⟨pc, fp⟩ (.deref o1 o2 o3) = some next)
    (r1 r2 r3 rbc : K) :
    DerefRefines mem (derefRowOf mem pc fp o1 o2 o3 r1 r2 r3 rbc) next := by
  have h := hexec
  simp only [execute, executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨p, hp, u, hu, v3, hv3, -⟩ := h
  have hin := guard_eq_some hu
  refine ⟨⟨?_, ?_⟩, hexec⟩
  · show mem.read (fp * o1) = some (E.ofLimbs (mem.limbsAt (fp * o1))[0] 0 0)
    rw [MemoryImage.limbsAt_getElem_zero hp, ofLimbs_of_isInK hin]; exact hp
  · show mem.read (fp * o3) = some (E.ofLimbs (mem.limbsAt (fp * o3))[0]
      (mem.limbsAt (fp * o3))[1] (mem.limbsAt (fp * o3))[2])
    rw [MemoryImage.ofLimbs_limbsAt hv3]; exact hv3

/-- Every valid `DEREF` execution has a satisfying row, from the execution alone: the
constraints of `main` hold of `derefRowOf` in the row environment over the data. -/
theorem deref_exec_complete {data : ProverData K} {pc fp o1 o2 o3 : K} {next : Registers K}
    (hexec : execute (imageOf data).2 ⟨pc, fp⟩ (.deref o1 o2 o3) = some next)
    (r1 r2 r3 rbc : K) :
    ConstraintsHold.Completeness (rowEnv data)
      ((derefTable.main
        (const (derefRowOf (imageOf data).2 pc fp o1 o2 o3 r1 r2 r3 rbc))).operations 0) :=
  (derefTable.completeness 0 (rowEnv data) (const _)
    -- No witness slot: the row environment uses the local witnesses vacuously.
    (by simp only [circuit_norm, derefTable, memRead, bytecodeRead, -BitVec.reduceNeg]) _
    ProvableType.eval_const_prover ⟨_, derefRowOf_refines hexec r1 r2 r3 rbc⟩).1

end LeanVM.Arithmetization
