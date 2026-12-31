/-
  LeanVM.Arithmetization.Soundness.Rows

  What an arbitrary row of each of the six opcode tables sends, in the shape every table shares,
  and what the table's soundness makes of it: under the guarantees of its pulls, the row is a step
  of the machine from its pulled state to its pushed state.
-/

module

public import LeanVM.Arithmetization.Sends
import LeanVM.Arithmetization.Soundness.KeccakRow
import LeanVM.Parameters.Field
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The rows of a satisfying witness

Specification §7 (the six AIRs, `doc/leanvm/body/07-*`) and §6 (their bus interactions): the
per-row soundness of the opcode tables, from the tables of `Arithmetization.Tables` and their Clean
soundness theorems; the bus is `Soundness.Bus`'s.

**The shape of a row** (`OpRow`). A raw row of a witness is an arbitrary array, read by its
component as the typed row `rowInput`. Whatever its cells, each opcode table's row circuit sends,
channel by channel, the messages of a record `RowRec` (`RowRec.sends`): the state pull `(pc, fp)`
and push `next`, the bytecode pull and push of the thirteen coordinates `e` at `pc`, per memory
read a pull of `(addr, count, v)` and a push of `(addr, g·count, v)`, and per gated read
`(flag, addr, count, v)` (`KECCAK`'s twenty-six reads, the fourteen it always makes at flag `1`) a pull of
`(addr, count, v)` and a push of `(addr, gatedCount flag count, v)`. A gated read at flag `1` is a
read (`RowRec.real`); at flag `0` a cancelled pair (`RowRec.skips`). A memory pull of multiplicity
`1` is a read the row makes, and under the row's assumptions and a bytecode entry that is an
instruction's every gate is `0` or `1` (`KECCAK`'s flags are the bits of its
flag word).

**The step.** Under its constraints and the guarantees of its pulls (the memory reads are the
image's words, the bytecode entry decodes), Clean's
instantiated soundness theorem (`Component.weakSoundness`) gives the table's `Spec`: some
instruction `ins` with `entry ins = e` executes from `(pc, fp)` to `next`, and to the fall-through
`(g·pc, fp)` unless it is a `JUMP`. A `KECCAK` row's step is `Soundness.KeccakRow`'s, under its
words (`KeccakRowValid`, the table's assumption).

## Wrong readings excluded

* A row is not assumed to be a typed row written by an honest prover: the shape holds for every
  array, the step only under the guarantees, which the bus supplies.
* The table does not know which instruction the program holds at `pc`: `e = entry ins` names the
  instruction the row's own columns encode, and that it is the program's is the bytecode pair's.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics
open Air.Flat (Component)

/-- The row operations of an opcode table: its circuit's, at the row variable. -/
theorem rowOperations_opcodeComponent {Row : TypeMap} [ProvableType Row]
    (c : GeneralFormalCircuit K Row Registers) :
    (opcodeComponent c).rowOperations = (c.main (varFromOffset Row 0)).operations (size Row) :=
  rfl

/-! ## The shape of a row -/

/-- The parameters of what an opcode-table row sends: the pulled state, the pushed successor, the
bytecode count and coordinates, the memory reads and the gated memory reads. -/
structure RowRec where
  /-- The pulled program counter. -/
  pc : K
  /-- The pulled frame pointer. -/
  fp : K
  /-- The pushed successor. -/
  next : Registers K
  /-- The bytecode read count. -/
  rbc : K
  /-- The bytecode coordinates `(opcode, op₁, …, op₁₂)`. -/
  e : Vector K 13
  /-- The memory reads `(addr, count, limbs)`. -/
  reads : List (K × K × Vector K 3)
  /-- The gated memory reads `(flag, addr, count, limbs)` (`memReadIf`): a `KECCAK` row's reads,
  after the reads. -/
  gated : List (K × K × K × Vector K 3)

/-- A record exists. -/
instance : Inhabited RowRec := ⟨⟨0, 0, ⟨0, 0⟩, 0, 0, [], []⟩⟩

/-- What a row with these parameters sends: its reads, then its gated reads. -/
def RowRec.sends (x : RowRec) : List (String × Array K) :=
  sendsOf x.pc x.fp x.next x.rbc x.e x.reads ++ gatedSends x.gated

/-- The reads a row makes: its reads and its gated reads at flag `1`. A gated read at flag `0` is a
cancelled pair, and makes none. -/
def RowRec.real (x : RowRec) : List (K × K × Vector K 3) :=
  x.reads ++ (x.gated.filter fun y ↦ y.1 = 1).map (·.2)

/-- The cancelled pairs of a row: its gated reads at flag `0`. -/
def RowRec.skips (x : RowRec) : List (K × K × Vector K 3) :=
  (x.gated.filter fun y ↦ y.1 = 0).map (·.2)

/-- The pulled state of a record. -/
def RowRec.src (x : RowRec) : Registers K := ⟨x.pc, x.fp⟩

/-- A row's messages on a channel other than the memory pair are those of its reads'
`sendsOf`. -/
theorem RowRec.chanOf_sends_of_ne (x : RowRec) {n : String} (h1 : n ≠ MemPull.name)
    (h2 : n ≠ MemPush.name) :
    chanOf n x.sends = chanOf n (sendsOf x.pc x.fp x.next x.rbc x.e x.reads) := by
  rw [RowRec.sends, chanOf_append, chanOf, chanOf, gatedSends_filter_eq_nil _ h1 h2,
    List.append_nil]

/-- A row's memory pulls: its reads' and its gated reads' tuples. -/
theorem RowRec.chanOf_memPull (x : RowRec) :
    chanOf MemPull.name x.sends = x.reads.map (fun y ↦ memMsgOf y.1 y.2.1 y.2.2) ++
      x.gated.map fun y ↦ memMsgOf y.2.1 y.2.2.1 y.2.2.2 := by
  rw [RowRec.sends, chanOf_append, chanOf, chanOf, sendsOf_memPull, gatedSends_memPull]

/-- A row's memory pushes: its reads' with the count `g·count`, its gated reads' with the gated
counter. -/
theorem RowRec.chanOf_memPush (x : RowRec) :
    chanOf MemPush.name x.sends = x.reads.map (fun y ↦ memMsgOf y.1 (g * y.2.1) y.2.2) ++
      x.gated.map fun y ↦ memMsgOf y.2.1 (gatedCount y.1 y.2.2.1) y.2.2.2 := by
  rw [RowRec.sends, chanOf_append, chanOf, chanOf, sendsOf_memPush, gatedSends_memPush]

/-- A component's row in the environment `env` has the shape of an opcode-table row: channel by
channel it sends a record's messages, with at most thirty memory reads, plain or gated; a
memory pull of multiplicity `1` is a read the row makes; under its assumptions, with a bytecode
entry that is an instruction's, its gates are `0` or `1`; and under its assumptions, constraints
and pull guarantees
it is a step: an instruction encoded by its bytecode coordinates executes from its pulled state to
its pushed state over the image the data names, to the fall-through unless it is a `JUMP`; its
bytecode coordinates name the opcode `op`, the table's. -/
def OpRow (c : Component K) (env : Environment K) : Prop :=
  ∃ x : RowRec, (∀ n, chanOf n (rowSends c env) = chanOf n x.sends) ∧
    x.reads.length + x.gated.length ≤ 30 ∧
    (∀ i ∈ c.rowOperations.interactions.map (AbstractInteraction.eval env),
      i.channel.name = MemPull.name → i.mult = 1 →
        i.msg ∈ x.real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2) ∧
    (c.CircuitAssumptions env → (∃ ins, x.e = busEntry ins) → ∀ y ∈ x.gated, y.1 = 0 ∨ y.1 = 1) ∧
    (c.CircuitAssumptions env → c.operations.ConstraintsHold env → c.operations.FullGuarantees env →
      ∃ ins, x.e = busEntry ins ∧
        execute (imageOf env.data).2 x.src ins = some x.next ∧
        (ins.opcode ≠ .jump → x.next = ⟨g * x.pc, x.fp⟩))

/-- A row with no gated read: its memory pulls are its reads. -/
theorem guarded_of_sends {c : Component K} {env : Environment K} {x : RowRec}
    (hs : rowSends c env = x.sends) (hg : x.gated = []) :
    ∀ i ∈ c.rowOperations.interactions.map (AbstractInteraction.eval env),
      i.channel.name = MemPull.name → i.mult = 1 →
        i.msg ∈ x.real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2 := by
  intro i hi hn _
  have hm : (i.channel.name, i.msg) ∈ rowSends c env :=
    List.mem_map.mpr ⟨i, hi, rfl⟩
  rw [hs] at hm
  have hm' : i.msg ∈ chanOf MemPull.name x.sends :=
    List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hm, by simp [hn]⟩, rfl⟩
  rw [RowRec.chanOf_memPull, hg] at hm'
  simpa [RowRec.real, hg] using hm'

/-- A row with no gated read is an opcode-table row where it is a step. -/
theorem opRow_of_assumptions {c : Component K} {env : Environment K}
    (h : ∃ x : RowRec, rowSends c env = x.sends ∧ x.gated = [] ∧
      x.reads.length ≤ 30 ∧
      (c.CircuitAssumptions env → c.operations.ConstraintsHold env → c.operations.FullGuarantees env →
        ∃ ins, x.e = busEntry ins ∧
          execute (imageOf env.data).2 x.src ins = some x.next ∧
          (ins.opcode ≠ .jump → x.next = ⟨g * x.pc, x.fp⟩))) :
    OpRow c env := by
  obtain ⟨x, hs, hg, hl, hd⟩ := h
  exact ⟨x, fun n ↦ by rw [hs], by simpa [hg] using hl, guarded_of_sends hs hg,
    fun _ _ ↦ by simp [hg], hd⟩

/-! ## The opcode tables -/

/-- An `XOR` row has the shape and, under the guarantees, steps. -/
theorem xor_opRow (env : Environment K) : OpRow (opcodeComponent xorTable) env := by
  set r := (opcodeComponent xorTable).rowInput env with hr
  have hx : eval env (varFromOffset XorRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions
    ⟨⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc, busEntry (.xor r.oA r.oB r.oC),
    [(r.fp * r.oA, r.rA, r.vA), (r.fp * r.oB, r.rB, r.vB),
     (r.fp * r.oC, r.rC, #v[r.vA[0] + r.vB[0], r.vA[1] + r.vB[1], r.vA[2] + r.vB[2]])], []⟩,
    ?_, rfl, by simp, ?_⟩
  · rw [rowSends_mk, xor_sends_gen _ _ _ _ hx]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf, busEntry]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : XorRefines (imageOf env.data).2 r ((opcodeComponent xorTable).rowOutput env) := hs
    obtain ⟨-, -, hnext⟩ := (xor_refines_iff _ _ _).mp hs'
    refine ⟨.xor r.oA r.oB r.oC, rfl, ?_, fun _ ↦ rfl⟩
    rw [← show ((opcodeComponent xorTable).rowOutput env) = ⟨g * r.pc, r.fp⟩ from hnext]
    exact hs'.exec_eq

/-- A `SET_CONSTANT` row has the shape and, under the guarantees, steps. -/
theorem set_opRow (env : Environment K) : OpRow (opcodeComponent setTable) env := by
  set r := (opcodeComponent setTable).rowInput env with hr
  have hx : eval env (varFromOffset SetRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions ⟨⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc,
    #v[Opcode.setConstant.busCode, r.o, r.k[0], r.k[1], r.k[2], 0, 0, 0, 0, 0, 0, 0, 0],
    [(r.fp * r.o, r.r, r.k)], []⟩, ?_, rfl, by simp, ?_⟩
  · rw [rowSends_mk, set_sends_gen _ _ _ _ hx]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : SetRefines (imageOf env.data).2 r ((opcodeComponent setTable).rowOutput env) := hs
    obtain ⟨-, hnext⟩ := (set_refines_iff _ _ _).mp hs'
    refine ⟨.setConstant r.o (E.ofLimbs r.k[0] r.k[1] r.k[2]), by simp [busEntry, limb_ofLimbs],
      ?_, fun _ ↦ rfl⟩
    rw [← show ((opcodeComponent setTable).rowOutput env) = ⟨g * r.pc, r.fp⟩ from hnext]
    exact hs'.exec_eq

/-- A `MUL_NATIVE` row has the shape and, under the guarantees, steps. -/
theorem mul_opRow (env : Environment K) : OpRow (opcodeComponent mulTable) env := by
  set r := (opcodeComponent mulTable).rowInput env with hr
  have hx : eval env (varFromOffset MulRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions
    ⟨⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc, busEntry (.mulNative r.oA r.oB r.oC),
    [(r.fp * r.oA, r.rA, r.vA), (r.fp * r.oB, r.rB, r.vB),
     (r.fp * r.oC, r.rC, #v[r.vA[0] * r.vB[0] + r.vA[1] * r.vB[2] + r.vA[2] * r.vB[1],
          r.vA[0] * r.vB[1] + r.vA[1] * r.vB[0] + r.vA[1] * r.vB[2] + r.vA[2] * r.vB[1] +
            r.vA[2] * r.vB[2],
          r.vA[0] * r.vB[2] + r.vA[1] * r.vB[1] + r.vA[2] * r.vB[0] + r.vA[2] * r.vB[2]])], []⟩,
    ?_, rfl, by simp, ?_⟩
  · rw [rowSends_mk, mul_sends_gen _ _ _ _ hx]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf, busEntry]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : MulRefines (imageOf env.data).2 r ((opcodeComponent mulTable).rowOutput env) := hs
    obtain ⟨-, -, hnext⟩ := (mul_refines_iff _ _ _).mp hs'
    refine ⟨.mulNative r.oA r.oB r.oC, rfl, ?_, fun _ ↦ rfl⟩
    rw [← show ((opcodeComponent mulTable).rowOutput env) = ⟨g * r.pc, r.fp⟩ from hnext]
    exact hs'.exec_eq

/-- A `DEREF` row has the shape and, under the guarantees, steps. -/
theorem deref_opRow (env : Environment K) : OpRow (opcodeComponent derefTable) env := by
  set r := (opcodeComponent derefTable).rowInput env with hr
  have hx : eval env (varFromOffset DerefRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions
    ⟨⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc, busEntry (.deref r.o1 r.o2 r.o3),
    [(r.fp * r.o1, r.r1, #v[r.p, 0, 0]), (r.p * r.o2, r.r2, r.v3), (r.fp * r.o3, r.r3, r.v3)],
    []⟩,
    ?_, rfl, by simp, ?_⟩
  · rw [rowSends_mk, deref_sends_gen _ _ _ _ hx]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf, busEntry]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : DerefRefines (imageOf env.data).2 r
      ((opcodeComponent derefTable).rowOutput env) := hs
    obtain ⟨-, -, hnext⟩ := (deref_refines_iff _ _ _).mp hs'
    refine ⟨.deref r.o1 r.o2 r.o3, rfl, ?_, fun _ ↦ rfl⟩
    rw [← show ((opcodeComponent derefTable).rowOutput env) = ⟨g * r.pc, r.fp⟩ from hnext]
    exact hs'.exec_eq

/-- The output of the `JUMP` row circuit at a row variable that evaluates to `r`: the successor
selected by the indicator `b`, the local witness at slot `n + 1`. -/
theorem jump_output_gen (x : Var JumpRow K) (env : Environment K) (n : ℕ) (r : JumpRow K)
    (hx : eval env x = r) (b : K) (hb : env.get (n + 1) = b) :
    eval env ((jumpTable.main x).output n) =
      (⟨b * r.vpc + b * (g * r.pc) + g * r.pc, b * r.vfp + b * r.fp + r.fp⟩ : Registers K) := by
  subst hx
  obtain ⟨pc, fp, oc, od, of, vcond, vpc, vfp, rc, rd, rf, rbc⟩ := x
  dsimp only [jumpTable]
  simp only [circuit_norm, memRead, bytecodeRead, hb, -BitVec.reduceNeg]

/-- A `JUMP` row has the shape, its pushed successor the table's output, and under the residuals
and the guarantees steps. -/
theorem jump_opRow (env : Environment K) : OpRow (opcodeComponent jumpTable) env := by
  set r := (opcodeComponent jumpTable).rowInput env with hr
  have hx : eval env (varFromOffset JumpRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions
    ⟨⟨r.pc, r.fp, (opcodeComponent jumpTable).rowOutput env, r.rbc,
    busEntry (.jump r.oc r.od r.of),
    [(r.fp * r.oc, r.rc, #v[r.vcond, 0, 0]), (r.fp * r.od, r.rd, #v[r.vpc, 0, 0]),
     (r.fp * r.of, r.rf, #v[r.vfp, 0, 0])], []⟩, ?_, rfl, by simp, ?_⟩
  · have ho : (opcodeComponent jumpTable).rowOutput env = _ :=
      jump_output_gen _ env (size JumpRow) r hx _ rfl
    rw [rowSends_mk, jump_sends_gen _ _ _ _ hx _ rfl, ho]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf, busEntry]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : JumpRefines (imageOf env.data).2 r
      ((opcodeComponent jumpTable).rowOutput env) := hs
    exact ⟨_, rfl, hs'.exec_eq, fun h ↦ absurd rfl h⟩

/-- A read is a read the row makes. -/
theorem RowRec.mem_real_of_read {x : RowRec} {y : K × K × Vector K 3} (h : y ∈ x.reads) :
    memMsgOf y.1 y.2.1 y.2.2 ∈ x.real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2 :=
  List.mem_map_of_mem (List.mem_append_left _ h)

/-- A gated read at flag `1` is a read the row makes. -/
theorem RowRec.mem_real_of_gated {x : RowRec} {y : K × K × K × Vector K 3} (h : y ∈ x.gated)
    (h1 : y.1 = 1) :
    memMsgOf y.2.1 y.2.2.1 y.2.2.2 ∈ x.real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2 :=
  List.mem_map_of_mem (List.mem_append_right _
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨h, by simp [h1]⟩)))

/-- A row's interactions as `((channel name, message), multiplicity)`: what it sends (`sends`),
each of multiplicity `1` but a gated read's pull, of multiplicity its flag. -/
def RowRec.mults (x : RowRec) : List ((String × Array K) × K) :=
  (sendsOf x.pc x.fp x.next x.rbc x.e x.reads).map (·, 1) ++
    gatedInteractions x.gated

/-- Without the multiplicities, a row's interactions are what it sends. -/
theorem RowRec.mults_map_fst (x : RowRec) : x.mults.map (·.1) = x.sends := by
  simp [RowRec.mults, RowRec.sends, gatedInteractions_map_fst, Function.comp_def]

/-- A memory pull of multiplicity `1` among a row's interactions is a read the row makes. -/
theorem RowRec.mem_real_of_mults {x : RowRec} {t : (String × Array K) × K} (ht : t ∈ x.mults)
    (hn : t.1.1 = MemPull.name) (hm : t.2 = 1) :
    t.1.2 ∈ x.real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2 := by
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    have h : s.2 ∈ ((sendsOf x.pc x.fp x.next x.rbc x.e x.reads).filter (·.1 = MemPull.name)).map
        (·.2) := List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, by simpa using hn⟩, rfl⟩
    rw [sendsOf_memPull] at h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    exact he ▸ RowRec.mem_real_of_read hy
  · obtain ⟨y, hy, ht⟩ := List.mem_flatMap.mp ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact RowRec.mem_real_of_gated hy hm
    · exact absurd (show MemPush.name = MemPull.name from hn) (by decide)

/-- The record of a `KECCAK` row: the state step, the bytecode read of its thirteen coordinates,
and its twenty-six reads as gated reads. -/
def keccakRecOf (r : KeccakRow K) : RowRec :=
  ⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc, r.entry, [],
    (List.finRange 26).map (keccakGatedRead r)⟩

/-- The interactions of the `KECCAK` row circuit, as `((channel name, message), multiplicity)`, are
its record's (`keccakRecOf`): a gated pull's multiplicity is its gate. -/
theorem keccak_mults_gen (x : Var KeccakRow K) (env : Environment K) (n : ℕ) (r : KeccakRow K)
    (hx : eval env x = r) :
    (((keccakTable.main x).operations n).interactionValues env).map
      (fun i ↦ ((i.channel.name, i.msg), i.mult)) = (keccakRecOf r).mults :=
  keccak_interactions x env n r hx

/-- A `KECCAK` memory pull of multiplicity `1` is a read the row makes. -/
theorem keccak_guarded_gen (x : Var KeccakRow K) (env : Environment K) (n : ℕ) (r : KeccakRow K)
    (hx : eval env x = r) :
    ∀ i ∈ ((keccakTable.main x).operations n).interactionValues env,
      i.channel.name = MemPull.name → i.mult = 1 →
        i.msg ∈ (keccakRecOf r).real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2 := by
  intro i hi hn hm
  have := List.mem_map_of_mem (f := fun i : Interaction K ↦ ((i.channel.name, i.msg), i.mult)) hi
  rw [keccak_mults_gen x env n r hx] at this
  exact RowRec.mem_real_of_mults this hn hm

/-- The interactions of the `KECCAK` table's row circuit, at the row variable, are the closed
form's. -/
theorem keccak_rowInteractions (env : Environment K) :
    (opcodeComponent keccakTable).rowOperations.interactions.map (AbstractInteraction.eval env) =
      ((keccakTable.main (varFromOffset KeccakRow 0)).operations (size KeccakRow)).interactionValues
        env := rfl

/-- A `KECCAK` row sends its record's messages, channel by channel. -/
theorem keccak_sends_eq (env : Environment K) (n : String) :
    chanOf n (rowSends (opcodeComponent keccakTable) env) =
      chanOf n (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).sends := by
  have hx : eval env (varFromOffset KeccakRow 0) = (opcodeComponent keccakTable).rowInput env :=
    eval_varFromOffset_valueFromOffset ..
  congr 1
  rw [rowSends_mk, ← RowRec.mults_map_fst, ← keccak_mults_gen _ env (size KeccakRow) _ hx,
    List.map_map]
  rfl

/-- **A `KECCAK` row's gates are bits**, under its words and a flag word that is some flags'. -/
theorem keccak_gates_bits {r : KeccakRow K} (hv : KeccakRowValid r) {f : KeccakFlags}
    (hF : r.fword = keccakFlagWord f) : ∀ y ∈ (keccakRecOf r).gated, y.1 = 0 ∨ y.1 = 1 := by
  intro y hy
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hy
  rw [keccakGatedRead, keccakGate_eq hv hF]
  exact bitK_bit _

/-- **What a `KECCAK` row binds**, under its words, its constraints and its pull guarantees: its
flag word is some flags' and the row is bound to the image the data names under it
(`KeccakBound`). -/
theorem keccak_row_bound (env : Environment K)
    (ha : (opcodeComponent keccakTable).CircuitAssumptions env)
    (hc : (opcodeComponent keccakTable).operations.ConstraintsHold env)
    (hg : (opcodeComponent keccakTable).operations.FullGuarantees env) :
    KeccakBound (imageOf env.data).2 ((opcodeComponent keccakTable).rowInput env) :=
  (Component.weakSoundness ha hc hg).1.1

/-- A `KECCAK` row's gates are bits under its words and an instruction's entry. -/
theorem keccak_opRow_gates (env : Environment K)
    (ha : (opcodeComponent keccakTable).CircuitAssumptions env)
    (he : ∃ ins, (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).e = busEntry ins) :
    ∀ y ∈ (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).gated, y.1 = 0 ∨ y.1 = 1 := by
  obtain ⟨ins, he⟩ := he
  have hv : KeccakRowValid ((opcodeComponent keccakTable).rowInput env) := ha
  generalize (opcodeComponent keccakTable).rowInput env = r at he hv ⊢
  have hdec : decode (keccakRecOf r).e = some ins := by rw [he]; exact decode_entry ins
  obtain ⟨f, hf⟩ := keccak_flags_of_decode hdec
  exact keccak_gates_bits hv hf

/-- A `KECCAK` row's bytecode coordinates are its instruction's entry. -/
theorem keccakRecOf_e (r : KeccakRow K) (f : KeccakFlags) (hf : r.fword = keccakFlagWord f) :
    (keccakRecOf r).e = busEntry (.keccak r.om.get r.ocap r.oout f) :=
  KeccakRow.entry_eq hf

/-- A `KECCAK` row steps to the fall-through under its words, its constraints and its pull
guarantees (`executeWith_keccak_of_row`). -/
theorem keccak_opRow_step (env : Environment K)
    (ha : (opcodeComponent keccakTable).CircuitAssumptions env)
    (hc : (opcodeComponent keccakTable).operations.ConstraintsHold env)
    (hg : (opcodeComponent keccakTable).operations.FullGuarantees env) :
    ∃ ins, (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).e = busEntry ins ∧
      execute (imageOf env.data).2
        (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).src ins =
          some (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).next ∧
      (ins.opcode ≠ .jump → (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).next =
        ⟨g * (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).pc,
          (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).fp⟩) := by
  obtain ⟨f, hf, hb⟩ := keccak_row_bound env ha hc hg
  have hv : KeccakRowValid ((opcodeComponent keccakTable).rowInput env) := ha
  generalize (opcodeComponent keccakTable).rowInput env = r at hf hb hv ⊢
  exact ⟨.keccak r.om.get r.ocap r.oout f, keccakRecOf_e r f hf, executeWith_keccak_of_row hb,
    fun _ ↦ rfl⟩

/-- **A `KECCAK` row has the shape and, under the guarantees, steps**: it moves to the
fall-through. Its gates are bits under its words and an instruction's entry. -/
theorem keccak_opRow (env : Environment K) : OpRow (opcodeComponent keccakTable) env :=
  ⟨keccakRecOf ((opcodeComponent keccakTable).rowInput env), keccak_sends_eq env,
    by simp [keccakRecOf], by
      rw [keccak_rowInteractions]
      exact keccak_guarded_gen _ env _ _ (eval_varFromOffset_valueFromOffset ..),
    keccak_opRow_gates env, keccak_opRow_step env⟩

/-! ## The guarantees of a row -/

/-- A channel whose guarantee a row may need: the memory pull, the bytecode pull, or a channel
guaranteeing nothing. -/
def ChannelOk (ch : RawChannel K) : Prop :=
  ch = MemPull.toRaw ∨ ch = BytecodePull.toRaw ∨ ∀ mult msg data, ch.Guarantees mult msg data

-- Each of the six channels is `ChannelOk`: the two lookup pulls by name, the others since their
-- guarantee is `True` at every multiplicity.
private theorem channelOk_memPull : ChannelOk MemPull.toRaw := Or.inl rfl
private theorem channelOk_bytecodePull : ChannelOk BytecodePull.toRaw := Or.inr (Or.inl rfl)
private theorem channelOk_statePull : ChannelOk StatePull.toRaw :=
  Or.inr (Or.inr fun _ _ _ _ ↦ trivial)
private theorem channelOk_statePush : ChannelOk StatePush.toRaw :=
  Or.inr (Or.inr fun _ _ _ _ ↦ trivial)
private theorem channelOk_memPush : ChannelOk MemPush.toRaw :=
  Or.inr (Or.inr fun _ _ _ _ ↦ trivial)
private theorem channelOk_bytecodePush : ChannelOk BytecodePush.toRaw :=
  Or.inr (Or.inr fun _ _ _ _ ↦ trivial)

/-- Every interaction of the `XOR` table is on one of the six channels. -/
theorem xor_channelOk : ∀ a ∈ (opcodeComponent xorTable).operations.interactions,
    ChannelOk a.channel := by
  rw [Component.interactions_eq]
  simp only [opcodeComponent, circuit_norm, xorTable, memRead, bytecodeRead,
    -BitVec.reduceNeg]
  simp only [forall_eq_or_imp, forall_eq, ChannelInteraction.toRaw_channel, channelOk_memPull,
    channelOk_bytecodePull, channelOk_statePull, channelOk_statePush, channelOk_memPush,
    channelOk_bytecodePush, and_self]

/-- Every interaction of the `MUL_NATIVE` table is on one of the six channels. -/
theorem mul_channelOk : ∀ a ∈ (opcodeComponent mulTable).operations.interactions,
    ChannelOk a.channel := by
  rw [Component.interactions_eq]
  simp only [opcodeComponent, circuit_norm, mulTable, memRead, bytecodeRead,
    -BitVec.reduceNeg]
  simp only [forall_eq_or_imp, forall_eq, ChannelInteraction.toRaw_channel, channelOk_memPull,
    channelOk_bytecodePull, channelOk_statePull, channelOk_statePush, channelOk_memPush,
    channelOk_bytecodePush, and_self]

/-- Every interaction of the `SET_CONSTANT` table is on one of the six channels. -/
theorem set_channelOk : ∀ a ∈ (opcodeComponent setTable).operations.interactions,
    ChannelOk a.channel := by
  rw [Component.interactions_eq]
  simp only [opcodeComponent, circuit_norm, setTable, memRead, bytecodeRead,
    -BitVec.reduceNeg]
  simp only [forall_eq_or_imp, forall_eq, ChannelInteraction.toRaw_channel, channelOk_memPull,
    channelOk_bytecodePull, channelOk_statePull, channelOk_statePush, channelOk_memPush,
    channelOk_bytecodePush, and_self]

/-- Every interaction of the `DEREF` table is on one of the six channels. -/
theorem deref_channelOk : ∀ a ∈ (opcodeComponent derefTable).operations.interactions,
    ChannelOk a.channel := by
  rw [Component.interactions_eq]
  simp only [opcodeComponent, circuit_norm, derefTable, memRead, bytecodeRead,
    -BitVec.reduceNeg]
  simp only [forall_eq_or_imp, forall_eq, ChannelInteraction.toRaw_channel, channelOk_memPull,
    channelOk_bytecodePull, channelOk_statePull, channelOk_statePush, channelOk_memPush,
    channelOk_bytecodePush, and_self]

/-- Every interaction of the `JUMP` table is on one of the six channels. -/
theorem jump_channelOk : ∀ a ∈ (opcodeComponent jumpTable).operations.interactions,
    ChannelOk a.channel := by
  rw [Component.interactions_eq]
  dsimp only [rowOperations_opcodeComponent, opcodeComponent, jumpTable]
  simp only [circuit_norm, memRead, bytecodeRead, -BitVec.reduceNeg]
  simp only [forall_eq_or_imp, forall_eq, ChannelInteraction.toRaw_channel, channelOk_memPull,
    channelOk_bytecodePull, channelOk_statePull, channelOk_statePush, channelOk_memPush,
    channelOk_bytecodePush, and_self]

/-- Every interaction of the `KECCAK` table is on one of the six channels. -/
theorem keccak_channelOk : ∀ a ∈ (opcodeComponent keccakTable).operations.interactions,
    ChannelOk a.channel := by
  rw [Component.interactions_eq]
  simp only [opcodeComponent, circuit_norm, keccakTable, keccakRead, memReadIf, bytecodeRead,
    -BitVec.reduceNeg]
  simp only [forall_eq_or_imp, forall_eq, ChannelInteraction.toRaw_channel, channelOk_memPull,
    channelOk_bytecodePull, channelOk_statePull, channelOk_statePush, channelOk_memPush,
    channelOk_bytecodePush, and_self]

/-! ## The opcode tables of a witness -/

variable {prog : LeanIsaProgram} {κ : ℕ}

/-- Each of the first six tables of a witness has rows of the opcode-table shape, and every
interaction it emits is on one of the six channels. -/
theorem tableAt_opRow (w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)) (j : Fin 8)
    (hj : (j : ℕ) < 6) :
    (∀ env, OpRow (tableAt w j).component env) ∧
      ∀ a ∈ (tableAt w j).component.operations.interactions, ChannelOk a.channel := by
  rw [tableAt_component]
  fin_cases j
  · exact ⟨xor_opRow, xor_channelOk⟩
  · exact ⟨mul_opRow, mul_channelOk⟩
  · exact ⟨set_opRow, set_channelOk⟩
  · exact ⟨deref_opRow, deref_channelOk⟩
  · exact ⟨jump_opRow, jump_channelOk⟩
  · exact ⟨keccak_opRow, keccak_channelOk⟩
  all_goals exact absurd hj (by decide)

end LeanVM.Arithmetization

end
