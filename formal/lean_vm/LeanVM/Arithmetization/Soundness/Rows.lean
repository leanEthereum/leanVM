/-
  LeanVM.Arithmetization.Soundness.Rows

  What an arbitrary row of each of the six opcode tables sends, in the shape every table shares,
  and what the table's soundness makes of it: under the guarantees of its pulls, the row is a step
  of the machine from its pulled state to its pushed state.
-/

module

public import LeanVM.Arithmetization.Sends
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
`(flag, addr, count, v)` (`KECCAK`'s thirteen reads, the six it always makes at flag `1`) a pull of
`(addr, count, v)` and a push of `(addr, gatedCount flag count, v)`. A gated read at flag `1` is a
read (`RowRec.real`); at flag `0` a cancelled pair (`RowRec.skips`). A memory pull of multiplicity
`1` is a read the row makes, and under the row's assumptions and a bytecode entry that is an
instruction's every gate is `0` or `1` (`KECCAK`'s flags are the bits of a valid combination's
word).

**The step.** Under its constraints and the guarantees of its pulls (the memory reads are the
image's words, the bytecode entry decodes), Clean's
instantiated soundness theorem (`Component.weakSoundness`) gives the table's `Spec`: some
instruction `ins` with `entry ins = e` executes from `(pc, fp)` to `next`, and to the fall-through
`(g·pc, fp)` unless it is a `JUMP`; a step but a `KECCAK` reads no hinted value (`noHint`). A
`KECCAK` row moves to the fall-through; that its step holds is `keccak_row_bound` with
`Soundness.KeccakRow`, under the hinted value its lanes carry, which `Soundness.Theorem` reads.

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
  reads : List (K × K × Vector K 2)
  /-- The gated memory reads `(flag, addr, count, limbs)` (`memReadIf`): a `KECCAK` row's reads,
  after the reads. -/
  gated : List (K × K × K × Vector K 2)

/-- A record exists. -/
instance : Inhabited RowRec := ⟨⟨0, 0, ⟨0, 0⟩, 0, 0, [], []⟩⟩

/-- What a row with these parameters sends: its reads, then its gated reads. -/
def RowRec.sends (x : RowRec) : List (String × Array K) :=
  sendsOf x.pc x.fp x.next x.rbc x.e x.reads ++ gatedSends x.gated

/-- The reads a row makes: its reads and its gated reads at flag `1`. A gated read at flag `0` is a
cancelled pair, and makes none. -/
def RowRec.real (x : RowRec) : List (K × K × Vector K 2) :=
  x.reads ++ (x.gated.filter fun y ↦ y.1 = 1).map (·.2)

/-- The cancelled pairs of a row: its gated reads at flag `0`. -/
def RowRec.skips (x : RowRec) : List (K × K × Vector K 2) :=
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

/-- A row's bytecode pull: its entry at its counter, with its count. -/
theorem RowRec.chanOf_bcPull (x : RowRec) :
    chanOf BytecodePull.name x.sends = [bcMsgOf x.pc x.rbc x.e] := by
  rw [RowRec.chanOf_sends_of_ne _ (by simp [BytecodePull, MemPull]) (by simp [BytecodePull, MemPush]),
    chanOf, sendsOf_bcPull]

/-- A component's row in the environment `env` has the shape of an opcode-table row: channel by
channel it sends a record's messages, with at most twenty-six memory reads, plain or gated; a
memory pull of multiplicity `1` is a read the row makes; under its assumptions, with a bytecode
entry that is an instruction's, its gates are `0` or `1`; and under its assumptions, constraints
and pull guarantees
it is a step: an instruction encoded by its bytecode coordinates executes from its pulled state to
its pushed state over the image the data names, to the fall-through unless it is a `JUMP`; its
bytecode coordinates name the opcode `op`, the table's. -/
def OpRow (op : Opcode) (c : Component K) (env : Environment K) : Prop :=
  ∃ x : RowRec, (∀ n, chanOf n (rowSends c env) = chanOf n x.sends) ∧
    x.reads.length + x.gated.length ≤ 26 ∧
    (∀ i ∈ c.rowOperations.interactions.map (AbstractInteraction.eval env),
      i.channel.name = MemPull.name → i.mult = 1 →
        i.msg ∈ x.real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2) ∧
    (c.CircuitAssumptions env → (∃ ins, x.e = busEntry ins) → ∀ y ∈ x.gated, y.1 = 0 ∨ y.1 = 1) ∧
    (c.CircuitAssumptions env → c.operations.ConstraintsHold env → c.operations.FullGuarantees env →
      ∃ ins, x.e = busEntry ins ∧
        (ins.opcode ≠ .keccak → execute (imageOf env.data).2 noHint x.src ins = some x.next) ∧
        (ins.opcode ≠ .jump → x.next = ⟨g * x.pc, x.fp⟩)) ∧
    x.e[0] = op.busCode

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
theorem opRow_of_assumptions {op : Opcode} {c : Component K} {env : Environment K}
    (h : ∃ x : RowRec, rowSends c env = x.sends ∧ x.gated = [] ∧
      x.reads.length ≤ 26 ∧
      (c.CircuitAssumptions env → c.operations.ConstraintsHold env → c.operations.FullGuarantees env →
        ∃ ins, x.e = busEntry ins ∧
          (ins.opcode ≠ .keccak → execute (imageOf env.data).2 noHint x.src ins = some x.next) ∧
          (ins.opcode ≠ .jump → x.next = ⟨g * x.pc, x.fp⟩)) ∧ x.e[0] = op.busCode) :
    OpRow op c env := by
  obtain ⟨x, hs, hg, hl, hd, he⟩ := h
  exact ⟨x, fun n ↦ by rw [hs], by simpa [hg] using hl, guarded_of_sends hs hg,
    fun _ _ ↦ by simp [hg], hd, he⟩

/-! ## The opcode tables -/

/-- An `XOR` row has the shape and, under the guarantees, steps. -/
theorem xor_opRow (env : Environment K) : OpRow .xor (opcodeComponent xorTable) env := by
  set r := (opcodeComponent xorTable).rowInput env with hr
  have hx : eval env (varFromOffset XorRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions
    ⟨⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc, busEntry (.xor r.oA r.oB r.oC),
    [(r.fp * r.oA, r.rA, r.vA), (r.fp * r.oB, r.rB, r.vB),
     (r.fp * r.oC, r.rC, #v[r.vA[0] + r.vB[0], r.vA[1] + r.vB[1]])], []⟩,
    ?_, rfl, by simp, ?_, by simp [busEntry]⟩
  · rw [rowSends_mk, xor_sends_gen _ _ _ _ hx]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf, busEntry]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : XorRefines (imageOf env.data).2 r ((opcodeComponent xorTable).rowOutput env) := hs
    obtain ⟨-, -, hnext⟩ := (xor_refines_iff _ _ _).mp hs'
    refine ⟨.xor r.oA r.oB r.oC, rfl, ?_, fun _ ↦ rfl⟩
    rw [← show ((opcodeComponent xorTable).rowOutput env) = ⟨g * r.pc, r.fp⟩ from hnext]
    exact fun _ ↦ hs'.exec_eq

/-- A `SET_CONSTANT` row has the shape and, under the guarantees, steps. -/
theorem set_opRow (env : Environment K) : OpRow .setConstant (opcodeComponent setTable) env := by
  set r := (opcodeComponent setTable).rowInput env with hr
  have hx : eval env (varFromOffset SetRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions ⟨⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc,
    #v[Opcode.setConstant.busCode, r.o, r.k[0], r.k[1], 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [(r.fp * r.o, r.r, r.k)], []⟩, ?_, rfl, by simp, ?_, by simp⟩
  · rw [rowSends_mk, set_sends_gen _ _ _ _ hx]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : SetRefines (imageOf env.data).2 r ((opcodeComponent setTable).rowOutput env) := hs
    obtain ⟨-, hnext⟩ := (set_refines_iff _ _ _).mp hs'
    refine ⟨.setConstant r.o (E.ofLimbs r.k[0] r.k[1]), by simp [busEntry, limb_ofLimbs],
      ?_, fun _ ↦ rfl⟩
    rw [← show ((opcodeComponent setTable).rowOutput env) = ⟨g * r.pc, r.fp⟩ from hnext]
    exact fun _ ↦ hs'.exec_eq

/-- A `MUL_NATIVE` row has the shape and, under the guarantees, steps. -/
theorem mul_opRow (env : Environment K) : OpRow .mulNative (opcodeComponent mulTable) env := by
  set r := (opcodeComponent mulTable).rowInput env with hr
  have hx : eval env (varFromOffset MulRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions
    ⟨⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc, busEntry (.mulNative r.oA r.oB r.oC),
    [(r.fp * r.oA, r.rA, r.vA), (r.fp * r.oB, r.rB, r.vB),
     (r.fp * r.oC, r.rC, #v[r.vA[0] * r.vB[0] + r.vA[1] * r.vB[1],
          r.vA[0] * r.vB[1] + r.vA[1] * r.vB[0] + g * (r.vA[1] * r.vB[1])])], []⟩,
    ?_, rfl, by simp, ?_, by simp [busEntry]⟩
  · rw [rowSends_mk, mul_sends_gen _ _ _ _ hx]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf, busEntry]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : MulRefines (imageOf env.data).2 r ((opcodeComponent mulTable).rowOutput env) := hs
    obtain ⟨-, -, hnext⟩ := (mul_refines_iff _ _ _).mp hs'
    refine ⟨.mulNative r.oA r.oB r.oC, rfl, ?_, fun _ ↦ rfl⟩
    rw [← show ((opcodeComponent mulTable).rowOutput env) = ⟨g * r.pc, r.fp⟩ from hnext]
    exact fun _ ↦ hs'.exec_eq

/-- A `DEREF` row has the shape and, under the guarantees, steps: the mode is the one its flags
name. -/
theorem deref_opRow (env : Environment K) : OpRow .deref (opcodeComponent derefTable) env := by
  set r := (opcodeComponent derefTable).rowInput env with hr
  have hx : eval env (varFromOffset DerefRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions ⟨⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc,
    #v[Opcode.deref.busCode, r.o1, r.o2, r.o3, r.fpc, r.ffp, 0, 0, 0, 0, 0, 0, 0],
    [(r.fp * r.o1, r.r1, #v[r.p, 0]),
     (r.p * r.o2, r.r2, #v[(1 + r.fpc + r.ffp) * r.v3[0] + r.fpc * (g ^ 2 * r.pc) + r.ffp * r.fp,
          (1 + r.fpc + r.ffp) * r.v3[1]]),
     (r.fp * r.o3, r.r3, r.v3)], []⟩,
    ?_, rfl, by simp, ?_, by simp⟩
  · rw [rowSends_mk, deref_sends_gen _ _ _ _ hx]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : DerefRefines (imageOf env.data).2 r
      ((opcodeComponent derefTable).rowOutput env) := hs
    obtain ⟨mode, hb, -, hnext⟩ := (deref_refines_iff _ _ _).mp hs'
    obtain ⟨mode', hb', hexec⟩ := hs'
    have hflags := hb.flags_eq
    have hm : mode' = mode := by
      have h1 := derefMode?_flags mode
      have h2 := derefMode?_flags mode'
      rw [hflags] at h1
      rw [hb'.flags_eq] at h2
      exact Option.some.inj (h2.symm.trans h1)
    subst hm
    refine ⟨.deref r.o1 r.o2 r.o3 mode', ?_, ?_, fun _ ↦ rfl⟩
    · simp [busEntry, hflags]
    · rw [← show ((opcodeComponent derefTable).rowOutput env) = ⟨g * r.pc, r.fp⟩ from hnext]
      exact fun _ ↦ hexec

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
theorem jump_opRow (env : Environment K) : OpRow .jump (opcodeComponent jumpTable) env := by
  set r := (opcodeComponent jumpTable).rowInput env with hr
  have hx : eval env (varFromOffset JumpRow 0) = r := eval_varFromOffset_valueFromOffset ..
  refine opRow_of_assumptions
    ⟨⟨r.pc, r.fp, (opcodeComponent jumpTable).rowOutput env, r.rbc,
    busEntry (.jump r.oc r.od r.of),
    [(r.fp * r.oc, r.rc, #v[r.vcond, 0]), (r.fp * r.od, r.rd, #v[r.vpc, 0]),
     (r.fp * r.of, r.rf, #v[r.vfp, 0])], []⟩, ?_, rfl, by simp, ?_, by simp [busEntry]⟩
  · have ho : (opcodeComponent jumpTable).rowOutput env = _ :=
      jump_output_gen _ env (size JumpRow) r hx _ rfl
    rw [rowSends_mk, jump_sends_gen _ _ _ _ hx _ rfl, ho]
    simp [RowRec.sends, sendsOf, gatedSends, memMsgOf, bcMsgOf, busEntry]
  · intro ha hc hg
    obtain ⟨hs, -⟩ := Component.weakSoundness ha hc hg
    have hs' : JumpRefines (imageOf env.data).2 r
      ((opcodeComponent jumpTable).rowOutput env) := hs
    exact ⟨_, rfl, fun _ ↦ hs'.exec_eq, fun h ↦ absurd rfl h⟩

/-- A read is a read the row makes. -/
theorem RowRec.mem_real_of_read {x : RowRec} {y : K × K × Vector K 2} (h : y ∈ x.reads) :
    memMsgOf y.1 y.2.1 y.2.2 ∈ x.real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2 :=
  List.mem_map_of_mem (List.mem_append_left _ h)

/-- A gated read at flag `1` is a read the row makes. -/
theorem RowRec.mem_real_of_gated {x : RowRec} {y : K × K × K × Vector K 2} (h : y ∈ x.gated)
    (h1 : y.1 = 1) :
    memMsgOf y.2.1 y.2.2.1 y.2.2.2 ∈ x.real.map fun y ↦ memMsgOf y.1 y.2.1 y.2.2 :=
  List.mem_map_of_mem (List.mem_append_right _
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨h, by simp [h1]⟩)))

/-- A row's interactions as `((channel name, message), multiplicity)`: what it sends (`sends`),
each of multiplicity `1` but a gated read's pull, of multiplicity its flag. -/
def RowRec.mults (x : RowRec) : List ((String × Array K) × K) :=
  (sendsOf x.pc x.fp x.next x.rbc x.e x.reads).map (·, 1) ++
    x.gated.flatMap (fun y ↦
      [((MemPull.name, memMsgOf y.2.1 y.2.2.1 y.2.2.2), y.1),
        ((MemPush.name, memMsgOf y.2.1 (gatedCount y.1 y.2.2.1) y.2.2.2), 1)])

/-- Without the multiplicities, a row's interactions are what it sends. -/
theorem RowRec.mults_map_fst (x : RowRec) : x.mults.map (·.1) = x.sends := by
  simp [RowRec.mults, RowRec.sends, gatedSends, List.map_flatMap, Function.comp_def]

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

/-- The limbs of a `KECCAK` row's cell `c`, as its circuit reads them. -/
def keccakCellVec (r : KeccakRow K) (c : Fin 13) : Vector K 2 :=
  #v[(keccakCells r.lin r.inw r.fill0 r.imm c).c0, (keccakCells r.lin r.inw r.fill0 r.imm c).c1]

/-- The limbs of a `KECCAK` row's written cell `c`, as its circuit writes them. -/
def keccakWriteVec (r : KeccakRow K) (c : Fin 13) : Vector K 2 :=
  #v[(keccakWrites r.out r.inw r.fill0 r.fill1 c).c0, (keccakWrites r.out r.inw r.fill0 r.fill1 c).c1]

/-- The record of a `KECCAK` row: the state step, the bytecode read of its thirteen coordinates,
and its twenty-six reads as gated reads: the nine message cells (gate `1` but cells `0` and `3`,
read unless their gates), the four capacity cells, and the thirteen writes (gates `w0 + st`,
`w1 + st`, then `st`). -/
def keccakRecOf (r : KeccakRow K) : RowRec :=
  ⟨r.pc, r.fp, ⟨g * r.pc, r.fp⟩, r.rbc,
    #v[Opcode.keccak.busCode, r.om[0], r.om[1], r.om[2], r.om[3], r.om[4], r.om[5], r.orun, r.ob8,
      r.ocap, r.oout, r.fword, r.imm], [],
    [(1 + r.inw[19], r.fp * r.om[0], r.cnt[0], keccakCellVec r 0),
     (1, r.fp * r.om[1], r.cnt[1], keccakCellVec r 1),
     (1, r.fp * r.om[2], r.cnt[2], keccakCellVec r 2),
     (1 + r.inw[7], r.fp * r.om[3], r.cnt[3], keccakCellVec r 3),
     (1, r.fp * r.om[4], r.cnt[4], keccakCellVec r 4),
     (1, r.fp * r.om[5], r.cnt[5], keccakCellVec r 5),
     (1, r.fp * (g ^ 0 * r.orun), r.cnt[6], keccakCellVec r 6),
     (1, r.fp * (g ^ 1 * r.orun), r.cnt[7], keccakCellVec r 7),
     (1, r.fp * r.ob8, r.cnt[8], keccakCellVec r 8),
     (1, r.fp * (g ^ 0 * r.ocap), r.cnt[9], keccakCellVec r 9),
     (1, r.fp * (g ^ 1 * r.ocap), r.cnt[10], keccakCellVec r 10),
     (1, r.fp * (g ^ 2 * r.ocap), r.cnt[11], keccakCellVec r 11),
     (1, r.fp * (g ^ 3 * r.ocap), r.cnt[12], keccakCellVec r 12),
     (r.inw[1] + r.inw[4], r.fp * (g ^ 0 * r.oout), r.cnt[13], keccakWriteVec r 0),
     (r.inw[2] + r.inw[4], r.fp * (g ^ 1 * r.oout), r.cnt[14], keccakWriteVec r 1),
     (r.inw[4], r.fp * (g ^ 2 * r.oout), r.cnt[15], keccakWriteVec r 2),
     (r.inw[4], r.fp * (g ^ 3 * r.oout), r.cnt[16], keccakWriteVec r 3),
     (r.inw[4], r.fp * (g ^ 4 * r.oout), r.cnt[17], keccakWriteVec r 4),
     (r.inw[4], r.fp * (g ^ 5 * r.oout), r.cnt[18], keccakWriteVec r 5),
     (r.inw[4], r.fp * (g ^ 6 * r.oout), r.cnt[19], keccakWriteVec r 6),
     (r.inw[4], r.fp * (g ^ 7 * r.oout), r.cnt[20], keccakWriteVec r 7),
     (r.inw[4], r.fp * (g ^ 8 * r.oout), r.cnt[21], keccakWriteVec r 8),
     (r.inw[4], r.fp * (g ^ 9 * r.oout), r.cnt[22], keccakWriteVec r 9),
     (r.inw[4], r.fp * (g ^ 10 * r.oout), r.cnt[23], keccakWriteVec r 10),
     (r.inw[4], r.fp * (g ^ 11 * r.oout), r.cnt[24], keccakWriteVec r 11),
     (r.inw[4], r.fp * (g ^ 12 * r.oout), r.cnt[25], keccakWriteVec r 12)]⟩

/-- The interactions of the `KECCAK` row circuit, as `((channel name, message), multiplicity)`, are
its record's (`keccakRecOf`): a gated pull's multiplicity is its gate. -/
theorem keccak_mults_gen (x : Var KeccakRow K) (env : Environment K) (n : ℕ) (r : KeccakRow K)
    (hx : eval env x = r) :
    (((keccakTable.main x).operations n).interactionValues env).map
      (fun i ↦ ((i.channel.name, i.msg), i.mult)) = (keccakRecOf r).mults := by
  subst hx
  obtain ⟨pc, fp, fword, fill1, om, orun, ob8, ocap, oout, imm, fill0, lin, out, inw, cnt, rbc⟩ :=
    x
  simp only [Operations.interactionValues, circuit_norm, keccakTable, memRead, memReadIf,
    bytecodeRead, AbstractInteraction.eval, Vector.toArray_map, regs_toArray,
    memMsg_toArray, bytecodeMsg_toArray, Vector.getElem_map, keccakRecOf, RowRec.mults, sendsOf,
    memMsgOf, bcMsgOf, keccakCellVec, keccakWriteVec, keccakCells, keccakWrites, List.flatMap_cons,
    List.flatMap_nil, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.append_nil, gatedCount_one, -BitVec.reduceNeg]
  simp only [gatedCount]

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

/-- **A `KECCAK` row's gates are bits**, under its words and a flag word that is a combination's:
its flags are the word's bits. -/
theorem keccak_gates_bits {r : KeccakRow K} (hv : KeccakRowValid r) {f : KeccakFlags}
    (hF : r.fword = keccakFlagWord f) : ∀ y ∈ (keccakRecOf r).gated, y.1 = 0 ∨ y.1 = 1 := by
  have hW : ∀ k (hk : k < 29), r.inw[k] = bitK (keccakFlagBit f.toKeccakFlagBits k) :=
    fun k hk ↦ (hv.2 ⟨k, by omega⟩).trans (by rw [hF]; exact inputWordK_flag _ f _ hk)
  obtain ⟨g0, g3, gw0, gw1, gw⟩ := keccak_gates f r.inw hW
  have e : (keccakRecOf r).gated.map (·.1) = [1 + r.inw[19], 1, 1, 1 + r.inw[7], 1, 1, 1, 1, 1,
      1, 1, 1, 1, r.inw[1] + r.inw[4], r.inw[2] + r.inw[4], r.inw[4], r.inw[4], r.inw[4],
      r.inw[4], r.inw[4], r.inw[4], r.inw[4], r.inw[4], r.inw[4], r.inw[4], r.inw[4]] := rfl
  intro y hy
  have hm : y.1 ∈ (keccakRecOf r).gated.map (·.1) := List.mem_map_of_mem hy
  rw [e] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h <;> rw [h]
  all_goals first
    | exact Or.inr rfl
    | (rw [g0]; exact bitK_bit _)
    | (rw [g3]; exact bitK_bit _)
    | (rw [gw0]; exact bitK_bit _)
    | (rw [gw1]; exact bitK_bit _)
    | (rw [gw]; exact bitK_bit _)

/-- **What a `KECCAK` row binds**, under its words, its constraints and its pull guarantees: its
flag word is a combination's and the row is bound to the image the data names under it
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
  have hdec' : decode #v[Opcode.keccak.busCode, r.om[0], r.om[1], r.om[2], r.om[3], r.om[4],
      r.om[5], r.orun, r.ob8, r.ocap, r.oout, r.fword, r.imm] = some ins := hdec
  obtain ⟨f, hf⟩ := keccak_flags_of_decode hdec'
  exact keccak_gates_bits hv hf

/-- A `KECCAK` row's bytecode coordinates are its instruction's entry. -/
theorem keccakRecOf_e (r : KeccakRow K) (f : KeccakFlags) (hf : r.fword = keccakFlagWord f) :
    (keccakRecOf r).e = busEntry (.keccak r.om r.orun r.ob8 r.ocap r.oout r.imm f) := by
  show #v[Opcode.keccak.busCode, r.om[0], r.om[1], r.om[2], r.om[3], r.om[4], r.om[5], r.orun, r.ob8,
      r.ocap, r.oout, r.fword, r.imm] = #v[Opcode.keccak.busCode, r.om[0], r.om[1], r.om[2], r.om[3],
      r.om[4], r.om[5], r.orun, r.ob8, r.ocap, r.oout, keccakFlagWord f, r.imm]
  rw [hf]

/-- A `KECCAK` row moves to the fall-through under its words, its constraints and its pull
guarantees; that its step holds is `Soundness.KeccakRow`'s, under its hinted value. -/
theorem keccak_opRow_step (env : Environment K)
    (ha : (opcodeComponent keccakTable).CircuitAssumptions env)
    (hc : (opcodeComponent keccakTable).operations.ConstraintsHold env)
    (hg : (opcodeComponent keccakTable).operations.FullGuarantees env) :
    ∃ ins, (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).e = busEntry ins ∧
      (ins.opcode ≠ .keccak → execute (imageOf env.data).2 noHint
        (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).src ins =
          some (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).next) ∧
      (ins.opcode ≠ .jump → (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).next =
        ⟨g * (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).pc,
          (keccakRecOf ((opcodeComponent keccakTable).rowInput env)).fp⟩) := by
  obtain ⟨f, hf, -⟩ := keccak_row_bound env ha hc hg
  generalize (opcodeComponent keccakTable).rowInput env = r at hf ⊢
  exact ⟨.keccak r.om r.orun r.ob8 r.ocap r.oout r.imm f, keccakRecOf_e r f hf,
    fun h ↦ absurd rfl h, fun _ ↦ rfl⟩

/-- **A `KECCAK` row has the shape and, under the guarantees, steps**: it moves to the
fall-through. Its gates are bits under its words and an instruction's entry. -/
theorem keccak_opRow (env : Environment K) : OpRow .keccak (opcodeComponent keccakTable) env :=
  ⟨keccakRecOf ((opcodeComponent keccakTable).rowInput env), keccak_sends_eq env,
    by simp [keccakRecOf], by
      rw [keccak_rowInteractions]
      exact keccak_guarded_gen _ env _ _ (eval_varFromOffset_valueFromOffset ..),
    keccak_opRow_gates env, keccak_opRow_step env, by simp [keccakRecOf]⟩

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
  simp only [opcodeComponent, circuit_norm, keccakTable, memRead, memReadIf, bytecodeRead,
    -BitVec.reduceNeg]
  simp only [forall_eq_or_imp, forall_eq, ChannelInteraction.toRaw_channel, channelOk_memPull,
    channelOk_bytecodePull, channelOk_statePull, channelOk_statePush, channelOk_memPush,
    channelOk_bytecodePush, and_self]

/-! ## The opcode tables of a witness -/

variable {prog : LeanIsaProgram} {κ : ℕ}

/-- The opcode of the table at component `j` (`XOR` past the six opcode tables). -/
def tableOp (j : Fin 8) : Opcode :=
  [Opcode.xor, .mulNative, .setConstant, .deref, .jump, .keccak].getD j .xor

/-- Each of the first six tables of a witness has rows of the opcode-table shape, and every
interaction it emits is on one of the six channels. -/
theorem tableAt_opRow (w : Air.Flat.EnsembleWitness (leanIsaEnsemble prog κ)) (j : Fin 8)
    (hj : (j : ℕ) < 6) :
    (∀ env, OpRow (tableOp j) (tableAt w j).component env) ∧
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
