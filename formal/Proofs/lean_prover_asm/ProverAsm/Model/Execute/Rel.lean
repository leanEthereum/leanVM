module

public import ProverAsm.Model.Execute.Dlog
public import ProverAsm.Model.Execute.SpecMem
public import Mathlib.Logic.Relation
import Mathlib.Tactic.SplitIfs

/-!
# The executor's model against the statement: the relation

The model of `execute.rs` (`ProverAsm.Model.Execute.Model`) and the statement's executor
(`LeanVM.Prover.Exec`, `formal/Spec/Prover/Execute.lean`) keep their state differently:

* a cell: the Rust's word and write state (`Cell`), the statement's `Exec.Cell` (free, a literal,
  or a link class whose value is shared). `MemRel` relates them: a written cell holds the
  statement's value, a cell in a class without a value is `linked` and holds zero, a free cell is
  `unwritten` and holds zero;
* the links: the Rust's adjacency lists (`Mem.links`), the statement's classes. `MemRel` asks that
  a link joins two cells of one class without a value, and that two cells of such a class are
  joined by a path of links, so that the Rust's `spread` writes exactly the class;
* the streams: the Rust's streams by index (`Plan`), the statement's cursors by name;
* the g-power tables: both give `dlogBelow` (`LawfulGPowTable`, `Dlog.log_fst`).

An instruction's read of an unwritten cell fails in the statement, and in the Rust reads zero and
records the cell (`unwrittenReads`): `Sim` relates a step of each, the Rust's either related, or
failed, or past such a read, which no later step undoes (`Mem.unwrittenReads` only grows).

The statement's memory facts that every arm uses are stated once (`MemFacts`); the arms take them
as a hypothesis, and `ProverAsm.Model.Execute.Mem` proves them.
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-! ## Results -/

/-- A Rust result against a statement result: the statement's success is the Rust's, related by
`R`; the statement's failure is the Rust's, or a Rust success in a `bad` state (one past an
unwritten read). -/
def Sim {ε ε' α β : Type} (bad : α → Prop) (R : α → β → Prop) (re : Except ε α)
    (se : Except ε' β) : Prop :=
  match se with
  | .ok s' => ∃ x, re = .ok x ∧ R x s'
  | .error _ => (∃ e, re = .error e) ∨ ∃ x, re = .ok x ∧ bad x

/-! ## The memory -/

/-- The statement's write state of cell `c`. -/
def sstate (sm : Exec.Mem) (c : Nat) : CellState :=
  match sm.get c with
  | some _ => .written
  | none => if (sm.clsOf c).isSome then .linked else .unwritten

variable {T : Type}

/-- The Rust's memory against the statement's. -/
structure MemRel (rm : Mem T) (sm : Exec.Mem) : Prop where
  used : rm.used = sm.used
  pages : rm.used ≤ rm.pages * page
  wf : SpecMem.WF sm
  state : ∀ c, (rm.cells c).state = sstate sm c
  word : ∀ c, (rm.cells c).word = sm.peek c
  above : ∀ c, sm.used ≤ c → sm.get c = none ∧ sm.clsOf c = none
  links : ∀ x y, y ∈ rm.links x → sm.Pending x ∧ sm.clsOf y = sm.clsOf x
  conn : ∀ x y k, sm.clsOf x = some k → sm.clsOf y = some k → (sm.vals[k]?).join = none →
    Relation.ReflTransGen (fun a b ↦ b ∈ rm.links a) x y
  reads : rm.unwrittenReads = #[]

/-- A Rust state past an instruction's read of an unwritten cell. -/
def Mem.Bad (rm : Mem T) : Prop := rm.unwrittenReads ≠ #[]

/-- The statement's cell-mode `DEREF` (`Exec.runOp`'s `.cell` arm). -/
def specDerefCell (m : Exec.Mem) (a2 a3 : Nat) : Except Exec.Fault Exec.Mem :=
  if m.written a2 then m.put a3 (m.peek a2)
  else if m.written a3 then m.put a2 (m.peek a3)
  else pure (m.link a2 a3)

/-- The facts on the memory every arm uses: the Rust's operations are the statement's, under
`MemRel`, and keep its g-power table. -/
structure MemFacts (T : Type) : Prop where
  word : ∀ {rm : Mem T} {sm c}, MemRel rm sm → rm.word c = sm.peek c
  isWritten : ∀ {rm : Mem T} {sm c}, MemRel rm sm → rm.isWritten c = sm.written c
  ensure : ∀ {rm : Mem T} {sm c}, MemRel rm sm → MemRel (rm.ensure c) (sm.ensure c)
  put : ∀ {rm : Mem T} {sm c v}, MemRel rm sm →
    Sim (fun _ ↦ False) (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g) (rm.put c v) (sm.put c v)
  read : ∀ {rm : Mem T} {sm c}, MemRel rm sm → (rm.read c).2.2.g = rm.g ∧
    match sm.read c with
    | .ok v => (rm.read c).1 = v ∧ MemRel (rm.read c).2.2 (sm.ensure c)
    | .error _ => Mem.Bad (rm.read c).2.2
  bump : ∀ {rm : Mem T} {sm c}, MemRel rm sm → MemRel (rm.bump c).2 (sm.ensure c) ∧
    (rm.bump c).2.g = rm.g
  derefCell : ∀ {rm : Mem T} {sm a2 a3}, MemRel rm sm →
    Sim (fun _ ↦ False) (fun rm' sm' ↦ MemRel rm' sm' ∧ rm'.g = rm.g) (rm.derefCell a2 a3)
      (specDerefCell sm a2 a3)

/-! ## The g-power table -/

/-- `gLogBelow` keeps the memory but for the table. -/
theorem Mem.gLogBelow_snd [GPowTable T] (m : Mem T) (x : K) (bound : Nat) :
    (m.gLogBelow x bound).2 = { m with g := (GPowTable.logBelow m.g x bound).2 } := rfl

/-- `gLogBelow` finds the discrete logarithm below `bound`. -/
theorem Mem.gLogBelow_fst [GPowTable T] [LawfulGPowTable T] {m : Mem T} (hg : LawfulGPowTable.Inv m.g) {x : K}
    {bound : Nat} (hb : bound ≤ maxIndex) : (m.gLogBelow x bound).1 = dlogBelow x bound :=
  LawfulGPowTable.logBelow_fst hg hb

/-- The statement's `St.log` finds the discrete logarithm below `bound`. -/
theorem St.log_fst (hg : GInj) {s : Exec.St} (hD : Dlog.Good s.dl) {x : K} {bound : Nat}
    (hb : bound ≤ 2 ^ 30) : (s.log x bound).1 = dlogBelow x bound := by
  unfold Exec.St.log
  exact Dlog.log_fst hg hD hb

/-- `St.log` changes only the table, keeping it good. -/
theorem St.log_snd {s : Exec.St} {x : K} {bound : Nat} :
    (s.log x bound).2 = { s with dl := (s.dl.log x bound).2 } := rfl

/-! ## The program and the run -/

/-- A Rust instruction against the statement's decoded one: the same offsets; a `KECCAK`'s read
cells `offsets[o] + step` (`cellParts`), its output run's offset the same. -/
inductive OpRel : Op → Exec.Op → Prop
  | xor (a b c : Nat) : OpRel (.xor a b c) (.xor a b c)
  | mul (a b c : Nat) : OpRel (.mul a b c) (.mul a b c)
  | set (o : Nat) (k : E) : OpRel (.set o k) (.set o k)
  | deref (o1 o2 o3 : Nat) (mode : DerefMode) : OpRel (.deref o1 o2 o3 mode) (.deref o1 o2 o3 mode)
  | jump (c d f : Nat) : OpRel (.jump c d f) (.jump c d f)
  | keccak (mo : Vector Nat 4) (tail b8 cap out : Nat) (x : Vector Nat 2) (flags : KeccakFlags)
      (ins : Array Nat) :
      ins.toList = (List.range 17).map (fun c ↦
        let (o, s) := cellParts (keccakOffsets mo tail b8 cap out x) c; o + s) →
      OpRel (.keccak mo tail b8 cap out x flags) (.keccak ins out flags)

/-- A Rust hint against the statement's: the same fields; a witness hint's stream `sid` is named
`names[sid]`, the hint's name. `print` has no statement counterpart. -/
inductive HintRel (names : Array String) : RHint → Nat → Exec.Hint → Prop
  | frameAddress (o sid : Nat) : HintRel names (.frameAddress o) sid (.frameAddress o)
  | allocFrames (ptr size stop : Nat) (si : K) (tail sid : Nat) :
      HintRel names (.allocFrames ptr size stop si tail) sid (.allocFrames ptr size stop si tail)
  | alloc (ptr size sid : Nat) : HintRel names (.alloc ptr size) sid (.alloc ptr size)
  | allocDyn (ptr size sid : Nat) : HintRel names (.allocDyn ptr size) sid (.allocDyn ptr size)
  | allocArm (ptr sel : Nat) (sizes : List Nat) (sid : Nat) :
      HintRel names (.allocArm ptr sel sizes) sid (.allocArm ptr sel sizes)
  | cellAddress (ptr cell sid : Nat) : HintRel names (.cellAddress ptr cell) sid (.cellAddress ptr cell)
  | witnessStack (n : String) (base len sid : Nat) : names[sid]? = some n →
      HintRel names (.witnessStack n base len) sid (.witnessStack n base len)
  | witnessHeap (n : String) (ptr lo len sid : Nat) : names[sid]? = some n →
      HintRel names (.witnessHeap n ptr lo len) sid (.witnessHeap n ptr lo len)
  | log2Ceil (bits : Exec.BitsDest) (dst nbits floor sid : Nat) :
      HintRel names (.log2Ceil bits dst nbits floor) sid (.log2Ceil bits dst nbits floor)
  | bitDecompose (value : Nat) (bits : Exec.BitsDest) (nbits sid : Nat) :
      HintRel names (.bitDecompose value bits nbits) sid (.bitDecompose value bits nbits)
  | bitDecomposeExp (value : Nat) (bits : Exec.BitsDest) (nbits sid : Nat) :
      HintRel names (.bitDecomposeExp value bits nbits) sid (.bitDecomposeExp value bits nbits)
  | digitDecomposeExp (value : Nat) (dst : Exec.BitsDest) (nbits ndigits digitBits start : Nat)
      (startCell : Option Nat) (sid : Nat) :
      HintRel names (.digitDecomposeExp value dst nbits ndigits digitBits start startCell) sid
        (.digitDecomposeExp value dst nbits ndigits digitBits start startCell)
  | windowsExp (value : Nat) (dest : Exec.BitsDest) (pos start width count sid : Nat) :
      HintRel names (.windowsExp value dest pos start width count) sid
        (.windowsExp value dest pos start width count)
  | fieldLimbs (value base len sid : Nat) :
      HintRel names (.fieldLimbs value base len) sid (.fieldLimbs value base len)
  | inverse (value dst sid : Nat) : HintRel names (.inverse value dst) sid (.inverse value dst)

/-- The Rust's streams against the statement's cursors: stream `sid`, named `names[sid]`, holds
the statement's entries of that name and its cursor. -/
def StreamRel (names : Array String) (C : Exec.Ctx) (streams : Array Stream)
    (cursor : Std.HashMap String Nat) : Prop :=
  ∀ (sid : Nat) (n : String), names[sid]? = some n →
    streams[sid]? = some ({ entries := C.streams[n]?, next := cursor.getD n 0 } : Stream)

/-- The plan against the statement's tabulated program: the instructions, the hints at each
`pc`, the stream names distinct. -/
structure PlanRel (names : Array String) (plan : Plan) (C : Exec.Ctx) : Prop where
  size : plan.prog.size = C.ops.size
  ops : ∀ i (h : i < plan.prog.size), OpRel plan.prog[i] (C.ops[i]'(size ▸ h))
  hints : ∀ pc, pc < plan.prog.size →
    List.Forall₂ (fun (hs : RHint × Nat) h' ↦ HintRel names hs.1 hs.2 h') (plan.hintsAt pc)
      (C.hints[pc]?.getD [])
  names : names.toList.Nodup

/-- The Rust's state against the statement's: the memory, the tables, the registers, the streams,
and the bounds the g-power table's operations need. -/
structure StRel (names : Array String) (C : Exec.Ctx) (m : Mem T) (r : Run) (s : Exec.St) : Prop
    where
  mem : MemRel m s.mem
  dl : Dlog.Good s.dl
  pc : r.pc = s.pc
  fp : r.fp = s.fp
  nextFree : r.nextFree = s.nextFree
  steps : r.steps = s.steps
  streams : StreamRel names C r.streams s.cursor
  fpLt : s.fp < maxCells
  nextFreeLe : s.nextFree ≤ maxCells

/-- `StRel` with the Rust's g-power table good. -/
def StRelG [GPowTable T] [LawfulGPowTable T] (names : Array String) (C : Exec.Ctx) (m : Mem T) (r : Run)
    (s : Exec.St) : Prop :=
  StRel names C m r s ∧ LawfulGPowTable.Inv m.g

/-! ## The Rust's unwritten reads only grow -/

namespace Mem

variable {m m' : Mem T}

@[simp] theorem reads_ensure (c : Nat) : (m.ensure c).unwrittenReads = m.unwrittenReads := by
  unfold Mem.ensure Mem.grow Mem.reserve; split <;> rfl

@[simp] theorem reads_setCell (c : Nat) (x : Cell) :
    (m.setCell c x).unwrittenReads = m.unwrittenReads := rfl

@[simp] theorem reads_setLinks (c : Nat) (l : List Nat) :
    (m.setLinks c l).unwrittenReads = m.unwrittenReads := rfl

theorem reads_store {c : Nat} {v : E} {p : Bool × Mem T} (h : m.store c v = .ok p) :
    p.2.unwrittenReads = m.unwrittenReads := by
  simp only [Mem.store] at h
  split_ifs at h
  cases h
  simp

theorem reads_spreadTo {v : E} : ∀ {ps : List Nat} {a b : List Nat × Mem T},
    spreadTo v ps a = .ok b → b.2.unwrittenReads = a.2.unwrittenReads
  | [], a, b, h => by cases h; rfl
  | p :: ps, (todo, m), b, h => by
    simp only [spreadTo, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      rw [reads_spreadTo h, reads_store hq]

theorem reads_spreadLoop {v : E} : ∀ {n : Nat} {todo : List Nat} {m m' : Mem T},
    spreadLoop v n todo m = .ok m' → m'.unwrittenReads = m.unwrittenReads
  | 0, _, _, _, h => by cases h; rfl
  | _ + 1, [], _, _, h => by cases h; rfl
  | n + 1, c :: todo, m, m', h => by
    simp only [spreadLoop, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i q hq
      rw [reads_spreadLoop h, reads_spreadTo hq]; rfl

theorem reads_put {c : Nat} {v : E} (h : m.put c v = .ok m') :
    m'.unwrittenReads = m.unwrittenReads := by
  simp only [Mem.put, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · rw [reads_spreadLoop h, reads_store hq]
    · cases h; exact reads_store hq

/-- A read's recorded cells extend the ones before. -/
theorem reads_read (c : Nat) : ∃ l, (m.read c).2.2.unwrittenReads = m.unwrittenReads ++ l := by
  unfold Mem.read
  dsimp only
  split
  · exact ⟨#[], by simp⟩
  · exact ⟨#[c], by simp⟩

theorem reads_bump (c : Nat) : (m.bump c).2.unwrittenReads = m.unwrittenReads := by
  unfold Mem.bump; simp

theorem bad_read {c : Nat} (h : Bad m) : Bad (m.read c).2.2 := by
  obtain ⟨l, hl⟩ := reads_read (m := m) c
  unfold Bad at *; intro he
  rw [he] at hl
  have h2 := congrArg Array.size hl
  rw [Array.size_append, Array.size_empty] at h2
  exact h (Array.eq_empty_of_size_eq_zero (by omega))

theorem bad_put {c : Nat} {v : E} (h : Bad m) (hp : m.put c v = .ok m') : Bad m' := by
  unfold Bad at *; rw [reads_put hp]; exact h

theorem bad_bump {c : Nat} (h : Bad m) : Bad (m.bump c).2 := by
  unfold Bad at *; rw [reads_bump]; exact h

end Mem

end

end ProverAsm.Model.Execute
