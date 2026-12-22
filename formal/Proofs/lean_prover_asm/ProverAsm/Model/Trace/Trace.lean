module

public import ProverAsm.Model.Trace.Rows

/-!
# The trace rows and the trace

The rest of `crates/prover/lean_vm_core/src/cpu/trace.rs`: the five row types a step records
(`Xrow`, `Srow`, `Drow`, `Jrow`, `Krow`: its `pc` and `fp`, the access counts it read as
exponents, how often its pc ran before it, and a `KECCAK`'s fill limbs), their `Row` instances
(the `row!` macro), the instruction tables (`Table`), the rows of a walk (`RowSet`, one `Rows` per
table, with `count` and `append`) and the assembled `Trace`.

`RowSet.WF rs` says that each of its buffers holds its rows (`Rows.Holds`). On it, `append` appends
each part's rows table by table, advanced by the part's offsets (`RowSet.toList_append`), and
`modifyCount` changes one count of one row (`RowSet.toList_modifyCount`).
-/

namespace ProverAsm.Model.Trace

@[expose] public section

/-! ## The rows -/

/-- `Xrow`: an `XOR` or `MUL` row, its three cells `fp + a`, `fp + b`, `fp + c` for the
instruction's offsets. -/
structure Xrow where
  pc : UInt32
  fp : UInt32
  ra : UInt32
  rb : UInt32
  rc : UInt32
  bytecodeRead : UInt32
  deriving Inhabited, DecidableEq

/-- `Srow`: a `SET` row. -/
structure Srow where
  pc : UInt32
  fp : UInt32
  r : UInt32
  bytecodeRead : UInt32
  deriving Inhabited, DecidableEq

/-- `Drow`: a `DEREF` row. -/
structure Drow where
  pc : UInt32
  fp : UInt32
  r1 : UInt32
  r2 : UInt32
  r3 : UInt32
  bytecodeRead : UInt32
  deriving Inhabited, DecidableEq

/-- `Jrow`: a `JUMP` row. -/
structure Jrow where
  pc : UInt32
  fp : UInt32
  rc : UInt32
  rd : UInt32
  rf : UInt32
  bytecodeRead : UInt32
  deriving Inhabited, DecidableEq

/-- `keccak::ROW_CELLS` (`verifier::layout::KECCAK_COUNTS`): a `KECCAK` row's access counts, the
seventeen cells it reads, then the thirteen it may write. -/
def rowCells : Nat := 30

/-- `Krow`: a `KECCAK` row, its access counts in flush order (zero for a cell it does not write),
the read limb that holds no lane (`fill`), and a placed write's `fill_b`, `part_b`, `part_a` and
`fill_a` (`placed`, zero without one). -/
structure Krow where
  pc : UInt32
  fp : UInt32
  r : Vector UInt32 rowCells
  bytecodeRead : UInt32
  fill : UInt64
  placed : Vector UInt64 4
  deriving Inhabited, DecidableEq

/-! ## `Row` (the `row!` macro)

A count position past a row's counts is a panic in the Rust (`nth(i).unwrap()`, an index out of
bounds); here it reads `0` and sets nothing. -/

instance : Row Xrow where
  pc r := r.pc
  bytecodeRead r := r.bytecodeRead
  setBytecodeRead r v := { r with bytecodeRead := v }
  count r i := match i with
    | 0 => r.ra
    | 1 => r.rb
    | 2 => r.rc
    | _ => 0
  setCount r i v := match i with
    | 0 => { r with ra := v }
    | 1 => { r with rb := v }
    | 2 => { r with rc := v }
    | _ => r

instance : Row Srow where
  pc r := r.pc
  bytecodeRead r := r.bytecodeRead
  setBytecodeRead r v := { r with bytecodeRead := v }
  count r _ := r.r
  setCount r _ v := { r with r := v }

instance : Row Drow where
  pc r := r.pc
  bytecodeRead r := r.bytecodeRead
  setBytecodeRead r v := { r with bytecodeRead := v }
  count r i := match i with
    | 0 => r.r1
    | 1 => r.r2
    | 2 => r.r3
    | _ => 0
  setCount r i v := match i with
    | 0 => { r with r1 := v }
    | 1 => { r with r2 := v }
    | 2 => { r with r3 := v }
    | _ => r

instance : Row Jrow where
  pc r := r.pc
  bytecodeRead r := r.bytecodeRead
  setBytecodeRead r v := { r with bytecodeRead := v }
  count r i := match i with
    | 0 => r.rc
    | 1 => r.rd
    | 2 => r.rf
    | _ => 0
  setCount r i v := match i with
    | 0 => { r with rc := v }
    | 1 => { r with rd := v }
    | 2 => { r with rf := v }
    | _ => r

instance : Row Krow where
  pc r := r.pc
  bytecodeRead r := r.bytecodeRead
  setBytecodeRead r v := { r with bytecodeRead := v }
  count r i := r.r[i]?.getD 0
  setCount r i v := if h : i < rowCells then { r with r := r.r.set i v h } else r

/-! ## The tables and the rows of a walk -/

/-- `Table`: an instruction table. -/
inductive Table where
  | xor
  | mul
  | set
  | deref
  | jump
  | keccak
  deriving DecidableEq

/-- Count `i` of a row changed by `f`. -/
def Row.modifyCount {α : Type} [Row α] (i : Nat) (f : UInt32 → UInt32) (r : α) : α :=
  Row.setCount r i (f (Row.count r i))

/-- `RowSet`: the rows a walk emits, one `Rows` per instruction table. -/
structure RowSet where
  xor : Rows Xrow
  mul : Rows Xrow
  set : Rows Srow
  deref : Rows Drow
  jump : Rows Jrow
  keccak : Rows Krow

namespace RowSet

/-- `RowSet::new`. -/
def new : RowSet := ⟨.new, .new, .new, .new, .new, .new⟩

/-- `*count(table, row, i)` read. -/
def count (rs : RowSet) (table : Table) (row i : Nat) : UInt32 :=
  match table with
  | .xor => Row.count (rs.xor.get row) i
  | .mul => Row.count (rs.mul.get row) i
  | .set => Row.count (rs.set.get row) i
  | .deref => Row.count (rs.deref.get row) i
  | .jump => Row.count (rs.jump.get row) i
  | .keccak => Row.count (rs.keccak.get row) i

/-- `*count(table, row, i)` changed by `f` (`segments.rs`'s `+= delta`). -/
def modifyCount (rs : RowSet) (table : Table) (row i : Nat) (f : UInt32 → UInt32) : RowSet :=
  match table with
  | .xor => { rs with xor := rs.xor.modify row (Row.modifyCount i f) }
  | .mul => { rs with mul := rs.mul.modify row (Row.modifyCount i f) }
  | .set => { rs with set := rs.set.modify row (Row.modifyCount i f) }
  | .deref => { rs with deref := rs.deref.modify row (Row.modifyCount i f) }
  | .jump => { rs with jump := rs.jump.modify row (Row.modifyCount i f) }
  | .keccak => { rs with keccak := rs.keccak.modify row (Row.modifyCount i f) }

/-- `RowSet::append`: `parts` appended table by table, each row's `bytecode_read` advanced by its
part's offset at its pc. -/
def append (rs : RowSet) (parts : List (RowSet × Array UInt32)) : RowSet where
  xor := rs.xor.append parts (·.xor)
  mul := rs.mul.append parts (·.mul)
  set := rs.set.append parts (·.set)
  deref := rs.deref.append parts (·.deref)
  jump := rs.jump.append parts (·.jump)
  keccak := rs.keccak.append parts (·.keccak)

end RowSet

/-- `Trace`: the rows of a run by table, the per-pc execution counts (as exponents) and one past
the highest access count. -/
structure Trace where
  xor : Rows Xrow
  mul : Rows Xrow
  set : Rows Srow
  deref : Rows Drow
  jump : Rows Jrow
  keccak : Rows Krow
  bytecodeCount : Array UInt32
  counts : Nat

/-- `Trace::new`. -/
def Trace.new (rows : RowSet) (bytecodeCount : Array UInt32) (counts : Nat) : Trace :=
  let ⟨xor, mul, set, deref, jump, keccak⟩ := rows
  ⟨xor, mul, set, deref, jump, keccak, bytecodeCount, counts⟩

/-- `Trace::row_counts`: the rows per instruction table. -/
def Trace.rowCounts (t : Trace) : List Nat :=
  [t.xor.len, t.mul.len, t.set.len, t.deref.len, t.jump.len, t.keccak.len]

/-! ## The view -/

namespace RowSet

/-- Each buffer holds its rows. -/
structure WF (rs : RowSet) : Prop where
  xor : rs.xor.Holds rs.xor.toList
  mul : rs.mul.Holds rs.mul.toList
  set : rs.set.Holds rs.set.toList
  deref : rs.deref.Holds rs.deref.toList
  jump : rs.jump.Holds rs.jump.toList
  keccak : rs.keccak.Holds rs.keccak.toList

theorem wf_new : new.WF := by
  have h {α : Type} : (Rows.new : Rows α).Holds (Rows.new : Rows α).toList := by
    rw [(Rows.holds_new).toList_eq]; exact Rows.holds_new
  exact ⟨h, h, h, h, h, h⟩

theorem toList_new_xor : new.xor.toList = [] := rfl
theorem toList_new_mul : new.mul.toList = [] := rfl
theorem toList_new_set : new.set.toList = [] := rfl
theorem toList_new_deref : new.deref.toList = [] := rfl
theorem toList_new_jump : new.jump.toList = [] := rfl
theorem toList_new_keccak : new.keccak.toList = [] := rfl

private theorem holds_append {α : Type} [Row α] [Inhabited α] {r : Rows α}
    (h : r.Holds r.toList) (parts : List (RowSet × Array UInt32)) (rows : RowSet → Rows α) :
    (r.append parts rows).Holds (r.append parts rows).toList ∧
      (r.append parts rows).toList = r.toList ++ Rows.appended parts rows := by
  have h' := h.append parts rows
  exact ⟨by rw [h'.toList_eq]; exact h', h'.toList_eq⟩

/-- `append` keeps each buffer holding its rows. -/
theorem WF.append {rs : RowSet} (h : rs.WF) (parts : List (RowSet × Array UInt32)) :
    (rs.append parts).WF :=
  ⟨(holds_append h.xor parts _).1, (holds_append h.mul parts _).1,
    (holds_append h.set parts _).1, (holds_append h.deref parts _).1,
    (holds_append h.jump parts _).1, (holds_append h.keccak parts _).1⟩

/-- **`append`'s rows**: each table's rows, then each part's, in order, advanced by the part's
offsets. -/
theorem toList_append {rs : RowSet} (h : rs.WF) (parts : List (RowSet × Array UInt32)) :
    (rs.append parts).xor.toList = rs.xor.toList ++ Rows.appended parts (·.xor) ∧
    (rs.append parts).mul.toList = rs.mul.toList ++ Rows.appended parts (·.mul) ∧
    (rs.append parts).set.toList = rs.set.toList ++ Rows.appended parts (·.set) ∧
    (rs.append parts).deref.toList = rs.deref.toList ++ Rows.appended parts (·.deref) ∧
    (rs.append parts).jump.toList = rs.jump.toList ++ Rows.appended parts (·.jump) ∧
    (rs.append parts).keccak.toList = rs.keccak.toList ++ Rows.appended parts (·.keccak) :=
  ⟨(holds_append h.xor parts _).2, (holds_append h.mul parts _).2,
    (holds_append h.set parts _).2, (holds_append h.deref parts _).2,
    (holds_append h.jump parts _).2, (holds_append h.keccak parts _).2⟩

private theorem holds_modify {α : Type} {r : Rows α} (h : r.Holds r.toList) (i : Nat)
    (f : α → α) :
    (r.modify i f).Holds (r.modify i f).toList ∧ (r.modify i f).toList = r.toList.modify i f := by
  have h' := h.modify i f
  exact ⟨by rw [h'.toList_eq]; exact h', h'.toList_eq⟩

/-- `modifyCount` keeps each buffer holding its rows. -/
theorem WF.modifyCount {rs : RowSet} (h : rs.WF) (table : Table) (row i : Nat)
    (f : UInt32 → UInt32) : (rs.modifyCount table row i f).WF := by
  cases table <;> simp only [RowSet.modifyCount]
  · exact { h with xor := (holds_modify h.xor _ _).1 }
  · exact { h with mul := (holds_modify h.mul _ _).1 }
  · exact { h with set := (holds_modify h.set _ _).1 }
  · exact { h with deref := (holds_modify h.deref _ _).1 }
  · exact { h with jump := (holds_modify h.jump _ _).1 }
  · exact { h with keccak := (holds_modify h.keccak _ _).1 }

/-- `modifyCount` on a table changes count `i` of its row `row`. -/
theorem toList_modifyCount {rs : RowSet} (h : rs.WF) (row i : Nat) (f : UInt32 → UInt32) :
    (rs.modifyCount .xor row i f).xor.toList = rs.xor.toList.modify row (Row.modifyCount i f) ∧
    (rs.modifyCount .mul row i f).mul.toList = rs.mul.toList.modify row (Row.modifyCount i f) ∧
    (rs.modifyCount .set row i f).set.toList = rs.set.toList.modify row (Row.modifyCount i f) ∧
    (rs.modifyCount .deref row i f).deref.toList =
      rs.deref.toList.modify row (Row.modifyCount i f) ∧
    (rs.modifyCount .jump row i f).jump.toList = rs.jump.toList.modify row (Row.modifyCount i f) ∧
    (rs.modifyCount .keccak row i f).keccak.toList =
      rs.keccak.toList.modify row (Row.modifyCount i f) :=
  ⟨(holds_modify h.xor _ _).2, (holds_modify h.mul _ _).2, (holds_modify h.set _ _).2,
    (holds_modify h.deref _ _).2, (holds_modify h.jump _ _).2, (holds_modify h.keccak _ _).2⟩

/-- `count` reads count `i` of row `row` of its table. -/
theorem count_eq {rs : RowSet} (h : rs.WF) (row i : Nat) :
    (∀ hr : row < rs.xor.toList.length, rs.count .xor row i = Row.count rs.xor.toList[row] i) ∧
    (∀ hr : row < rs.mul.toList.length, rs.count .mul row i = Row.count rs.mul.toList[row] i) ∧
    (∀ hr : row < rs.set.toList.length, rs.count .set row i = Row.count rs.set.toList[row] i) ∧
    (∀ hr : row < rs.deref.toList.length,
      rs.count .deref row i = Row.count rs.deref.toList[row] i) ∧
    (∀ hr : row < rs.jump.toList.length,
      rs.count .jump row i = Row.count rs.jump.toList[row] i) ∧
    (∀ hr : row < rs.keccak.toList.length,
      rs.count .keccak row i = Row.count rs.keccak.toList[row] i) :=
  ⟨fun hr ↦ by simp only [count, h.xor.get hr], fun hr ↦ by simp only [count, h.mul.get hr],
    fun hr ↦ by simp only [count, h.set.get hr], fun hr ↦ by simp only [count, h.deref.get hr],
    fun hr ↦ by simp only [count, h.jump.get hr], fun hr ↦ by simp only [count, h.keccak.get hr]⟩

end RowSet

theorem Trace.rowCounts_new {rows : RowSet} (h : rows.WF) (bc : Array UInt32) (counts : Nat) :
    (Trace.new rows bc counts).rowCounts =
      [rows.xor.toList.length, rows.mul.toList.length, rows.set.toList.length,
        rows.deref.toList.length, rows.jump.toList.length, rows.keccak.toList.length] := by
  simp only [Trace.new, Trace.rowCounts, h.xor.len_eq, h.mul.len_eq, h.set.len_eq,
    h.deref.len_eq, h.jump.len_eq, h.keccak.len_eq]

end

end ProverAsm.Model.Trace
