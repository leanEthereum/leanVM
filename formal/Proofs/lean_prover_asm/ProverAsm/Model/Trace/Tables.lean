module

public import ProverAsm.Model.Trace.Entries
public import ProverAsm.Model.Witness.Tables.Equiv

/-!
# The recorded trace is the instruction tables' trace

The instruction tables' model (`ProverAsm.Model.Witness.Tables`) reads the trace as flat arrays of
rows with `Nat` fields (`Tables.Trace`); the trace here holds `u32` fields in chunked buffers.
`RowSet.toTables` is the one read as the other: each buffer's rows in order (`Rows::get`, by
`Holds.get`: `toTables_xor_getElem` and the like), each field's value as a `Nat`.

`tableRel_of_records`: where the recorded rows record the run's entries (`RowSet.Records`, from
`record_entries`), the fill's context reads this trace and its decoded program at each pc of the
program is the program's instruction there, each table's rows are related to its entries as the
tables' fill needs (`TableRel`, at `TableKind.index`), given `q_keccak`'s input lanes for the
`KECCAK` table (which the walk's `keccak_steps` give, not the trace).
-/

namespace ProverAsm.Model.Trace

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction LeanVM.Prover
open LeanVM.Protocol.Verifier
open ProverAsm.Model.Witness.Tables (Entry FillCtx TableKind TableRel RowRel KeccakRel
  keccakParts Op)

@[expose] public section

/-! ## The flat view -/

/-- An `Xrow` as the tables read it. -/
def Xrow.toTables (r : Xrow) : Witness.Tables.Xrow :=
  ⟨r.pc.toNat, r.fp.toNat, r.ra.toNat, r.rb.toNat, r.rc.toNat, r.bytecodeRead.toNat⟩

/-- An `Srow` as the tables read it. -/
def Srow.toTables (r : Srow) : Witness.Tables.Srow :=
  ⟨r.pc.toNat, r.fp.toNat, r.r.toNat, r.bytecodeRead.toNat⟩

/-- A `Drow` as the tables read it. -/
def Drow.toTables (r : Drow) : Witness.Tables.Drow :=
  ⟨r.pc.toNat, r.fp.toNat, r.r1.toNat, r.r2.toNat, r.r3.toNat, r.bytecodeRead.toNat⟩

/-- A `Jrow` as the tables read it. -/
def Jrow.toTables (r : Jrow) : Witness.Tables.Jrow :=
  ⟨r.pc.toNat, r.fp.toNat, r.rc.toNat, r.rd.toNat, r.rf.toNat, r.bytecodeRead.toNat⟩

/-- A `Krow` as the tables read it. -/
def Krow.toTables (r : Krow) : Witness.Tables.Krow :=
  ⟨r.pc.toNat, r.fp.toNat, r.r.toArray.map UInt32.toNat, r.bytecodeRead.toNat, r.fill,
    r.placed.toArray⟩

/-- The recorded rows as the tables read them: each table's rows in order. -/
def RowSet.toTables (rs : RowSet) : Witness.Tables.Trace :=
  ⟨(rs.xor.toList.map Xrow.toTables).toArray, (rs.mul.toList.map Xrow.toTables).toArray,
    (rs.set.toList.map Srow.toTables).toArray, (rs.deref.toList.map Drow.toTables).toArray,
    (rs.jump.toList.map Jrow.toTables).toArray, (rs.keccak.toList.map Krow.toTables).toArray⟩

private theorem getElem_toArray_map {α β : Type} [Inhabited α] {r : Rows α} (h : r.Holds r.toList)
    (f : α → β) {x : Nat} (hx : x < (r.toList.map f).toArray.size) :
    (r.toList.map f).toArray[x] = f (r.get x) := by
  simp only [List.size_toArray, List.length_map] at hx
  simp [h.get hx]

/-- Row `x` of the flat view is `Rows::get x` of its buffer. -/
theorem toTables_getElem {rs : RowSet} (h : rs.WF) (x : Nat) :
    (∀ hx, rs.toTables.xor[x]'hx = (rs.xor.get x).toTables) ∧
    (∀ hx, rs.toTables.mul[x]'hx = (rs.mul.get x).toTables) ∧
    (∀ hx, rs.toTables.set[x]'hx = (rs.set.get x).toTables) ∧
    (∀ hx, rs.toTables.deref[x]'hx = (rs.deref.get x).toTables) ∧
    (∀ hx, rs.toTables.jump[x]'hx = (rs.jump.get x).toTables) ∧
    (∀ hx, rs.toTables.keccak[x]'hx = (rs.keccak.get x).toTables) :=
  ⟨fun hx ↦ getElem_toArray_map h.xor _ hx, fun hx ↦ getElem_toArray_map h.mul _ hx,
    fun hx ↦ getElem_toArray_map h.set _ hx, fun hx ↦ getElem_toArray_map h.deref _ hx,
    fun hx ↦ getElem_toArray_map h.jump _ hx, fun hx ↦ getElem_toArray_map h.keccak _ hx⟩

/-! ## The relation -/

/-- Lists related pointwise have one length and related entries. -/
theorem forall₂_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {l : List α} {m : List β}, List.Forall₂ R l m →
      l.length = m.length ∧ ∀ x (h₁ : x < l.length) (h₂ : x < m.length), R l[x] m[x]
  | _, _, .nil => ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | _, _, .cons hab h => by
    obtain ⟨hl, hx⟩ := forall₂_getElem h
    refine ⟨by simp [hl], fun x h₁ h₂ ↦ ?_⟩
    cases x with
    | zero => exact hab
    | succ x => exact hx x (by simpa using h₁) (by simpa using h₂)

/-- Arrays from lists related pointwise, row by row through `f`. -/
theorem forall₂_array {α β γ : Type} {R : α → γ → Prop} {S : β → γ → Prop} (f : α → β)
    (hf : ∀ a c, R a c → S (f a) c) {l : List α} {es : Array γ}
    (h : List.Forall₂ R l es.toList) :
    (l.map f).toArray.size = es.size ∧ ∀ x (h₁ : x < (l.map f).toArray.size) (h₂ : x < es.size),
      S (l.map f).toArray[x] es[x] := by
  obtain ⟨hl, hx⟩ := forall₂_getElem h
  refine ⟨by simpa using hl, fun x h₁ h₂ ↦ ?_⟩
  simp only [List.size_toArray, List.length_map] at h₁
  simp only [List.getElem_toArray, List.getElem_map]
  have := hx x h₁ (by simpa using h₂)
  simp only [Array.getElem_toList] at this
  exact hf _ _ this

/-- A recorded row's relation is the tables' `RowRel`, its fields as `Nat`s, where the decoded
program at each pc of the program is the program's instruction there. -/
theorem rowRel_of {ctx : FillCtx} {κ : Nat} {prog : LeanIsaProgram}
    (hcode : ∀ n < 2 ^ prog.logSize, (ctx.prog.getD n default).toIns = insAt prog n)
    {pc fp br : UInt32} {cs : List UInt32} {e : Entry}
    (h : RecordsEntry κ prog ctx.prog pc fp br cs e) :
    RowRel ctx κ pc.toNat fp.toNat br.toNat (cs.map UInt32.toNat) e where
  pc := h.pc
  fp := h.fp
  ins := (hcode _ h.pcLt).trans h.ins
  bc := h.bc
  counts j hj := by simpa using h.counts j (by simpa using hj)
  inMem := h.inMem

/-- `rowIn`'s fills of a step are `keccakParts`'s. -/
theorem stepFills_eq_keccakParts (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (fp : K) (ins : LeanIsaInstruction) :
    stepFills memIdx img fp ins = (keccakParts memIdx img fp ins).2 := by
  cases ins <;> rfl

theorem rowCells_eq_keccakCounts : rowCells = keccakCounts := rfl

/-- A recorded `KECCAK` row's relation is the tables' `KeccakRel`. -/
theorem keccakRel_of {ctx : FillCtx} {κ : Nat} {img : MemoryImage κ} {prog : LeanIsaProgram}
    (hcode : ∀ n < 2 ^ prog.logSize, (ctx.prog.getD n default).toIns = insAt prog n)
    {r : Krow} {e : Entry}
    (h : RecordsEntry κ prog ctx.prog r.pc r.fp r.bytecodeRead r.r.toList e)
    (hf : r.fills = stepFills (powIndex κ) img e.step.fp e.step.ins) :
    KeccakRel ctx κ img r.toTables e := by
  rw [stepFills_eq_keccakParts] at hf
  have hr := rowRel_of hcode h
  have hl : r.toTables.r.toList = r.r.toList.map UInt32.toNat := by
    simp only [Krow.toTables, Array.toList_map]; rfl
  have e0 : r.fill = (keccakParts (powIndex κ) img e.step.fp e.step.ins).2.1.lane :=
    congrArg (fun p : K × K × K × K × K ↦ p.1.lane) hf
  have ep : ∀ (F : K × K × K × K × K → K), F r.fills =
      F (keccakParts (powIndex κ) img e.step.fp e.step.ins).2 := fun F ↦ congrArg F hf
  refine ⟨by rw [hl]; exact hr, by simp [Krow.toTables, rowCells_eq_keccakCounts], e0, ?_⟩
  apply Array.ext (by simp [Krow.toTables])
  intro j hj _
  simp only [Krow.toTables, Vector.size_toArray] at hj ⊢
  rcases j with _ | _ | _ | _ | j
  · exact congrArg K.lane (ep fun p ↦ p.2.1)
  · exact congrArg K.lane (ep fun p ↦ p.2.2.1)
  · exact congrArg K.lane (ep fun p ↦ p.2.2.2.1)
  · exact congrArg K.lane (ep fun p ↦ p.2.2.2.2)
  · omega

/-- **The recorded trace is the tables' trace.** Where the recorded rows record the entries'
tables `tabs` (`RowSet.Records`, at the memory's index), the fill's context reads the recorded
rows (`RowSet.toTables`), and its decoded program at each pc of the program is the program's
instruction, each table's rows are related to its entries as the fill needs (`TableRel`), given
for the `KECCAK` table its input lanes in `q_keccak` (`hkin`). -/
theorem tableRel_of_records {ctx : FillCtx} {κ : Nat} {img : MemoryImage κ}
    {prog : LeanIsaProgram} {rs : RowSet} {tabs : Array (Array Entry)}
    (hrec : rs.Records (powIndex κ) img prog ctx.prog tabs) (htr : ctx.trace = rs.toTables)
    (hcode : ∀ n < 2 ^ prog.logSize, (ctx.prog.getD n default).toIns = insAt prog n)
    (hkin : ∀ x (hx : x < (tabs.getD 5 #[]).size) (l : Fin 25),
      ctx.keccakInputs.getD (l.val * ctx.height + x) 0 =
        K.ofLane (Keccak.lane (keccakParts (powIndex κ) img (tabs.getD 5 #[])[x].step.fp
          (tabs.getD 5 #[])[x].step.ins).1 l))
    (t : TableKind) : TableRel ctx κ img t (tabs.getD t.index #[]) := by
  obtain ⟨hx, hmu, hse, hde, hju, hke⟩ := hrec
  cases t with
  | arith isXor =>
    cases isXor
    · obtain ⟨h1, h2⟩ := forall₂_array Xrow.toTables
        (S := fun (r : Witness.Tables.Xrow) e ↦ RowRel ctx κ r.pc r.fp r.bytecodeRead [r.ra, r.rb, r.rc] e)
        (fun r e h ↦ rowRel_of hcode h) hmu
      exact ⟨by rw [htr]; exact h1, fun x hx₁ hx₂ ↦ by
        simp only [htr] at hx₁ ⊢; exact h2 x hx₁ hx₂⟩
    · obtain ⟨h1, h2⟩ := forall₂_array Xrow.toTables
        (S := fun (r : Witness.Tables.Xrow) e ↦ RowRel ctx κ r.pc r.fp r.bytecodeRead [r.ra, r.rb, r.rc] e)
        (fun r e h ↦ rowRel_of hcode h) hx
      exact ⟨by rw [htr]; exact h1, fun x hx₁ hx₂ ↦ by
        simp only [htr] at hx₁ ⊢; exact h2 x hx₁ hx₂⟩
  | set =>
    obtain ⟨h1, h2⟩ := forall₂_array Srow.toTables
      (S := fun (r : Witness.Tables.Srow) e ↦ RowRel ctx κ r.pc r.fp r.bytecodeRead [r.r] e)
      (fun r e h ↦ rowRel_of hcode h) hse
    exact ⟨by rw [htr]; exact h1, fun x hx₁ hx₂ ↦ by
      simp only [htr] at hx₁ ⊢; exact h2 x hx₁ hx₂⟩
  | deref =>
    obtain ⟨h1, h2⟩ := forall₂_array Drow.toTables
      (S := fun (r : Witness.Tables.Drow) e ↦ RowRel ctx κ r.pc r.fp r.bytecodeRead [r.r1, r.r2, r.r3] e)
      (fun r e h ↦ rowRel_of hcode h) hde
    exact ⟨by rw [htr]; exact h1, fun x hx₁ hx₂ ↦ by
      simp only [htr] at hx₁ ⊢; exact h2 x hx₁ hx₂⟩
  | jump =>
    obtain ⟨h1, h2⟩ := forall₂_array Jrow.toTables
      (S := fun (r : Witness.Tables.Jrow) e ↦ RowRel ctx κ r.pc r.fp r.bytecodeRead [r.rc, r.rd, r.rf] e)
      (fun r e h ↦ rowRel_of hcode h) hju
    exact ⟨by rw [htr]; exact h1, fun x hx₁ hx₂ ↦ by
      simp only [htr] at hx₁ ⊢; exact h2 x hx₁ hx₂⟩
  | keccak =>
    obtain ⟨h1, h2⟩ := forall₂_array Krow.toTables
      (S := fun r e ↦ KeccakRel ctx κ img r e) (fun r e h ↦ keccakRel_of hcode h.1 h.2) hke
    exact ⟨by rw [htr]; exact h1, fun x hx₁ hx₂ ↦ by
      simp only [htr] at hx₁ ⊢; exact ⟨h2 x hx₁ hx₂, hkin x hx₂⟩⟩

end

end ProverAsm.Model.Trace
