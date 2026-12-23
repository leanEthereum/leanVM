module

public import ProverAsm.Model.Trace.Equiv
public import ProverAsm.Model.Witness.Tables.Entries

/-!
# The trace rows record the run's entries

The statement's pass over a run with its counters as exponents
(`ProverAsm.Model.Witness.Tables.entriesOf`: each step with its reads' counts and its bytecode
count, an `Entry`, on its opcode's table), as the instruction tables' fill reads the trace. `record_entries`: on steps that `Matches` the run, row `x` of each
recorded table records entry `x` of the run's table of that opcode (`RecordsEntry`): its `pc` and
`fp` the indices of the step's (`g^pc`, `g^fp`), the instruction at `pc` the step's, its bytecode
count and its counts the entry's exponents, and a `KECCAK` row's fills the statement's; and the
cells' and the slots' counters are the entries'.
-/

namespace ProverAsm.Model.Trace

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Prover (Step countReads addrsIn opTableIdx)
open ProverAsm.Model.Witness.Tables (countReadsN Entry Entries stepEntries entriesOf Op)

@[expose] public section

/-! ## A row records an entry -/

/-- A trace row records entry `e`: its `pc` and `fp` are the indices of the step's, the
instruction at `pc` is the step's, its bytecode count and its counts are the entry's exponents;
`pc` lies in the program and the cells the fill reads at `code[pc]`'s offsets in memory. -/
structure RecordsEntry (κ : Nat) (prog : LeanIsaProgram) (code : Array Op) (rpc rfp rbc : UInt32)
    (rcounts : List UInt32) (e : Entry) : Prop where
  pc : gAt rpc = e.step.pc
  fp : gAt rfp = e.step.fp
  ins : insAt prog rpc.toNat = e.step.ins
  bc : rbc.toNat = e.bc
  counts : ∀ j (hj : j < rcounts.length), rcounts[j].toNat = e.reads.getD j 0
  pcLt : rpc.toNat < 2 ^ prog.logSize
  inMem : ∀ o ∈ (code.getD rpc.toNat default).readOffsets, rfp.toNat + o < 2 ^ κ

/-- The recorded tables record the entries' tables `tabs`, row by row; a `KECCAK` row's fills the
statement's. -/
def RowSet.Records (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (code : Array Op) (rs : RowSet) (tabs : Array (Array Entry)) : Prop :=
  List.Forall₂ (fun (r : Xrow) e ↦ RecordsEntry κ prog code r.pc r.fp r.bytecodeRead [r.ra, r.rb, r.rc] e)
      rs.xor.toList (tabs.getD 0 #[]).toList ∧
  List.Forall₂ (fun (r : Xrow) e ↦ RecordsEntry κ prog code r.pc r.fp r.bytecodeRead [r.ra, r.rb, r.rc] e)
      rs.mul.toList (tabs.getD 1 #[]).toList ∧
  List.Forall₂ (fun (r : Srow) e ↦ RecordsEntry κ prog code r.pc r.fp r.bytecodeRead [r.r] e)
      rs.set.toList (tabs.getD 2 #[]).toList ∧
  List.Forall₂ (fun (r : Drow) e ↦ RecordsEntry κ prog code r.pc r.fp r.bytecodeRead [r.r1, r.r2, r.r3] e)
      rs.deref.toList (tabs.getD 3 #[]).toList ∧
  List.Forall₂ (fun (r : Jrow) e ↦ RecordsEntry κ prog code r.pc r.fp r.bytecodeRead [r.rc, r.rd, r.rf] e)
      rs.jump.toList (tabs.getD 4 #[]).toList ∧
  List.Forall₂ (fun (r : Krow) e ↦ RecordsEntry κ prog code r.pc r.fp r.bytecodeRead r.r.toList e ∧
      r.fills = stepFills memIdx img e.step.fp e.step.ins)
      rs.keccak.toList (tabs.getD 5 #[]).toList

/-! ## The proof -/

theorem forall₂_concat {α β : Type} {R : α → β → Prop} {l : List α} {m : List β}
    (h : List.Forall₂ R l m) {a : α} {b : β} (hab : R a b) :
    List.Forall₂ R (l ++ [a]) (m ++ [b]) := by
  induction h with
  | nil => exact .cons hab .nil
  | cons h _ ih => exact .cons h ih

theorem getD_modify_self {α : Type} (a : Array (Array α)) (k : Nat) (f : Array α → Array α)
    (hk : k < a.size) : (a.modify k f).getD k #[] = f (a.getD k #[]) := by
  simp [Array.getD_eq_getD_getElem?, hk, Array.getElem_modify]

theorem getD_modify_ne {α : Type} (a : Array (Array α)) {k t : Nat} (f : Array α → Array α)
    (hkt : k ≠ t) : (a.modify k f).getD t #[] = a.getD t #[] := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_modify, hkt]

theorem toNat_add_one {x : UInt32} (h : x.toNat + 1 < 2 ^ 32) : (x + 1).toNat = x.toNat + 1 := by
  rw [UInt32.toNat_add, UInt32.toNat_one]; exact Nat.mod_eq_of_lt h

theorem getD_map_toNat (xs : Array UInt32) (i : Nat) :
    (xs.map UInt32.toNat).getD i 0 = (xs.getD i 0).toNat := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases xs[i]? <;> simp

theorem modify_map_toNat (xs : Array UInt32) (i R : Nat) (hle : ∀ x ∈ xs, x.toNat ≤ R)
    (hR : R + 1 < 2 ^ 32) :
    (xs.map UInt32.toNat).modify i (· + 1) = (xs.modify i (· + 1)).map UInt32.toNat := by
  apply Array.ext (by simp)
  intro j h1 h2
  simp only [Array.getElem_modify, Array.getElem_map]
  split
  · rename_i hij
    subst hij
    exact (toNat_add_one (by have := hle _ (Array.getElem_mem (by simpa using h2)); omega)).symm
  · rfl

/-- The exponent counts of reads of the cells `cells` resolve to are `readCounts`'. -/
theorem countReadsN_eq (memIdx : Std.HashMap UInt64 Nat) (κ : Nat) :
    ∀ (addrs : List K) (cells : List Nat) (cs : Array Nat) (mc : Array UInt32) (R : Nat),
      addrs.map (fun a ↦ (gLogIn memIdx κ a).map Fin.val) = cells.map some →
      (∀ x ∈ mc, x.toNat ≤ R) → R + cells.length < 2 ^ 32 →
      countReadsN memIdx κ addrs cs (mc.map UInt32.toNat) =
        (cs ++ ((readCounts cells mc).1.map UInt32.toNat).toArray,
          (readCounts cells mc).2.map UInt32.toNat)
  | [], [], cs, mc, R, _, _, _ => by simp [countReadsN, readCounts]
  | [], _ :: _, _, _, _, h, _, _ => by simp at h
  | _ :: _, [], _, _, _, h, _, _ => by simp at h
  | a :: addrs, c :: cells, cs, mc, R, h, hle, hR => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨ha, hrest⟩ := h
    cases hi : gLogIn memIdx κ a with
    | none => rw [hi] at ha; simp at ha
    | some i =>
      rw [hi] at ha
      simp only [Option.map_some, Option.some.injEq] at ha
      simp only [List.length_cons] at hR
      have h1 := countReadsN_eq memIdx κ addrs cells (cs.push (mc.getD c 0).toNat)
        (mc.modify c (· + 1)) (R + 1) hrest (le_of_modify hle (by omega)) (by omega)
      simp only [countReadsN, hi, ha, getD_map_toNat, modify_map_toNat mc c R hle (by omega), h1,
        readCounts]
      simp

theorem readCounts_le (cells : List Nat) :
    ∀ (mc : Array UInt32) (R : Nat), (∀ x ∈ mc, x.toNat ≤ R) → R + cells.length < 2 ^ 32 →
      ∀ x ∈ (readCounts cells mc).2, x.toNat ≤ R + cells.length := by
  induction cells with
  | nil => intro mc R hle _; simpa [readCounts] using hle
  | cons c cells ih =>
    intro mc R hle hR
    simp only [List.length_cons] at hR ⊢
    have := ih (mc.modify c (· + 1)) (R + 1) (le_of_modify hle (by omega)) (by omega)
    simpa [readCounts, Nat.add_assoc, Nat.add_comm 1] using this

theorem getD_toArray_map_toNat (ks : List UInt32) (j : Nat) :
    (#[] ++ (ks.map UInt32.toNat).toArray).getD j 0 = (ks.getD j 0).toNat := by
  rw [Array.empty_append, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases ks[j]? <;> simp

/-- The trace's state records the entries, its counters below `R` and `S`. -/
structure AgreesE (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (code : Array Op) (s : Rec) (acc : Entries) (R S : Nat) : Prop where
  wf : s.rows.WF
  size : acc.tabs.size = 6
  tabs : s.rows.Records memIdx img prog code acc.tabs
  mem : acc.mem = s.memCount.map UInt32.toNat
  bc : acc.bc = s.bytecodeCount.map UInt32.toNat
  memLe : ∀ x ∈ s.memCount, x.toNat ≤ R
  bcLe : ∀ x ∈ s.bytecodeCount, x.toNat ≤ S

/-- One step keeps the record. -/
theorem AgreesE.step {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}
    {prog : LeanIsaProgram} {code : Array Op} {s : Rec} {acc : Entries} {R S : Nat}
    (h : AgreesE memIdx img prog code s acc R S) {st : Step} {e : Emit}
    (hm : Matches memIdx img prog code st e) (hR : R + e.cells.length < 2 ^ 32)
    (hS : S + 1 < 2 ^ 32) :
    AgreesE memIdx img prog code (s.step e) (stepEntries memIdx img acc st) (R + e.cells.length)
      (S + 1) := by
  obtain ⟨rows, bc, mc⟩ := s
  obtain ⟨tabs, mem, bcN⟩ := acc
  obtain ⟨hwf, hsize, ⟨hx, hmu, hse, hde, hju, hke⟩, hmem, hbc, hmemLe, hbcLe⟩ := h
  simp only at hsize hmem hbc hwf hmemLe hbcLe hx hmu hse hde hju hke
  subst hmem hbc
  have hcs := countReadsN_eq memIdx κ _ e.cells #[] mc R hm.cells hmemLe hR
  have hmc := readCounts_le e.cells mc R hmemLe hR
  generalize hp : readCounts e.cells mc = p at hcs hmc
  obtain ⟨ks, mc'⟩ := p
  have hbc' := modify_map_toNat bc e.pc.toNat S hbcLe hS
  have hbcLe' := le_of_modify (i := e.pc.toNat) hbcLe hS
  simp only [stepEntries, Rec.step, hcs, hp, hm.slot, hbc', getD_map_toNat]
  have hins := hm.ins
  have hfills := hm.fills
  rw [hins] at hfills ⊢
  -- the entry and the row of the step
  have hrec : ∀ c : List UInt32, (∀ j (hj : j < c.length), c[j] = ks.getD j 0) →
      RecordsEntry κ prog code e.pc e.fp (bc.getD e.pc.toNat 0) c
        ⟨st, #[] ++ (ks.map UInt32.toNat).toArray, (bc.getD e.pc.toNat 0).toNat⟩ :=
    fun c hc ↦ ⟨hm.pc.symm, hm.fp.symm, hm.insAt.trans hins.symm, rfl, fun j hj ↦ by
      rw [hc j hj, getD_toArray_map_toNat], hm.pcLt, hm.inMem⟩
  have h3 : ∀ j (hj : j < [ks.getD 0 0, ks.getD 1 0, ks.getD 2 0].length),
      [ks.getD 0 0, ks.getD 1 0, ks.getD 2 0][j] = ks.getD j 0 := fun j hj ↦ by
    simp only [List.length_cons, List.length_nil] at hj
    rcases j with _ | _ | _ | j <;> first | rfl | omega
  cases hie : e.ins with
  | xor oA oB oC =>
    obtain ⟨hw, hl⟩ := holds_push hwf.xor (⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0,
      bc.getD e.pc.toNat 0⟩ : Xrow)
    refine ⟨{ hwf with xor := hw }, by simpa using hsize, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp (disch := simp [hsize]) only [RowSet.Records, opTableIdx, LeanIsaInstruction.opcode,
      getD_modify_self, getD_modify_ne, hl, Array.toList_push]
    exact ⟨forall₂_concat hx (hrec _ h3), hmu, hse, hde, hju, hke⟩
  | mulNative oA oB oC =>
    obtain ⟨hw, hl⟩ := holds_push hwf.mul (⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0,
      bc.getD e.pc.toNat 0⟩ : Xrow)
    refine ⟨{ hwf with mul := hw }, by simpa using hsize, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp (disch := simp [hsize]) only [RowSet.Records, opTableIdx, LeanIsaInstruction.opcode,
      getD_modify_self, getD_modify_ne, hl, Array.toList_push]
    exact ⟨hx, forall₂_concat hmu (hrec _ h3), hse, hde, hju, hke⟩
  | setConstant o k =>
    obtain ⟨hw, hl⟩ := holds_push hwf.set (⟨e.pc, e.fp, ks.getD 0 0, bc.getD e.pc.toNat 0⟩ : Srow)
    refine ⟨{ hwf with set := hw }, by simpa using hsize, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp (disch := simp [hsize]) only [RowSet.Records, opTableIdx, LeanIsaInstruction.opcode,
      getD_modify_self, getD_modify_ne, hl, Array.toList_push]
    refine ⟨hx, hmu, forall₂_concat hse (hrec _ fun j hj ↦ ?_), hde, hju, hke⟩
    simp only [List.length_cons, List.length_nil] at hj
    rcases j with _ | j <;> first | rfl | omega
  | deref o1 o2 o3 mode =>
    obtain ⟨hw, hl⟩ := holds_push hwf.deref (⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0,
      bc.getD e.pc.toNat 0⟩ : Drow)
    refine ⟨{ hwf with deref := hw }, by simpa using hsize, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp (disch := simp [hsize]) only [RowSet.Records, opTableIdx, LeanIsaInstruction.opcode,
      getD_modify_self, getD_modify_ne, hl, Array.toList_push]
    exact ⟨hx, hmu, hse, forall₂_concat hde (hrec _ h3), hju, hke⟩
  | jump oc od of =>
    obtain ⟨hw, hl⟩ := holds_push hwf.jump (⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0,
      bc.getD e.pc.toNat 0⟩ : Jrow)
    refine ⟨{ hwf with jump := hw }, by simpa using hsize, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp (disch := simp [hsize]) only [RowSet.Records, opTableIdx, LeanIsaInstruction.opcode,
      getD_modify_self, getD_modify_ne, hl, Array.toList_push]
    exact ⟨hx, hmu, hse, hde, forall₂_concat hju (hrec _ h3), hke⟩
  | keccak om otail ob8 ocap oout ox f =>
    obtain ⟨hw, hl⟩ := holds_push hwf.keccak (⟨e.pc, e.fp, Vector.ofFn fun j ↦ ks.getD j.val 0,
      bc.getD e.pc.toNat 0, e.fill, e.placed⟩ : Krow)
    refine ⟨{ hwf with keccak := hw }, by simpa using hsize, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp (disch := simp [hsize]) only [RowSet.Records, opTableIdx, LeanIsaInstruction.opcode,
      getD_modify_self, getD_modify_ne, hl, Array.toList_push]
    refine ⟨hx, hmu, hse, hde, hju, forall₂_concat hke ⟨hrec _ fun j hj ↦ ?_, ?_⟩⟩
    · simp at hj ⊢
    · exact (hfills (by rw [hie]; rfl)).trans (by rw [hm.fp, hie]; exact congrArg _ (hins.trans hie).symm)

theorem agreesE_init (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (code : Array Op) :
    AgreesE memIdx img prog code
      ⟨RowSet.new, Array.replicate (2 ^ prog.logSize) 0, Array.replicate (2 ^ κ) 0⟩
      ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 0, Array.replicate (2 ^ prog.logSize) 0⟩
      0 0 := by
  refine ⟨RowSet.wf_new, by simp, ?_, by simp, by simp, by simp, by simp⟩
  simp only [RowSet.Records, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  exact ⟨.nil, .nil, .nil, .nil, .nil, .nil⟩

theorem AgreesE.record {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}
    {prog : LeanIsaProgram} {code : Array Op} :
    ∀ {steps : List Step} {emits : List Emit} {s : Rec} {acc : Entries} {R S : Nat},
      AgreesE memIdx img prog code s acc R S → List.Forall₂ (Matches memIdx img prog code) steps emits →
      R + (emits.map (·.cells.length)).sum < 2 ^ 32 → S + emits.length < 2 ^ 32 →
      AgreesE memIdx img prog code (record emits s) (steps.foldl (stepEntries memIdx img) acc)
        (R + (emits.map (·.cells.length)).sum) (S + emits.length)
  | _, _, _, _, _, _, h, .nil, _, _ => by simpa [Trace.record] using h
  | _, e :: _, _, _, _, _, h, .cons hm hrest, hR, hS => by
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hR hS ⊢
    have h' := (h.step hm (by omega) (by omega)).record hrest (by omega) (by omega)
    simp only [Trace.record, List.foldl_cons] at h' ⊢
    rwa [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1] at h'

/-- **The trace rows record the run's entries.** Recording, from empty rows and zero counters,
steps that match the statement's run `steps` one to one: row `x` of each recorded table records
entry `x` of the run's table of its opcode (`entriesOf`, `RowSet.Records`), and the cells' and the
slots' counters are the entries', as `u32` exponents; each buffer holds its rows. The reads and
the steps number fewer than `2^32`, so no counter wraps. -/
theorem record_entries (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (code : Array Op) (steps : Array Step) (emits : List Emit)
    (hm : List.Forall₂ (Matches memIdx img prog code) steps.toList emits)
    (hR : (emits.map (·.cells.length)).sum < 2 ^ 32) (hS : emits.length < 2 ^ 32) :
    let s := record emits
      ⟨RowSet.new, Array.replicate (2 ^ prog.logSize) 0, Array.replicate (2 ^ κ) 0⟩
    let E := entriesOf memIdx img prog.logSize steps
    s.rows.Records memIdx img prog code E.tabs ∧ E.mem = s.memCount.map UInt32.toNat ∧
      E.bc = s.bytecodeCount.map UInt32.toNat ∧ s.rows.WF := by
  have h := (agreesE_init memIdx img prog code).record hm (by omega) (by omega)
  simp only [entriesOf, ← Array.foldl_toList]
  exact ⟨h.tabs, h.mem, h.bc, h.wf⟩

end

end ProverAsm.Model.Trace
