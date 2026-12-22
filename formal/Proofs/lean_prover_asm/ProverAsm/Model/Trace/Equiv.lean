module

public import ProverAsm.Model.Trace.Trace
public import Spec.Prover.Witness
public import Batteries.Data.List.Basic
public import ProverAsm.Model.Witness.Tables.RowEq
import Common.FieldBridgeK

/-!
# The trace rows are the statement's rows

A step of `walk` (`crates/prover/lean_vm_core/src/cpu/execute.rs`) hands the trace its `pc` and
`fp`, its instruction and the cells its reads count, in flush order (`Emit`); the trace reads its
pc's execution count and each cell's access count, as exponents of `g`, advances them, and pushes
the step's row on its table (`Rec.step`, the trace's part of `walk`'s loop body).

A row carries only what the table fill cannot recover: its operands come from the program at its
pc, its values from the final memory image, and its counts are the powers `g^k` of its exponents
(`expandX`, `expandS`, `expandD`, `expandJ`, `expandK`). A `KECCAK` row carries its fill limbs,
which the fill takes from the row (`keccakRow`).

The theorem (`rowsOf_eq`): on steps that `Matches` the statement's run (the same `pc`, `fp` and
instruction, the cells its reads resolve to, a `KECCAK`'s fills), recording them from empty rows
and zero counters gives the statement's rows (`LeanVM.Prover.rowsOf`, `Spec/Prover/Witness.lean`):
each table's rows expanded, and the cells' and the pcs' counters the powers of the exponents,
provided no counter passes `2^32 - 1`.
-/

namespace ProverAsm.Model.Trace

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol.Verifier
open LeanVM.Prover (Step rowIn stepRows rowsOf countReads addrsIn limbsIn readIn keccakFills
  laneK outputWordsK opTableIdx)
open ProverAsm.Model.Witness.Tables (Op)

@[expose] public section

/-! ## The trace's part of a step -/

/-- What a step of `walk` hands the trace: its `pc` and `fp`, its instruction, the cells its
reads count, in flush order (a `KECCAK`'s seventeen read cells, then the cells it writes), and a
`KECCAK`'s fill limbs (`fill`, and `placed`: `fill_b`, `part_b`, `part_a`, `fill_a`). -/
structure Emit where
  pc : UInt32
  fp : UInt32
  ins : LeanIsaInstruction
  cells : List Nat
  fill : UInt64
  placed : Vector UInt64 4

/-- The trace's state in `walk`: the rows, the per-pc execution counts and the per-cell access
counts, as exponents. -/
structure Rec where
  rows : RowSet
  bytecodeCount : Array UInt32
  memCount : Array UInt32

/-- The access counts of reads of `cells`, in order (`Machine::read`, `put_counted`, `bump`): each
read gets its cell's count, which then advances. -/
def readCounts : List Nat → Array UInt32 → List UInt32 × Array UInt32
  | [], mc => ([], mc)
  | c :: cs, mc =>
    let k := mc.getD c 0
    let (ks, mc) := readCounts cs (mc.modify c (· + 1))
    (k :: ks, mc)

/-- One step: its pc's count read and advanced (`bytecode_read`), its reads' counts, and its row
pushed on its table, a `KECCAK` row's counts in flush order, zero past its reads. -/
def Rec.step (s : Rec) (e : Emit) : Rec :=
  let ⟨rows, bc, mc⟩ := s
  let bytecodeRead := bc.getD e.pc.toNat 0
  let bc := bc.modify e.pc.toNat (· + 1)
  let (ks, mc) := readCounts e.cells mc
  let k (j : Nat) : UInt32 := ks.getD j 0
  let rows := match e.ins with
    | .xor .. => { rows with xor := rows.xor.push ⟨e.pc, e.fp, k 0, k 1, k 2, bytecodeRead⟩ }
    | .mulNative .. => { rows with mul := rows.mul.push ⟨e.pc, e.fp, k 0, k 1, k 2, bytecodeRead⟩ }
    | .setConstant .. => { rows with set := rows.set.push ⟨e.pc, e.fp, k 0, bytecodeRead⟩ }
    | .deref .. =>
      { rows with deref := rows.deref.push ⟨e.pc, e.fp, k 0, k 1, k 2, bytecodeRead⟩ }
    | .jump .. => { rows with jump := rows.jump.push ⟨e.pc, e.fp, k 0, k 1, k 2, bytecodeRead⟩ }
    | .keccak .. =>
      let row : Krow := ⟨e.pc, e.fp, Vector.ofFn fun j ↦ k j.val, bytecodeRead, e.fill, e.placed⟩
      { rows with keccak := rows.keccak.push row }
  ⟨rows, bc, mc⟩

/-- The steps `emits` recorded from `s`. -/
def record (emits : List Emit) (s : Rec) : Rec := emits.foldl Rec.step s

/-! ## The rows expanded -/

/-- `g^k`, the column value of an exponent. -/
def gAt (k : UInt32) : K := g ^ k.toNat

/-- The instruction at slot `n` of the program. -/
def insAt (prog : LeanIsaProgram) (n : Nat) : LeanIsaInstruction :=
  if h : n < 2 ^ prog.logSize then prog.instructions ⟨n, h⟩ else .setConstant 0 0

/-- The statement's row of the instruction at slot `pc` run from frame `fp`, with counts
`c` and bytecode count `br`, as exponents. -/
def expandWith (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (pc fp : UInt32) (c : Nat → UInt32) (br : UInt32) : Array K :=
  rowIn memIdx img (gAt pc) (gAt fp) (fun j ↦ gAt (c j)) (gAt br) (insAt prog pc.toNat)

/-- An `XOR` or `MUL` row expanded. -/
def expandX (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (r : Xrow) : Array K :=
  expandWith memIdx img prog r.pc r.fp (Row.count r) r.bytecodeRead

/-- A `SET` row expanded. -/
def expandS (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (r : Srow) : Array K :=
  expandWith memIdx img prog r.pc r.fp (Row.count r) r.bytecodeRead

/-- A `DEREF` row expanded. -/
def expandD (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (r : Drow) : Array K :=
  expandWith memIdx img prog r.pc r.fp (Row.count r) r.bytecodeRead

/-- A `JUMP` row expanded. -/
def expandJ (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (r : Jrow) : Array K :=
  expandWith memIdx img prog r.pc r.fp (Row.count r) r.bytecodeRead

/-- A `KECCAK` row of `rowIn` with its fill limbs `fills` given rather than computed. -/
def keccakRow (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (pc fp : K)
    (c : Nat → K) (rbc : K) (om : Fin 4 → K) (otail ob8 ocap oout : K) (ox : Fin 2 → K)
    (f : KeccakFlags) (fills : K × K × K × K × K) : Array K :=
  let cells :=
    (readCells (readIn memIdx img) fp (keccakInputCellOffset om otail ob8 ocap ox)).getD fun _ ↦ 0
  let input := (keccakInput f cells).getD (Vector.replicate 25 0)
  let (fill, fillB, partB, partA, fillA) := fills
  #[pc, fp, keccakFlagWord f, partB, partA, om 0, om 1, om 2, om 3, otail, ob8, ocap, oout, ox 0,
      ox 1, fill, fillB, fillA] ++ Array.ofFn (fun l : Fin 25 ↦ laneK input l) ++
    outputWordsK (keccakF1600 input) ++
    ((inputWords input (keccakFlagWord f).lane partB.lane partA.lane).map K.ofLane).toArray ++
    Array.ofFn (fun j : Fin keccakCounts ↦ c j) ++ #[rbc]

/-- The fill limbs the statement computes for a `KECCAK` run from `fp` (`rowIn`), zero for the
other instructions. -/
def stepFills (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ) (fp : K) :
    LeanIsaInstruction → K × K × K × K × K
  | .keccak om otail ob8 ocap oout ox f =>
    let cells :=
      (readCells (readIn memIdx img) fp (keccakInputCellOffset om otail ob8 ocap ox)).getD
        fun _ ↦ 0
    let outs := (List.range f.written).map fun k ↦ (readIn memIdx img (fp * (g ^ k * oout))).getD 0
    keccakFills f cells outs
  | _ => (0, 0, 0, 0, 0)

/-- A `KECCAK` row's fill limbs, as words. -/
def Krow.fills (r : Krow) : K × K × K × K × K :=
  (K.ofLane r.fill, K.ofLane r.placed[0], K.ofLane r.placed[1], K.ofLane r.placed[2],
    K.ofLane r.placed[3])

/-- A `KECCAK` row expanded, its fill limbs its own. -/
def expandK (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (r : Krow) : Array K :=
  match insAt prog r.pc.toNat with
  | .keccak om otail ob8 ocap oout ox f =>
    keccakRow memIdx img (gAt r.pc) (gAt r.fp) (fun j ↦ gAt (Row.count r j)) (gAt r.bytecodeRead)
      om otail ob8 ocap oout ox f r.fills
  | _ => expandWith memIdx img prog r.pc r.fp (Row.count r) r.bytecodeRead

/-- The six tables' rows expanded, in the ensemble's order. -/
def RowSet.expand (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (rs : RowSet) : Array (Array (Array K)) :=
  #[(rs.xor.toList.map (expandX memIdx img prog)).toArray,
    (rs.mul.toList.map (expandX memIdx img prog)).toArray,
    (rs.set.toList.map (expandS memIdx img prog)).toArray,
    (rs.deref.toList.map (expandD memIdx img prog)).toArray,
    (rs.jump.toList.map (expandJ memIdx img prog)).toArray,
    (rs.keccak.toList.map (expandK memIdx img prog)).toArray]

/-! ## The match with the statement's run -/

/-- The step `e` the trace records is the statement's step `st`: the same `pc` (its slot), `fp`
and instruction, the instruction the program holds at `pc`, the cells its reads count those the
statement's reads resolve to, in order, and a `KECCAK`'s fill limbs the statement's. Two facts
the walk supplies for the tables' fill (`RowRel`), about the decoded program `code` the walk runs
(`program.prog`): `pc` lies in the program, and the cells `fp + o` the fill reads, at the
offsets `o` of `code[pc]` (`Op.readOffsets`), lie in the final memory image's `2^κ` cells. -/
structure Matches (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (code : Array Op) (st : Step) (e : Emit) : Prop where
  pc : st.pc = gAt e.pc
  fp : st.fp = gAt e.fp
  slot : st.slot = e.pc.toNat
  ins : st.ins = e.ins
  insAt : insAt prog e.pc.toNat = e.ins
  cells : (addrsIn memIdx img st.fp st.ins).map (fun a ↦ (gLogIn memIdx κ a).map Fin.val) =
    e.cells.map some
  fills : st.ins.opcode = .keccak →
    (K.ofLane e.fill, K.ofLane e.placed[0], K.ofLane e.placed[1], K.ofLane e.placed[2],
      K.ofLane e.placed[3]) = stepFills memIdx img st.fp st.ins
  pcLt : e.pc.toNat < 2 ^ prog.logSize
  inMem : ∀ o ∈ (code.getD e.pc.toNat default).readOffsets, e.fp.toNat + o < 2 ^ κ

/-! ## The proof -/

theorem g_mul_gAt {x : UInt32} (h : x.toNat + 1 < 2 ^ 32) : g * gAt x = gAt (x + 1) := by
  have hx : (x + 1).toNat = x.toNat + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_one]; exact Nat.mod_eq_of_lt h
  apply K.toBF_injective
  simp only [gAt, hx, K.toBF_mul, K.toBF_pow, pow_succ, mul_comm]

theorem gAt_zero : gAt 0 = 1 := by
  apply K.toBF_injective; simp [gAt]

theorem getD_map_gAt (xs : Array UInt32) (i : Nat) :
    (xs.map gAt).getD i 1 = gAt (xs.getD i 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_map]
  cases xs[i]? <;> simp [gAt_zero]

theorem modify_map_gAt (xs : Array UInt32) (i : Nat) (R : Nat) (hle : ∀ x ∈ xs, x.toNat ≤ R)
    (hR : R + 1 < 2 ^ 32) : (xs.map gAt).modify i (g * ·) = (xs.modify i (· + 1)).map gAt := by
  apply Array.ext (by simp)
  intro j h1 h2
  simp only [Array.getElem_modify, Array.getElem_map]
  split
  · rename_i hij
    subst hij
    exact g_mul_gAt (by have := hle _ (Array.getElem_mem (by simpa using h2)); omega)
  · rfl

theorem le_of_modify {xs : Array UInt32} {i R : Nat} (hle : ∀ x ∈ xs, x.toNat ≤ R)
    (hR : R + 1 < 2 ^ 32) : ∀ x ∈ xs.modify i (· + 1), x.toNat ≤ R + 1 := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hx
  simp only [Array.getElem_modify]
  have := hle _ (Array.getElem_mem (by simpa using hj))
  split
  · rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]; omega
  · omega

/-- The statement's counts of reads of the cells `cells` resolve to are the powers of
`readCounts`'. -/
theorem countReads_eq (memIdx : Std.HashMap UInt64 Nat) (κ : Nat) :
    ∀ (addrs : List K) (cells : List Nat) (cs : Array K) (mc : Array UInt32) (R : Nat),
      addrs.map (fun a ↦ (gLogIn memIdx κ a).map Fin.val) = cells.map some →
      (∀ x ∈ mc, x.toNat ≤ R) → R + cells.length < 2 ^ 32 →
      countReads memIdx κ addrs cs (mc.map gAt) =
        (cs ++ ((readCounts cells mc).1.map gAt).toArray, (readCounts cells mc).2.map gAt) ∧
      ∀ x ∈ (readCounts cells mc).2, x.toNat ≤ R + cells.length
  | [], [], cs, mc, R, _, hle, _ => ⟨by simp [countReads, readCounts], by simpa [readCounts] using hle⟩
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
      have hle' := le_of_modify (i := c) hle (by omega)
      obtain ⟨h1, h2⟩ := countReads_eq memIdx κ addrs cells (cs.push (gAt (mc.getD c 0)))
        (mc.modify c (· + 1)) (R + 1) hrest hle' (by omega)
      refine ⟨?_, by simpa [readCounts, Nat.add_assoc, Nat.add_comm 1] using h2⟩
      simp only [countReads, hi, ha, getD_map_gAt, modify_map_gAt mc c R hle (by omega), h1,
        readCounts]
      simp

theorem getD_toArray_map_gAt (ks : List UInt32) (j : Nat) :
    (#[] ++ (ks.map gAt).toArray).getD j 1 = gAt (ks.getD j 0) := by
  rw [Array.empty_append, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases ks[j]? <;> simp [gAt_zero]

theorem rowIn_keccak (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (pc fp rbc : K) (c : Nat → K) (om : Fin 4 → K) (otail ob8 ocap oout : K) (ox : Fin 2 → K)
    (f : KeccakFlags) :
    rowIn memIdx img pc fp c rbc (.keccak om otail ob8 ocap oout ox f) =
      keccakRow memIdx img pc fp c rbc om otail ob8 ocap oout ox f
        (stepFills memIdx img fp (.keccak om otail ob8 ocap oout ox f)) := rfl

/-- The counts an instruction's row reads. -/
def countsOf : LeanIsaInstruction → Nat
  | .setConstant .. => 1
  | .keccak .. => keccakCounts
  | _ => 3

/-- `rowIn` reads the counts at the instruction's count positions only. -/
theorem rowIn_congr (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (pc fp rbc : K) (c c' : Nat → K) (ins : LeanIsaInstruction)
    (h : ∀ j < countsOf ins, c j = c' j) :
    rowIn memIdx img pc fp c rbc ins = rowIn memIdx img pc fp c' rbc ins := by
  cases ins with
  | keccak om otail ob8 ocap oout ox f =>
    have hf : Array.ofFn (fun j : Fin keccakCounts ↦ c j) = Array.ofFn (fun j ↦ c' j) :=
      congrArg Array.ofFn (funext fun j ↦ h j j.isLt)
    rw [rowIn_keccak, rowIn_keccak]
    unfold keccakRow
    rw [hf]
  | setConstant o k => simp only [rowIn, h 0 (by simp only [countsOf]; omega)]
  | _ => simp only [rowIn, h 0 (by simp only [countsOf]; omega), h 1 (by simp only [countsOf]; omega), h 2 (by simp only [countsOf]; omega)]


/-- The trace's state agrees with the statement's rows, its counters below `R` and `S`. -/
structure Agrees (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (s : Rec) (acc : LeanVM.Prover.Rows) (R S : Nat) : Prop where
  wf : s.rows.WF
  tabs : acc.tabs = s.rows.expand memIdx img prog
  mem : acc.mem = s.memCount.map gAt
  bc : acc.bc = s.bytecodeCount.map gAt
  memLe : ∀ x ∈ s.memCount, x.toNat ≤ R
  bcLe : ∀ x ∈ s.bytecodeCount, x.toNat ≤ S

theorem modify_lit {β : Type} (a0 a1 a2 a3 a4 a5 : β) (f : β → β) :
    (#[a0, a1, a2, a3, a4, a5].modify 0 f = #[f a0, a1, a2, a3, a4, a5]) ∧
    (#[a0, a1, a2, a3, a4, a5].modify 1 f = #[a0, f a1, a2, a3, a4, a5]) ∧
    (#[a0, a1, a2, a3, a4, a5].modify 2 f = #[a0, a1, f a2, a3, a4, a5]) ∧
    (#[a0, a1, a2, a3, a4, a5].modify 3 f = #[a0, a1, a2, f a3, a4, a5]) ∧
    (#[a0, a1, a2, a3, a4, a5].modify 4 f = #[a0, a1, a2, a3, f a4, a5]) ∧
    (#[a0, a1, a2, a3, a4, a5].modify 5 f = #[a0, a1, a2, a3, a4, f a5]) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem holds_push {α : Type} {r : Rows α} (h : r.Holds r.toList) (x : α) :
    (r.push x).Holds (r.push x).toList ∧ (r.push x).toList = r.toList ++ [x] := by
  have h' := h.push x
  exact ⟨by rw [h'.toList_eq]; exact h', h'.toList_eq⟩

theorem toArray_push_map {α β : Type} (l : List α) (x : α) (f : α → β) :
    ((l ++ [x]).map f).toArray = (l.map f).toArray.push (f x) := by
  simp

/-- One step keeps the agreement. -/
theorem Agrees.step {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}
    {prog : LeanIsaProgram} {code : Array Op} {s : Rec} {acc : LeanVM.Prover.Rows} {R S : Nat}
    (h : Agrees memIdx img prog s acc R S) {st : Step} {e : Emit}
    (hm : Matches memIdx img prog code st e) (hR : R + e.cells.length < 2 ^ 32)
    (hS : S + 1 < 2 ^ 32) :
    Agrees memIdx img prog (s.step e) (stepRows memIdx img acc st) (R + e.cells.length)
      (S + 1) := by
  obtain ⟨rows, bc, mc⟩ := s
  obtain ⟨tabs, mem, bcK⟩ := acc
  obtain ⟨hwf, htabs, hmem, hbc, hmemLe, hbcLe⟩ := h
  simp only at htabs hmem hbc hwf hmemLe hbcLe
  subst htabs hmem hbc
  obtain ⟨hcs, hmc⟩ := countReads_eq memIdx κ _ e.cells #[] mc R hm.cells hmemLe hR
  generalize hp : readCounts e.cells mc = p at hcs hmc
  obtain ⟨ks, mc'⟩ := p
  have hbc' := modify_map_gAt bc e.pc.toNat S hbcLe hS
  have hbcLe' := le_of_modify (i := e.pc.toNat) hbcLe hS
  have hrow : rowIn memIdx img st.pc st.fp (fun j ↦ (#[] ++ (ks.map gAt).toArray).getD j 1)
      ((bc.map gAt).getD e.pc.toNat 1) st.ins =
      rowIn memIdx img (gAt e.pc) (gAt e.fp) (fun j ↦ gAt (ks.getD j 0))
        (gAt (bc.getD e.pc.toNat 0)) (insAt prog e.pc.toNat) := by
    simp only [getD_toArray_map_gAt, getD_map_gAt, hm.pc, hm.fp, hm.ins, hm.insAt]
  simp only [stepRows, Rec.step, hcs, hp, hm.slot, hbc', hrow]
  have hfills := hm.fills
  have hinsAt := hm.insAt
  rw [hm.ins] at hfills ⊢
  cases hins : e.ins with
  | xor oA oB oC =>
    obtain ⟨hw, hl⟩ := holds_push hwf.xor (⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0, bc.getD e.pc.toNat 0⟩ : Xrow)
    refine ⟨{ hwf with xor := hw }, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp only [RowSet.expand, hl, toArray_push_map, opTableIdx, LeanIsaInstruction.opcode,
      (modify_lit ..).1]
    have hr : expandX memIdx img prog ⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0, bc.getD e.pc.toNat 0⟩ = rowIn memIdx img (gAt e.pc) (gAt e.fp)
        (fun j ↦ gAt (ks.getD j 0)) (gAt (bc.getD e.pc.toNat 0)) (insAt prog e.pc.toNat) := by
      rw [expandX, expandWith, hinsAt, hins]
      exact rowIn_congr _ _ _ _ _ _ _ _ fun j hj ↦ by
        simp only [countsOf] at hj
        rcases j with _ | _ | _ | j <;> first | rfl | omega
    rw [hr]
  | mulNative oA oB oC =>
    obtain ⟨hw, hl⟩ := holds_push hwf.mul (⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0, bc.getD e.pc.toNat 0⟩ : Xrow)
    refine ⟨{ hwf with mul := hw }, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp only [RowSet.expand, hl, toArray_push_map, opTableIdx, LeanIsaInstruction.opcode,
      (modify_lit ..).2.1]
    have hr : expandX memIdx img prog ⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0, bc.getD e.pc.toNat 0⟩ = rowIn memIdx img (gAt e.pc) (gAt e.fp)
        (fun j ↦ gAt (ks.getD j 0)) (gAt (bc.getD e.pc.toNat 0)) (insAt prog e.pc.toNat) := by
      rw [expandX, expandWith, hinsAt, hins]
      exact rowIn_congr _ _ _ _ _ _ _ _ fun j hj ↦ by
        simp only [countsOf] at hj
        rcases j with _ | _ | _ | j <;> first | rfl | omega
    rw [hr]
  | setConstant o k =>
    obtain ⟨hw, hl⟩ := holds_push hwf.set (⟨e.pc, e.fp, ks.getD 0 0, bc.getD e.pc.toNat 0⟩ : Srow)
    refine ⟨{ hwf with set := hw }, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp only [RowSet.expand, hl, toArray_push_map, opTableIdx, LeanIsaInstruction.opcode,
      (modify_lit ..).2.2.1]
    have hr : expandS memIdx img prog ⟨e.pc, e.fp, ks.getD 0 0, bc.getD e.pc.toNat 0⟩ = rowIn memIdx img (gAt e.pc) (gAt e.fp)
        (fun j ↦ gAt (ks.getD j 0)) (gAt (bc.getD e.pc.toNat 0)) (insAt prog e.pc.toNat) := by
      rw [expandS, expandWith, hinsAt, hins]
      exact rowIn_congr _ _ _ _ _ _ _ _ fun j hj ↦ by
        simp only [countsOf] at hj
        rcases j with _ | j <;> first | rfl | omega
    rw [hr]
  | deref o1 o2 o3 mode =>
    obtain ⟨hw, hl⟩ := holds_push hwf.deref (⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0, bc.getD e.pc.toNat 0⟩ : Drow)
    refine ⟨{ hwf with deref := hw }, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp only [RowSet.expand, hl, toArray_push_map, opTableIdx, LeanIsaInstruction.opcode,
      (modify_lit ..).2.2.2.1]
    have hr : expandD memIdx img prog ⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0, bc.getD e.pc.toNat 0⟩ = rowIn memIdx img (gAt e.pc) (gAt e.fp)
        (fun j ↦ gAt (ks.getD j 0)) (gAt (bc.getD e.pc.toNat 0)) (insAt prog e.pc.toNat) := by
      rw [expandD, expandWith, hinsAt, hins]
      exact rowIn_congr _ _ _ _ _ _ _ _ fun j hj ↦ by
        simp only [countsOf] at hj
        rcases j with _ | _ | _ | j <;> first | rfl | omega
    rw [hr]
  | jump oc od of =>
    obtain ⟨hw, hl⟩ := holds_push hwf.jump (⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0, bc.getD e.pc.toNat 0⟩ : Jrow)
    refine ⟨{ hwf with jump := hw }, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp only [RowSet.expand, hl, toArray_push_map, opTableIdx, LeanIsaInstruction.opcode,
      (modify_lit ..).2.2.2.2.1]
    have hr : expandJ memIdx img prog ⟨e.pc, e.fp, ks.getD 0 0, ks.getD 1 0, ks.getD 2 0, bc.getD e.pc.toNat 0⟩ = rowIn memIdx img (gAt e.pc) (gAt e.fp)
        (fun j ↦ gAt (ks.getD j 0)) (gAt (bc.getD e.pc.toNat 0)) (insAt prog e.pc.toNat) := by
      rw [expandJ, expandWith, hinsAt, hins]
      exact rowIn_congr _ _ _ _ _ _ _ _ fun j hj ↦ by
        simp only [countsOf] at hj
        rcases j with _ | _ | _ | j <;> first | rfl | omega
    rw [hr]
  | keccak om otail ob8 ocap oout ox f =>
    obtain ⟨hw, hl⟩ := holds_push hwf.keccak (⟨e.pc, e.fp, Vector.ofFn fun j ↦ ks.getD j.val 0, bc.getD e.pc.toNat 0, e.fill, e.placed⟩ : Krow)
    refine ⟨{ hwf with keccak := hw }, ?_, rfl, rfl, hmc, hbcLe'⟩
    simp only [RowSet.expand, hl, toArray_push_map, opTableIdx, LeanIsaInstruction.opcode,
      (modify_lit ..).2.2.2.2.2]
    have hcount : ∀ j < countsOf (.keccak om otail ob8 ocap oout ox f),
        gAt (ks.getD j 0) = gAt (Row.count (⟨e.pc, e.fp, Vector.ofFn fun j ↦ ks.getD j.val 0, bc.getD e.pc.toNat 0, e.fill, e.placed⟩ : Krow) j) := fun j hj ↦ by
      simp only [countsOf] at hj
      show _ = gAt ((Vector.ofFn fun j : Fin rowCells ↦ ks.getD j.val 0)[j]?.getD 0)
      rw [Vector.getElem?_ofFn]
      simp [rowCells, show j < 30 from hj]
    have hr : expandK memIdx img prog (⟨e.pc, e.fp, Vector.ofFn fun j ↦ ks.getD j.val 0, bc.getD e.pc.toNat 0, e.fill, e.placed⟩ : Krow) = rowIn memIdx img (gAt e.pc) (gAt e.fp)
        (fun j ↦ gAt (ks.getD j 0)) (gAt (bc.getD e.pc.toNat 0)) (insAt prog e.pc.toNat) := by
      rw [hinsAt, hins, rowIn_congr _ _ _ _ _ _ _ _ hcount, rowIn_keccak, expandK, hinsAt, hins]
      rw [hm.fp, hins] at hfills
      rw [← hfills rfl]
      rfl
    rw [hr]

/-- Empty rows and zero counters agree with the statement's start. -/
theorem agrees_init (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) :
    Agrees memIdx img prog
      ⟨RowSet.new, Array.replicate (2 ^ prog.logSize) 0, Array.replicate (2 ^ κ) 0⟩
      ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 1, Array.replicate (2 ^ prog.logSize) 1⟩
      0 0 := by
  refine ⟨RowSet.wf_new, rfl, ?_, ?_, ?_, ?_⟩
  · simp [Array.map_replicate, gAt_zero]
  · simp [Array.map_replicate, gAt_zero]
  · simp
  · simp

/-- Recording matching steps keeps the agreement. -/
theorem Agrees.record {memIdx : Std.HashMap UInt64 Nat} {κ : Nat} {img : MemoryImage κ}
    {prog : LeanIsaProgram} {code : Array Op} :
    ∀ {steps : List Step} {emits : List Emit} {s : Rec} {acc : LeanVM.Prover.Rows} {R S : Nat},
      Agrees memIdx img prog s acc R S → List.Forall₂ (Matches memIdx img prog code) steps emits →
      R + (emits.map (·.cells.length)).sum < 2 ^ 32 → S + emits.length < 2 ^ 32 →
      Agrees memIdx img prog (record emits s) (steps.foldl (stepRows memIdx img) acc)
        (R + (emits.map (·.cells.length)).sum) (S + emits.length)
  | _, _, _, _, _, _, h, .nil, _, _ => by simpa [Trace.record] using h
  | _, e :: _, _, _, _, _, h, .cons hm hrest, hR, hS => by
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hR hS ⊢
    have h' := (h.step hm (by omega) (by omega)).record hrest (by omega) (by omega)
    simp only [Trace.record, List.foldl_cons] at h' ⊢
    rwa [Nat.add_assoc, Nat.add_assoc, Nat.add_comm 1] at h'

/-- **The trace rows are the statement's rows.** Recording, from empty rows and zero counters,
steps that match the statement's run `steps` one to one gives its rows (`rowsOf`): each table's
rows the recorded rows expanded, the cells' counters (over the `2^κ` cells) and the pcs' (over the
`2^logSize` slots) the powers of the recorded exponents; and each buffer holds its rows. The
counters stay below `2^32 - 1`: the reads number fewer than `2^32` and so do the steps. -/
theorem rowsOf_eq (memIdx : Std.HashMap UInt64 Nat) {κ : Nat} (img : MemoryImage κ)
    (prog : LeanIsaProgram) (code : Array Op) (steps : Array Step) (emits : List Emit)
    (hm : List.Forall₂ (Matches memIdx img prog code) steps.toList emits)
    (hR : (emits.map (·.cells.length)).sum < 2 ^ 32) (hS : emits.length < 2 ^ 32) :
    let s := record emits
      ⟨RowSet.new, Array.replicate (2 ^ prog.logSize) 0, Array.replicate (2 ^ κ) 0⟩
    rowsOf memIdx img prog.logSize steps =
      ⟨s.rows.expand memIdx img prog, s.memCount.map gAt, s.bytecodeCount.map gAt⟩ ∧
    s.rows.WF := by
  have h := (agrees_init memIdx img prog).record hm (by omega) (by omega)
  simp only [Nat.zero_add] at h
  refine ⟨?_, h.wf⟩
  rw [rowsOf, ← Array.foldl_toList]
  generalize List.foldl _ _ _ = acc at h ⊢
  obtain ⟨tabs, mem, bc⟩ := acc
  obtain ⟨_, htabs, hmem, hbc, _, _⟩ := h
  simp only at htabs hmem hbc
  rw [htabs, hmem, hbc]

end

end ProverAsm.Model.Trace
