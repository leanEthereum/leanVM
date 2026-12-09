module

public import Statement.Prover.Columns
public import LeanVM.Arithmetization.Completeness.Theorem
import LeanVM.Protocol.Extraction.Run
public import LeanVM.Protocol.EndToEnd.Front.LayoutStack
public import Statement.LeanVm
public import LeanVM.Arithmetization.Completeness.Witness
public import LeanVM.Protocol.LeanIsa.Complete
public import LeanVM.Protocol.EndToEnd.Complete.Claims
public import LeanVM.Protocol.EndToEnd.Front.LayoutInstance
public import LeanVM.Protocol.EndToEnd.Front.LayoutSizes
public import LeanVM.Protocol.EndToEnd.Complete.Small
import LeanVM.Arithmetization.Completeness.Satisfied
import LeanVM.Parameters.Generator
import LeanVM.Facts.CommittedSize
import Common.Log2Ceil

/-!
# The witness of an execution

The executable prover's columns and stack (`witness?`) are the specification's at the witness of
an execution (`traceWitness`). In order:

* the run of a trace (`stepsFrom_eq`, `runSteps_eq`);
* the rows of a run (`rowsInv_rowsOf`), the `KECCAK` table put in the trace's order
  (`keccakTable_trace`);
* the instance's columns of the stack of a witness, cell by cell;
* the columns of an execution (`traceWitness`, `traceRows`) and every column (`cols_trace`);
* the stack (`stackArray_eq`);
* the witness of an execution (`isSome_witness?_iff`, `witness?_spec`).
-/

namespace LeanVM.Prover

@[expose] public section

/-!
## The run of a trace

`stepsFrom_eq`: the run through the indices is `run`, its steps those of the states the run
passes through (`stepOf`). `runSteps_eq`: the run of a trace that ends in the final state gives the
steps of its first `t.steps` states, whose skeletons are the run's (`runSkels_eq_steps`), and
`opCount` counts them as `Execution.opcodeCount` does (`opCount_traceSteps`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol.Halting LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front

variable {prog : LeanIsaProgram} {κ : ℕ}

/-- The skeleton of a step of the execution `t`: for a `KECCAK`, its position in `t`'s table and
the state the row before leaves (`Execution.skelOf`). -/
noncomputable def Step.toSkel (t : Execution prog) (st : Step) : Skel :=
  t.skelOf ⟨st.pc, st.fp⟩ st.ins

/-- The step taken from the state `r`: its registers, the bytecode slot of its counter (`0` if
none) and the instruction fetched there (`skAt`'s default if none). -/
noncomputable def stepOf (prog : LeanIsaProgram) (r : Registers K) : Step :=
  ⟨r.pc, r.fp, ((addressIndex? prog.logSize r.pc).map Fin.val).getD 0,
    (prog.fetch r.pc).getD (.setConstant 0 0)⟩

/-- The run through the indices is `run`, the steps recorded those of the states it passes
through. -/
theorem stepsFrom_eq (hκ : κ < 64) (img : MemoryImage κ) :
    ∀ (n : ℕ) (r : Registers K) (acc : Array Step),
      stepsFrom (powIndex κ) (powIndex prog.logSize) prog (Vector.ofFn prog.instructions) img n
          r acc =
        (run prog img n r).map fun rf ↦
          (acc ++ ((List.range n).map fun k ↦
            stepOf prog ((run prog img k r).getD Registers.initial)).toArray, rf)
  | 0, r, acc => by simp [stepsFrom]
  | n + 1, r, acc => by
    by_cases hr : r = Registers.final prog
    · simp [stepsFrom, hr, run_succ_of_eq rfl]
    · rw [stepsFrom, ite_eq_right hr, run_succ_of_ne_final hr,
        gLogIn_powIndex (LeanVM.Protocol.Halting.logSize_lt prog)]
      have hread : readIn (powIndex κ) img = img.read := by
        funext a
        unfold readIn MemoryImage.read
        rw [gLogIn_powIndex hκ]
      cases hg : addressIndex? prog.logSize r.pc with
      | none =>
        simp [step, LeanIsaProgram.fetch, hg]
      | some i =>
        have hstep : step prog img r = execute img r (prog.instructions i) := by
          simp [step, LeanIsaProgram.fetch, hg]
        rw [hstep]
        have hci : (Vector.ofFn prog.instructions)[i] = prog.instructions i := by simp
        simp only [hread, hci]
        cases he : execute img r (prog.instructions i) with
        | none =>
          have he' : executeWith img.read r (prog.instructions i) = none := he
          simp [he']
        | some r' =>
          have he' : executeWith img.read r (prog.instructions i) = some r' := he
          simp only [he']
          rw [stepsFrom_eq hκ img n r' _]
          refine Option.map_congr fun rf _ ↦ ?_
          congr 1
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          have h0 : stepOf prog ((run prog img 0 r).getD Registers.initial) =
              ⟨r.pc, r.fp, i.val, prog.instructions i⟩ := by
            simp [stepOf, hg, LeanIsaProgram.fetch]
          have hk : ∀ k, (run prog img (k + 1) r) = run prog img k r' := fun k ↦ by
            rw [run_succ_of_ne_final hr]
            simp [step, LeanIsaProgram.fetch, hg, execute, he']
          simp only [h0, Function.comp_def, hk]
          rw [List.toArray_cons, ← Array.append_assoc]
          rfl

/-- The steps of a trace: the steps taken from its first `t.steps` states. -/
noncomputable def traceSteps (t : Execution prog) : List Step :=
  (List.range t.stepCount).map fun k ↦ stepOf prog ((run prog t.memory k Registers.initial).getD
    Registers.initial)

/-- **The run of a trace** through the indices: its steps when it ends in the final state. -/
theorem runSteps_eq (t : Execution prog) (hκ : t.logMemorySize < 64) :
    runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t =
      if run prog t.memory t.stepCount Registers.initial = some (Registers.final prog) then
        some (traceSteps t).toArray
      else none := by
  unfold runSteps
  rw [stepsFrom_eq hκ]
  cases h : run prog t.memory t.stepCount Registers.initial with
  | none => simp
  | some rf =>
    by_cases hf : rf = Registers.final prog
    · subst hf; simp [traceSteps]
    · simp [hf]

/-- The skeletons of the steps of a valid run are the run's. -/
theorem runSkels_eq_steps {t : Execution prog}
    (hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) :
    (traceSteps t).map (Step.toSkel t) = t.runSkels := by
  rw [runSkels_eq hv, traceSteps, List.map_map]
  rfl

/-- A step of a valid run: its slot is its counter's, it fetches its instruction there, and the
instruction executes. -/
def StepOk (prog : LeanIsaProgram) {κ : ℕ} (img : MemoryImage κ) (st : Step) : Prop :=
  ∃ h : st.slot < 2 ^ prog.logSize, st.pc = Parameters.addressOfIndex st.slot ∧
    prog.instructions ⟨st.slot, h⟩ = st.ins ∧ ∃ next, execute img ⟨st.pc, st.fp⟩ st.ins = some next

/-- Every step of a valid run is sound. -/
theorem stepOk_traceSteps {t : Execution prog}
    (hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) :
    ∀ st ∈ traceSteps t, StepOk prog t.memory st := by
  intro st hst
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hst
  have hk' := List.mem_range.mp hk
  obtain ⟨ins, hf, hex⟩ := stateAt_exec hv hk'
  obtain ⟨i, hi, hci⟩ := (LeanIsaProgram.fetch_eq_some_iff prog).mp hf
  have hg : addressIndex? prog.logSize (stateAt t k).pc = some i :=
    (gLog?_spec (LeanVM.Protocol.Halting.logSize_lt prog)).mpr hi
  have hs : stateAt t k = (run prog t.memory k Registers.initial).getD Registers.initial := rfl
  rw [← hs]
  have hslot : (stepOf prog (stateAt t k)).slot = i := by simp [stepOf, hg]
  refine ⟨by rw [hslot]; exact i.isLt, ?_, ?_, ⟨stateAt t (k + 1), ?_⟩⟩
  · simpa [stepOf, hg] using hi
  · simp [stepOf, hg, hf, hci]
  · simpa [stepOf, hf] using hex

/-- The counts of the steps of a valid run are `Execution.opcodeCount`. -/
theorem opCount_traceSteps {t : Execution prog}
    (hv : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) (op :
        Opcode) :
    opCount (traceSteps t).toArray op = t.opcodeCount op := by
  rw [Execution.count_eq_runRows hv, ← Execution.count_runSkels, ← runSkels_eq_steps hv]
  unfold opCount Skel.count Skel.onTable
  rw [List.countP_toArray, List.countP_eq_length_filter, List.filter_map, List.length_map]
  rfl

/-- The executable committed size is `Execution.committedSize` at the trace's counts. -/
theorem committedSizeOf_eq (t : Execution prog) {count : Opcode → ℕ}
    (h : ∀ op, count op = t.opcodeCount op) :
    committedSizeOf prog.logSize t.logMemorySize count = t.committedSize := by
  simp only [committedSizeOf, Execution.committedSize, log2Ceil_eq_clog, h]

end

/-!
## The rows of a run

`passRow_eq_raw`: through the memory index, a step's row is `rowOf`, cell for cell (the typed
rows of the tables flattened, `xorRow_toArray` and its siblings), but a `KECCAK`'s, which
`keccakRowAt` completes in the table's order (`keccakRowAt_passRow`). `countReads_spec`: the counts
of a sequence of reads, some not made, are `g` to the numbers `readExps` gives the reads made and
`1` for the others (`optCounts`, in the circuit's order `passCnt_eq`), and the counters after them
`g` to `readBump`. `rowsInv_rowsOf`: over the steps of a valid run, `rowsOf` holds in table `op`
but `KECCAK` the raw rows of the rows of `skelRows` of the skeletons with that opcode, the
`KECCAK` steps in run order with their partial rows, and counters `g` to `skelMemFin` and
`skelBcFin`, cell by cell.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol.Halting LeanVM.Protocol.Verifier

/-! ### The typed rows, flattened -/

theorem xorRow_toArray {F : Type} (r : XorRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.oA, r.oB, r.oC, r.vA[0], r.vA[1], r.vB[0], r.vB[1], r.rA, r.rB, r.rC,
      r.rbc] := by
  obtain ⟨pc, fp, oA, oB, oC, vA, vB, rA, rB, rC, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec2_toList, vec2_toList]
  simp

theorem mulRow_toArray {F : Type} (r : MulRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.oA, r.oB, r.oC, r.vA[0], r.vA[1], r.vB[0], r.vB[1], r.rA, r.rB, r.rC,
      r.rbc] := by
  obtain ⟨pc, fp, oA, oB, oC, vA, vB, rA, rB, rC, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec2_toList, vec2_toList]
  simp

theorem setRow_toArray {F : Type} (r : SetRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.o, r.k[0], r.k[1], r.r, r.rbc] := by
  obtain ⟨pc, fp, o, k, rr, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec2_toList]
  simp

theorem derefRow_toArray {F : Type} (r : DerefRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.o1, r.o2, r.o3, r.fpc, r.ffp, r.p, r.v3[0], r.v3[1], r.r1, r.r2, r.r3,
      r.rbc] := by
  obtain ⟨pc, fp, o1, o2, o3, fpc, ffp, p, v3, r1, r2, r3, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec2_toList]
  simp

theorem jumpRow_toArray {F : Type} (r : JumpRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.oc, r.od, r.of, r.vcond, r.vpc, r.vfp, r.rc, r.rd, r.rf, r.rbc] := by
  obtain ⟨pc, fp, oc, od, of, vcond, vpc, vfp, rc, rd, rf, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  simp

theorem keccakRow_toArray {F : Type} (r : KeccakRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.fword, r.fill1] ++ r.om.toArray ++
      #[r.orun, r.ob8, r.otok, r.oout, r.imm, r.fill0] ++ r.lin.toArray ++ r.out.toArray ++
        r.prev.toArray ++ #[r.idx] ++ r.inw.toArray ++ r.cnt.toArray ++ #[r.rbc] := by
  obtain ⟨pc, fp, fword, fill1, om, orun, ob8, otok, oout, imm, fill0, lin, out, prev, idx, inw,
    cnt, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  simp [Vector.toList_push, Vector.toList_toArray]

theorem memRow_toArray {F : Type} (r : MemRow F) : (toElements r).toArray =
    #[r.m[0], r.m[1], r.idx, r.cntFin] := by
  obtain ⟨m, idx, cntFin⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec2_toList]
  simp

theorem bytecodeRow_toArray {F : Type} (r : BytecodeRow F) : (toElements r).toArray =
    #[r.idx, r.cntFin, r.opcode] ++ r.op.toArray := by
  obtain ⟨idx, cntFin, opcode, op⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  simp [Vector.toList_toArray]

/-! ### Through the index -/

variable {κ : ℕ}

/-- The reader through the index is the image's. -/
theorem readIn_powIndex (hκ : κ < 64) (img : MemoryImage κ) :
    readIn (powIndex κ) img = img.read := by
  funext a
  unfold readIn MemoryImage.read
  rw [gLogIn_powIndex hκ]

/-- The limbs through the index are the image's. -/
theorem limbsIn_powIndex (hκ : κ < 64) (img : MemoryImage κ) :
    limbsIn (powIndex κ) img = img.limbsAt := by
  funext a
  unfold limbsIn MemoryImage.limbsAt
  rw [readIn_powIndex hκ]
  cases img.read a <;> rfl

/-- The `KECCAK` message cells, in order. -/
theorem finRange_nine_map {α : Type} (f : Fin 9 → α) :
    (List.finRange 9).map f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8] := rfl

/-- The cells an instruction other than `KECCAK` reads, through the index, are `readAddrs`, each
read made. -/
theorem addrsIn_powIndex (hκ : κ < 64) (img : MemoryImage κ) (fp : K) {ins : LeanIsaInstruction}
    (h : ins.opcode ≠ .keccak) :
    addrsIn (powIndex κ) img fp ins = (readAddrs img fp ins).map some := by
  cases ins with
  | keccak => exact absurd rfl h
  | _ => simp [addrsIn, readAddrs, limbsIn_powIndex hκ]

/-- The cells a `KECCAK` reads, through the index: its thirteen reads in the circuit's order, a
read its flags leave off not made. -/
theorem addrsIn_keccak (memIdx : Std.HashMap UInt64 ℕ) (img : MemoryImage κ) (fp : K)
    (om : Vector K 6) (orun ob8 otok oout imm : K) (f : KeccakFlags) :
    addrsIn memIdx img fp (.keccak om orun ob8 otok oout imm f) =
      ((keccakGates f).zip (keccakAddrs fp om orun ob8 otok oout)).map fun x ↦
        if x.1 then some x.2 else none := by
  simp only [addrsIn, finRange_nine_map, keccakMessageOffset, keccakGates, keccakAddrs,
    KeccakFlagBits.skips]
  simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right, List.cons_append,
    List.nil_append]
  simp
  refine ⟨by by_cases h : f.dig = true <;> simp [h],
    by by_cases h1 : f.start = true <;> by_cases h2 : f.nodeR = true <;> simp [h1, h2],
    by by_cases h : f.nodeL = true <;> simp [h]⟩

/-! ### The counters -/

/-- Powers of `g` below `2^κ`, `κ < 64`, are distinct. -/
theorem gpow_inj (hκ : κ < 64) {i j : ℕ} (hi : i < 2 ^ κ) (hj : j < 2 ^ κ) :
    addressOfIndex i = addressOfIndex j ↔ i = j := by
  have hb : 2 ^ κ ≤ 2 ^ 63 := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨fun h ↦ gpow_injOn (by simp; omega) (by simp; omega) h, fun h ↦ h ▸ rfl⟩

/-- A counter array: `g` to the counter of each address, `2^κ` of them. -/
def CtrOk (κ : ℕ) (s : K → ℕ) (ctr : Array K) : Prop :=
  ctr.size = 2 ^ κ ∧ ∀ i (h : i < ctr.size), ctr[i] = g ^ s (addressOfIndex i)

/-- One read steps its cell's counter. -/
theorem ctrOk_modify (hκ : κ < 64) {s : K → ℕ} {ctr : Array K} (h : CtrOk κ s ctr) {i : ℕ}
    (hi : i < 2 ^ κ) :
    CtrOk κ (Function.update s (addressOfIndex i) (s (addressOfIndex i) + 1))
      (ctr.modify i (g * ·)) := by
  refine ⟨by rw [Array.size_modify, h.1], fun j hj ↦ ?_⟩
  have hj' : j < 2 ^ κ := by rw [Array.size_modify, h.1] at hj; exact hj
  rw [Array.getElem_modify]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, h.2 i (by rw [h.1]; exact hi), Function.update_self, pow_succ']
  · rw [ite_eq_right hij, h.2 j (by rw [h.1]; exact hj'), Function.update_of_ne]
    exact fun e ↦ hij ((gpow_inj hκ hj' hi).mp e).symm

/-- The counts of a sequence of reads, some not made: `g` to each made read's number, the reads
of its cell before it, `1` for a read not made. -/
def optCounts (s : K → ℕ) : List (Option K) → List K
  | [] => []
  | some a :: rest => g ^ s a :: optCounts (Function.update s a (s a + 1)) rest
  | none :: rest => 1 :: optCounts s rest

/-- With every read made, the counts are `g` to `readExps`. -/
theorem optCounts_map_some (s : K → ℕ) (l : List K) :
    optCounts s (l.map some) = (readExps s l).map (g ^ ·) := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp [optCounts, readExps, ih]

/-- The counts of gated reads are `gatedCnts`: a read made takes the next count, `cnt n`, from the
numbers of the reads made. -/
theorem optCounts_gated (cnt : ℕ → K) :
    ∀ (gl : List (Bool × K)) (s : K → ℕ) (n : ℕ),
      (∀ m, cnt (n + m) = g ^ (readExps s ((gl.filter (·.1)).map (·.2))).getD m 0) →
      optCounts s (gl.map fun x ↦ if x.1 then some x.2 else none) =
        gatedCnts cnt n (gl.map (·.1))
  | [], _, _, _ => rfl
  | (b, a) :: rest, s, n, h => by
    cases b with
    | false =>
      simp only [List.map_cons, Bool.false_eq_true, ↓reduceIte, optCounts, gatedCnts]
      refine congrArg _ (optCounts_gated cnt rest s n fun m ↦ ?_)
      simpa using h m
    | true =>
      simp only [List.map_cons, ↓reduceIte, optCounts, gatedCnts]
      have h0 := h 0
      simp only [Nat.add_zero, List.filter_cons, ↓reduceIte, List.map_cons, readExps,
        List.getD_cons_zero] at h0
      rw [h0]
      refine congrArg _ (optCounts_gated cnt rest _ (n + 1) fun m ↦ ?_)
      have hm := h (m + 1)
      simp only [List.filter_cons, ↓reduceIte, List.map_cons, readExps,
        List.getD_cons_succ] at hm
      rw [← hm]
      congr 1
      omega

/-- **The counts of a sequence of reads**, some not made: `optCounts`, the counters after them `g`
to `readBump` of the reads made. -/
theorem countReads_spec (hκ : κ < 64) :
    ∀ (as : List (Option K)) (s : K → ℕ) (cs ctr : Array K),
      (∀ a ∈ as.filterMap id, ∃ i, i < 2 ^ κ ∧ a = addressOfIndex i) → CtrOk κ s ctr →
      (countReads (powIndex κ) κ as cs ctr).1 = cs ++ (optCounts s as).toArray ∧
      CtrOk κ (readBump s (as.filterMap id)) (countReads (powIndex κ) κ as cs ctr).2
  | [], s, cs, ctr, _, h => by simp [countReads, optCounts, readBump, h]
  | none :: rest, s, cs, ctr, ha, h => by
    obtain ⟨h1, h2⟩ := countReads_spec hκ rest s (cs.push 1) ctr ha h
    simp only [countReads, optCounts]
    refine ⟨?_, h2⟩
    rw [h1]
    simp
  | some a :: rest, s, cs, ctr, ha, h => by
    obtain ⟨i, hi, rfl⟩ := ha a (by simp)
    have hg : gLogIn (powIndex κ) κ (addressOfIndex i) = some ⟨i, hi⟩ := by
      rw [gLogIn_powIndex hκ]
      exact (gLog?_spec hκ (i := ⟨i, hi⟩)).mpr rfl
    have hget : ctr.getD i 1 = g ^ s (addressOfIndex i) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.1]; exact hi),
        Option.getD_some, h.2]
    obtain ⟨h1, h2⟩ := countReads_spec hκ rest
      (Function.update s (addressOfIndex i) (s (addressOfIndex i) + 1))
      (cs.push (ctr.getD i 1)) (ctr.modify i (g * ·))
      (fun a ha' ↦ ha a (List.mem_cons_of_mem _ ha'))
      (ctrOk_modify hκ h hi)
    simp only [countReads, hg, optCounts]
    refine ⟨?_, h2⟩
    rw [h1, hget]
    simp

/-! ### The rows through the index -/

/-- The counts the pass gives a row of the witness: a `KECCAK`'s in the circuit's order
(`keccakCnt`), every other's as they are. -/
noncomputable def passCnt (r : PRow) : ℕ → K :=
  match r.sk.ins with
  | .keccak _ _ _ _ _ _ f => fun j ↦ (keccakCnt f r.cnt).toArray.getD j 1
  | _ => r.cnt

/-- The row the pass pushes for a row of the witness (`rowIn`, at its counts); a `KECCAK`'s is
partial, completed in the table's order by `keccakRowAt`. -/
noncomputable def passRow {κ : ℕ} (img : MemoryImage κ) (r : PRow) : Array K :=
  rowIn (powIndex κ) img r.sk.pc r.sk.fp (passCnt r) (g ^ r.bc) r.sk.ins

/-- **The pass's row through the index is `rowOf`**, for every instruction but `KECCAK`. -/
theorem passRow_eq_raw (hκ : κ < 64) (img : MemoryImage κ) (r : PRow)
    (h : r.sk.ins.opcode ≠ .keccak) : passRow img r = r.raw img := by
  obtain ⟨⟨pc, fp, ins, pos, prev, hint⟩, exps, bc⟩ := r
  unfold passRow passCnt PRow.raw
  cases ins with
  | keccak => exact absurd rfl h
  | xor oA oB oC =>
    simp only [rowIn, rowOf, rawRow, xorRow_toArray, xorRowOf, limbsIn_powIndex hκ]
  | mulNative oA oB oC =>
    simp only [rowIn, rowOf, rawRow, mulRow_toArray, mulRowOf, limbsIn_powIndex hκ]
  | setConstant o k =>
    simp only [rowIn, rowOf, rawRow, setRow_toArray, setRowOf]
    simp
  | deref o1 o2 o3 mode =>
    simp only [rowIn, rowOf, rawRow, derefRow_toArray, derefRowOf, limbsIn_powIndex hκ]
  | jump oc od of =>
    simp only [rowIn, rowOf, jumpRaw, rawRow, jumpRow_toArray, jumpRowOf, limbsIn_powIndex hκ]
    simp

/-- An array read through `getD` within its size is the array. -/
theorem ofFn_getD_toArray {n : ℕ} (v : Vector K n) (d : K) :
    Array.ofFn (fun j : Fin n ↦ v.toArray.getD j d) = v.toArray := by
  apply Array.ext (by simp)
  intro i h1 h2
  simp [Array.getD_eq_getD_getElem?]

/-- A vector of six is the array of its entries. -/
theorem vec6_toArray {F : Type} (v : Vector F 6) :
    v.toArray = #[v[0], v[1], v[2], v[3], v[4], v[5]] := by
  apply Array.ext (by simp)
  intro i h1 h2
  have : i < 6 := by simpa using h1
  interval_cases i <;> rfl

/-- A state's output words, as `keccakRowOf` lists them, are `outputWordsK`. -/
theorem ofFn_outputWordK (S : KeccakState) :
    (Vector.ofFn fun w : Fin 35 ↦ outputWordK S w).toArray = outputWordsK S := by
  have h35 : keccakOutputWords = 35 := by decide
  apply Array.ext (by simp [outputWordsK, outputWords, h35])
  intro i h1 h2
  have hi : i < 35 := by simpa using h1
  simp [outputWordK, outputWordsK, List.getD_eq_getElem?_getD, outputWords, h35]

/-- The previous words of a state, as `keccakRowOf` lists them, are the pass's. -/
theorem ofFn_prevWordK (S : KeccakState) :
    (Vector.ofFn fun j : Fin 29 ↦ prevWordK S j).toArray =
      (keccakPrevWords.map ((outputWordsK S).getD · 0)).toArray := by
  apply Array.ext (by simp [keccakPrevWords])
  intro j h1 h2
  have hj : j < 29 := by simpa using h1
  have hlt := keccakPrevWords_getD_lt j
  simp only [Vector.toArray_ofFn, Array.getElem_ofFn, List.getElem_toArray, List.getElem_map]
  have h35 : keccakOutputWords = 35 := by decide
  rw [prevWordK, ← List.getD_eq_getElem _ 0 (by simpa using h2), outputWordK,
    Array.getD_eq_getD_getElem?]
  have hlt' : keccakPrevWords[j]?.getD 0 < 35 := by simpa [List.getD_eq_getElem?_getD] using hlt
  simp [outputWordsK, outputWords, h35, List.getD_eq_getElem?_getD, List.getElem?_range hlt']

/-- The input words, as `keccakRowOf` lists them, are the pass's. -/
theorem ofFn_inputWordK (L : KeccakState) (F fill1 : K) :
    (Vector.ofFn fun i : Fin 39 ↦ inputWordK L F fill1 i).toArray =
      ((inputWords L F.lane fill1.lane).map K.ofLane).toArray := by
  have h39 : keccakInputWords = 39 := by decide
  apply Array.ext (by simp [inputWords, h39])
  intro i h1 h2
  have hi : i < 39 := by simpa using h1
  simp [inputWordK, List.getD_eq_getElem?_getD, inputWords, h39]

/-- **The completed `KECCAK` row**: where the step holds at its position after its previous state
(`keccakRow?`), `keccakRowAt` puts its row's columns before the counts `cnt` and `rbc`, the step's
output with it. -/
theorem keccakRowAt_eq (hκ : κ < 64) {prog : LeanIsaProgram} (img : MemoryImage κ) {p : ℕ}
    {prev out : KeccakState} {v : Vector UInt8 18} {pc fp : K} {om : Vector K 6}
    {orun ob8 otok oout imm : K} {f : KeccakFlags}
    (hf : prog.fetch pc = some (.keccak om orun ob8 otok oout imm f))
    (hk : keccakRow? prog img.read p prev v ⟨pc, fp⟩ = some out) (cnt : Vector K 13) (rbc : K) :
    keccakRowAt (powIndex κ) img p prev pc fp v (.keccak om orun ob8 otok oout imm f)
        (cnt.toArray ++ #[rbc]) =
      some (out, rawRow (keccakRowOf img pc fp om orun ob8 otok oout imm f p prev v cnt rbc)) := by
  obtain ⟨cells, input, hc, hi, rfl, htok, hsw, hw0, hw1, hmore⟩ := keccakRow?_facts hf hk
  have hat : keccakCellsAt img fp om orun ob8 f = cells := by simp [keccakCellsAt, hc]
  have hin : keccakInputAt img fp om orun ob8 imm f prev v = input := by
    simp [keccakInputAt, hat, hi]
  have hcell : ∀ a, (let l := limbsIn (powIndex κ) img a; E.ofLimbs l[0] l[1]) = LeanVM.Arithmetization.cellAt img a :=
    fun a ↦ by simp [LeanVM.Arithmetization.cellAt, limbsIn_powIndex hκ]
  have hfills : keccakFillsAt img fp om orun ob8 oout f =
      keccakFills f cells (LeanVM.Arithmetization.cellAt img (fp * oout)) (LeanVM.Arithmetization.cellAt img (fp * (g * oout))) := by
    rw [keccakFillsAt, hat]
  have hrow : rawRow (keccakRowOf img pc fp om orun ob8 otok oout imm f p prev v cnt rbc) =
      #[pc, fp, keccakFlagWord f, (keccakFills f cells (LeanVM.Arithmetization.cellAt img (fp * oout))
          (LeanVM.Arithmetization.cellAt img (fp * (g * oout)))).2, om[0], om[1], om[2], om[3], om[4], om[5], orun, ob8,
          otok, oout, imm, (keccakFills f cells (LeanVM.Arithmetization.cellAt img (fp * oout))
          (LeanVM.Arithmetization.cellAt img (fp * (g * oout)))).1] ++
        Array.ofFn (fun l : Fin 25 ↦ laneK input l) ++ outputWordsK (keccakF1600 input) ++
        (keccakPrevWords.map ((outputWordsK prev).getD · 0)).toArray ++ #[g ^ p] ++
        ((inputWords input (keccakFlagWord f).lane (keccakFills f cells (LeanVM.Arithmetization.cellAt img (fp * oout))
          (LeanVM.Arithmetization.cellAt img (fp * (g * oout)))).2.lane).map K.ofLane).toArray ++
        (cnt.toArray ++ #[rbc]) := by
    rw [rawRow, keccakRow_toArray, keccakRowOf]
    simp only [hin, hfills]
    rw [ofFn_outputWordK, ofFn_prevWordK, ofFn_inputWordK, vec6_toArray, Vector.toArray_ofFn]
    apply Array.toList_inj.mp
    simp only [Array.toList_append, List.append_assoc]
    rfl
  rw [hrow]
  unfold keccakRowAt
  rw [readIn_powIndex hκ]
  simp only [hc, hi, Option.bind_eq_bind, Option.bind_some, hcell]
  cases hs : f.sw with
  | none =>
    cases hl : f.linked <;> cases hw0' : f.w0 <;> cases hw1' : f.w1 <;> cases hm : f.more <;>
      simp_all
  | some c =>
    obtain ⟨h0, a, b, ha, hb, hwin⟩ := hsw c hs
    cases hl : f.linked <;> cases hm : f.more <;> simp_all

/-- **A `KECCAK` row through the index**: where the step of a row of the witness holds at its
position after its previous state with its hinted value (`keccakRow?`), `keccakRowAt` completes
the pass's row to `rowOf`'s, with the step's output. -/
theorem keccakRowAt_passRow (hκ : κ < 64) {prog : LeanIsaProgram} (img : MemoryImage κ) (r : PRow)
    {om : Vector K 6} {orun ob8 otok oout imm : K} {f : KeccakFlags}
    (hins : r.sk.ins = .keccak om orun ob8 otok oout imm f) (hf : prog.fetch r.sk.pc = some r.sk.ins)
    {out : KeccakState}
    (hk : keccakRow? prog img.read r.sk.pos r.sk.prev r.sk.hint r.sk.regs = some out) :
    keccakRowAt (powIndex κ) img r.sk.pos r.sk.prev r.sk.pc r.sk.fp r.sk.hint r.sk.ins
      (passRow img r) = some (out, r.raw img) := by
  rw [hins] at hf
  have hrow : passRow img r = (keccakCnt f r.cnt).toArray ++ #[g ^ r.bc] := by
    unfold passRow passCnt
    rw [hins]
    simp only [rowIn, ofFn_getD_toArray]
  rw [hrow, hins, keccakRowAt_eq hκ img hf hk, PRow.raw, rowOf, hins]
  rfl

/-! ### The rows of a list of skeletons, one more -/

/-- The rows of a list of skeletons with one more: the rows of the list, then the row of the last,
its reads numbered from the counters the list leaves. -/
theorem mkRows_concat (img : MemoryImage κ) (S : List Skel) (sk : Skel) :
    ∀ sm sb : K → ℕ, mkRows img sm sb (S ++ [sk]) = mkRows img sm sb S ++
      [⟨sk, readExps (readBump sm (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins))
          (readAddrs img sk.fp sk.ins), readBump sb (S.map (·.pc)) sk.pc⟩] := by
  induction S with
  | nil => intro sm sb; rfl
  | cons a S ih =>
    intro sm sb
    simp only [List.cons_append, mkRows, ih, List.flatMap_cons, readBump_append, List.map_cons]
    rfl

/-! ### The invariant of the pass -/

/-- The `KECCAK` steps the pass records for rows of the witness: each row's state, instruction
and partial row. -/
noncomputable def passSteps (img : MemoryImage κ) (R : List PRow) :
    List (Registers K × LeanIsaInstruction × Array K) :=
  (R.filter fun r ↦ r.sk.ins.opcode = .keccak).map fun r ↦ (r.sk.regs, r.sk.ins, passRow img r)

/-- What the pass has built after the steps of the skeletons `S`: each table's rows but
`KECCAK`'s are the raw rows of `S`'s rows of its opcode, the `KECCAK` steps are recorded in run
order with their partial rows, and the counters are `g` to the reads so far. -/
structure RowsInv (img : MemoryImage κ) (logSize : ℕ) (acc : Rows) (S : List Skel) : Prop where
  tabs_size : acc.tabs.size = 6
  tabs : ∀ op, op ≠ .keccak → (acc.tabs.getD (opTableIdx op) #[]).toList =
    ((mkRows img (fun _ ↦ 0) (fun _ ↦ 0) S).filter fun r ↦ r.sk.ins.opcode = op).map
      (PRow.raw img)
  keccakTab : acc.tabs.getD 5 #[] = #[]
  keccak : acc.keccak.toList = passSteps img (mkRows img (fun _ ↦ 0) (fun _ ↦ 0) S)
  mem : CtrOk κ (readBump (fun _ ↦ 0) (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) acc.mem
  bc : CtrOk logSize (readBump (fun _ ↦ 0) (S.map (·.pc))) acc.bc

/-- The table index of an opcode is below six. -/
theorem tableOf_lt (op : Opcode) : opTableIdx op < 6 := by cases op <;> decide

/-- Distinct opcodes have distinct tables. -/
theorem tableOf_inj {op op' : Opcode} (h : opTableIdx op = opTableIdx op') : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd h (by decide)

/-- The pass starts from the invariant. -/
theorem rowsInv_init (img : MemoryImage κ) (logSize : ℕ) :
    RowsInv img logSize ⟨Array.replicate 6 #[], Array.replicate (2 ^ κ) 1,
      Array.replicate (2 ^ logSize) 1, #[]⟩ [] := by
  refine ⟨by simp, fun op _ ↦ ?_, by simp, rfl, ⟨by simp, fun i h ↦ ?_⟩, ⟨by simp, fun i h ↦ ?_⟩⟩
  · have := tableOf_lt op
    simp [mkRows, Array.getD_eq_getD_getElem?, this]
  · simp [readBump]
  · simp [readBump]

/-- One read bumps its cell's counter. -/
theorem readBump_single {ι : Type} [DecidableEq ι] (s : ι → ℕ) (a : ι) :
    readBump s [a] = Function.update s a (s a + 1) := rfl

/-- `g` to a list of numbers, read with the default `1`, is `g` to the list read with `0`. -/
theorem getD_map_pow (l : List ℕ) (j : ℕ) : (l.map (g ^ ·)).toArray.getD j 1 = g ^ l.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases l[j]? <;> simp

/-- `gatedCnts` gives one count per gate. -/
theorem gatedCnts_length (cnt : ℕ → K) : ∀ (n : ℕ) (bs : List Bool),
    (gatedCnts cnt n bs).length = bs.length
  | _, [] => rfl
  | n, b :: bs => by simp [gatedCnts, gatedCnts_length cnt _ bs]

/-- A `KECCAK`'s gates, as the zip of its gates and addresses gives them. -/
theorem keccakZip_fst (f : KeccakFlags) (fp : K) (om : Vector K 6) (orun ob8 otok oout : K) :
    ((keccakGates f).zip (keccakAddrs fp om orun ob8 otok oout)).map (·.1) = keccakGates f := by
  simp [keccakGates, keccakAddrs]

/-- The pass's counts of a row of the witness are `passCnt`: the counts of its reads, some not
made, in the circuit's order. -/
theorem passCnt_eq (hκ : κ < 64) (img : MemoryImage κ) (sm : K → ℕ) (sk : Skel) (sb : ℕ) :
    (fun j ↦ (optCounts sm (addrsIn (powIndex κ) img sk.fp sk.ins)).toArray.getD j 1) =
      passCnt ⟨sk, readExps sm (readAddrs img sk.fp sk.ins), sb⟩ := by
  funext j
  by_cases hk : sk.ins.opcode = .keccak
  · obtain ⟨pc, fp, ins, pos, prev, hint⟩ := sk
    cases ins with
    | keccak om orun ob8 otok oout imm f =>
      rw [addrsIn_keccak, optCounts_gated (PRow.cnt ⟨⟨pc, fp, .keccak om orun ob8 otok oout imm f,
        pos, prev, hint⟩, readExps sm (readAddrs img fp (.keccak om orun ob8 otok oout imm f)), sb⟩)
        _ sm 0 (fun m ↦ by simp [PRow.cnt, readAddrs]), keccakZip_fst]
      simp only [passCnt, Arithmetization.keccakCnt]
      rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, List.getElem?_toArray,
        Vector.toArray_ofFn, Array.getElem?_ofFn]
      by_cases hj : j < 13
      · rw [dite_eq_left hj, Option.getD_some, List.getD_eq_getElem?_getD]
      · rw [dite_eq_right hj, List.getElem?_eq_none (by
          rw [gatedCnts_length]; simp [keccakGates]; omega)]
    | _ => exact absurd hk (by simp [LeanIsaInstruction.opcode])
  · rw [addrsIn_powIndex hκ img _ hk, optCounts_map_some, getD_map_pow]
    obtain ⟨pc, fp, ins, pos, prev, hint⟩ := sk
    cases ins <;> first | exact absurd rfl hk | rfl

/-- Gated reads, the ones made. -/
theorem filterMap_gated (l : List (Bool × K)) :
    (l.map fun x ↦ if x.1 = true then some x.2 else none).filterMap id =
      (l.filter (·.1)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨b, a⟩ := x
    cases b <;> simpa using ih

/-- The reads the pass makes are `readAddrs`. -/
theorem addrsIn_filterMap (hκ : κ < 64) (img : MemoryImage κ) (fp : K) (ins : LeanIsaInstruction) :
    (addrsIn (powIndex κ) img fp ins).filterMap id = readAddrs img fp ins := by
  by_cases hk : ins.opcode = .keccak
  · cases ins with
    | keccak om orun ob8 otok oout imm f =>
      rw [addrsIn_keccak, filterMap_gated]
      rfl
    | _ => exact absurd hk (by simp [LeanIsaInstruction.opcode])
  · rw [addrsIn_powIndex hκ img fp hk]
    simp

/-- One step of the pass, unfolded. -/
theorem stepRows_eq (memIdx : Std.HashMap UInt64 ℕ) (img : MemoryImage κ) (acc : Rows) (st : Step) :
    stepRows memIdx img acc st =
      let cs := countReads memIdx κ (addrsIn memIdx img st.fp st.ins) #[] acc.mem
      let row := rowIn memIdx img st.pc st.fp (fun j ↦ cs.1.getD j 1) (acc.bc.getD st.slot 1)
        st.ins
      if st.ins.opcode = .keccak then
        ⟨acc.tabs, cs.2, acc.bc.modify st.slot (g * ·), acc.keccak.push (⟨st.pc, st.fp⟩, st.ins, row)⟩
      else ⟨acc.tabs.modify (opTableIdx st.ins.opcode) (·.push row), cs.2,
        acc.bc.modify st.slot (g * ·), acc.keccak⟩ := rfl

/-- **One step keeps the invariant**, at the step's skeleton in the execution `t`, sound. -/
theorem rowsInv_step (hκ : κ < 64) {prog : LeanIsaProgram} {t : Execution prog} (img : MemoryImage κ)
    {acc : Rows} {S : List Skel} (h : RowsInv img prog.logSize acc S) {st : Step}
    (hst : StepOk prog img st) (hok : SkelOk prog img (st.toSkel t)) :
    RowsInv img prog.logSize (stepRows (powIndex κ) img acc st) (S ++ [st.toSkel t]) := by
  obtain ⟨hslot, hpc, -, -⟩ := hst
  set sk := st.toSkel t with hsk
  have hskfp : sk.fp = st.fp := rfl
  have hskins : sk.ins = st.ins := rfl
  set sm := readBump (fun _ ↦ 0) (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)
  set sb := readBump (fun _ ↦ 0) (S.map (·.pc))
  set r : PRow := ⟨sk, readExps sm (readAddrs img sk.fp sk.ins), sb sk.pc⟩ with hr
  have hvalid : ∀ a ∈ (addrsIn (powIndex κ) img st.fp st.ins).filterMap id,
      ∃ i, i < 2 ^ κ ∧ a = addressOfIndex i := by
    intro a ha
    rw [addrsIn_filterMap hκ] at ha
    obtain ⟨w, hw⟩ := readAddrs_valid_of_ok hok a ha
    obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff hκ img).mp hw
    exact ⟨i, i.isLt, hi⟩
  obtain ⟨hc1, hc2⟩ := countReads_spec hκ (addrsIn (powIndex κ) img st.fp st.ins) sm #[] acc.mem
    hvalid h.mem
  have hbc : acc.bc.getD st.slot 1 = g ^ sb st.pc := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.bc.1]; exact hslot),
      Option.getD_some, h.bc.2, hpc]
  have hrow : rowIn (powIndex κ) img st.pc st.fp
      (fun j ↦ (countReads (powIndex κ) κ (addrsIn (powIndex κ) img st.fp st.ins) #[]
        acc.mem).1.getD j 1) (acc.bc.getD st.slot 1) st.ins = passRow img r := by
    have hcnt : (fun j ↦ (countReads (powIndex κ) κ (addrsIn (powIndex κ) img st.fp st.ins) #[]
        acc.mem).1.getD j 1) = passCnt r := by
      rw [← passCnt_eq hκ img sm sk]
      funext j
      rw [hc1, Array.empty_append]
      rfl
    rw [hcnt, hbc]
    rfl
  have hcat : mkRows img (fun _ ↦ 0) (fun _ ↦ 0) (S ++ [sk]) =
      mkRows img (fun _ ↦ 0) (fun _ ↦ 0) S ++ [r] := mkRows_concat img S sk _ _
  have hmem' : CtrOk κ (readBump (fun _ ↦ 0) ((S ++ [sk]).flatMap fun sk ↦ readAddrs img sk.fp sk.ins))
      (countReads (powIndex κ) κ (addrsIn (powIndex κ) img st.fp st.ins) #[] acc.mem).2 := by
    rw [List.flatMap_append, readBump_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← addrsIn_filterMap hκ]
    exact hc2
  have hbc' : CtrOk prog.logSize (readBump (fun _ ↦ 0) ((S ++ [sk]).map (·.pc)))
      (acc.bc.modify st.slot (g * ·)) := by
    have := ctrOk_modify (LeanVM.Protocol.Halting.logSize_lt prog) h.bc hslot
    rw [← hpc] at this
    rw [List.map_append, readBump_append, List.map_cons, List.map_nil, readBump_single]
    exact this
  have hrins : r.sk.ins = st.ins := rfl
  rw [stepRows_eq]
  split_ifs with hk
  · refine ⟨h.tabs_size, fun op hop ↦ ?_, h.keccakTab, ?_, hmem', hbc'⟩
    · rw [h.tabs op hop, hcat, List.filter_append, List.map_append]
      simp [hrins, hk, Ne.symm hop]
    · rw [Array.toList_push, h.keccak, hcat, passSteps, passSteps, List.filter_append,
        List.map_append, hrow]
      simp only [List.filter_cons, List.filter_nil, hrins, hk, decide_true, ↓reduceIte,
        List.map_cons, List.map_nil]
      rfl
  · have hlt := tableOf_lt st.ins.opcode
    refine ⟨by simp [h.tabs_size], fun op hop ↦ ?_, ?_, ?_, hmem', hbc'⟩
    · rw [hcat, List.filter_append, List.map_append]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
        (by rw [Array.size_modify, h.tabs_size]; exact tableOf_lt op), Option.getD_some,
        Array.getElem_modify]
      have hold := h.tabs op hop
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
        (by rw [h.tabs_size]; exact tableOf_lt op), Option.getD_some] at hold
      by_cases hop' : st.ins.opcode = op
      · rw [ite_eq_left (by rw [hop']), Array.toList_push, hold, hrow,
          passRow_eq_raw hκ img r hk]
        simp [hrins, hop']
      · rw [ite_eq_right (fun e ↦ hop' (tableOf_inj e)), hold]
        simp [hrins, hop']
    · have h5 : opTableIdx st.ins.opcode ≠ 5 := fun e ↦ hk (tableOf_inj (e.trans rfl))
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
        (by rw [Array.size_modify, h.tabs_size]; omega), Option.getD_some, Array.getElem_modify,
        ite_eq_right h5]
      have := h.keccakTab
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.tabs_size]; omega),
        Option.getD_some] at this
      exact this
    · rw [h.keccak, hcat, passSteps, passSteps, List.filter_append, List.map_append]
      simp [hrins, hk]

/-- **The rows of a valid run's steps.** Over steps that each fetch, execute and, at their
skeletons in `t`, are sound, the pass holds the raw rows of the rows of their skeletons in every
table but `KECCAK`, the `KECCAK` steps in run order, and counters `g` to the finalize counts. -/
theorem rowsInv_rowsOf (hκ : κ < 64) {prog : LeanIsaProgram} {t : Execution prog}
    (img : MemoryImage κ) (L : List Step)
    (hL : ∀ st ∈ L, StepOk prog img st ∧ SkelOk prog img (st.toSkel t)) :
    RowsInv img prog.logSize (rowsOf (powIndex κ) img prog.logSize L.toArray)
      (L.map (Step.toSkel t)) := by
  unfold rowsOf
  rw [List.foldl_toArray]
  suffices ∀ (L₁ L₂ : List Step) (acc : Rows),
      (∀ st ∈ L₂, StepOk prog img st ∧ SkelOk prog img (st.toSkel t)) →
      RowsInv img prog.logSize acc (L₁.map (Step.toSkel t)) →
      RowsInv img prog.logSize (L₂.foldl (stepRows (powIndex κ) img) acc)
        ((L₁ ++ L₂).map (Step.toSkel t)) from
    this [] L _ hL (rowsInv_init img prog.logSize)
  intro L₁ L₂
  induction L₂ generalizing L₁ with
  | nil => intro acc _ h; simpa using h
  | cons st rest ih =>
    intro acc hrest h
    have hs := hrest st List.mem_cons_self
    have h' := rowsInv_step hκ img h hs.1 hs.2
    have := ih (L₁ ++ [st]) _ (fun st' hs' ↦ hrest st' (List.mem_cons_of_mem _ hs'))
      (by simpa using h')
    simpa using this

end

/-!
## The instance's columns of the stack of a witness

For a witness `w` at the sizes it carries (`witnessSizes w hp`), the instance's column `c` read
off `stackOf` is, cell by cell (`x < 2^τ`):

* a committed column: the witness's column (`column_toArray_committed`, from `column_stackOf`);
* a column of an opcode table that is not derived: the table's cells (`column_toArray_table`),
  the `KECCAK` input lanes and spare columns through `QKECCAK`'s slots (`keccakWitness_getElem`),
  a padding row zero;
* a `KECCAK` derived column, read off `QKECCAK` by the instance (`LeanIsa/Complete.lean`): an
  output word that of Keccak-f[1600] of the row's input lanes (`outCol_stackOf`), a previous lane
  the row before's (`prevCol_stackOf`), the index `g^x` (`column_idxCol`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol LeanVM.Protocol.LeanIsa
open Air.Flat (EnsembleWitness)

/-- A missing row's cells are zero. -/
theorem cellOf_of_le {t : Air.Flat.Table K} {x : ℕ} (h : t.table.length ≤ x) (i : ℕ) :
    cellOf t x i = 0 := by
  simp [cellOf, List.getElem?_eq_none h]

/-- The opcode table of a column of table `opIdx j`. -/
theorem opIdx_inj {j j' : Fin 6} (h : opIdx j = opIdx j') : j = j' := by
  have := congrArg Fin.val h
  simp only [opIdx] at this
  exact Fin.ext (by omega)

/-- A column of the `KECCAK` table in `16 … 40` is an input lane. -/
theorem eq_inCol {i : Fin (width (opIdx 5))} (h : 16 ≤ i.val) (h' : i.val < 41) :
    (⟨opIdx 5, i⟩ : Col) = inCol ⟨i.val - 16, by omega⟩ := by
  unfold inCol
  congr 1
  exact Fin.ext (by simp; omega)

variable {prog : LeanIsaProgram} {κ : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))
  (hp : 0 < (imageOf w.data).1)

/-- An input lane of a witness, at the sizes it carries, is its cell, a padding row's zero. -/
theorem inLaneOf_eq (x : ℕ) (l : Fin 25) :
    inLaneOf prog (witnessSizes w hp) w x l = cellOf (tableAt w 5) x (16 + l) := by
  unfold inLaneOf
  split_ifs with hx
  · rfl
  · exact (cellOf_of_le (Nat.not_lt.mp hx) _).symm

/-- **A committed column of the stack is the witness's column.** -/
theorem column_toArray_committed (c : Col) (h : ¬ IsVirtual c) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
        c).values.toArray = (witnessColumn prog (witnessSizes w hp) w c).toArray := by
  refine congrArg Vector.toArray (Vector.ext fun x hx ↦ ?_)
  exact column_stackOf prog (witnessSizes w hp) w c h ⟨x, hx⟩

/-- Cell `x` of input lane `l` of the stack is the row's cell. -/
theorem column_getElem_in (l : Fin 25) (x : ℕ) (hx : x < 2 ^ (witnessSizes w hp).τ 5) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
        (inCol l)).values[x]'hx = cellOf (tableAt w 5) x (16 + l) := by
  have h1 := column_inCol prog (witnessSizes w hp) (stackOf prog (witnessSizes w hp) w) l ⟨x, hx⟩
  rw [word_stackOf prog (witnessSizes w hp) w l (by omega) ⟨x, hx⟩,
    keccakWitness_getElem prog (witnessSizes w hp) w l (by omega) x hx, dite_eq_left l.isLt,
    inLaneOf_eq w hp] at h1
  exact h1

/-- Cell `x` of a spare column of the stack is the row's cell. -/
theorem column_getElem_spare (c : Col) (h : IsSpare c) (x : ℕ)
    (hx : x < 2 ^ (witnessSizes w hp).τ 5) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
        c).values[x]'(by
          show x < 2 ^ kappa prog (witnessSizes w hp) c
          rw [kappa_of_isVirtual prog _ h.isVirtual]; exact hx) =
      cellOf (tableAt w 5) x c.2 := by
  obtain ⟨h50, hcol⟩ := qSlot_spare h
  have h1 := column_spare prog (witnessSizes w hp) (stackOf prog (witnessSizes w hp) w) c h
    ⟨x, hx⟩
  rw [word_stackOf prog (witnessSizes w hp) w _ (qSlot c).isLt ⟨x, hx⟩,
    keccakWitness_getElem prog (witnessSizes w hp) w _ (qSlot c).isLt x hx,
    dite_eq_right (by omega), dite_eq_right (by omega), hcol] at h1
  exact h1

/-- **A column of an opcode table that is not derived** is the table's cells, a padding row
zero. -/
theorem column_toArray_table (j : Fin 6) (i : Fin (width (opIdx j)))
    (hd : ¬ IsDerived ⟨opIdx j, i⟩) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
        ⟨opIdx j, i⟩).values.toArray =
      Array.ofFn (n := 2 ^ (witnessSizes w hp).τ j) fun x ↦
        cellOf (tableAt w ⟨j, by omega⟩) x i := by
  by_cases hv : IsVirtual ⟨opIdx j, i⟩
  · obtain rfl : j = 5 := opIdx_inj hv.1
    rcases hv.cases with hl | hs | hd'
    · have h13 : 16 ≤ i.val := hl.2.1
      have h38 : i.val < 41 := hl.2.2
      refine (congrArg (fun c : Col ↦ ((leanIsaInstance prog (witnessSizes w hp)).column
        (stackOf prog (witnessSizes w hp) w) c).values.toArray) (eq_inCol h13 h38)).trans ?_
      refine Array.ext (by simp only [Vector.size_toArray, Array.size_ofFn]; rfl)
        fun x h1 h2 ↦ ?_
      have hx : x < 2 ^ (witnessSizes w hp).τ 5 := by simpa using h2
      rw [Array.getElem_ofFn, Vector.getElem_toArray]
      exact (column_getElem_in w hp ⟨i.val - 16, by omega⟩ x hx).trans
        (congrArg (cellOf (tableAt w 5) x) (by simp; omega))
    · refine Array.ext (by simp only [Vector.size_toArray, Array.size_ofFn]; rfl)
        fun x h1 h2 ↦ ?_
      have hx : x < 2 ^ (witnessSizes w hp).τ 5 := by simpa using h2
      rw [Array.getElem_ofFn, Vector.getElem_toArray]
      exact column_getElem_spare w hp _ hs x hx
    · exact absurd hd' hd
  · exact (column_toArray_committed w hp _ hv).trans rfl

end

/-!
## The columns of an execution

`traceWitness prog input t` is the specification's witness of an execution (`skelWitness` of its
run's skeletons, a child's witness by `childFor_trace`), `traceSizes` the sizes it carries, and
`traceRows t` the executable pass over the run's steps. On a valid execution:

* the pass's tables are the witness's opcode tables, row for row (`tabs_trace`), its counters the
  memory and bytecode blocks' finalize counts;
* the sizes are the trace's memory log-size and the pass's row counts (`logMem_trace`,
  `rows_trace`);
* **every column** (`cols_trace`): `colsOf` at the verifier's number of an instance column is that
  column of the stack of the witness, the `KECCAK` output lanes the instance's derived columns.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Halting
open Air.Flat (EnsembleWitness)

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-! ### The specification's witness and the executable pass -/

/-- What `skelWitness` needs of an execution: its memory within the address space and every
opcode's rows within the rows' cap (Clean's tables hold at most `2^64` rows). A valid execution
within the committed-size cap has them (`traceBounds_of`). -/
def TraceBounds (t : Execution prog) : Prop :=
  t.logMemorySize ≤ maxLogMem ∧ ∀ op, Skel.count op t.runSkels ≤ 2 ^ maxLogRows

/-- A valid execution within the committed-size cap is within `skelWitness`'s bounds. -/
theorem traceBounds_of (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30) :
    TraceBounds t := by
  refine ⟨hv.1.2.1, fun op ↦ ?_⟩
  have hcount : ∀ op, t.opcodeCount op = t.runRows op := Execution.count_eq_runRows hv.2.1
  have hheight : 2 ^ Nat.clog 2 (t.opcodeCount op) ≤ t.committedSize := by
    have : 0 < 2 ^ prog.logSize := Nat.two_pow_pos _
    have hk : 2 ^ Nat.clog 2 (t.opcodeCount .keccak) ≤ 2 ^ max (Nat.clog 2 (t.opcodeCount
        .keccak)) 9 :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    simp only [Execution.committedSize_eq_clog]
    cases op <;> omega
  have h28 : (2 : ℕ) ^ 30 ≤ 2 ^ maxLogRows := Nat.pow_le_pow_right (by norm_num) (by decide)
  rw [Execution.count_runSkels, ← hcount]
  exact (Nat.le_pow_clog (by norm_num) _).trans ((hheight.trans hcap).trans h28)

/-- Some witness at every memory log-size: `skelWitness` of no skeletons within the address
space, `witnessOf` past it. `traceWitness`'s value off `TraceBounds`, where nothing reads it. -/
theorem nonempty_witness (prog : LeanIsaProgram) (κ : ℕ) :
    Nonempty (EnsembleWitness (leanIsaEnsemble prog κ)) := by
  by_cases hκ : κ ≤ maxLogMem
  · exact ⟨skelWitness prog ⟨fun _ ↦ 0⟩ (fun _ ↦ 0) [] hκ fun op ↦ by
      simp [Skel.count, Skel.onTable]⟩
  · exact ⟨witnessOf prog ⟨κ, by unfold maxLogMem at hκ; omega, fun _ ↦ 0⟩
      ⟨(Vector.replicate _ 0 : Vector K _)⟩⟩

open Classical in
/-- **The specification's witness of an execution**: the rows of its run's skeletons, its image,
the program (`skelWitness`; a child's witness by `childFor_trace`), at the execution's memory
log-size, within `skelWitness`'s bounds (`TraceBounds`; any witness off them). -/
noncomputable def traceWitness (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) :
    EnsembleWitness (leanIsaEnsemble prog t.logMemorySize) :=
  if h : TraceBounds t then skelWitness prog input t.memory t.runSkels h.1 h.2
  else Classical.choice (nonempty_witness prog _)

/-- Within the bounds, the specification's witness is `skelWitness` of the run's skeletons. -/
theorem traceWitness_eq (h : TraceBounds t) :
    traceWitness prog input t = skelWitness prog input t.memory t.runSkels h.1 h.2 := by
  unfold traceWitness
  rw [dite_eq_left h]

/-- The executable pass over the steps of an execution's run. -/
noncomputable def passRows (t : Execution prog) : Rows :=
  rowsOf (powIndex t.logMemorySize) t.memory prog.logSize (traceSteps t).toArray

/-- The rows of an execution: the pass's, its `KECCAK` table the witness's (`keccakPRows`, its
rows by position), as `keccakTable` puts it (`keccakTable_trace`). -/
noncomputable def traceRows (t : Execution prog) : Rows :=
  { passRows t with
    tabs := (passRows t).tabs.set! 5 ((keccakPRows t).map (PRow.raw t.memory)).toArray }

/-- A valid execution's memory is within `addressIndex?`'s address space. -/
theorem κ_lt_of_valid (hv : ValidExecution prog input t) : t.logMemorySize < 64 := by
  have := hv.1.2.1; unfold maxLogMem at this; omega

/-- The steps of a valid run are sound at their skeletons. -/
theorem skelOk_traceSteps (hv : ValidExecution prog input t) :
    ∀ st ∈ traceSteps t, SkelOk prog t.memory (st.toSkel t) := by
  intro st hst
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hst
  exact skAt_ok hv (List.mem_range.mp hk)

/-- The pass over a valid run keeps the invariant at the run's skeletons. -/
theorem rowsInv_trace (hv : ValidExecution prog input t) :
    RowsInv t.memory prog.logSize (passRows t) t.runSkels := by
  have := rowsInv_rowsOf (t := t) (κ_lt_of_valid hv) t.memory (traceSteps t)
    fun st hst ↦ ⟨stepOk_traceSteps hv.2.1 st hst, skelOk_traceSteps hv st hst⟩
  rwa [runSkels_eq_steps hv.2.1] at this

/-- The rows of the opcode tables of `skelWitness`. -/
theorem tableAt_skelWitness {κ : ℕ} (img : MemoryImage κ) (S : List Skel) (hκ : κ ≤ maxLogMem)
    (hrows : ∀ op, Skel.count op S ≤ 2 ^ maxLogRows) (j : Fin 6) :
    (tableAt (skelWitness prog input img S hκ hrows) ⟨j, by omega⟩).table =
      Arithmetization.opRows img (skelRows img S) (tableOpcode j) := by
  rw [skelWitness_tableAt_table]
  fin_cases j <;> rfl

/-- A table other than `KECCAK` keeps its rows' order. -/
theorem opOrder_of_ne {op : Opcode} (h : op ≠ .keccak) (l : List PRow) : opOrder op l = l := by
  cases op <;> first | exact absurd rfl h | rfl

/-- The table of the opcode of table `j` is `j`. -/
theorem tableOf_tableOpcode (j : Fin 6) : opTableIdx (tableOpcode j) = j := by
  fin_cases j <;> rfl

/-- **The tables of an execution are the witness's opcode tables**: the pass's, and the
witness's `KECCAK` table. -/
theorem tabs_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (j : Fin 6) :
    ((traceRows t).tabs.getD j #[]).toList =
      (tableAt (traceWitness prog input t) ⟨j, by omega⟩).table := by
  have hI := rowsInv_trace hv
  rw [traceWitness_eq hb, tableAt_skelWitness]
  unfold traceRows
  dsimp only
  by_cases hj : j = 5
  · subst hj
    simp [Array.getD_eq_getD_getElem?, hI.tabs_size]
    rfl
  · have hne : (5 : ℕ) ≠ j := fun e ↦ hj (Fin.ext e.symm)
    have hop : tableOpcode j ≠ .keccak := fun e ↦ hj (by
      have := tableOf_tableOpcode j; rw [e] at this; exact Fin.ext this.symm)
    rw [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      ite_eq_right hne, ← Array.getD_eq_getD_getElem?]
    have h := hI.tabs (tableOpcode j) hop
    rw [tableOf_tableOpcode] at h
    rw [h, Arithmetization.opRows, opPRows, opOrder_of_ne hop]
    rfl

/-! ### The `KECCAK` table -/

/-- Taking the step at `r` out of steps that are, up to order, `x` and others at other registers
gives `x` and the others. -/
theorem takeStep_perm {pending L : List (Registers K × LeanIsaInstruction × Array K)}
    {x : Registers K × LeanIsaInstruction × Array K} (hp : pending.Perm (x :: L))
    (hx : ∀ y ∈ L, y.1 ≠ x.1) :
    ∃ rest, takeStep x.1 pending = some (x.2, rest) ∧ rest.Perm L := by
  have hmem : x ∈ pending := hp.symm.mem_iff.mp List.mem_cons_self
  obtain ⟨i, hi⟩ : ∃ i, pending.findIdx? (fun y ↦ decide (y.1 = x.1)) = some i := by
    cases h : pending.findIdx? (fun y ↦ decide (y.1 = x.1)) with
    | none => exact absurd ((List.findIdx?_eq_none_iff.mp h) x hmem) (by simp)
    | some i => exact ⟨i, rfl⟩
  obtain ⟨hlt, hpi, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
  have hpi' : pending[i].1 = x.1 := by simpa using hpi
  have hxi : pending[i] = x := by
    rcases List.mem_cons.mp (hp.mem_iff.mp (List.getElem_mem hlt)) with h | h
    · exact h
    · exact absurd hpi' (hx _ h)
  refine ⟨pending.eraseIdx i, ?_, ?_⟩
  · unfold takeStep
    rw [hi]
    simp [List.getElem?_eq_getElem hlt, hxi]
  · have h1 := List.getElem_cons_eraseIdx_perm hlt
    rw [hxi] at h1
    exact (h1.trans hp).cons_inv

/-- The pass's `KECCAK` steps are the witness's `KECCAK` rows', up to order. -/
theorem passSteps_perm (t : Execution prog) :
    (passSteps t.memory (skelRows t.memory t.runSkels)).Perm
      ((keccakPRows t).map fun r ↦ (r.sk.regs, r.sk.ins, passRow t.memory r)) := by
  unfold passSteps keccakPRows opPRows
  exact ((opOrder_perm .keccak _).map _).symm

/-- The witness's `KECCAK` rows are at the trace's table's states, in its order. -/
theorem keccakPRows_regs (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact) :
    (keccakPRows t).map (·.sk.regs) = t.keccakRows.map (·.1) := by
  refine List.ext_getElem (by rw [List.length_map, List.length_map, keccakPRows_length hv hex])
    fun p h1 h2 ↦ ?_
  have hp : p < (keccakPRows t).length := by simpa using h1
  obtain ⟨k, -, hsk, -, hpr, hrow, -⟩ := keccakPRows_get hv hex hp
  rw [List.getElem_map, List.getElem_map, hsk, skAt_regs, hrow]

/-- **`keccakTable` puts the `KECCAK` rows in the trace's order**, from position `p` on: the raw
rows of the witness's `KECCAK` table from `p`, each after the state the row before leaves. -/
theorem keccakRowsFrom_trace (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact) :
    ∀ (m p : ℕ), m + p = t.keccakRows.length →
      ∀ (pending : List (Registers K × LeanIsaInstruction × Array K)) (acc : Array (Array K)),
      pending.Perm (((keccakPRows t).drop p).map fun r ↦ (r.sk.regs, r.sk.ins,
        passRow t.memory r)) →
      keccakRowsFrom (powIndex t.logMemorySize) t.memory (t.keccakRows.drop p) p (t.keccakPrev p)
          pending acc =
        some (acc ++ (((keccakPRows t).drop p).map (PRow.raw t.memory)).toArray) := by
  have hlen := keccakPRows_length hv hex
  have hregs := keccakPRows_regs hv hex
  have hnd : (t.keccakRows.map (·.1)).Nodup :=
    hex.nodup_iff.mp (keccakStepsInRun_facts _ _ hv.2.1).1
  intro m
  induction m with
  | zero =>
    intro p hp pending acc hpend
    rw [Nat.zero_add] at hp
    subst hp
    have hd : (keccakPRows t).drop t.keccakRows.length = [] :=
      List.drop_eq_nil_of_le (by rw [hlen])
    rw [hd, List.map_nil] at hpend
    rw [List.drop_length, hd, List.perm_nil.mp hpend]
    simp [keccakRowsFrom]
  | succ m ih =>
    intro p hp pending acc hpend
    have hpl : p < t.keccakRows.length := by omega
    have hpk : p < (keccakPRows t).length := by omega
    obtain ⟨k, hk, hsk, hpos, hpr, hrow, om, orun, ob8, otok, oout, imm, f, hf⟩ :=
      keccakPRows_get hv hex hpk
    have hpos' : (keccakPRows t)[p].sk.pos = p := by rw [hsk]; exact hpos
    have hins : (keccakPRows t)[p].sk.ins = .keccak om orun ob8 otok oout imm f := by
      rw [hsk]
      exact skAt_ins hf
    have hrp : (keccakPRows t)[p].sk.regs = t.keccakRows[p].1 := by
      rw [hsk, skAt_regs, hrow]
    have hhint : (keccakPRows t)[p].sk.hint = t.keccakRows[p].2 := by
      rw [hsk, skAt_hint, ← hsk, hpos', keccakHintAt_eq hpl]
    have hprev : (keccakPRows t)[p].sk.prev = t.keccakPrev p := by
      rw [hsk, skAt_prev, hpos]
    have hfetch : prog.fetch (keccakPRows t)[p].sk.pc = some (keccakPRows t)[p].sk.ins := by
      rw [hins, hsk]
      exact hf
    have hkr : keccakRow? prog t.memory.read (keccakPRows t)[p].sk.pos (keccakPRows t)[p].sk.prev
        (keccakPRows t)[p].sk.hint (keccakPRows t)[p].sk.regs = some (t.keccakPrev (p + 1)) := by
      have hh := keccakRowsHold_get hv.2.2.2.2 p hpl
      rw [Nat.zero_add] at hh
      rw [hpos', hprev, hrp, hhint]
      exact hh
    have hat := keccakRowAt_passRow (κ_lt_of_valid hv) t.memory _ hins hfetch hkr
    rw [hpos', hprev] at hat
    rw [List.drop_eq_getElem_cons hpk, List.map_cons] at hpend
    have hx : ∀ y ∈ ((keccakPRows t).drop (p + 1)).map fun r ↦ (r.sk.regs, r.sk.ins,
        passRow t.memory r), y.1 ≠ ((keccakPRows t)[p].sk.regs, (keccakPRows t)[p].sk.ins,
          passRow t.memory (keccakPRows t)[p]).1 := by
      intro y hy e
      obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hy
      have hpl' : p < (t.keccakRows.map (·.1)).length := by simpa using hpl
      have hin : r'.sk.regs ∈ (t.keccakRows.map (·.1)).drop (p + 1) := by
        rw [← hregs, ← List.map_drop]
        exact List.mem_map_of_mem hr'
      have hnd' := (List.drop_eq_getElem_cons hpl' ▸ hnd.sublist (List.drop_sublist p _) :
        ((t.keccakRows.map (·.1))[p] :: (t.keccakRows.map (·.1)).drop (p + 1)).Nodup)
      have e' : r'.sk.regs = (t.keccakRows.map (·.1))[p] := by
        rw [List.getElem_map]; exact e.trans hrp
      rw [e'] at hin
      exact (List.nodup_cons.mp hnd').1 hin
    obtain ⟨rest, htake, hrest⟩ := takeStep_perm hpend hx
    rw [hhint] at hat
    have hat' : keccakRowAt (powIndex t.logMemorySize) t.memory p (t.keccakPrev p)
        (keccakPRows t)[p].sk.regs.pc (keccakPRows t)[p].sk.regs.fp t.keccakRows[p].2
        (keccakPRows t)[p].sk.ins (passRow t.memory (keccakPRows t)[p]) =
        some (t.keccakPrev (p + 1), (keccakPRows t)[p].raw t.memory) := hat
    rw [List.drop_eq_getElem_cons hpl, keccakRowsFrom]
    have hkp : t.keccakRows[p] = ((keccakPRows t)[p].sk.regs, t.keccakRows[p].2) := by
      rw [hrp]
    rw [hkp]
    simp only [htake, Option.bind_eq_bind, Option.bind_some, hat']
    have e : (keccakPRows t).drop p = (keccakPRows t)[p] :: (keccakPRows t).drop (p + 1) :=
      List.drop_eq_getElem_cons hpk
    rw [ih (p + 1) (by omega) rest _ hrest, e]
    simp [List.drop_eq_getElem_cons (l := (keccakPRows t).map (PRow.raw t.memory))
      (by simpa using hpk)]

/-- **The `KECCAK` table of an execution**: `keccakTable` of the pass in the trace's order is the
rows of the execution. -/
theorem keccakTable_trace (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact) :
    keccakTable (powIndex t.logMemorySize) t.memory t.keccakRows (passRows t) =
      some (traceRows t) := by
  unfold keccakTable
  have hprev : t.keccakPrev 0 = zeroState := rfl
  have h := keccakRowsFrom_trace hv hex t.keccakRows.length 0 (by simp) (passRows t).keccak.toList
    #[] (by rw [(rowsInv_trace hv).keccak]; exact passSteps_perm t)
  rw [List.drop_zero, hprev] at h
  rw [h]
  simp [traceRows]

/-! ### The sizes -/

/-- The witness's memory log-size is the trace's. -/
theorem traceWitness_logSize (hb : TraceBounds t) :
    (imageOf (traceWitness prog input t).data).1 = t.logMemorySize := by
  rw [traceWitness_eq hb, imageOf_skelWitness]

/-- The witness has at least two memory cells. -/
theorem traceWitness_pos (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    0 < (imageOf (traceWitness prog input t).data).1 := by
  rw [traceWitness_logSize hb]
  have := hv.1.1
  unfold minLogMem at this
  omega

/-- **The sizes of an execution**: those its specification witness carries (`witnessSizes`); a
placeholder when it carries none (never, on a valid execution). -/
noncomputable def traceSizes (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) :
    Sizes :=
  if h : 0 < (imageOf (traceWitness prog input t).data).1 then
    witnessSizes (traceWitness prog input t) h
  else ⟨1, Nat.one_pos, fun _ ↦ 0⟩

theorem traceSizes_eq (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    traceSizes prog input t =
      witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb) := by
  unfold traceSizes
  rw [dite_eq_left (traceWitness_pos hv hb)]

/-- The memory log-size is the trace's. -/
theorem logMem_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    (traceSizes prog input t).logMem = t.logMemorySize := by
  rw [traceSizes_eq hv hb]
  exact traceWitness_logSize hb

/-- The row counts are the pass's tables' sizes. -/
theorem rows_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (j : Fin 6) :
    (traceSizes prog input t).rows j = ((traceRows t).tabs.getD j #[]).size := by
  rw [traceSizes_eq hv hb, ← Array.length_toList, tabs_trace hv hb j]
  rfl

/-- The pass's row counts, as a list, are the sizes'. -/
theorem rowsList_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    (traceRows t).tabs.toList.map (·.size) = List.ofFn (traceSizes prog input t).rows := by
  have h6 : (traceRows t).tabs.size = 6 := by
    simp [traceRows, (rowsInv_trace hv).tabs_size]
  apply List.ext_getElem (by simp [h6])
  intro i h1 h2
  have hi : i < 6 := by simpa [h6] using h1
  rw [List.getElem_map, List.getElem_ofFn, rows_trace hv hb ⟨i, hi⟩, Array.getElem_toList]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (h6 ▸ hi)]

/-! ### Cells -/

/-- A table read through the pass is the witness's table. -/
theorem cellAt_eq {R : Array (Array K)} {T : Air.Flat.Table K} (h : R.toList = T.table) (x i : ℕ) :
    cellAt R x i = cellOf T x i := by
  unfold cellAt cellOf
  rw [← h, Array.getElem?_toList]

/-- The twelve-round states of the pass. -/
theorem midStates_getD (R : Array (Array K)) (h x : ℕ) (hx : x < 2 ^ h) :
    (midStates R h).getD x zeroState =
      keccakSegment 0 (laneState fun l : Fin 25 ↦ cellAt R x (16 + l.val)) := by
  have hin : Protocol.Verifier.keccakIn = 16 := by decide +kernel
  simp only [midStates, inState, hin, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hx,
    dite_true, Option.getD_some]
  split_ifs with hr
  · rfl
  · have hz : (fun l : Fin 25 ↦ cellAt R x (16 + l.val)) = fun _ ↦ 0 := funext fun l ↦ by
      simp [cellAt, Array.getElem?_eq_none (Nat.not_lt.mp hr)]
    rw [hz, Semantics.laneState_zero]
    rfl

/-- The memory block's cells. -/
theorem memCell_trace (hb : TraceBounds t) (x : ℕ) (hx : x < 2 ^ t.logMemorySize) (k : ℕ) :
    cellOf (tableAt (traceWitness prog input t) 6) x k =
      (#[(t.memory ⟨x, hx⟩).limb 0, (t.memory ⟨x, hx⟩).limb 1, addressOfIndex x,
        g ^ skelMemFin t.memory t.runSkels (addressOfIndex x)][k]?).getD 0 := by
  rw [cellOf, traceWitness_eq hb, skelWitness_tableAt_table]
  show ((List.ofFn fun i : Fin (2 ^ t.logMemorySize) ↦ rawRow (memRowOf t.memory i
    (g ^ skelMemFin t.memory t.runSkels (addressOfIndex i))))[x]?.bind (·[k]?)).getD 0 = _
  rw [List.getElem?_ofFn]
  simp [hx, rawRow, memRow_toArray, memRowOf]

/-- The bytecode block's finalize counts. -/
theorem bcCell_trace (hb : TraceBounds t) (x : ℕ) (hx : x < 2 ^ prog.logSize) :
    cellOf (tableAt (traceWitness prog input t) 7) x 1 = g ^ skelBcFin t.runSkels (addressOfIndex
        x) := by
  rw [cellOf, traceWitness_eq hb, skelWitness_tableAt_table]
  show ((List.ofFn fun i : Fin (2 ^ prog.logSize) ↦ rawRow (bytecodeRowOf prog i
    (g ^ skelBcFin t.runSkels (addressOfIndex i))))[x]?.bind (·[1]?)).getD 0 = _
  rw [List.getElem?_ofFn]
  simp [hx, rawRow, bytecodeRow_toArray, bytecodeRowOf]


end

/-!
## Every column

`cols_trace`: on a valid execution whose `KECCAK` table is its run's steps, `colsOf` at `refCol c`
is the instance's column `c` read off `stackOf` of the specification witness, for every column
`c`: the memory's (its limbs and its finalize counts), `BYTECODE_FINAL_COUNTERS`, `QKECCAK`
(`qkeccak_trace`), the opcode tables' columns, the `KECCAK` input lanes and
spare columns among them, and the `KECCAK` derived columns (`keccakVirtual_trace`), which the
instance reads off `QKECCAK`: they agree because the witness's `KECCAK` table is valid.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Verifier
open Air.Flat (EnsembleWitness)

/-! ### The executable dispatch -/

/-- The opcode tables' first global columns follow the five framework columns. -/
theorem globalColumnBases_ge : ∀ j : Fin 6, 5 ≤ globalColumnBases.getD j 0 := by decide +kernel

/-- The table a column number of an opcode table falls in is that table. -/
theorem tableIndexOf_base : ∀ j : Fin 6, ∀ i : Fin (width (opIdx j)),
    tableIndexOf (globalColumnBases.getD j 0 + i) = j := by decide +kernel

/-- The `KECCAK` table's derived columns, by number. -/
theorem keccak_numbers : keccakOut = 41 ∧ keccakPrev = 76 ∧ keccakIdx = 105 ∧
    Verifier.keccakCnt = 145 := by
  decide +kernel

/-- The instance's columns, as many as the executable's. -/
theorem columnCount_eq : columnCount = 225 := by decide +kernel

/-- The columns, by number. -/
theorem colsOf_getD {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ) (n : ℕ)
    (hn : n < columnCount) :
    (colsOf img acc logs).getD n #[] =
      columnAt img acc logs (midStates (acc.tabs.getD 5 #[]) (logs.getD 5 0)) n := by
  simp only [colsOf, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hn, dite_true,
    Option.getD_some]

/-- The column of an opcode table's column number: a `KECCAK` derived column from the table's
rows, the table's column otherwise. -/
theorem columnAt_base {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) (j : Fin 6) (i : Fin (width (opIdx j))) :
    columnAt img acc logs mids (globalColumnBases.getD j 0 + i) =
      if j.val = 5 ∧ 41 ≤ i.val ∧ i.val < 145 then
        keccakVirtual (acc.tabs.getD 5 #[]) (logs.getD 5 0) i
      else tableColumn (acc.tabs.getD j #[]) (logs.getD j 0) i := by
  have hb := globalColumnBases_ge j
  have hidx := tableIndexOf_base j i
  obtain ⟨h41, -, -, h145⟩ := keccak_numbers
  unfold columnAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [hidx, Nat.add_sub_cancel_left, h41, h145]

/-- The memory's limb columns, by number. -/
theorem columnAt_limb {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) (k : ℕ) (hk : k < 2) :
    columnAt img acc logs mids k = Array.ofFn (n := 2 ^ κ) fun x ↦ (img x).limb ⟨k, hk⟩ := by
  interval_cases k <;> rfl

theorem columnAt_two {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) : columnAt img acc logs mids 2 = acc.mem := rfl

theorem columnAt_three {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) : columnAt img acc logs mids 3 = acc.bc := rfl

theorem columnAt_four {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) :
    columnAt img acc logs mids 4 = qkeccakColumn (acc.tabs.getD 5 #[]) (logs.getD 5 0) mids :=
  rfl

/-- An output word of `outWordsOf`, as the pass lists it. -/
theorem outWordsOf_getElem_K (S : KeccakState) (o : Fin 35) :
    (outWordsOf S)[o] = (outputWordsK S).getD o 0 := by
  have h35 : keccakOutputWords = 35 := by decide
  rw [outWordsOf, Fin.getElem_fin, Vector.getElem_ofFn, K.ofBits, UInt64.ofNat_toNat]
  simp [outputWordsK, outputWords, h35, List.getD_eq_getElem?_getD]

/-- The input words of the zero row are zero. -/
theorem inWordsOf_zero : ∀ v : Fin 39, (inWordsOf zeroState 0 0)[v] = 0 := by
  decide +kernel

/-! ### Every column of an execution -/

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-- The tables of an execution, by number. -/
theorem tabs_trace' (hv : ValidExecution prog input t) (hb : TraceBounds t) (j : ℕ) (hj : j < 6) :
    ((traceRows t).tabs.getD j #[]).toList =
      (tableAt (traceWitness prog input t) ⟨j, by omega⟩).table :=
  tabs_trace hv hb ⟨j, hj⟩

/-- The rows of an execution's counters are the pass's. -/
theorem traceRows_counters (t : Execution prog) :
    (traceRows t).mem = (passRows t).mem ∧ (traceRows t).bc = (passRows t).bc := ⟨rfl, rfl⟩

/-- **The memory columns**, computed: the image's limbs and the finalize counts. -/
theorem memColumn_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (logs : List ℕ)
    (mids : Array KeccakState) (k : Fin 3) :
    columnAt t.memory (traceRows t) logs mids k =
      (witnessColumn prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
        (traceWitness prog input t) (memCol k)).toArray := by
  have hlog := traceWitness_logSize (input := input) hb
  have hI := rowsInv_trace (input := input) hv
  apply Array.ext_getElem?
  intro x
  have hR : (witnessColumn prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
      (traceWitness prog input t) (memCol k)).toArray[x]? =
      if x < 2 ^ t.logMemorySize then
        some (cellOf (tableAt (traceWitness prog input t) 6) x (memRowCell k))
      else none := by
    rw [Vector.getElem?_toArray]
    show (Vector.ofFn fun y : Fin (2 ^ (imageOf (traceWitness prog input t).data).1) ↦
      cellOf (tableAt (traceWitness prog input t) 6) y (memRowCell k))[x]? = _
    rw [Vector.getElem?_ofFn]
    by_cases hx : x < 2 ^ t.logMemorySize
    · rw [dite_eq_left_of_eq_true (eq_true (by rw [hlog]; exact hx)), ite_eq_left hx]
    · rw [dite_eq_right_of_eq_false (eq_false (by rw [hlog]; exact hx)), ite_eq_right hx]
  rw [hR]
  obtain ⟨k, hk⟩ := k
  by_cases hx : x < 2 ^ t.logMemorySize
  · rw [ite_eq_left hx, memCell_trace hb x hx]
    by_cases hk2 : k < 2
    · rw [columnAt_limb _ _ _ _ k hk2, Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hx)]
      interval_cases k <;> simp [memRowCell]
    · obtain rfl : k = 2 := by omega
      rw [columnAt_two, (traceRows_counters t).1,
        Array.getElem?_eq_getElem (by rw [hI.mem.1]; exact hx), hI.mem.2]
      simp [memRowCell, skelMemFin]
  · rw [ite_eq_right hx]
    by_cases hk2 : k < 2
    · rw [columnAt_limb _ _ _ _ k hk2, Array.getElem?_ofFn,
        dite_eq_right_of_eq_false (eq_false hx)]
    · obtain rfl : k = 2 := by omega
      rw [columnAt_two, (traceRows_counters t).1, Array.getElem?_eq_none (by rw [hI.mem.1]; omega)]

/-- **The bytecode's finalize counts**, computed. -/
theorem bfcntColumn_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (logs : List ℕ)
    (mids : Array KeccakState) :
    columnAt t.memory (traceRows t) logs mids 3 =
      (witnessColumn prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
        (traceWitness prog input t) bfcntCol).toArray := by
  have hI := rowsInv_trace (input := input) hv
  rw [columnAt_three, (traceRows_counters t).2]
  apply Array.ext_getElem?
  intro x
  rw [Vector.getElem?_toArray]
  show _ = (Vector.ofFn fun y : Fin (2 ^ prog.logSize) ↦
    cellOf (tableAt (traceWitness prog input t) 7) y 1)[x]?
  rw [Vector.getElem?_ofFn]
  by_cases hx : x < 2 ^ prog.logSize
  · rw [dite_eq_left_of_eq_true (eq_true hx), bcCell_trace (input := input) hb x hx,
      Array.getElem?_eq_getElem (by rw [hI.bc.1]; exact hx), hI.bc.2]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false hx), Array.getElem?_eq_none (by rw [hI.bc.1]; omega)]

/-- **`QKECCAK`**, computed once per step: the witness's. -/
theorem qkeccak_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) {logs : List ℕ}
    (hl : logs.getD 5 0 =
      (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5) :
    qkeccakColumn ((traceRows t).tabs.getD 5 #[]) (logs.getD 5 0)
        (midStates ((traceRows t).tabs.getD 5 #[]) (logs.getD 5 0)) =
      (keccakWitness prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
        (traceWitness prog input t)).toArray := by
  have hR : ((traceRows t).tabs.getD 5 #[]).toList =
      (tableAt (traceWitness prog input t) 5).table := tabs_trace' hv hb 5 (by omega)
  have hin : keccakIn = 16 := by decide +kernel
  rw [hl]
  unfold qkeccakColumn keccakWitness
  rw [Vector.toArray_ofFn]
  dsimp only
  refine congrArg Array.ofFn (funext fun i ↦ ?_)
  have hx : i.val % 2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5 <
      2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5 :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  split_ifs with h1 h2
  · rw [inLaneOf_eq _ (traceWitness_pos hv hb), hin]
    exact cellAt_eq hR _ _
  · rw [midStates_getD _ _ _ hx]
    have hin' : (fun l : Fin 25 ↦ cellAt ((traceRows t).tabs.getD 5 #[])
        (i.val % 2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5)
        (16 + l.val)) =
          inLaneOf prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
          (traceWitness prog input t)
          (i.val % 2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5) :=
      funext fun l ↦ by rw [inLaneOf_eq _ (traceWitness_pos hv hb)]; exact cellAt_eq hR _ _
    rw [hin']
    rfl
  · exact cellAt_eq hR _ _

/-- The specification witness of a valid execution satisfies the constraint system. -/
theorem satisfiedBy_trace (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hb : TraceBounds t) : SatisfiedBy prog input (traceWitness prog input t) := by
  obtain ⟨⟨hmin, hκ, hw0, hw1⟩, hrun, -⟩ := id hv
  have hS : ∀ sk ∈ t.runSkels, SkelOk prog t.memory sk := by
    intro sk hsk
    rw [runSkels_eq hrun] at hsk
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsk
    exact skAt_ok hv (List.mem_range.mp hk)
  rw [traceWitness_eq hb]
  exact skelWitness_satisfiedBy prog input t.memory _ hmin hκ hS (runSkels_state_perm hrun) hb.2
    hw0 hw1 (skelWitness_keccakTableValid hv hex hκ hb.2)

/-- **The `KECCAK` derived columns**, computed from the table's rows: the instance's, which it
reads off `QKECCAK`, as the witness's `KECCAK` table is valid. -/
theorem keccakVirtual_trace (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hb : TraceBounds t) {logs : List ℕ}
    (hl : logs.getD 5 0 =
      (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5)
    (i : Fin (width (opIdx 5))) (hd : IsDerived ⟨opIdx 5, i⟩) :
    keccakVirtual ((traceRows t).tabs.getD 5 #[]) (logs.getD 5 0) i =
      ((leanIsaInstance prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))).column
        (stackOf prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
          (traceWitness prog input t)) ⟨opIdx 5, i⟩).values.toArray := by
  have hsat := satisfiedBy_trace hv hex hb
  have hp := traceWitness_pos hv hb
  have hs : Sizes.ofWitness (traceWitness prog input t) =
      some (witnessSizes (traceWitness prog input t) hp) := by
    unfold Sizes.ofWitness
    simp only [hp, dite_true]
    rfl
  have hR : ((traceRows t).tabs.getD 5 #[]).toList = (tableAt (traceWitness prog input t) 5).table :=
    tabs_trace' hv hb 5 (by omega)
  have hsize : ((traceRows t).tabs.getD 5 #[]).size =
      (witnessSizes (traceWitness prog input t) hp).rows 5 := by
    rw [← Array.length_toList, hR]
    rfl
  -- past the rows, the input lanes are zero
  have hzero : ∀ x, (witnessSizes (traceWitness prog input t) hp).rows 5 ≤ x →
      laneState (inLaneOf prog (witnessSizes (traceWitness prog input t) hp)
        (traceWitness prog input t) x) = zeroState := fun x hx ↦ by
    have : inLaneOf prog (witnessSizes (traceWitness prog input t) hp)
        (traceWitness prog input t) x = fun _ ↦ 0 := funext fun l ↦ by
      simp [inLaneOf, Nat.not_lt.mpr hx]
    rw [this, Semantics.laneState_zero]
  -- an output word of row `x`, as `keccakVirtual` reads it
  have hword : ∀ (x : ℕ) (o : Fin 35),
      (if x < ((traceRows t).tabs.getD 5 #[]).size then
          cellAt ((traceRows t).tabs.getD 5 #[]) x (41 + o)
        else (outputWordsK (keccakF1600 zeroState)).getD o 0) =
        (outWordsOf (keccakF1600 (laneState (inLaneOf prog
          (witnessSizes (traceWitness prog input t) hp) (traceWitness prog input t) x))))[o] := by
    intro x o
    split_ifs with hxs
    · rw [cellAt_eq hR, outWord_of_satisfiedBy hsat hs x (hsize ▸ hxs) o]
    · rw [hzero x (by rw [← hsize]; exact Nat.le_of_not_lt hxs), outWordsOf_getElem_K]
  obtain ⟨h41, h76, h105, -⟩ := keccak_numbers
  have hi41 : 41 ≤ i.val := hd.2.1
  have hi145 : i.val < 145 := hd.2.2
  rw [hl]
  refine Array.ext (by
    simp only [keccakVirtual, Array.size_ofFn, Vector.size_toArray]
    exact congrArg (2 ^ ·) (kappa_of_isVirtual prog _ hd.isVirtual).symm) fun x h1 h2 ↦ ?_
  have hx : x < 2 ^ (witnessSizes (traceWitness prog input t) hp).τ 5 := by
    simpa [keccakVirtual] using h1
  rw [Vector.getElem_toArray]
  simp only [keccakVirtual, Array.getElem_ofFn, h41, h76, h105]
  by_cases h76' : i.val < 76
  · obtain ⟨o, rfl⟩ : ∃ o : Fin 35, i = (outCol o).2 :=
      ⟨⟨i.val - 41, by omega⟩, Fin.ext (by simp only [outCol]; omega)⟩
    have hv : (outCol o).2.val = 41 + o.val := rfl
    rw [ite_eq_left h76', hv, Nat.add_sub_cancel_left, hword]
    exact (outCol_stackOf prog (witnessSizes (traceWitness prog input t) hp)
      (traceWitness prog input t) o ⟨x, hx⟩).symm
  · rw [ite_eq_right h76']
    by_cases h105' : i.val < 105
    · obtain ⟨p, rfl⟩ : ∃ p : Fin 29, i = (prevCol p).2 :=
        ⟨⟨i.val - 76, by omega⟩, Fin.ext (by simp only [prevCol]; omega)⟩
      have hv : (prevCol p).2.val = 76 + p.val := rfl
      rw [ite_eq_left h105', hv, Nat.add_sub_cancel_left]
      refine Eq.trans ?_ (prevCol_stackOf prog (witnessSizes (traceWitness prog input t) hp)
        (traceWitness prog input t) p ⟨x, hx⟩).symm
      by_cases h0 : x = 0
      · rw [ite_eq_left h0, ite_eq_left (show (⟨x, hx⟩ : Fin _).val = 0 from h0)]
      · rw [ite_eq_right h0, ite_eq_right (show ¬ (⟨x, hx⟩ : Fin _).val = 0 from h0)]
        rw [← prevWord_eq p]
        exact hword (x - 1) (prevWord p)
    · rw [ite_eq_right h105']
      by_cases h105'' : i.val = 105
      · rw [ite_eq_left h105'']
        obtain rfl : i = idxCol.2 := Fin.ext (by simp only [idxCol]; omega)
        exact (column_idxCol prog (witnessSizes (traceWitness prog input t) hp)
          (stackOf prog (witnessSizes (traceWitness prog input t) hp) (traceWitness prog input t))
          ⟨x, hx⟩).symm
      · rw [ite_eq_right h105'']
        obtain ⟨v, rfl⟩ : ∃ v : Fin 39, i = (inwCol v).2 :=
          ⟨⟨i.val - 106, by omega⟩, Fin.ext (by simp only [inwCol]; omega)⟩
        have hv : (inwCol v).2.val = 106 + v.val := rfl
        rw [hv, cellAt_eq hR]
        refine Eq.trans ?_ (inwCol_stackOf prog (witnessSizes (traceWitness prog input t) hp)
          (traceWitness prog input t) v ⟨x, hx⟩).symm
        by_cases hxs : x < (witnessSizes (traceWitness prog input t) hp).rows 5
        · exact inWord_of_satisfiedBy hsat hs x hxs v
        · have hle : (tableAt (traceWitness prog input t) 5).table.length ≤ x := by
            rw [← hR, Array.length_toList, hsize]; exact Nat.le_of_not_lt hxs
          rw [cellOf_of_le hle, cellOf_of_le hle, cellOf_of_le hle,
            hzero x (Nat.le_of_not_lt hxs), inWordsOf_zero]

/-- **Every column of an execution.** On a valid execution whose `KECCAK` table is its run's
steps, the executable columns at the verifier's number of an instance column are that column of
the stack of the specification witness at its sizes: the committed columns, the `KECCAK` input
lanes and spare columns, and the derived `KECCAK` columns. -/
theorem cols_trace (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact) (hb : TraceBounds t)
    (c : Col) :
    (colsOf t.memory (traceRows t) (tableLogs (traceSizes prog input t))).getD (refCol c) #[] =
      ((inst prog (traceSizes prog input t)).column
        (stackOf prog (traceSizes prog input t) (traceWitness prog input t)) c).values.toArray := by
  rw [colsOf_getD _ _ _ _ (lt_of_lt_of_eq (refCol_lt c) columnCount_eq.symm), traceSizes_eq hv hb]
  have hl : ∀ j (hj : j < 6),
      (tableLogs (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))).getD j 0 =
        (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ ⟨j, hj⟩ := by
    intro j hj
    rw [tableLogs, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp [hj]
  generalize tableLogs (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)) = logs
    at hl
  rcases c with ⟨⟨j, hj⟩, i⟩
  match j, hj, i with
  | 0, _, i =>
    have hnv : ¬ IsVirtual (memCol i) := fun hk ↦ by
      have := congrArg Fin.val hk.1; simp [memCol, opIdx] at this
    exact (congrArg (columnAt t.memory (traceRows t) logs _) (refCol_memCol i)).trans
      ((memColumn_trace hv hb _ _ i).trans (column_toArray_committed _ _ _ hnv).symm)
  | 1, _, i =>
    obtain ⟨i, hi1⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi1; omega
    exact (congrArg (columnAt t.memory (traceRows t) logs _) refCol_bfcntCol).trans
      ((bfcntColumn_trace hv hb _ _).trans
        (column_toArray_committed _ _ bfcntCol (by decide)).symm)
  | 2, _, i =>
    obtain ⟨i, hi1⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi1; omega
    exact (congrArg (columnAt t.memory (traceRows t) logs _) refCol_keccakCol).trans
      ((columnAt_four _ _ _ _).trans ((qkeccak_trace hv hb (hl 5 (by omega))).trans
        (column_toArray_committed _ _ keccakCol not_isVirtual_keccakCol).symm))
  | j + 3, hj, i =>
    have hj6 : j < 6 := by omega
    refine (congrArg (columnAt t.memory (traceRows t) logs _) (refCol_opIdx ⟨j, hj6⟩ i)).trans
      ((columnAt_base _ _ _ _ ⟨j, hj6⟩ i).trans ?_)
    by_cases hd : j = 5 ∧ 41 ≤ i.val ∧ i.val < 145
    · rw [ite_eq_left hd]
      obtain ⟨rfl, h41, h145⟩ := hd
      exact keccakVirtual_trace hv hex hb (hl 5 (by omega)) i ⟨rfl, h41, h145⟩
    · rw [ite_eq_right hd]
      have hd' : ¬ IsDerived ⟨opIdx ⟨j, hj6⟩, i⟩ := fun h ↦ hd ⟨by
        have := congrArg Fin.val h.1; simp [opIdx] at this; omega, h.2⟩
      refine Eq.trans ?_ (column_toArray_table _ _ ⟨j, hj6⟩ i hd').symm
      rw [← hl j hj6]
      unfold tableColumn
      congr 1
      funext x
      exact cellAt_eq (tabs_trace' hv hb j hj6) _ _

end

/-!
## The stack

`stackArray_eq`: the stack the prover writes (`stackArray`: each column with a placement written
from its placement's index on, over zeros) is the stack `q` its columns are read off, given each
column's array is the instance's column of `q` and `q` is zero past the blocks: a committed
column sits at its block's offset (`placement_committed`, `column_committed`), a column with a
slot at its slot of `QKECCAK` (`placement_slot`, the cells `QKECCAK` holds), and every cell below
the blocks' total lies in a committed column's block (`exists_inWindow`).
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Verifier
open Air.Flat (EnsembleWitness)

/-! ### Writes -/

/-- Writing the first `n` cells of `col` from `idx` on keeps the size. -/
theorem size_write (col : Array K) (idx : ℕ) :
    ∀ n (hn : n ≤ col.size) (a : Array K),
      (Nat.fold n (fun i h stack ↦ stack.set! (idx + i) (col[i]'(by omega))) a).size = a.size
  | 0, _, a => by simp
  | n + 1, hn, a => by
    rw [Nat.fold_succ, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
    exact size_write col idx n (by omega) a

/-- Writing the first `n` cells of `col` from `idx` on: cell `x` is `col`'s cell `x - idx` in the
window, the old cell elsewhere. -/
theorem getElem?_write (col : Array K) (idx : ℕ) :
    ∀ n (hn : n ≤ col.size) (a : Array K) (x : ℕ),
      (Nat.fold n (fun i h stack ↦ stack.set! (idx + i) (col[i]'(by omega))) a)[x]? =
        if idx ≤ x ∧ x < idx + n ∧ x < a.size then col[x - idx]? else a[x]?
  | 0, _, a, x => by
    simp only [Nat.fold_zero, Nat.add_zero]
    split <;> first | rfl | omega
  | n + 1, hn, a, x => by
    rw [Nat.fold_succ, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
      size_write col idx n (by omega), getElem?_write col idx n (by omega) a x]
    split_ifs <;> first
      | rfl
      | omega
      | (subst_vars; rw [Nat.add_sub_cancel_left, Array.getElem?_eq_getElem (by omega)])
      | (subst_vars; rw [Array.getElem?_eq_none (by omega)])

/-- **Writes that agree with `T`, covering every cell of `T` the start does not hold, give `T`.**
Each step `f acc a` sets the cells of its window `win a` to `T`'s and keeps the others. -/
theorem foldl_eq_of_writes {α : Type} (T : Array K) (f : Array K → α → Array K)
    (win : α → ℕ → Prop) :
    ∀ (L : List α) (acc : Array K),
      (∀ a ∈ L, ∀ acc : Array K, acc.size = T.size → (f acc a).size = T.size ∧
        ∀ x, (win a x → (f acc a)[x]? = T[x]?) ∧ (¬ win a x → (f acc a)[x]? = acc[x]?)) →
      acc.size = T.size → (∀ x, acc[x]? = T[x]? ∨ ∃ a ∈ L, win a x) →
      L.foldl f acc = T
  | [], acc, _, _, hx => Array.ext_getElem? fun x ↦ (hx x).resolve_right (by simp)
  | a :: L, acc, hf, hs, hx => by
    rw [List.foldl_cons]
    obtain ⟨hs', hw⟩ := hf a List.mem_cons_self acc hs
    refine foldl_eq_of_writes T f win L _ (fun a' ha' ↦ hf a' (List.mem_cons_of_mem a ha')) hs'
      fun x ↦ ?_
    by_cases h : win a x
    · exact .inl ((hw x).1 h)
    · rw [(hw x).2 h]
      rcases hx x with e | ⟨a', ha', hwin⟩
      · exact .inl e
      · rcases List.mem_cons.mp ha' with rfl | ha'
        · exact absurd hwin h
        · exact .inr ⟨a', ha', hwin⟩

/-! ### The placements -/

/-- The global number of the column at a global number is that number. -/
theorem refCol_getElem_columns (i : ℕ) (hi : i < columns.length) : refCol columns[i] = i :=
  nodup_columns.idxOf_getElem i hi

variable (prog : LeanIsaProgram) (s : Sizes)

/-- A column that is not derived has its placement. -/
theorem placements_getD_some (c : Col) (h : ¬ IsDerived c) :
    (verifierLayout prog s).placements.getD (refCol c) none =
      some ((verifierLayout prog s).placement (refCol c)) := by
  have hno : refCol c ∉ keccakVirtualColumns := (mem_keccakVirtualColumns_pyCol c).not.mpr h
  unfold Verifier.Layout.placement
  rw [placements_getD, keccakSlot_pyCol]
  split_ifs <;> rfl

/-- A cell of a column read off the stack, as an entry of the stack's array. -/
theorem getElem?_column {q : Column (leanIsaμ prog s)} {c : Col} {i y : ℕ}
    (hi : i < 2 ^ kappa prog s c) (hy : y < 2 ^ leanIsaμ prog s)
    (e : ((inst prog s).column q c).values[i] = q.values[y]) :
    ((inst prog s).column q c).values.toArray[i]? = q.values.toArray[y]? := by
  rw [Array.getElem?_eq_getElem (by rw [Vector.size_toArray]; exact hi),
    Array.getElem?_eq_getElem (by rw [Vector.size_toArray]; exact hy), Vector.getElem_toArray,
    Vector.getElem_toArray]
  exact congrArg some e

/-- A column with a slot is the stack's cells at its slot of `QKECCAK`. -/
theorem column_slot (q : Column (leanIsaμ prog s)) (c : Col) (h : IsVirtual c ∧ ¬ IsDerived c)
    (i : ℕ) (hi : i < 2 ^ s.τ 5) :
    i + 2 ^ s.τ 5 * (qSlot c).val + (blocks prog s).offset (keccakBlock prog s) <
        2 ^ leanIsaμ prog s ∧
      ((inst prog s).column q c).values.toArray[i]? =
        q.values.toArray[i + 2 ^ s.τ 5 * (qSlot c).val +
          (blocks prog s).offset (keccakBlock prog s)]? := by
  have hfit := blocks_fits prog s
  have hoff := (blocks prog s).offset_add_pow_le_total (keccakBlock prog s)
  rw [size_keccakBlock] at hoff
  have hcube : i + 2 ^ s.τ 5 * (qSlot c).val < 2 ^ (s.τ 5 + 6) :=
    slot_lt (⟨i, hi⟩ : Fin (2 ^ s.τ 5)) (qSlot c) (qSlot c).isLt
  have hx : i + 2 ^ s.τ 5 * (qSlot c).val + (blocks prog s).offset (keccakBlock prog s) <
      2 ^ leanIsaμ prog s := by omega
  refine ⟨hx, ?_⟩
  have hk : i < 2 ^ kappa prog s c := by rw [kappa_of_isVirtual prog s h.1]; exact hi
  refine getElem?_column prog s hk hx ?_
  rcases c with ⟨j, k⟩
  obtain ⟨hj, -⟩ := h.1
  subst hj
  by_cases hsp : IsSpare ⟨opIdx 5, k⟩
  · have e := column_spare prog s q _ hsp ⟨i, hi⟩
    rw [word_keccakColumn prog s q _ (qSlot _).isLt ⟨i, hi⟩] at e
    exact e
  · have hb : 16 ≤ k.val ∧ k.val < 41 := by
      have h1 : k.val < 14 ∨ 16 ≤ k.val ∧ k.val < 145 := h.1.2
      have h2 : ¬ (41 ≤ k.val ∧ k.val < 145) := fun hh ↦ h.2 ⟨rfl, hh⟩
      have h3 : ¬ (k.val < 14) := fun hh ↦ hsp ⟨rfl, hh⟩
      omega
    obtain ⟨l, rfl⟩ : ∃ l : Fin 25, k = (inCol l).2 :=
      ⟨⟨k.val - 16, by omega⟩, Fin.ext (by simp only [inCol]; omega)⟩
    have hq : (qSlot (⟨opIdx 5, (inCol l).2⟩ : Col)).val = l.val :=
      congrArg Fin.val (qSlot_inCol l)
    simp only [hq]
    exact column_inCol_stack prog s q l ⟨i, hi⟩

/-- **A column at its placement is the stack's cells there**: cell `i` of a column but an output
lane is the stack's cell `i` past its placement's index. -/
theorem column_at_placement (q : Column (leanIsaμ prog s)) (c : Col) (h : ¬ IsDerived c) (i : ℕ)
    (hi : i < 2 ^ kappa prog s c) :
    ((verifierLayout prog s).placement (refCol c)).index + i < 2 ^ leanIsaμ prog s ∧
      ((inst prog s).column q c).values.toArray[i]? =
        q.values.toArray[((verifierLayout prog s).placement (refCol c)).index + i]? := by
  by_cases hv : IsVirtual c
  · rw [placement_slot prog s c ⟨hv, h⟩]
    have e := column_slot prog s q c ⟨hv, h⟩ i (kappa_of_isVirtual prog s hv ▸ hi)
    rwa [show (blocks prog s).offset (keccakBlock prog s) + (qSlot c).val * 2 ^ s.τ 5 + i =
      i + 2 ^ s.τ 5 * (qSlot c).val + (blocks prog s).offset (keccakBlock prog s) by ring]
  · rw [placement_committed prog s c hv]
    dsimp only
    have hfit := blocks_fits prog s
    have hoff := (blocks prog s).offset_add_pow_le_total (blockOf c hv)
    rw [size_blockOf] at hoff
    have hx : (blocks prog s).offset (blockOf c hv) + i < 2 ^ leanIsaμ prog s := by omega
    refine ⟨hx, ?_⟩
    rw [Nat.add_comm]
    exact getElem?_column prog s hi (by omega) (column_committed prog s q c hv ⟨i, hi⟩)

/-- The writes of the prover's stack: the placements of the instance's columns, with their
arrays. -/
theorem mem_zip_placements {cols : Array (Array K)} (hsize : cols.size = 225) :
    ∀ a, a ∈ (verifierLayout prog s).placements.zip cols.toList ↔ ∃ c : Col,
      a = ((verifierLayout prog s).placements.getD (refCol c) none, cols.getD (refCol c) #[]) := by
  have hlen : (verifierLayout prog s).placements.length = 225 := by
    show (placementsOf (refKappas prog s)).1.length = 225
    rw [placementsOf_pyKappas]
    simp [length_pyKappas]
  have hz : ((verifierLayout prog s).placements.zip cols.toList).length = 225 := by
    simp [hlen, hsize]
  have hget : ∀ i (hi : i < 225),
      ((verifierLayout prog s).placements.zip cols.toList)[i]'(hz ▸ hi) =
        ((verifierLayout prog s).placements.getD i none, cols.getD i #[]) := by
    intro i hi
    rw [List.getElem_zip, List.getD_eq_getElem _ _ (by omega), Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem (by omega)]
    simp
  intro a
  constructor
  · intro ha
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    rw [hz] at hi
    refine ⟨columns[i]'(by rw [length_columns]; exact hi), ?_⟩
    rw [refCol_getElem_columns, hget i hi]
  · rintro ⟨c, rfl⟩
    rw [← hget _ (refCol_lt c)]
    exact List.getElem_mem _

/-- **The stack the prover writes is the stack its columns are read off**: given each column's
array is the instance's column of `q`, and `q` is zero past the blocks. -/
theorem stackArray_eq (q : Column (leanIsaμ prog s)) (cols : Array (Array K))
    (hsize : cols.size = 225)
    (hcols : ∀ c : Col, cols.getD (refCol c) #[] = ((inst prog s).column q c).values.toArray)
    (hzero : ∀ x (hx : x < 2 ^ leanIsaμ prog s), (blocks prog s).total ≤ x → q.values[x] = 0) :
    stackArray (verifierLayout prog s) cols = q.values.toArray := by
  have hmem := mem_zip_placements prog s hsize
  unfold stackArray
  rw [stackLog_verifierLayout]
  refine foldl_eq_of_writes _ _
    (fun a x ↦ ∃ pl, a.1 = some pl ∧ pl.index ≤ x ∧ x < pl.index + a.2.size) _ _ ?_
    (by simp) ?_
  · intro a ha acc hacc
    obtain ⟨c, rfl⟩ := (hmem a).mp ha
    have hcs : (cols.getD (refCol c) #[]).size = 2 ^ kappa prog s c := by
      rw [hcols, Vector.size_toArray]; rfl
    have hT : q.values.toArray.size = 2 ^ leanIsaμ prog s := Vector.size_toArray _
    by_cases ho : IsDerived c
    · rw [placements_derived prog s c ho]
      dsimp only
      refine ⟨hacc, fun x ↦ ⟨?_, fun _ ↦ rfl⟩⟩
      rintro ⟨_, hpl, -⟩
      exact absurd hpl (by simp)
    · rw [placements_getD_some prog s c ho]
      dsimp only
      refine ⟨(size_write _ _ _ le_rfl acc).trans hacc, fun x ↦ ⟨?_, ?_⟩⟩
      · rintro ⟨pl, hpl, h1, h2⟩
        cases hpl
        rw [hcs] at h2
        obtain ⟨hx, e⟩ := column_at_placement prog s q c ho
          (x - ((verifierLayout prog s).placement (refCol c)).index) (by omega)
        rw [getElem?_write _ _ _ le_rfl, ite_eq_left ⟨h1, by rw [hcs]; exact h2, by omega⟩,
          hcols, e, Nat.add_sub_cancel' h1]
      · intro hw
        rw [getElem?_write _ _ _ le_rfl, ite_eq_right fun h' ↦ hw ⟨_, rfl, h'.1, h'.2.1⟩]
  · intro x
    by_cases hx : x < 2 ^ leanIsaμ prog s
    · by_cases ht : x < (blocks prog s).total
      · right
        obtain ⟨b, hb⟩ := (blocks prog s).exists_inWindow ht
        have hc : (stackOrder prog s)[b.val] ∈ committedColumns :=
          List.mem_mergeSort.mp (List.getElem_mem _)
        have hv : ¬ IsVirtual (stackOrder prog s)[b.val] := by
          simp only [committedColumns, List.mem_filter, Bool.not_eq_true',
            decide_eq_false_iff_not] at hc
          exact hc.2
        have hnd : (stackOrder prog s).Nodup :=
          (List.mergeSort_perm _ _).nodup_iff.mpr nodup_committedColumns
        have hbo : blockOf (prog := prog) (s := s) _ hv = b := Fin.ext (hnd.idxOf_getElem _ _)
        refine ⟨_, (hmem _).mpr ⟨_, rfl⟩, _,
          placements_getD_some prog s _ fun ho ↦ hv ho.isVirtual, ?_⟩
        rw [placement_committed prog s _ hv, hbo, hcols]
        simp only [Vector.size_toArray]
        have := hb.2
        exact ⟨hb.1, this⟩
      · left
        rw [Array.getElem?_eq_getElem (by simpa using hx),
          Array.getElem?_eq_getElem (by simpa using hx), Array.getElem_replicate,
          Vector.getElem_toArray, hzero x hx (Nat.le_of_not_lt ht)]
    · left
      rw [Array.getElem?_eq_none (by simpa using hx), Array.getElem?_eq_none (by simpa using hx)]

end

/-!
## The witness of an execution

The specification prover runs at `traceWitness prog input t` (`skelWitness` of the run's
skeletons) and `traceSizes prog input t` (the sizes it carries, `witnessSizes`), with the stack
`stackOf prog s w`. The executable prover runs `witness?` (`Statement/Prover/Columns.lean`).

* `witness?_spec`: on a valid execution whose `KECCAK` table is its run's steps and whose committed
  size is at most `2^30`, `witness?` returns data meeting `WitnessSpec`: the row counts of
  `traceSizes`, the verifier's layout of them, every column at its verifier's number the instance's
  column of `stackOf` (the `KECCAK` derived columns included), the stack `stackOf`'s cells, and the
  announcement `announce`.
* `isSome_witness?_iff`: `witness?` returns exactly there. Conversely, the steps `keccakTable`
  takes in the trace's order are the run's `KECCAK` steps, each once, and each holds
  (`keccakRowsFrom_sound`).
* `childFor_trace`: the specification witness at its sizes is a child's witness at every valid
  rate: honest (`HonestFor`), with the execution's committed size as its stack's.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Halting LeanVM.Protocol.Verifier
open Air.Flat (EnsembleWitness)

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-! ### The specification witness is a child's -/

/-- The run's skeletons are sound. -/
theorem skelOk_runSkels (hv : ValidExecution prog input t) :
    ∀ sk ∈ t.runSkels, SkelOk prog t.memory sk := by
  intro sk hsk
  rw [runSkels_eq hv.2.1] at hsk
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsk
  exact skAt_ok hv (List.mem_range.mp hk)

/-- The specification witness's opcode tables hold the run's rows. -/
theorem length_traceWitness (hb : TraceBounds t) (j : Fin 6) :
    (tableAt (traceWitness prog input t) ⟨j, by omega⟩).table.length =
      Skel.count (tableOpcode j) t.runSkels := by
  rw [traceWitness_eq hb, tableAt_skelWitness, Arithmetization.opRows, List.length_map, opPRows,
    (opOrder_perm _ _).length_eq, skelRows, length_filter_mkRows]

/-- The specification witness carries its sizes. -/
theorem ofWitness_traceWitness (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    Sizes.ofWitness (traceWitness prog input t) = some (traceSizes prog input t) := by
  rw [traceSizes_eq hv hb]
  unfold Sizes.ofWitness
  simp only [traceWitness_pos hv hb, dite_true]
  rfl

/-- **The specification witness is a child's witness** (`ChildFor`, unfolded), for a valid
execution whose `KECCAK` table is its run's steps, within the cap, at a valid rate. -/
theorem childFor_trace (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hbudget : t.committedSize ≤ 2 ^ 30) {ρ : ℕ} (hρ : validRate ρ) :
    HonestFor prog input t ρ (traceWitness prog input t) (traceSizes prog input t) ∧
      (LeanIsa.blocks prog (traceSizes prog input t)).total = t.committedSize := by
  have hb : TraceBounds t := traceBounds_of hv hbudget
  have hcount : ∀ op, t.opcodeCount op = t.runRows op := Execution.count_eq_runRows hv.2.1
  have hw := satisfiedBy_trace hv hex hb
  have hrep : AssignmentRepresents (traceWitness prog input t) t := by
    rw [traceWitness_eq hb]
    exact skelWitness_represents prog input hv hex hb.1 hb.2 (skelOk_runSkels hv)
  have hs0 := ofWitness_traceWitness hv hb
  rw [traceSizes_eq hv hb] at hs0 ⊢
  have hmem : (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).logMem =
      t.logMemorySize := hrep.κ_eq
  have hr : ∀ j : Fin 6,
      (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).rows j =
        t.opcodeCount (tableOpcode j) :=
    fun j ↦ (length_traceWitness hb j).trans ((t.count_runSkels _).trans (hcount _).symm)
  have htotal := total_eq_committedSize (prog := prog) hmem hr
  refine ⟨⟨hρ, hw, hs0, ⟨?_, ?_, fun j ↦ ?_, leanIsaμ_le_of_total_le (htotal ▸ hbudget)⟩, hrep⟩,
    htotal⟩
  · rw [hmem]
    exact hv.1.1
  · rw [hmem]
    exact hv.1.2.1
  · rw [hr j, hcount, ← t.count_runSkels]
    exact hb.2 _

/-! ### The executable data -/

/-- **What the executable data of an execution is**: the row counts of the specification
witness (`traceSizes`), the verifier's layout of its sizes, every column of the instance read off
its stack by the verifier's column number, the stack's cells, and the announcement. -/
structure WitnessSpec (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (W : Witness) : Prop where
  /-- The six row counts. -/
  rows : W.rows = List.ofFn (traceSizes prog input t).rows
  /-- The verifier's layout. -/
  layout : W.layout = verifierLayout prog (traceSizes prog input t)
  /-- Every column, the `KECCAK` derived columns included. -/
  cols : ∀ c : Col, W.cols.getD (refCol c) #[] =
    ((inst prog (traceSizes prog input t)).column
      (stackOf prog (traceSizes prog input t) (traceWitness prog input t)) c).values.toArray
  /-- The stack. -/
  stack : W.stack =
    (stackOf prog (traceSizes prog input t) (traceWitness prog input t)).values.toArray
  /-- The announced sizes and rate. -/
  announce : ∀ ρ, W.announce ρ = LeanVM.Protocol.EndToEnd.Front.announce (traceSizes prog input t) ρ

/-- The fields of the data built at a layout. -/
theorem buildWitness_fields {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (layout : Layout) :
    (buildWitness img acc layout).layout = layout ∧
      (buildWitness img acc layout).cols = colsOf img acc layout.tableLogHeights ∧
      (buildWitness img acc layout).stack =
        stackArray layout (colsOf img acc layout.tableLogHeights) :=
  ⟨rfl, by simp only [buildWitness], by simp only [buildWitness]⟩

/-- The verifier's layout's log-heights are the tables'. -/
theorem verifierLayout_tableLogHeights (s : Sizes) :
    (verifierLayout prog s).tableLogHeights = tableLogs s := rfl

/-- **The data built from a valid run at the verifier's layout is the specification's.** -/
theorem buildWitness_spec (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hcap : t.committedSize ≤ 2 ^ 30) :
    WitnessSpec prog input t
      (buildWitness t.memory (traceRows t) (verifierLayout prog (traceSizes prog input t))) := by
  have hb := traceBounds_of hv hcap
  obtain ⟨hL, hC, hS⟩ := buildWitness_fields t.memory (traceRows t)
    (verifierLayout prog (traceSizes prog input t))
  rw [verifierLayout_tableLogHeights] at hC hS
  have hsize :
      (colsOf t.memory (traceRows t) (tableLogs (traceSizes prog input t))).size = 225 := by
    unfold colsOf
    exact Array.size_ofFn.trans columnCount_eq
  refine ⟨rowsList_trace hv hb, hL, fun c ↦ by rw [hC]; exact cols_trace hv hex hb c, ?_,
    fun ρ ↦ ?_⟩
  · rw [hS]
    refine stackArray_eq prog _ _ _ hsize (cols_trace hv hex hb) fun x hx h ↦ ?_
    exact Blocks.stackAt_getElem_of_total_le _ _ _ hx h
  · show (((traceSizes prog input t).logMem :: (traceRows t).tabs.toList.map (·.size)) ++
      [ρ]).map eOfNat = _
    rw [rowsList_trace hv hb]
    rfl

/-- The verifier's layout of a valid execution's sizes within the cap is built. -/
theorem buildLayout_trace (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hcap : t.committedSize ≤ 2 ^ 30) :
    buildLayout (bytecodeWords prog) t.logMemorySize ((traceRows t).tabs.toList.map (·.size)) =
      some (verifierLayout prog (traceSizes prog input t)) := by
  obtain ⟨⟨-, -, -, hadm, -⟩, -⟩ := childFor_trace hv hex hcap (ρ := 1) ⟨le_rfl, by decide⟩
  have hb := traceBounds_of hv hcap
  rw [← logMem_trace hv hb, rowsList_trace hv hb]
  have e := buildLayout_eq prog (traceSizes prog input t)
  rw [tableRows] at e
  have hok : LayoutOk (traceSizes prog input t) := ⟨hadm.1, hadm.2.1, hadm.2.2.1⟩
  simp only [e, hok, ↓reduceIte]

/-- **The executable witness of a valid execution within the cap** is built from its run, at the
verifier's layout. -/
theorem witness?_eq (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hcap : t.committedSize ≤ 2 ^ 30) :
    witness? prog input t =
      some (buildWitness t.memory (traceRows t) (verifierLayout prog (traceSizes prog input t))) := by
  unfold witness?
  rw [ite_eq_left ((boundaryOK_iff input t).mpr hv.1)]
  simp only
  rw [runSteps_eq t (κ_lt_of_valid hv), ite_eq_left hv.2.1]
  simp only
  rw [committedSizeOf_eq t (opCount_traceSteps hv.2.1), ite_eq_left (show _ ≤ maxCommitted from hcap)]
  rw [show rowsOf (powIndex t.logMemorySize) t.memory prog.logSize (traceSteps t).toArray =
    passRows t from rfl, keccakTable_trace hv hex]
  exact congrArg (Option.map _) (buildLayout_trace hv hex hcap)

/-- **The executable witness** of a valid execution within the cap meets `WitnessSpec`. -/
theorem witness?_spec (hv : ValidExecution prog input t) (hex : t.KeccakRowsExact)
    (hcap : t.committedSize ≤ 2 ^ 30) :
    ∃ W, witness? prog input t = some W ∧ WitnessSpec prog input t W :=
  ⟨_, witness?_eq hv hex hcap, buildWitness_spec hv hex hcap⟩

/-! ### Only on a valid execution -/

/-- The pass records the `KECCAK` steps in run order, each with its instruction. -/
theorem rowsOf_keccak (memIdx : Std.HashMap UInt64 ℕ) {κ : ℕ} (img : MemoryImage κ)
    (logSize : ℕ) (L : List Step) :
    (rowsOf memIdx img logSize L.toArray).keccak.toList.map (fun x ↦ (x.1, x.2.1)) =
      (L.filter fun st ↦ st.ins.opcode = .keccak).map fun st ↦ (⟨st.pc, st.fp⟩, st.ins) := by
  unfold rowsOf
  rw [List.foldl_toArray]
  suffices ∀ (L : List Step) (acc : Rows), (L.foldl (stepRows memIdx img) acc).keccak.toList.map
      (fun x ↦ (x.1, x.2.1)) = acc.keccak.toList.map (fun x ↦ (x.1, x.2.1)) ++
        (L.filter fun st ↦ st.ins.opcode = .keccak).map fun st ↦ (⟨st.pc, st.fp⟩, st.ins) by
    rw [this]
    simp
  intro L
  induction L with
  | nil => intro acc; simp
  | cons st rest ih =>
    intro acc
    rw [List.foldl_cons, ih, stepRows_eq]
    by_cases hk : st.ins.opcode = .keccak
    · simp [hk]
    · simp [hk]

/-- Taking a step out of `pending`: one of its entries, at the registers asked, and the rest. -/
theorem takeStep_spec {r : Registers K} {pending pending' : List (Registers K × LeanIsaInstruction ×
    Array K)} {x : LeanIsaInstruction × Array K} (h : takeStep r pending = some (x, pending')) :
    ∃ i, ∃ hi : i < pending.length, pending[i] = (r, x) ∧ pending' = pending.eraseIdx i := by
  unfold takeStep at h
  cases hf : pending.findIdx? (fun y ↦ decide (y.1 = r)) with
  | none => rw [hf] at h; cases h
  | some i =>
    rw [hf] at h
    obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    simp only [List.getElem?_eq_getElem hi, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 : pending[i].1 = r := by simpa using hp
    exact ⟨i, hi, Prod.ext h1 rfl, rfl⟩

/-- **A row `keccakRowAt` completes holds**: at an instruction the program fetches, its output is
`keccakRow?`'s. -/
theorem keccakRowAt_sound {κ : ℕ} (hκ : κ < 64) (img : MemoryImage κ) {p : ℕ}
    {prev out : KeccakState} {pc fp : K} {v : Vector UInt8 18} {ins : LeanIsaInstruction}
    {row R : Array K} (hf : prog.fetch pc = some ins)
    (h : keccakRowAt (powIndex κ) img p prev pc fp v ins row = some (out, R)) :
    keccakRow? prog img.read p prev v ⟨pc, fp⟩ = some out := by
  cases ins with
  | keccak om orun ob8 otok oout imm f =>
    have h' := congrArg (Option.map Prod.fst) h
    clear h
    simp only [Option.map_some] at h'
    unfold keccakRowAt at h'
    unfold keccakRow?
    rw [hf]
    rw [readIn_powIndex hκ] at h'
    cases hm : readMessage img.read fp (keccakMessageOffset om orun ob8) f.skips with
    | none => simp [hm] at h'
    | some cells =>
      cases hi : keccakInput f cells imm prev v.toList with
      | none => simp [hm, hi] at h'
      | some input =>
        simp only [hm, hi, Option.bind_eq_bind, Option.bind_some] at h' ⊢
        cases hl : f.linked <;> cases hs : f.sw <;> cases hw0 : f.w0 <;> cases hw1 : f.w1 <;>
          cases hmo : f.more
        all_goals simp only [hl, hs, hw0, hw1, hmo, Option.map_bind, Function.comp_def,
          Option.pure_def, Option.map_some, Bool.false_eq_true, ite_true, ite_false] at h' ⊢
        all_goals exact h'
  | xor | mulNative | setConstant | deref | jump => exact absurd h (by simp only [keccakRowAt]; simp)

/-- **The steps `keccakRowsFrom` takes**: where it completes, the order is the pending steps'
registers, up to order, and each step holds at its position after the one before. -/
theorem keccakRowsFrom_sound {κ : ℕ} (hκ : κ < 64) (img : MemoryImage κ) :
    ∀ (order : List (Registers K × Vector UInt8 18)) (p : ℕ) (prev : KeccakState)
      (pending : List (Registers K × LeanIsaInstruction × Array K)) (acc res : Array (Array K)),
      (∀ x ∈ pending, prog.fetch x.1.pc = some x.2.1) →
      keccakRowsFrom (powIndex κ) img order p prev pending acc = some res →
      (order.map (·.1)).Perm (pending.map (·.1)) ∧ KeccakRowsHold prog img.read p prev order
  | [], p, prev, pending, acc, res, _, h => by
    simp only [keccakRowsFrom] at h
    split_ifs at h with he
    obtain rfl : pending = [] := List.isEmpty_iff.mp he
    exact ⟨List.Perm.refl _, trivial⟩
  | (r, v) :: order, p, prev, pending, acc, res, hf, h => by
    simp only [keccakRowsFrom, Option.bind_eq_bind] at h
    obtain ⟨⟨⟨ins, row⟩, pending'⟩, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨out, row'⟩, hk, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i, hi, hpi, rfl⟩ := takeStep_spec ht
    have hfi : prog.fetch r.pc = some ins := by
      have := hf _ (List.getElem_mem hi)
      rwa [hpi] at this
    have hrow := keccakRowAt_sound hκ img hfi hk
    obtain ⟨hperm, hhold⟩ := keccakRowsFrom_sound hκ img order (p + 1) out _ _ _
      (fun x hx ↦ hf x (List.mem_of_mem_eraseIdx hx)) h
    refine ⟨?_, ?_⟩
    · have hp := (List.getElem_cons_eraseIdx_perm hi).map (·.1)
      rw [hpi, List.map_cons] at hp
      exact (hperm.cons r).trans hp
    · unfold KeccakRowsHold
      rw [show r = ⟨r.pc, r.fp⟩ from rfl, hrow]
      exact hhold

/-- The steps of a valid run fetch their instructions. -/
theorem fetch_traceSteps
    (hr : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) :
    ∀ st ∈ traceSteps t, prog.fetch st.pc = some st.ins := by
  intro st hst
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hst
  obtain ⟨ins, hf, -⟩ := stateAt_exec hr (List.mem_range.mp hk)
  have hs : (run prog t.memory k Registers.initial).getD Registers.initial = stateAt t k := rfl
  simp only [stepOf, hs, hf, Option.getD_some]

/-- The `KECCAK` steps of a valid run, as the pass records them, are the run's. -/
theorem keccakSteps_traceSteps
    (hr : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) :
    ((traceSteps t).filter fun st ↦ st.ins.opcode = .keccak).map (fun st ↦ (⟨st.pc, st.fp⟩ :
      Registers K)) = keccakStepsInRun prog t.memory t.stepCount Registers.initial := by
  rw [keccakSteps_eq hr, traceSteps, List.filter_map, List.map_map, List.filter_map]
  have hc : ∀ k ∈ List.range t.stepCount,
      ((fun st : Step ↦ decide (st.ins.opcode = .keccak)) ∘ fun k ↦ stepOf prog
        ((run prog t.memory k Registers.initial).getD Registers.initial)) k =
      ((fun r : Registers K ↦ decide ((prog.fetch r.pc).map LeanIsaInstruction.opcode =
        some .keccak)) ∘ stateAt t) k := by
    intro k hk
    obtain ⟨ins, hf, -⟩ := stateAt_exec hr (List.mem_range.mp hk)
    have hs : (run prog t.memory k Registers.initial).getD Registers.initial = stateAt t k := rfl
    simp [stepOf, hs, hf]
  rw [List.filter_congr hc]
  exact List.map_congr_left fun k _ ↦ rfl

/-- The run's `KECCAK` steps number its `KECCAK` instructions. -/
theorem length_keccakSteps
    (hr : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)) :
    (keccakStepsInRun prog t.memory t.stepCount Registers.initial).length =
      t.opcodeCount .keccak := by
  rw [Execution.count_eq_runRows hr, Execution.runRows, regs_eq_map hr, List.range_succ,
    List.map_append, List.map_singleton, List.dropLast_concat, keccakSteps_eq hr]

/-- `witness?` returns exactly on a valid execution whose `KECCAK` table is its run's steps, within
the cap. -/
theorem isSome_witness?_iff (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) :
    (witness? prog input t).isSome = true ↔
      ValidExecution prog input t ∧ t.KeccakRowsExact ∧ t.committedSize ≤ 2 ^ 30 := by
  refine ⟨fun h ↦ ?_, fun ⟨hv, hex, hcap⟩ ↦ by rw [witness?_eq hv hex hcap]; rfl⟩
  unfold witness? at h
  by_cases hb : boundaryOK input t = true
  swap
  · simp [hb] at h
  rw [ite_eq_left hb] at h
  have hB := (boundaryOK_iff input t).mp hb
  have hκ : t.logMemorySize < 64 := by have := hB.2.1; unfold maxLogMem at this; omega
  simp only at h
  rw [runSteps_eq t hκ] at h
  by_cases hr : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)
  swap
  · simp [hr] at h
  rw [ite_eq_left hr] at h
  simp only at h
  rw [committedSizeOf_eq t (opCount_traceSteps hr)] at h
  by_cases hc : t.committedSize ≤ maxCommitted
  swap
  · simp [hc] at h
  rw [ite_eq_left hc] at h
  cases hk : keccakTable (powIndex t.logMemorySize) t.memory t.keccakRows
      (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize (traceSteps t).toArray) with
  | none => rw [hk] at h; simp at h
  | some acc =>
    unfold keccakTable at hk
    obtain ⟨rows, hrows, -⟩ := Option.map_eq_some_iff.mp hk
    have hpend := rowsOf_keccak (powIndex t.logMemorySize) t.memory prog.logSize (traceSteps t)
    have hfetch : ∀ x ∈ (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize
        (traceSteps t).toArray).keccak.toList, prog.fetch x.1.pc = some x.2.1 := by
      intro x hx
      have hm : (x.1, x.2.1) ∈ ((traceSteps t).filter fun st ↦ st.ins.opcode = .keccak).map
          fun st ↦ ((⟨st.pc, st.fp⟩ : Registers K), st.ins) := hpend ▸ List.mem_map_of_mem hx
      obtain ⟨st, hst, he⟩ := List.mem_map.mp hm
      simp only [Prod.mk.injEq] at he
      rw [← he.1, ← he.2]
      exact fetch_traceSteps hr st (List.mem_filter.mp hst).1
    obtain ⟨hperm, hhold⟩ := keccakRowsFrom_sound hκ t.memory _ _ _ _ _ _ hfetch hrows
    have hregs : (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize
        (traceSteps t).toArray).keccak.toList.map (·.1) =
          keccakStepsInRun prog t.memory t.stepCount Registers.initial := by
      have := congrArg (List.map Prod.fst) hpend
      simp only [List.map_map] at this
      rw [← keccakSteps_traceSteps hr]
      exact this
    rw [hregs] at hperm
    have hex : t.KeccakRowsExact := hperm.symm
    have hlen : t.keccakRows.length ≤ 2 ^ 30 := by
      rw [← List.length_map (f := (·.1)), hperm.length_eq, length_keccakSteps hr]
      refine le_trans ?_ hc
      have hk9 : 2 ^ Nat.clog 2 (t.opcodeCount .keccak) ≤
          2 ^ max (Nat.clog 2 (t.opcodeCount .keccak)) 9 :=
        Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
      have h3 : 2 ^ max (Nat.clog 2 (t.opcodeCount .keccak)) 9 ≤ t.committedSize := by
        have : 0 < 2 ^ prog.logSize := Nat.two_pow_pos _
        simp only [Execution.committedSize_eq_clog]
        omega
      exact (Nat.le_pow_clog (b := 2) (by norm_num) _).trans (hk9.trans h3)
    exact ⟨⟨hB, hr, ⟨[], by rw [List.append_nil]; exact hex⟩, hlen, hhold⟩, hex, hc⟩

end

end

end LeanVM.Prover
