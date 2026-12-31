module

public import Spec.Prover.Columns
public import LeanVM.Arithmetization.Completeness.Theorem
import LeanVM.Protocol.Extraction.Run
public import LeanVM.Protocol.EndToEnd.Front.LayoutStack
public import Security.LeanVmSoundness
public import LeanVM.Arithmetization.Completeness.Witness
public import LeanVM.Protocol.LeanIsa.Complete
public import LeanVM.Protocol.EndToEnd.Complete.Claims
public import LeanVM.Protocol.EndToEnd.Front.LayoutInstance
public import LeanVM.Protocol.EndToEnd.Front.LayoutSizes
public import LeanVM.Protocol.EndToEnd.Complete.Small
import LeanVM.Arithmetization.Completeness.Satisfied
import LeanVM.Parameters.Generator
import LeanVM.Facts.LayoutNumbers

/-!
# The witness of an execution

The executable prover's columns and stack (`witness?`) are the specification's at the witness of
an execution (`traceWitness`). In order:

* the run of a trace (`stepsFrom_eq`, `runSteps_eq`);
* the rows of a run (`rowsInv_rowsOf`);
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

/-- The skeleton of a step. -/
def Step.toSkel (st : Step) : Skel := ⟨st.pc, st.fp, st.ins⟩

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
  (List.range t.stepCount).map fun k ↦ stepOf prog
    ((run prog t.memory k Registers.initial).getD Registers.initial)

/-- **The run of a trace** through the indices: its steps when it ends in the final state. -/
theorem runSteps_eq (t : Execution prog) (hκ : t.logMemorySize < 64) :
    runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t =
      if run prog t.memory t.stepCount Registers.initial =
          some (Registers.final prog) then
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
    (hv : run prog t.memory t.stepCount Registers.initial =
      some (Registers.final prog)) :
    (traceSteps t).map Step.toSkel = t.runSkels := by
  rw [runSkels_eq hv, traceSteps, List.map_map]
  rfl

/-- A step of a valid run: its slot is its counter's, it fetches its instruction there, and the
instruction executes. -/
def StepOk (prog : LeanIsaProgram) {κ : ℕ} (img : MemoryImage κ)
    (st : Step) : Prop :=
  ∃ h : st.slot < 2 ^ prog.logSize, st.pc = Parameters.addressOfIndex st.slot ∧
    prog.instructions ⟨st.slot, h⟩ = st.ins ∧
    ∃ next, execute img ⟨st.pc, st.fp⟩ st.ins = some next

/-- Every step of a valid run is sound. -/
theorem stepOk_traceSteps {t : Execution prog}
    (hv : run prog t.memory t.stepCount Registers.initial =
      some (Registers.final prog)) :
    ∀ st ∈ traceSteps t, StepOk prog t.memory st := by
  intro st hst
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hst
  have hk' := List.mem_range.mp hk
  obtain ⟨ins, hf, hex⟩ := stateAt_exec hv hk'
  obtain ⟨i, hi, hci⟩ := (LeanIsaProgram.fetch_eq_some_iff prog).mp hf
  have hg : addressIndex? prog.logSize (stateAt t k).pc = some i :=
    (gLog?_spec (LeanVM.Protocol.Halting.logSize_lt prog)).mpr hi
  have hs : stateAt t k =
      (run prog t.memory k Registers.initial).getD Registers.initial := rfl
  rw [← hs]
  have hslot : (stepOf prog (stateAt t k)).slot = i := by simp [stepOf, hg]
  refine ⟨by rw [hslot]; exact i.isLt, ?_, ?_, ⟨stateAt t (k + 1), ?_⟩⟩
  · simpa [stepOf, hg] using hi
  · simp [stepOf, hg, hf, hci]
  · simpa [stepOf, hf] using hex

/-- The counts of the steps of a valid run are `Execution.opcodeCount`. -/
theorem opCount_traceSteps {t : Execution prog}
    (hv : run prog t.memory t.stepCount Registers.initial =
      some (Registers.final prog)) (op :
        Opcode) :
    opCount (traceSteps t).toArray op = t.opcodeCount op := by
  rw [Execution.count_eq_runRows hv, ← Execution.count_runSkels, ← runSkels_eq_steps hv]
  unfold opCount Skel.count Skel.onTable
  rw [List.countP_toArray, List.countP_eq_length_filter, List.filter_map, List.length_map]
  rfl

/-- The executable committed size is `Execution.committedSize` at the trace's counts. -/
theorem committedSizeOf_eq (t : Execution prog) {count : Opcode → ℕ}
    (h : ∀ op, count op = t.opcodeCount op) :
    committedSizeOf prog.logSize t.logMemorySize count = t.committedSize :=
  congrArg (committedSizeOf prog.logSize t.logMemorySize) (funext h)

end

/-!
## The rows of a run

`rowIn_powIndex`: through the memory index, a step's raw row is `rowOf`, cell for cell (the typed
rows of the tables flattened, `xorRow_toArray` and its siblings), at counts `1` past its reads (a
`KECCAK`'s in the circuit's order, `keccakCnt_eq`). `countReads_spec`: the counts of a sequence of
reads are `g` to the numbers `readExps` gives them, and the counters after them `g` to
`readBump`. `rowsInv_rowsOf`: over the steps of a valid run, `rowsOf` holds in table `op` the raw
rows of the rows of `skelRows` of the skeletons with that opcode, and its counters are `g` to
`skelMemFin` and `skelBcFin`, cell by cell.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol.Halting LeanVM.Protocol.Verifier

/-! ### The typed rows, flattened -/

theorem xorRow_toArray {F : Type} (r : XorRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.oA, r.oB, r.oC, r.vA[0], r.vA[1], r.vA[2], r.vB[0], r.vB[1], r.vB[2], r.rA,
      r.rB, r.rC, r.rbc] := by
  obtain ⟨pc, fp, oA, oB, oC, vA, vB, rA, rB, rC, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec3_toList, vec3_toList]
  simp

theorem mulRow_toArray {F : Type} (r : MulRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.oA, r.oB, r.oC, r.vA[0], r.vA[1], r.vA[2], r.vB[0], r.vB[1], r.vB[2], r.rA,
      r.rB, r.rC, r.rbc] := by
  obtain ⟨pc, fp, oA, oB, oC, vA, vB, rA, rB, rC, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec3_toList, vec3_toList]
  simp

theorem setRow_toArray {F : Type} (r : SetRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.o, r.k[0], r.k[1], r.k[2], r.r, r.rbc] := by
  obtain ⟨pc, fp, o, k, rr, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec3_toList]
  simp

theorem derefRow_toArray {F : Type} (r : DerefRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.o1, r.o2, r.o3, r.p, r.v3[0], r.v3[1], r.v3[2], r.r1, r.r2, r.r3, r.rbc] := by
  obtain ⟨pc, fp, o1, o2, o3, p, v3, r1, r2, r3, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec3_toList]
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
    #[r.pc, r.fp, r.fword, r.partB, r.partA] ++ r.om.toArray ++
      #[r.otail, r.ob8, r.ocap, r.oout] ++ r.ox.toArray ++ #[r.fill, r.fillB, r.fillA] ++
        r.lin.toArray ++ r.out.toArray ++ r.inw.toArray ++ r.cnt.toArray ++ #[r.rbc] := by
  obtain ⟨pc, fp, fword, partB, partA, om, otail, ob8, ocap, oout, ox, fill, fillB, fillA, lin,
    out, inw, cnt, rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  simp [Vector.toList_push, Vector.toList_toArray]

theorem memRow_toArray {F : Type} (r : MemRow F) : (toElements r).toArray =
    #[r.m[0], r.m[1], r.m[2], r.idx, r.cntFin] := by
  obtain ⟨m, idx, cntFin⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  rw [vec3_toList]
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

/-- A step writes at most the thirteen cells of the state. -/
theorem written_le (f : KeccakFlags) : f.written ≤ 13 := by
  unfold KeccakFlagBits.written
  split
  · rename_i c _
    fin_cases c <;> simp [placedCells, placedCellsAt, keccakValueBytes]
  · split_ifs <;> omega

/-- A `KECCAK`'s gates: its reads made, then its writes left off. -/
theorem keccakGates_eq (f : KeccakFlags) :
    keccakGates f =
      List.replicate (17 + f.written) true ++ List.replicate (13 - f.written) false := by
  obtain ⟨⟨odd, outOdd, val, state, two, place⟩, hv⟩ := f
  cases place with
  | none =>
    cases state <;> cases two
    case false.false | true.true => exact absurd hv (by cases odd <;> cases outOdd <;> cases val <;> decide)
    all_goals simp_all [keccakGates, KeccakFlagBits.writes, KeccakFlagBits.written]
  | some p =>
    cases state <;> cases two
    · fin_cases p <;> rfl
    all_goals simp [KeccakFlagBits.valid] at hv

/-- The cells a `KECCAK` reads, in the circuit's order: its seventeen cells, then the first
`written` cells from `[o_out]`, those it writes. -/
theorem readAddrs_keccak (img : MemoryImage κ) (fp : K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (ox : Fin 2 → K) (f : KeccakFlags) :
    readAddrs img fp (.keccak om otail ob8 ocap oout ox f) =
      (List.finRange 17).map (fun c ↦ fp * keccakInputCellOffset om otail ob8 ocap ox c) ++
        (List.range f.written).map fun k ↦ fp * (g ^ k * oout) := by
  have hw := written_le f
  have hl : (keccakAddrs fp om otail ob8 ocap oout ox).length = 17 + 13 := rfl
  have hA : keccakAddrs fp om otail ob8 ocap oout ox =
      (List.finRange 17).map (fun c ↦ fp * keccakInputCellOffset om otail ob8 ocap ox c) ++
        (List.range 13).map fun k ↦ fp * (g ^ k * oout) := by
    simp [keccakAddrs, keccakInputCellOffset, List.finRange, List.range_succ]
  have key : ∀ (n m : ℕ) (l : List K), l.length = n + m →
      (((List.replicate n true ++ List.replicate m false).zip l).filter (·.1)).map (·.2) =
        l.take n := by
    intro n m
    induction n generalizing m with
    | zero =>
      intro l hl
      induction m generalizing l with
      | zero => cases l <;> simp_all
      | succ m ih => cases l <;> simp_all [List.replicate_succ]
    | succ n ih =>
      intro l hl
      cases l with
      | nil => exfalso; simp only [List.length_nil] at hl; omega
      | cons a l => simp [List.replicate_succ, ih m l (by simp at hl; omega)]
  show (((keccakGates f).zip _).filter (·.1)).map (·.2) = _
  rw [keccakGates_eq, key _ _ _ (by rw [hl]; omega), hA, List.take_append]
  simp only [List.length_map, List.length_finRange]
  rw [List.take_of_length_le (by simp), show 17 + f.written - 17 = f.written by omega]
  simp [← List.map_take, List.take_range, Nat.min_eq_left hw]

/-- The cells an instruction reads, through the index, are `readAddrs`. -/
theorem addrsIn_powIndex (hκ : κ < 64) (img : MemoryImage κ) (fp : K) (ins : LeanIsaInstruction) :
    addrsIn (powIndex κ) img fp ins = readAddrs img fp ins := by
  cases ins with
  | keccak om otail ob8 ocap oout ox f => rw [readAddrs_keccak]; rfl
  | _ => simp [addrsIn, readAddrs, limbsIn_powIndex hκ]

/-- The word at an address, as its limbs read back, is the word read, `0` where there is none. -/
theorem cellAt_eq_getD (img : MemoryImage κ) (a : K) :
    LeanVM.Arithmetization.cellAt img a = (img.read a).getD 0 := by
  unfold LeanVM.Arithmetization.cellAt MemoryImage.limbsAt
  cases img.read a with
  | none => rfl
  | some v => exact ofLimbs_limb v

/-- A state's output words, as `keccakRowOf` lists them, are `outputWordsK`. -/
theorem ofFn_outputWordK (S : KeccakState) :
    (Vector.ofFn fun w : Fin 36 ↦ outputWordK S w).toArray = outputWordsK S := by
  have h36 : keccakOutputWords = 36 := by decide
  apply Array.ext (by simp [outputWordsK, outputWords, h36])
  intro i h1 h2
  have hi : i < 36 := by simpa using h1
  simp [outputWordK, outputWordsK, List.getD_eq_getElem?_getD, outputWords, h36]

/-- The input words, as `keccakRowOf` lists them, are the pass's. -/
theorem ofFn_inputWordK (L : KeccakState) (F partB partA : K) :
    (Vector.ofFn fun i : Fin 27 ↦ inputWordK L F partB partA i).toArray =
      ((inputWords L F.lane partB.lane partA.lane).map K.ofLane).toArray := by
  have h27 : keccakInputWords = 27 := by decide
  apply Array.ext (by simp [inputWords, h27])
  intro i h1 h2
  have hi : i < 27 := by simpa using h1
  simp [inputWordK, List.getD_eq_getElem?_getD, inputWords, h27]

/-- **A `KECCAK`'s row through the index** is `keccakRowOf`'s, its counts `c 0, …, c 29`. -/
theorem rowIn_keccak (hκ : κ < 64) (img : MemoryImage κ) (pc fp : K) (c : ℕ → K) (rbc : K)
    (om : Fin 4 → K) (otail ob8 ocap oout : K) (ox : Fin 2 → K) (f : KeccakFlags) :
    rowIn (powIndex κ) img pc fp c rbc (.keccak om otail ob8 ocap oout ox f) =
      rawRow (keccakRowOf img pc fp om otail ob8 ocap oout ox f (Vector.ofFn fun j ↦ c j) rbc) := by
  have hcells : (readCells (readIn (powIndex κ) img) fp
      (keccakInputCellOffset om otail ob8 ocap ox)).getD (fun _ ↦ 0) =
        keccakCellsAt img fp om otail ob8 ocap ox := by
    rw [readIn_powIndex hκ]
    rfl
  have hcell : ∀ a, (readIn (powIndex κ) img a).getD 0 = LeanVM.Arithmetization.cellAt img a :=
    fun a ↦ by rw [readIn_powIndex hκ, cellAt_eq_getD]
  generalize hF : keccakFillsAt img fp om otail ob8 ocap oout ox f = F
  have hF' : keccakFills f (keccakCellsAt img fp om otail ob8 ocap ox)
      (keccakOutsAt img fp oout f) = F := hF
  generalize hI : keccakInputAt img fp om otail ob8 ocap ox f = I
  have hI' : (keccakInput f (keccakCellsAt img fp om otail ob8 ocap ox)).getD
      (Vector.replicate 25 0) = I := hI
  obtain ⟨fill, fillB, partB, partA, fillA⟩ := F
  rw [rawRow, keccakRow_toArray, keccakRowOf]
  simp only [hI, hF]
  rw [ofFn_outputWordK, ofFn_inputWordK, Vector.toArray_ofFn]
  have hout : ((List.range f.written).map fun k ↦
      LeanVM.Arithmetization.cellAt img (fp * (g ^ k * oout))) = keccakOutsAt img fp oout f := rfl
  simp only [rowIn, hcells, hcell, hI', hout, hF', Vector.toArray_ofFn]
  apply Array.toList_inj.mp
  simp only [Array.toList_append, List.append_assoc]
  rfl

/-- The gated counts of reads made then reads not made: the made reads' counts, then `1`. -/
theorem gatedCnts_prefix (c : ℕ → K) (b : ℕ) : ∀ (a n : ℕ),
    gatedCnts c n (List.replicate a true ++ List.replicate b false) =
      (List.range a).map (fun i ↦ c (n + i)) ++ List.replicate b 1
  | 0, n => by
    induction b with
    | zero => rfl
    | succ b ih =>
      have h : gatedCnts c n (List.replicate 0 true ++ List.replicate (b + 1) false) =
          1 :: gatedCnts c n (List.replicate 0 true ++ List.replicate b false) := rfl
      rw [h, ih]
      rfl
  | a + 1, n => by
    have h : gatedCnts c n (List.replicate (a + 1) true ++ List.replicate b false) =
        c n :: gatedCnts c (n + 1) (List.replicate a true ++ List.replicate b false) := rfl
    rw [h, gatedCnts_prefix c b a (n + 1), List.range_succ_eq_map, List.map_cons, List.map_map,
      List.cons_append]
    congr 2
    exact List.map_congr_left fun i _ ↦ congrArg c (by omega)

/-- **A `KECCAK`'s counts in the circuit's order** are its counts, given `1` past its reads. -/
theorem keccakCnt_eq (f : KeccakFlags) (c : ℕ → K) (hc : ∀ j, 17 + f.written ≤ j → c j = 1) :
    LeanVM.Arithmetization.keccakCnt f c = Vector.ofFn fun j ↦ c j := by
  have hw := written_le f
  unfold LeanVM.Arithmetization.keccakCnt
  rw [keccakGates_eq, gatedCnts_prefix]
  refine Vector.ext fun j hj ↦ ?_
  simp only [Vector.getElem_ofFn, Nat.zero_add, List.getD_eq_getElem?_getD]
  by_cases hjw : j < 17 + f.written
  · rw [List.getElem?_append_left (by simpa using hjw)]
    simp [hjw]
  · rw [List.getElem?_append_right (by simp; omega), hc j (by omega)]
    simp only [List.length_map, List.length_range, List.getElem?_replicate]
    split_ifs <;> rfl

/-- **The raw row through the index is `rowOf`**, at counts `1` past the instruction's reads. -/
theorem rowIn_powIndex (hκ : κ < 64) (img : MemoryImage κ) (sk : Skel) (c : ℕ → K) (rbc : K)
    (hc : ∀ j, (readAddrs img sk.fp sk.ins).length ≤ j → c j = 1) :
    rowIn (powIndex κ) img sk.pc sk.fp c rbc sk.ins = rowOf img sk c rbc := by
  obtain ⟨pc, fp, ins⟩ := sk
  cases ins with
  | xor oA oB oC =>
    simp only [rowIn, rowOf, rawRow, xorRow_toArray, xorRowOf, limbsIn_powIndex hκ]
  | mulNative oA oB oC =>
    simp only [rowIn, rowOf, rawRow, mulRow_toArray, mulRowOf, limbsIn_powIndex hκ]
  | setConstant o k =>
    simp only [rowIn, rowOf, rawRow, setRow_toArray, setRowOf]
    simp
  | deref o1 o2 o3 =>
    simp only [rowIn, rowOf, rawRow, derefRow_toArray, derefRowOf, limbsIn_powIndex hκ]
  | jump oc od of =>
    simp only [rowIn, rowOf, jumpRaw, rawRow, jumpRow_toArray, jumpRowOf, limbsIn_powIndex hκ]
    simp
  | keccak om otail ob8 ocap oout ox f =>
    have hc' : ∀ j, 17 + f.written ≤ j → c j = 1 := fun j hj ↦ hc j (by
      show (readAddrs img fp (.keccak om otail ob8 ocap oout ox f)).length ≤ j
      rw [readAddrs_keccak]
      simpa using hj)
    simp only [rowOf, keccakRowOfSk, keccakCnt_eq f c hc']
    exact rowIn_keccak hκ img pc fp c rbc om otail ob8 ocap oout ox f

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

/-- **The counts of a sequence of reads**: `g` to the numbers `readExps` gives them, the counters
after them `g` to `readBump`. -/
theorem countReads_spec (hκ : κ < 64) :
    ∀ (as : List K) (s : K → ℕ) (cs ctr : Array K),
      (∀ a ∈ as, ∃ i, i < 2 ^ κ ∧ a = addressOfIndex i) → CtrOk κ s ctr →
      (countReads (powIndex κ) κ as cs ctr).1 = cs ++ ((readExps s as).map (g ^ ·)).toArray ∧
      CtrOk κ (readBump s as) (countReads (powIndex κ) κ as cs ctr).2
  | [], s, cs, ctr, _, h => by simp [countReads, readExps, readBump, h]
  | a :: rest, s, cs, ctr, ha, h => by
    obtain ⟨i, hi, rfl⟩ := ha a List.mem_cons_self
    have hg : gLogIn (powIndex κ) κ (addressOfIndex i) = some ⟨i, hi⟩ := by
      rw [gLogIn_powIndex hκ]
      exact (gLog?_spec hκ (i := ⟨i, hi⟩)).mpr rfl
    have hget : ctr.getD i 1 = g ^ s (addressOfIndex i) := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.1]; exact hi),
        Option.getD_some, h.2]
    obtain ⟨h1, h2⟩ := countReads_spec hκ rest
      (Function.update s (addressOfIndex i) (s (addressOfIndex i) + 1))
      (cs.push (ctr.getD i 1)) (ctr.modify i (g * ·))
      (fun a ha' ↦ ha a (List.mem_cons_of_mem _ ha')) (ctrOk_modify hκ h hi)
    simp only [countReads, hg]
    refine ⟨?_, h2⟩
    rw [h1, hget]
    simp [readExps]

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

/-- What the pass has built after the steps of the skeletons `S`: each table's rows are the raw
rows of `S`'s rows of its opcode, and the counters are `g` to the reads so far. -/
structure RowsInv (img : MemoryImage κ) (logSize : ℕ) (acc : Rows) (S : List Skel) : Prop where
  tabs_size : acc.tabs.size = 6
  tabs : ∀ op, (acc.tabs.getD (opTableIdx op) #[]).toList =
    ((mkRows img inputCounts (fun _ ↦ 0) S).filter fun r ↦ r.sk.ins.opcode = op).map
      (PRow.raw img)
  mem : CtrOk κ (readBump inputCounts (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) acc.mem
  bc : CtrOk logSize (readBump (fun _ ↦ 0) (S.map (·.pc))) acc.bc

/-- The table index of an opcode is below six. -/
theorem tableOf_lt (op : Opcode) : opTableIdx op < 6 := by cases op <;> decide

/-- Distinct opcodes have distinct tables. -/
theorem tableOf_inj {op op' : Opcode} (h : opTableIdx op = opTableIdx op') : op = op' := by
  cases op <;> cases op' <;> first | rfl | exact absurd h (by decide)

/-- The memory counters the pass starts from are those after the verifier's two reads. -/
theorem ctrOk_input (hκ : κ < 64) (hκ0 : 0 < κ) :
    CtrOk κ inputCounts (Array.replicate 2 g ++ Array.replicate (2 ^ κ - 2) 1) := by
  have h2 : 2 ≤ 2 ^ κ := Nat.le_self_pow hκ0.ne' 2
  refine ⟨by simp; omega, fun i h ↦ ?_⟩
  have hi : i < 2 ^ κ := by simp at h; omega
  have hne : addressOfIndex 1 ≠ addressOfIndex 0 := by decide +kernel
  have h0 := gpow_inj hκ hi (j := 0) (by omega)
  have h1 := gpow_inj hκ hi (j := 1) (by omega)
  simp only [inputCounts, readBump, Function.update_of_ne hne, Array.getElem_append,
    Array.size_replicate, Array.getElem_replicate]
  split_ifs with hlt
  · interval_cases i
    · rw [Function.update_of_ne hne.symm, Function.update_self]
      simp
    · rw [Function.update_self]
      simp
  · rw [Function.update_of_ne (mt h1.mp (by omega)), Function.update_of_ne (mt h0.mp (by omega)),
      pow_zero]

/-- The pass starts from the invariant. -/
theorem rowsInv_init (hκ : κ < 64) (hκ0 : 0 < κ) (img : MemoryImage κ) (logSize : ℕ) :
    RowsInv img logSize ⟨Array.replicate 6 #[],
      Array.replicate 2 g ++ Array.replicate (2 ^ κ - 2) 1,
      Array.replicate (2 ^ logSize) 1⟩ [] := by
  refine ⟨by simp, fun op ↦ ?_, by simpa [readBump] using ctrOk_input hκ hκ0,
    ⟨by simp, fun i h ↦ ?_⟩⟩
  · have := tableOf_lt op
    simp [mkRows, Array.getD_eq_getD_getElem?, this]
  · simp [readBump]

/-- One read bumps its cell's counter. -/
theorem readBump_single {ι : Type} [DecidableEq ι] (s : ι → ℕ) (a : ι) :
    readBump s [a] = Function.update s a (s a + 1) := rfl

/-- `g` to a list of numbers, read with the default `1`, is `g` to the list read with `0`. -/
theorem getD_map_pow (l : List ℕ) (j : ℕ) : (l.map (g ^ ·)).toArray.getD j 1 = g ^ l.getD j 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getD_eq_getElem?_getD]
  cases l[j]? <;> simp

/-- One step of the pass, unfolded. -/
theorem stepRows_eq (memIdx : Std.HashMap UInt64 ℕ) (img : MemoryImage κ) (acc : Rows) (st : Step) :
    stepRows memIdx img acc st =
      ⟨acc.tabs.modify (opTableIdx st.ins.opcode) (·.push (rowIn memIdx img st.pc st.fp
          (fun j ↦ (countReads memIdx κ (addrsIn memIdx img st.fp st.ins) #[] acc.mem).1.getD j 1)
          (acc.bc.getD st.slot 1) st.ins)),
        (countReads memIdx κ (addrsIn memIdx img st.fp st.ins) #[] acc.mem).2,
        acc.bc.modify st.slot (g * ·)⟩ := rfl

/-- **One step keeps the invariant.** -/
theorem rowsInv_step (hκ : κ < 64) {prog : LeanIsaProgram} (img : MemoryImage κ) {acc : Rows}
    {S : List Skel} (h : RowsInv img prog.logSize acc S) {st : Step}
    (hst : StepOk prog img st) :
    RowsInv img prog.logSize (stepRows (powIndex κ) img acc st) (S ++ [st.toSkel]) := by
  obtain ⟨hslot, hpc, -, next, hex⟩ := hst
  have hvalid : ∀ a ∈ readAddrs img st.fp st.ins, ∃ i, i < 2 ^ κ ∧ a = addressOfIndex i := by
    intro a ha
    obtain ⟨w, hw⟩ := readAddrs_valid_of_exec hex a ha
    obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff hκ img).mp hw
    exact ⟨i, i.isLt, hi⟩
  obtain ⟨hc1, hc2⟩ := countReads_spec hκ (readAddrs img st.fp st.ins)
    (readBump inputCounts (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) #[] acc.mem
    hvalid h.mem
  have hbc : acc.bc.getD st.slot 1 = g ^ readBump (fun _ ↦ 0) (S.map (·.pc)) st.pc := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.bc.1]; exact hslot),
      Option.getD_some, h.bc.2, hpc]
  have hrow : rowIn (powIndex κ) img st.pc st.fp
      (fun j ↦ (countReads (powIndex κ) κ (addrsIn (powIndex κ) img st.fp st.ins) #[]
        acc.mem).1.getD j 1) (acc.bc.getD st.slot 1) st.ins =
      PRow.raw img ⟨st.toSkel, readExps (readBump inputCounts
        (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) (readAddrs img st.fp st.ins),
        readBump (fun _ ↦ 0) (S.map (·.pc)) st.pc⟩ := by
    have hcnt : (fun j ↦ (countReads (powIndex κ) κ (addrsIn (powIndex κ) img st.fp st.ins) #[]
        acc.mem).1.getD j 1) = PRow.cnt ⟨st.toSkel, readExps (readBump inputCounts
          (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) (readAddrs img st.fp st.ins),
          readBump (fun _ ↦ 0) (S.map (·.pc)) st.pc⟩ := by
      funext j
      rw [addrsIn_powIndex hκ, hc1]
      simp only [PRow.cnt, Array.empty_append, getD_map_pow]
    rw [hcnt, hbc]
    refine rowIn_powIndex hκ img st.toSkel _ _ fun j hj ↦ ?_
    simp only [PRow.cnt, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [readExps_length]; exact hj)]
    simp
  rw [stepRows_eq]
  refine ⟨by simp [h.tabs_size], fun op ↦ ?_, ?_, ?_⟩
  · rw [mkRows_concat, List.filter_append, List.map_append]
    have hlt := tableOf_lt op
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem
      (by rw [Array.size_modify, h.tabs_size]; exact hlt), Option.getD_some, Array.getElem_modify]
    have hold := h.tabs op
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.tabs_size]; exact hlt),
      Option.getD_some] at hold
    by_cases hop : st.ins.opcode = op
    · rw [ite_eq_left (by rw [hop]), Array.toList_push, hold, hrow]
      simp [Step.toSkel, hop]
    · rw [ite_eq_right (fun e ↦ hop (tableOf_inj e)), hold]
      simp [Step.toSkel, hop]
  · rw [List.flatMap_append, readBump_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, addrsIn_powIndex hκ]
    exact hc2
  · have := ctrOk_modify (LeanVM.Protocol.Halting.logSize_lt prog) h.bc hslot
    rw [← hpc] at this
    rw [List.map_append, readBump_append, List.map_cons, List.map_nil, readBump_single]
    exact this

/-- **The rows of a valid run's steps.** Over steps that each fetch and execute, the pass holds,
table by table, the raw rows of the rows of their skeletons, and its counters are `g` to the
finalize counts. -/
theorem rowsInv_rowsOf (hκ : κ < 64) (hκ0 : 0 < κ) {prog : LeanIsaProgram} (img : MemoryImage κ)
    (L : List Step)
    (hL : ∀ st ∈ L, StepOk prog img st) :
    RowsInv img prog.logSize (rowsOf (powIndex κ) img prog.logSize L.toArray)
      (L.map Step.toSkel) := by
  unfold rowsOf
  rw [List.foldl_toArray]
  suffices ∀ (L₁ L₂ : List Step) (acc : Rows), (∀ st ∈ L₂, StepOk prog img st) →
      RowsInv img prog.logSize acc (L₁.map Step.toSkel) →
      RowsInv img prog.logSize (L₂.foldl (stepRows (powIndex κ) img) acc)
        ((L₁ ++ L₂).map Step.toSkel) from
    this [] L _ hL (rowsInv_init hκ hκ0 img prog.logSize)
  intro L₁ L₂
  induction L₂ generalizing L₁ with
  | nil => intro acc _ h; simpa using h
  | cons st rest ih =>
    intro acc hrest h
    have h' := rowsInv_step hκ img h (hrest st List.mem_cons_self)
    have := ih (L₁ ++ [st]) _ (fun st' hs ↦ hrest st' (List.mem_cons_of_mem _ hs))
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

/-- A column of the `KECCAK` table in `18 … 42` is an input lane. -/
theorem eq_inCol {i : Fin (width (opIdx 5))} (h : 18 ≤ i.val) (h' : i.val < 43) :
    (⟨opIdx 5, i⟩ : Col) = inCol ⟨i.val - 18, by omega⟩ := by
  unfold inCol
  congr 1
  exact Fin.ext (by simp; omega)

variable {prog : LeanIsaProgram} {κ : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))
  (hp : 0 < (imageOf w.data).1)

/-- An input lane of a witness, at the sizes it carries, is its cell, a padding row's zero. -/
theorem inLaneOf_eq (x : ℕ) (l : Fin 25) :
    inLaneOf prog (witnessSizes w hp) w x l = cellOf (tableAt w 5) x (18 + l) := by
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
        (inCol l)).values[x]'hx = cellOf (tableAt w 5) x (18 + l) := by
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
    · have h13 : 18 ≤ i.val := hl.2.1
      have h38 : i.val < 43 := hl.2.2
      refine (congrArg (fun c : Col ↦ ((leanIsaInstance prog (witnessSizes w hp)).column
        (stackOf prog (witnessSizes w hp) w) c).values.toArray) (eq_inCol h13 h38)).trans ?_
      refine Array.ext (by simp only [Vector.size_toArray, Array.size_ofFn]; rfl)
        fun x h1 h2 ↦ ?_
      have hx : x < 2 ^ (witnessSizes w hp).τ 5 := by simpa using h2
      rw [Array.getElem_ofFn, Vector.getElem_toArray]
      exact (column_getElem_in w hp ⟨i.val - 18, by omega⟩ x hx).trans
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
theorem traceBounds_of (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ maxCommitted) :
    TraceBounds t := by
  refine ⟨hv.1.2.1, fun op ↦ ?_⟩
  rw [Execution.count_runSkels, ← Execution.count_eq_runRows hv.2]
  exact opcodeCount_le_of_budget hcap op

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
noncomputable def traceRows (t : Execution prog) : Rows :=
  rowsOf (powIndex t.logMemorySize) t.memory prog.logSize (traceSteps t).toArray

/-- A valid execution's memory is within `addressIndex?`'s address space. -/
theorem κ_lt_of_valid (hv : ValidExecution prog input t) : t.logMemorySize < 64 := by
  have := hv.1.2.1; unfold maxLogMem at this; omega

/-- The pass over a valid run keeps the invariant at the run's skeletons. -/
theorem rowsInv_trace (hv : ValidExecution prog input t) :
    RowsInv t.memory prog.logSize (traceRows t) t.runSkels := by
  have hκ0 : 0 < t.logMemorySize := by
    have := hv.1.1
    unfold minLogMem at this
    omega
  have := rowsInv_rowsOf (κ_lt_of_valid hv) hκ0 t.memory (traceSteps t) (stepOk_traceSteps hv.2)
  rwa [runSkels_eq_steps hv.2] at this

/-- The rows of the opcode tables of `skelWitness`. -/
theorem tableAt_skelWitness {κ : ℕ} (img : MemoryImage κ) (S : List Skel) (hκ : κ ≤ maxLogMem)
    (hrows : ∀ op, Skel.count op S ≤ 2 ^ maxLogRows) (j : Fin 6) :
    (tableAt (skelWitness prog input img S hκ hrows) ⟨j, by omega⟩).table =
      Arithmetization.opRows img (skelRows img S) (tableOpcode j) := by
  rw [skelWitness_tableAt_table]
  fin_cases j <;> rfl

/-- The table of the opcode of table `j` is `j`. -/
theorem tableOf_tableOpcode (j : Fin 6) : opTableIdx (tableOpcode j) = j := by
  fin_cases j <;> rfl

/-- **The pass's tables are the witness's opcode tables.** -/
theorem tabs_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (j : Fin 6) :
    ((traceRows t).tabs.getD j #[]).toList =
      (tableAt (traceWitness prog input t) ⟨j, by omega⟩).table := by
  have h := (rowsInv_trace hv).tabs (tableOpcode j)
  rw [tableOf_tableOpcode] at h
  rw [h, traceWitness_eq hb, tableAt_skelWitness]
  rfl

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
  have h6 := (rowsInv_trace hv).tabs_size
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

/-- The state of zero lanes is the zero state. -/
theorem laneState_zero : laneState (fun _ ↦ 0) = zeroState := by
  apply Vector.ext
  intro i hi
  simp [laneState, zeroState]

/-- The twelve-round states of the pass. -/
theorem midStates_getD (R : Array (Array K)) (h x : ℕ) (hx : x < 2 ^ h) :
    (midStates R h).getD x zeroState =
      keccakSegment 0 (laneState fun l : Fin 25 ↦ cellAt R x (18 + l.val)) := by
  have hin : Protocol.Verifier.keccakIn = 18 := by decide +kernel
  simp only [midStates, inState, hin, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hx,
    dite_true, Option.getD_some]
  split_ifs with hr
  · rfl
  · have hz : (fun l : Fin 25 ↦ cellAt R x (18 + l.val)) = fun _ ↦ 0 := funext fun l ↦ by
      simp [cellAt, Array.getElem?_eq_none (Nat.not_lt.mp hr)]
    rw [hz, laneState_zero]
    rfl

/-- The memory block's cells. -/
theorem memCell_trace (hb : TraceBounds t) (x : ℕ) (hx : x < 2 ^ t.logMemorySize) (k : ℕ) :
    cellOf (tableAt (traceWitness prog input t) 6) x k =
      (#[(t.memory ⟨x, hx⟩).limb 0, (t.memory ⟨x, hx⟩).limb 1, (t.memory ⟨x, hx⟩).limb 2,
        addressOfIndex x,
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

`cols_trace`: on a valid execution, `colsOf` at `refCol c`
is the instance's column `c` read off `stackOf` of the specification witness, for every column
`c`: the memory's (its limbs and its finalize counts), `BYTECODE_FINAL_COUNTERS`, `QKECCAK`
(`qkeccak_trace`), the opcode tables' columns, the `KECCAK` input lanes and
spare columns among them, and the `KECCAK` derived columns (`keccakOutColumn_trace`,
`keccakInwColumn_trace`), which the
instance reads off `QKECCAK`: they agree because the witness's `KECCAK` table is valid.
-/

section

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Verifier
open Air.Flat (EnsembleWitness)

/-! ### The executable dispatch -/

/-- The opcode tables' first global columns follow the six framework columns. -/
theorem globalColumnBases_ge : ∀ j : Fin 6, 6 ≤ globalColumnBases.getD j 0 := by decide +kernel

/-- The table a column number of an opcode table falls in is that table. -/
theorem tableIndexOf_base : ∀ j : Fin 6, ∀ i : Fin (width (opIdx j)),
    tableIndexOf (globalColumnBases.getD j 0 + i) = j := by decide +kernel

/-- The `KECCAK` table's derived columns, by number. -/
theorem keccak_numbers : keccakOut = 43 ∧ keccakInw = 79 ∧ Verifier.keccakCnt = 106 := by
  decide +kernel

/-- The columns, by number. -/
theorem colsOf_getD {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ) (n : ℕ)
    (hn : n < lit% nGlobalCols) :
    (colsOf img acc logs).getD n #[] =
      columnAt img acc logs (midStates (acc.tabs.getD 5 #[]) (logs.getD 5 0)) n := by
  simp only [colsOf, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    Nat.lt_of_lt_of_eq hn nGlobalCols_eq.symm, dite_true, Option.getD_some]

/-- The column of an opcode table's column number: a `KECCAK` output word's from the table's rows
and the padding row, the table's column otherwise. -/
theorem columnAt_base {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) (j : Fin 6) (i : Fin (width (opIdx j))) :
    columnAt img acc logs mids (globalColumnBases.getD j 0 + i) =
      if j.val = 5 ∧ 43 ≤ i.val ∧ i.val < 79 then
        keccakOutColumn (acc.tabs.getD 5 #[]) (logs.getD 5 0) i
      else tableColumn (acc.tabs.getD j #[]) (logs.getD j 0) i := by
  have hb := globalColumnBases_ge j
  have hidx := tableIndexOf_base j i
  obtain ⟨h43, h79, -⟩ := keccak_numbers
  unfold columnAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [hidx, Nat.add_sub_cancel_left, h43, h79]

/-- The memory's limb columns, by number. -/
theorem columnAt_limb {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) (k : ℕ) (hk : k < 3) :
    columnAt img acc logs mids k = Array.ofFn (n := 2 ^ κ) fun x ↦ (img x).limb ⟨k, hk⟩ := by
  interval_cases k <;> rfl

theorem columnAt_mem {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) : columnAt img acc logs mids 3 = acc.mem := rfl

theorem columnAt_bc {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) : columnAt img acc logs mids 4 = acc.bc := rfl

theorem columnAt_qkeccak {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids : Array KeccakState) :
    columnAt img acc logs mids 5 = qkeccakColumn (acc.tabs.getD 5 #[]) (logs.getD 5 0) mids :=
  rfl

/-- An output word of `outWordsOf`, as the pass lists it. -/
theorem outWordsOf_getElem_K (S : KeccakState) (o : Fin 36) :
    (outWordsOf S)[o] = (outputWordsK S).getD o 0 := by
  have h36 : keccakOutputWords = 36 := by decide
  rw [outWordsOf, Fin.getElem_fin, Vector.getElem_ofFn, K.ofBits, UInt64.ofNat_toNat]
  simp [outputWordsK, outputWords, h36, List.getD_eq_getElem?_getD]

/-- The input words of the zero row are zero. -/
theorem inWordsOf_zero : ∀ v : Fin 27, (inWordsOf zeroState 0 0 0)[v] = 0 := by
  decide +kernel

/-! ### Every column of an execution -/

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-- The tables of an execution, by number. -/
theorem tabs_trace' (hv : ValidExecution prog input t) (hb : TraceBounds t) (j : ℕ) (hj : j < 6) :
    ((traceRows t).tabs.getD j #[]).toList =
      (tableAt (traceWitness prog input t) ⟨j, by omega⟩).table :=
  tabs_trace hv hb ⟨j, hj⟩

/-- **The memory columns**, computed: the image's limbs and the finalize counts. -/
theorem memColumn_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (logs : List ℕ)
    (mids : Array KeccakState) (k : Fin 4) :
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
    by_cases hk2 : k < 3
    · rw [columnAt_limb _ _ _ _ k hk2, Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hx)]
      interval_cases k <;> simp [memRowCell]
    · obtain rfl : k = 3 := by omega
      rw [columnAt_mem, Array.getElem?_eq_getElem (by rw [hI.mem.1]; exact hx), hI.mem.2]
      simp [memRowCell, skelMemFin]
  · rw [ite_eq_right hx]
    by_cases hk2 : k < 3
    · rw [columnAt_limb _ _ _ _ k hk2, Array.getElem?_ofFn,
        dite_eq_right_of_eq_false (eq_false hx)]
    · obtain rfl : k = 3 := by omega
      rw [columnAt_mem, Array.getElem?_eq_none (by rw [hI.mem.1]; omega)]

/-- **The bytecode's finalize counts**, computed. -/
theorem bfcntColumn_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (logs : List ℕ)
    (mids : Array KeccakState) :
    columnAt t.memory (traceRows t) logs mids 4 =
      (witnessColumn prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
        (traceWitness prog input t) bfcntCol).toArray := by
  have hI := rowsInv_trace (input := input) hv
  rw [columnAt_bc]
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
  have hin : keccakIn = 18 := by decide +kernel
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
        (18 + l.val)) =
          inLaneOf prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
          (traceWitness prog input t)
          (i.val % 2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5) :=
      funext fun l ↦ by rw [inLaneOf_eq _ (traceWitness_pos hv hb)]; exact cellAt_eq hR _ _
    rw [hin']
    rfl
  · exact cellAt_eq hR _ _

/-- The specification witness of a valid execution satisfies the constraint system. -/
theorem satisfiedBy_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    SatisfiedBy prog input (traceWitness prog input t) := by
  obtain ⟨⟨hmin, hκ, hw0, hw1⟩, hrun⟩ := id hv
  have hS : ∀ sk ∈ t.runSkels, SkelOk prog t.memory sk := by
    intro sk hsk
    rw [runSkels_eq hrun] at hsk
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsk
    exact skAt_ok hv.2 (List.mem_range.mp hk)
  rw [traceWitness_eq hb]
  exact skelWitness_satisfiedBy prog input t.memory _ hmin hκ hS (runSkels_state_perm hrun) hb.2
    hw0 hw1

/-- Past the rows of a valid execution's `KECCAK` table, the input lanes are zero. -/
theorem laneState_inLaneOf_of_le (hv : ValidExecution prog input t) (hb : TraceBounds t) (x : ℕ)
    (hx : (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).rows 5 ≤ x) :
    laneState (inLaneOf prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
      (traceWitness prog input t) x) = zeroState := by
  have : inLaneOf prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
      (traceWitness prog input t) x = fun _ ↦ 0 := funext fun l ↦ by
    simp [inLaneOf, Nat.not_lt.mpr hx]
  rw [this, laneState_zero]

/-- The `KECCAK` table of an execution has as many rows as its sizes say. -/
theorem keccakRows_size (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    ((traceRows t).tabs.getD 5 #[]).size =
      (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).rows 5 := by
  rw [← Array.length_toList, tabs_trace' hv hb 5 (by omega)]
  rfl

/-- **A `KECCAK` output word's column**, computed from the table's rows and the padding row: the
instance's, which it reads off `QKECCAK`, as the witness's `KECCAK` table is valid. -/
theorem keccakOutColumn_trace (hv : ValidExecution prog input t) (hb : TraceBounds t)
    {logs : List ℕ}
    (hl : logs.getD 5 0 =
      (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5)
    (i : Fin (width (opIdx 5))) (h43 : 43 ≤ i.val) (h79 : i.val < 79) :
    keccakOutColumn ((traceRows t).tabs.getD 5 #[]) (logs.getD 5 0) i =
      ((leanIsaInstance prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))).column
        (stackOf prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
          (traceWitness prog input t)) ⟨opIdx 5, i⟩).values.toArray := by
  obtain ⟨o, rfl⟩ : ∃ o : Fin 36, i = (outCol o).2 :=
    ⟨⟨i.val - 43, by omega⟩, Fin.ext (by simp only [outCol]; omega)⟩
  have hsat := satisfiedBy_trace hv hb
  have hp := traceWitness_pos hv hb
  have hs : Sizes.ofWitness (traceWitness prog input t) =
      some (witnessSizes (traceWitness prog input t) hp) := by
    unfold Sizes.ofWitness
    simp only [hp, dite_true]
    rfl
  have hR : ((traceRows t).tabs.getD 5 #[]).toList = (tableAt (traceWitness prog input t) 5).table :=
    tabs_trace' hv hb 5 (by omega)
  have hsize := keccakRows_size hv hb
  have hd : IsDerived (outCol o) := ⟨rfl, h43, by omega⟩
  obtain ⟨hko, -, -⟩ := keccak_numbers
  have ho : (outCol o).2.val = 43 + o.val := rfl
  rw [hl]
  refine Array.ext (by
    simp only [keccakOutColumn, Array.size_ofFn, Vector.size_toArray]
    exact congrArg (2 ^ ·) (kappa_of_isVirtual prog _ hd.isVirtual).symm) fun x h1 h2 ↦ ?_
  have hx : x < 2 ^ (witnessSizes (traceWitness prog input t) hp).τ 5 := by
    simpa [keccakOutColumn] using h1
  rw [Vector.getElem_toArray]
  simp only [keccakOutColumn, Array.getElem_ofFn, hko, ho, Nat.add_sub_cancel_left]
  refine Eq.trans ?_ (outCol_stackOf prog (witnessSizes (traceWitness prog input t) hp)
    (traceWitness prog input t) o ⟨x, hx⟩).symm
  split_ifs with hxs
  · rw [cellAt_eq hR, outWord_of_satisfiedBy hsat hs x (hsize ▸ hxs) o]
  · rw [laneState_inLaneOf_of_le hv hb x (by rw [← hsize]; exact Nat.le_of_not_lt hxs),
      outWordsOf_getElem_K]

/-- **A `KECCAK` input word's column**, the table's: the instance's, which it reads off
`QKECCAK`, as the witness's `KECCAK` table is valid. -/
theorem keccakInwColumn_trace (hv : ValidExecution prog input t) (hb : TraceBounds t)
    {logs : List ℕ}
    (hl : logs.getD 5 0 =
      (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5)
    (i : Fin (width (opIdx 5))) (h79 : 79 ≤ i.val) (h106 : i.val < 106) :
    tableColumn ((traceRows t).tabs.getD 5 #[]) (logs.getD 5 0) i =
      ((leanIsaInstance prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))).column
        (stackOf prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
          (traceWitness prog input t)) ⟨opIdx 5, i⟩).values.toArray := by
  obtain ⟨v, rfl⟩ : ∃ v : Fin 27, i = (inwCol v).2 :=
    ⟨⟨i.val - 79, by omega⟩, Fin.ext (by simp only [inwCol]; omega)⟩
  have hsat := satisfiedBy_trace hv hb
  have hp := traceWitness_pos hv hb
  have hs : Sizes.ofWitness (traceWitness prog input t) =
      some (witnessSizes (traceWitness prog input t) hp) := by
    unfold Sizes.ofWitness
    simp only [hp, dite_true]
    rfl
  have hR : ((traceRows t).tabs.getD 5 #[]).toList = (tableAt (traceWitness prog input t) 5).table :=
    tabs_trace' hv hb 5 (by omega)
  have hsize := keccakRows_size hv hb
  have hd : IsDerived (inwCol v) := ⟨rfl, by omega, h106⟩
  rw [hl]
  refine Array.ext (by
    simp only [tableColumn, Array.size_ofFn, Vector.size_toArray]
    exact congrArg (2 ^ ·) (kappa_of_isVirtual prog _ hd.isVirtual).symm) fun x h1 h2 ↦ ?_
  have hx : x < 2 ^ (witnessSizes (traceWitness prog input t) hp).τ 5 := by
    simpa [tableColumn] using h1
  rw [Vector.getElem_toArray]
  simp only [tableColumn, Array.getElem_ofFn]
  rw [cellAt_eq hR]
  refine Eq.trans ?_ (inwCol_stackOf prog (witnessSizes (traceWitness prog input t) hp)
    (traceWitness prog input t) v ⟨x, hx⟩).symm
  by_cases hxs : x < (witnessSizes (traceWitness prog input t) hp).rows 5
  · exact inWord_of_satisfiedBy hsat hs x hxs v
  · have hle : (tableAt (traceWitness prog input t) 5).table.length ≤ x := by
      rw [← hR, Array.length_toList, hsize]; exact Nat.le_of_not_lt hxs
    rw [cellOf_of_le hle, cellOf_of_le hle, cellOf_of_le hle, cellOf_of_le hle,
      laneState_inLaneOf_of_le hv hb x (Nat.le_of_not_lt hxs), inWordsOf_zero]

/-- **Every column of an execution.** On a valid execution, the executable columns at the verifier's number of an instance column are that column of
the stack of the specification witness at its sizes: the committed columns, the `KECCAK` input
lanes and spare columns, and the derived `KECCAK` columns. -/
theorem cols_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (c : Col) :
    (colsOf t.memory (traceRows t) (tableLogs (traceSizes prog input t))).getD (refCol c) #[] =
      ((inst prog (traceSizes prog input t)).column
        (stackOf prog (traceSizes prog input t) (traceWitness prog input t)) c).values.toArray := by
  rw [colsOf_getD _ _ _ _ (refCol_lt c), traceSizes_eq hv hb]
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
      ((columnAt_qkeccak _ _ _ _).trans ((qkeccak_trace hv hb (hl 5 (by omega))).trans
        (column_toArray_committed _ _ keccakCol not_isVirtual_keccakCol).symm))
  | j + 3, hj, i =>
    have hj6 : j < 6 := by omega
    refine (congrArg (columnAt t.memory (traceRows t) logs _) (refCol_opIdx ⟨j, hj6⟩ i)).trans
      ((columnAt_base _ _ _ _ ⟨j, hj6⟩ i).trans ?_)
    by_cases hd : j = 5 ∧ 43 ≤ i.val ∧ i.val < 106
    · obtain ⟨rfl, h43, h106⟩ := hd
      by_cases h79 : i.val < 79
      · rw [ite_eq_left ⟨rfl, h43, h79⟩]
        exact keccakOutColumn_trace hv hb (hl 5 (by omega)) i h43 h79
      · rw [ite_eq_right fun h ↦ h79 h.2.2]
        exact keccakInwColumn_trace hv hb (hl 5 (by omega)) i (by omega) h106
    · rw [ite_eq_right fun h ↦ hd ⟨h.1, h.2.1, by omega⟩]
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
  · have hb : 18 ≤ k.val ∧ k.val < 43 := by
      have h1 : k.val < 14 ∨ 18 ≤ k.val ∧ k.val < 106 := h.1.2
      have h2 : ¬ (43 ≤ k.val ∧ k.val < 106) := fun hh ↦ h.2 ⟨rfl, hh⟩
      have h3 : ¬ (k.val < 14) := fun hh ↦ hsp ⟨rfl, hh⟩
      omega
    obtain ⟨l, rfl⟩ : ∃ l : Fin 25, k = (inCol l).2 :=
      ⟨⟨k.val - 18, by omega⟩, Fin.ext (by simp only [inCol]; omega)⟩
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
theorem mem_zip_placements {cols : Array (Array K)} (hsize : cols.size = lit% nGlobalCols) :
    ∀ a, a ∈ (verifierLayout prog s).placements.zip cols.toList ↔ ∃ c : Col,
      a = ((verifierLayout prog s).placements.getD (refCol c) none, cols.getD (refCol c) #[]) := by
  have hlen : (verifierLayout prog s).placements.length = lit% nGlobalCols := by
    show (placementsOf (refKappas prog s)).1.length = lit% nGlobalCols
    rw [placementsOf_pyKappas]
    simp [length_pyKappas]
  have hz : ((verifierLayout prog s).placements.zip cols.toList).length = lit% nGlobalCols := by
    simp [hlen, hsize]
  have hget : ∀ i (hi : i < lit% nGlobalCols),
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
    (hsize : cols.size = lit% nGlobalCols)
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
`stackOf prog s w`. The executable prover runs `witness?` (`Spec/Prover/Columns.lean`).

* `witness?_spec`: on a valid execution whose
  committed size is at most `2^30`, `witness?` returns data meeting `WitnessSpec`: the row counts of
  `traceSizes`, the verifier's layout of them, every column at its verifier's number the instance's
  column of `stackOf` (the `KECCAK` derived columns included), the stack `stackOf`'s cells, and the
  announcement `announce`.
* `isSome_witness?_iff`: `witness?` returns exactly there.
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

/-- The specification witness's opcode tables hold the run's rows. -/
theorem length_traceWitness (hb : TraceBounds t) (j : Fin 6) :
    (tableAt (traceWitness prog input t) ⟨j, by omega⟩).table.length =
      Skel.count (tableOpcode j) t.runSkels := by
  rw [traceWitness_eq hb, tableAt_skelWitness, Arithmetization.opRows, List.length_map, skelRows,
    length_filter_mkRows]

/-- The specification witness carries its sizes. -/
theorem ofWitness_traceWitness (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    Sizes.ofWitness (traceWitness prog input t) = some (traceSizes prog input t) := by
  rw [traceSizes_eq hv hb]
  unfold Sizes.ofWitness
  simp only [traceWitness_pos hv hb, dite_true]
  rfl

/-- **The specification witness is a child's witness** (`ChildFor`, unfolded), for an execution
whose run reaches the final state, within the cap, at a valid rate. -/
theorem childFor_trace (hv : ValidExecution prog input t)
    (hbudget : t.committedSize ≤ maxCommitted) {ρ : ℕ} (hρ : validRate ρ) :
    HonestFor prog input t ρ (traceWitness prog input t) (traceSizes prog input t) ∧
      (LeanIsa.blocks prog (traceSizes prog input t)).total = t.committedSize := by
  have hb : TraceBounds t := traceBounds_of hv hbudget
  have hcount : ∀ op, t.opcodeCount op = t.runRows op := Execution.count_eq_runRows hv.2
  have hw := satisfiedBy_trace hv hb
  have hrep : AssignmentRepresents (traceWitness prog input t) t := by
    rw [traceWitness_eq hb]
    exact skelWitness_represents prog input hb.1 hv.2 hb.2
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
theorem buildWitness_spec (hv : ValidExecution prog input t)
    (hcap : t.committedSize ≤ maxCommitted) :
    WitnessSpec prog input t
      (buildWitness t.memory (traceRows t) (verifierLayout prog (traceSizes prog input t))) := by
  have hb := traceBounds_of hv hcap
  obtain ⟨hL, hC, hS⟩ := buildWitness_fields t.memory (traceRows t)
    (verifierLayout prog (traceSizes prog input t))
  rw [verifierLayout_tableLogHeights] at hC hS
  have hsize :
      (colsOf t.memory (traceRows t) (tableLogs (traceSizes prog input t))).size = lit% nGlobalCols := by
    unfold colsOf
    exact Array.size_ofFn.trans nGlobalCols_eq
  refine ⟨rowsList_trace hv hb, hL, fun c ↦ by rw [hC]; exact cols_trace hv hb c, ?_,
    fun ρ ↦ ?_⟩
  · rw [hS]
    refine stackArray_eq prog _ _ _ hsize (cols_trace hv hb) fun x hx h ↦ ?_
    exact Blocks.stackAt_getElem_of_total_le _ _ _ hx h
  · show (((traceSizes prog input t).logMem :: (traceRows t).tabs.toList.map (·.size)) ++
      [ρ]).map eOfNat = _
    rw [rowsList_trace hv hb]
    rfl

/-- The verifier's layout of a valid execution's sizes within the cap is built. -/
theorem buildLayout_trace (hv : ValidExecution prog input t)
    (hcap : t.committedSize ≤ maxCommitted) :
    buildLayout (bytecodeWords prog) t.logMemorySize ((traceRows t).tabs.toList.map (·.size)) =
      some (verifierLayout prog (traceSizes prog input t)) := by
  obtain ⟨⟨-, -, -, hadm, -⟩, -⟩ := childFor_trace hv hcap (ρ := 1) ⟨le_rfl, by decide⟩
  have hb := traceBounds_of hv hcap
  rw [← logMem_trace hv hb, rowsList_trace hv hb]
  have e := buildLayout_eq prog (traceSizes prog input t)
  rw [tableRows] at e
  have hok : LayoutOk (traceSizes prog input t) := ⟨hadm.1, hadm.2.1, hadm.2.2.1⟩
  simp only [e, hok, ↓reduceIte]

/-- **The executable witness of a valid execution within the cap** is built from its run, at the
verifier's layout. -/
theorem witness?_eq (hv : ValidExecution prog input t)
    (hcap : t.committedSize ≤ maxCommitted) :
    witness? prog input t =
      some (buildWitness t.memory (traceRows t) (verifierLayout prog (traceSizes prog input t))) := by
  unfold witness?
  rw [ite_eq_left ((boundaryOK_iff input t).mpr hv.1)]
  simp only
  rw [runSteps_eq t (κ_lt_of_valid hv), ite_eq_left hv.2]
  simp only
  rw [committedSizeOf_eq t (opCount_traceSteps hv.2), ite_eq_left (show _ ≤ maxCommitted from hcap)]
  exact congrArg (Option.map _) (buildLayout_trace hv hcap)

/-- **The executable witness** of a valid execution within the cap meets `WitnessSpec`. -/
theorem witness?_spec (hv : ValidExecution prog input t)
    (hcap : t.committedSize ≤ maxCommitted) :
    ∃ W, witness? prog input t = some W ∧ WitnessSpec prog input t W :=
  ⟨_, witness?_eq hv hcap, buildWitness_spec hv hcap⟩

/-! ### Only on a valid execution -/

/-- `witness?` returns exactly on a valid execution within the cap. -/
theorem isSome_witness?_iff (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) :
    (witness? prog input t).isSome = true ↔
      ValidExecution prog input t ∧ t.committedSize ≤ maxCommitted := by
  refine ⟨fun h ↦ ?_, fun ⟨hv, hcap⟩ ↦ by rw [witness?_eq hv hcap]; rfl⟩
  unfold witness? at h
  by_cases hb : boundaryOK input t = true
  swap
  · simp [hb] at h
  rw [ite_eq_left hb] at h
  have hB := (boundaryOK_iff input t).mp hb
  have hκ : t.logMemorySize < 64 := by have := hB.2.1; unfold maxLogMem at this; omega
  simp only at h
  rw [runSteps_eq t hκ] at h
  by_cases hr : run prog t.memory t.stepCount Registers.initial =
    some (Registers.final prog)
  swap
  · simp [hr] at h
  rw [ite_eq_left hr] at h
  simp only at h
  rw [committedSizeOf_eq t (opCount_traceSteps hr)] at h
  by_cases hc : t.committedSize ≤ maxCommitted
  swap
  · simp [hc] at h
  exact ⟨⟨hB, hr⟩, hc⟩

end

end

end LeanVM.Prover
