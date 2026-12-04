module

public import Executable.Statement.Prover.Columns
public import Zkvm.Piop.Arithmetization.Completeness.Theorem
public import Zkvm.Extraction.Run
public import Zkvm.EndToEnd.Front.LayoutStack
public import Zkvm.Statement.LeanVmSpec
public import Zkvm.Statement.LeanVm
public import Zkvm.Statement.CostMachine
public import Zkvm.Statement.CompletenessChoice
public import Zkvm.Piop.Arithmetization.Completeness.Witness
public import Zkvm.Piop.LeanIsa.Complete
public import Zkvm.EndToEnd.Complete.Claims
public import Zkvm.EndToEnd.Front.LayoutInstance
public import Zkvm.EndToEnd.Complete.Small
public import Zkvm.Facts.Limits

-- LeanVM/Prover/WitnessRun.lean
section

/-!
# The run of a trace

`stepsFrom_eq`: the run through the indices is `run`, its steps those of the states the run
passes through (`stepOf`). `runSteps_eq`: the run of a trace that ends in the final state gives the
steps of its first `t.steps` states, whose skeletons are the run's (`runSkels_eq_steps`), and
`opCount` counts them as `Execution.opcodeCount` does (`opCount_traceSteps`). `checkTrace_iff`: the
check is a valid execution within the cap.
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction Common.Parameters
open LeanVM.Protocol.Halting LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd.Front

@[expose] public section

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
    (traceSteps t).map Step.toSkel = t.runSkels := by
  rw [runSkels_eq hv, traceSteps, List.map_map]
  rfl

/-- A step of a valid run: its slot is its counter's, it fetches its instruction there, and the
instruction executes. -/
def StepOk (prog : LeanIsaProgram) {κ : ℕ} (img : MemoryImage κ) (st : Step) : Prop :=
  ∃ h : st.slot < 2 ^ prog.logSize, st.pc = Common.Parameters.addressOfIndex st.slot ∧
    prog.instructions ⟨st.slot, h⟩ = st.ins ∧ ∃ next, execute img st.toSkel.regs st.ins = some next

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
  · simpa [stepOf, Step.toSkel, Skel.regs, hf] using hex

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

/-- **The check of a trace**: it has the public boundary of `input`, its run ends in the final
state, and its committed size is at most `2^30`; one run through the address indices. -/
def checkTrace (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) : Bool :=
  boundaryOK input t &&
    match runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t with
    | some steps =>
      decide (committedSizeOf prog.logSize t.logMemorySize (opCount steps) ≤ maxCommitted)
    | none => false

/-- **The check of a trace decides a valid execution within the cap.** -/
theorem checkTrace_iff (input : PublicInput) (t : Execution prog) :
    checkTrace prog input t = true ↔ ValidExecution prog input t ∧ t.committedSize ≤ 2 ^ 30 := by
  unfold checkTrace
  by_cases hb : boundaryOK input t = true
  · have hB := (boundaryOK_iff input t).mp hb
    have hκ : t.logMemorySize < 64 := by have := hB.2.2; unfold maxLogMem at this; omega
    rw [hb, Bool.true_and, runSteps_eq t hκ]
    by_cases hr : run prog t.memory t.stepCount Registers.initial = some (Registers.final prog)
    · rw [ite_eq_left hr]
      simp only [decide_eq_true_eq]
      rw [committedSizeOf_eq t (opCount_traceSteps hr)]
      exact ⟨fun h ↦ ⟨⟨hB.1, hr⟩, h⟩, fun h ↦ h.2⟩
    · rw [ite_eq_right hr]
      simp only [Bool.false_eq_true, false_iff, not_and]
      exact fun hv ↦ absurd hv.2 hr
  · simp only [Bool.not_eq_true] at hb
    rw [hb, Bool.false_and]
    simp only [Bool.false_eq_true, false_iff, not_and]
    exact fun hv hcap ↦ absurd ((boundaryOK_iff input t).mpr
      ⟨hv.1, withinLimits_of_committedSize hv.1 hcap⟩) (by rw [hb]; simp)

end

end LeanVM.Prover

end

-- LeanVM/Prover/WitnessRows.lean
section

/-!
# The rows of a run

`rowIn_powIndex`: through the memory index, a step's raw row is `rowOf`, cell for cell (the typed
rows of the tables flattened, `xorRow_toArray` and its siblings). `countReads_spec`: the counts
of a sequence of reads are `g` to the numbers `readExps` gives them, and the counters after them
`g` to `readBump`. `rowsInv_rowsOf`: over the steps of a valid run, `rowsOf` holds in table `op` the
raw rows of the rows of `skelRows` of the skeletons with that opcode, and its counters are `g` to
`skelMemFin` and `skelBcFin`, cell by cell.
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction Common.Parameters
open LeanVM.Protocol.Halting

@[expose] public section

/-! ## The typed rows, flattened -/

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

/-- A vector of four is the list of its entries. -/
theorem vec4_toList {F : Type} (v : Vector F 4) : v.toList = [v[0], v[1], v[2], v[3]] := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have : i < 4 := by simpa using h1
  interval_cases i <;> simp

theorem keccakRow_toArray {F : Type} (r : KeccakRow F) : (toElements r).toArray =
    #[r.pc, r.fp, r.om[0], r.om[1], r.om[2], r.om[3], r.otail, r.ob8, r.ocap, r.oout, r.oddIn,
      r.oddOut, r.outTwo, r.outAll, r.free] ++ r.lin.toArray ++ r.lout.toArray ++ r.cnt.toArray ++
        #[r.rbc] := by
  obtain ⟨pc, fp, om, otail, ob8, ocap, oout, oddIn, oddOut, outTwo, outAll, free, lin, lout, cnt,
    rbc⟩ := r
  simp [circuit_norm, explicit_provable_type, ProvableStruct.toComponents]
  apply Array.toList_inj.mp
  rw [Vector.toList_toArray]
  repeat rw [Vector.toList_append]
  simp [vec4_toList, Vector.toList_push, Vector.toList_toArray]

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

/-! ## Through the index -/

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

/-- The cells an instruction reads, through the index, are `readAddrs`. -/
theorem addrsIn_powIndex (hκ : κ < 64) (img : MemoryImage κ) (fp : K) (ins : LeanIsaInstruction) :
    addrsIn (powIndex κ) img fp ins = readAddrs img fp ins := by
  cases ins <;> first | (simp only [addrsIn, readAddrs, limbsIn_powIndex hκ]; done) | rfl

/-- The cells a `KECCAK` reads, through the index, are `keccakInputCells`. -/
theorem keccakInputIn_powIndex (hκ : κ < 64) (img : MemoryImage κ) (fp : K) (om : Fin 4 → K)
    (otail ob8 ocap : K) :
    keccakInputIn (powIndex κ) img fp om otail ob8 ocap =
      keccakInputCells img fp om otail ob8 ocap := by
  funext c
  unfold keccakInputIn keccakInputCells
  rw [readIn_powIndex hκ]

/-- **The raw row through the index is `rowOf`.** -/
theorem rowIn_powIndex (hκ : κ < 64) (img : MemoryImage κ) (pc fp : K) (c : ℕ → K) (rbc : K)
    (ins : LeanIsaInstruction) : rowIn (powIndex κ) img pc fp c rbc ins = rowOf img pc fp c rbc
        ins := by
  cases ins with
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
  | keccak om otail ob8 ocap oout inOdd outOdd outCells =>
    simp only [rowIn, rowOf, rawRow, keccakRow_toArray, keccakRowOf,
      keccakInputIn_powIndex hκ]
    simp [laneK, freeLimb]
    rfl

/-! ## The counters -/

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
    CtrOk κ (Function.update s (addressOfIndex i) (s (addressOfIndex i) + 1)) (ctr.modify i (g *
        ·)) := by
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
    ∀ (as : List K) (s : K → ℕ) (cs ctr : Array K), (∀ a ∈ as, ∃ i, i < 2 ^ κ ∧ a =
        addressOfIndex i) →
      CtrOk κ s ctr →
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
    obtain ⟨h1, h2⟩ := countReads_spec hκ rest (Function.update s (addressOfIndex i) (s
        (addressOfIndex i) + 1))
      (cs.push (ctr.getD i 1)) (ctr.modify i (g * ·))
      (fun a ha' ↦ ha a (List.mem_cons_of_mem _ ha')) (ctrOk_modify hκ h hi)
    simp only [countReads, hg]
    refine ⟨?_, h2⟩
    rw [h1, hget]
    simp [readExps]

/-! ## The rows of a list of skeletons, one more -/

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

/-! ## The invariant of the pass -/

/-- What the pass has built after the steps of the skeletons `S`: each table's rows are the raw
rows of `S`'s rows of its opcode, and the counters are `g` to the reads so far. -/
structure RowsInv (img : MemoryImage κ) (logSize : ℕ) (acc : Rows) (S : List Skel) : Prop where
  tabs_size : acc.tabs.size = 6
  tabs : ∀ op, (acc.tabs.getD (opTableIdx op) #[]).toList =
    ((mkRows img (fun _ ↦ 0) (fun _ ↦ 0) S).filter fun r ↦ r.sk.ins.opcode = op).map
      (PRow.raw img)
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
      Array.replicate (2 ^ logSize) 1⟩ [] := by
  refine ⟨by simp, fun op ↦ ?_, ⟨by simp, fun i h ↦ ?_⟩, ⟨by simp, fun i h ↦ ?_⟩⟩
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
    obtain ⟨w, hw⟩ := readAddrs_valid hex a ha
    obtain ⟨i, hi, -⟩ := (MemoryImage.read_eq_some_iff hκ img).mp hw
    exact ⟨i, i.isLt, hi⟩
  obtain ⟨hc1, hc2⟩ := countReads_spec hκ (readAddrs img st.fp st.ins)
    (readBump (fun _ ↦ 0) (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) #[] acc.mem
    hvalid h.mem
  have hbc : acc.bc.getD st.slot 1 = g ^ readBump (fun _ ↦ 0) (S.map (·.pc)) st.pc := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [h.bc.1]; exact hslot),
      Option.getD_some, h.bc.2, hpc]
  have hrow : rowIn (powIndex κ) img st.pc st.fp
      (fun j ↦ (countReads (powIndex κ) κ (addrsIn (powIndex κ) img st.fp st.ins) #[]
        acc.mem).1.getD j 1) (acc.bc.getD st.slot 1) st.ins =
      PRow.raw img ⟨st.toSkel, readExps (readBump (fun _ ↦ 0)
        (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) (readAddrs img st.fp st.ins),
        readBump (fun _ ↦ 0) (S.map (·.pc)) st.pc⟩ := by
    have hcnt : (fun j ↦ (countReads (powIndex κ) κ (addrsIn (powIndex κ) img st.fp st.ins) #[]
        acc.mem).1.getD j 1) = PRow.cnt ⟨st.toSkel, readExps (readBump (fun _ ↦ 0)
          (S.flatMap fun sk ↦ readAddrs img sk.fp sk.ins)) (readAddrs img st.fp st.ins),
          readBump (fun _ ↦ 0) (S.map (·.pc)) st.pc⟩ := by
      funext j
      rw [addrsIn_powIndex hκ, hc1]
      simp only [PRow.cnt, Array.empty_append, getD_map_pow]
    rw [hcnt, rowIn_powIndex hκ, hbc]
    rfl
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
theorem rowsInv_rowsOf (hκ : κ < 64) {prog : LeanIsaProgram} (img : MemoryImage κ) (L : List Step)
    (hL : ∀ st ∈ L, StepOk prog img st) :
    RowsInv img prog.logSize (rowsOf (powIndex κ) img prog.logSize L.toArray)
      (L.map Step.toSkel) := by
  unfold rowsOf
  rw [List.foldl_toArray]
  suffices ∀ (L₁ L₂ : List Step) (acc : Rows), (∀ st ∈ L₂, StepOk prog img st) →
      RowsInv img prog.logSize acc (L₁.map Step.toSkel) →
      RowsInv img prog.logSize (L₂.foldl (stepRows (powIndex κ) img) acc)
        ((L₁ ++ L₂).map Step.toSkel) from
    this [] L _ hL (rowsInv_init img prog.logSize)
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

end LeanVM.Prover

end

-- LeanVM/Prover/WitnessSpec.lean
section

/-!
# The instance's columns of the stack of a witness

For a witness `w` at the sizes it carries (`witnessSizes w hp`), the instance's column `c` read
off `stackOf` is, cell by cell (`x < 2^τ`):

* a committed column: the witness's column (`column_toArray_committed`, from `column_stackOf`);
* a column of an opcode table that is no `KECCAK` output lane: the table's cells
  (`column_toArray_table`), the `KECCAK` input lanes and spare columns through `QKECCAK`'s slots
  (`keccakWitness_getElem`), a padding row zero;
* a `KECCAK` output lane: the last twelve rounds of the first twelve of the row's input lanes
  (`column_getElem_out`), as the instance derives it from `QKECCAK`.
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Common Common.Parameters
open LeanVM.Protocol Snark LeanVM.Protocol.LeanIsa
open Air.Flat (EnsembleWitness)

@[expose] public section

/-- A missing row's cells are zero. -/
theorem cellOf_of_le {t : Air.Flat.Table K} {x : ℕ} (h : t.table.length ≤ x) (i : ℕ) :
    cellOf t x i = 0 := by
  simp [cellOf, List.getElem?_eq_none h]

/-- The opcode table of a column of table `opIdx j`. -/
theorem opIdx_inj {j j' : Fin 6} (h : opIdx j = opIdx j') : j = j' := by
  have := congrArg Fin.val h
  simp only [opIdx] at this
  exact Fin.ext (by omega)

/-- A column of the `KECCAK` table that is a lane but no output lane is an input lane. -/
theorem eq_inCol {i : Fin (width (opIdx 5))} (h : 15 ≤ i.val) (h' : i.val < 40) :
    (⟨opIdx 5, i⟩ : Col) = inCol ⟨i.val - 15, by omega⟩ := by
  unfold inCol
  congr 1
  exact Fin.ext (by simp; omega)

/-- A column of the `KECCAK` table in `40 … 64` is an output lane. -/
theorem eq_outCol {i : Fin (width (opIdx 5))} (h : 40 ≤ i.val) (h' : i.val < 65) :
    (⟨opIdx 5, i⟩ : Col) = outCol ⟨i.val - 40, by omega⟩ := by
  unfold outCol
  congr 1
  exact Fin.ext (by simp; omega)

variable {prog : LeanIsaProgram} {κ : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))
  (hp : 0 < (imageOf w.data).1)

/-- An input lane of a witness, at the sizes it carries, is its cell, a padding row's zero. -/
theorem inLaneOf_eq (x : ℕ) (l : Fin 25) :
    inLaneOf prog (witnessSizes w hp) w x l = cellOf (tableAt w 5) x (15 + l) := by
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
        (inCol l)).values[x]'hx = cellOf (tableAt w 5) x (15 + l) := by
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

/-- The state after twelve rounds the stack of a witness commits at step `x`: the first twelve
rounds of the row's input lanes. -/
theorem state_mid_stackOf (x : Fin (2 ^ (witnessSizes w hp).τ 5)) :
    (keccakRegion prog (witnessSizes w hp)).state
        ((leanIsaInstance prog (witnessSizes w hp)).keccakColumn
          (keccakRegion prog (witnessSizes w hp)) (stackOf prog (witnessSizes w hp) w)) 25 x =
      keccakSegment 0 (laneState (inLaneOf prog (witnessSizes w hp) w x)) := by
  have hmid : (fun l : Fin 25 ↦ (keccakRegion prog (witnessSizes w hp)).word
      ((leanIsaInstance prog (witnessSizes w hp)).keccakColumn
        (keccakRegion prog (witnessSizes w hp)) (stackOf prog (witnessSizes w hp) w)) (25 + l)
        x) = stateLanes (keccakSegment 0 (laneState (inLaneOf prog (witnessSizes w hp) w x))) := by
    funext l
    refine (word_stackOf prog _ w (25 + l) (by omega) x).trans ?_
    rw [keccakWitness_getElem prog _ w (25 + l) (by omega) _ x.isLt,
      dite_eq_right (by omega), dite_eq_left (by omega)]
    congr 1
    ext
    simp
  simp only [KeccakRegion.state]
  rw [hmid, laneState_stateLanes]

/-- **Cell `x` of output lane `l` of the stack**: the last twelve rounds of the first twelve of
the row's input lanes. -/
theorem column_getElem_out (l : Fin 25) (x : ℕ) (hx : x < 2 ^ (witnessSizes w hp).τ 5) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
        (outCol l)).values[x]'hx =
      stateLanes (keccakSegment 1 (keccakSegment 0
        (laneState fun l' : Fin 25 ↦ cellOf (tableAt w 5) x (15 + l'.val)))) l := by
  have h1 := column_outCol prog (witnessSizes w hp) (stackOf prog (witnessSizes w hp) w) l
    ⟨x, hx⟩
  rw [state_mid_stackOf w hp] at h1
  have hin : inLaneOf prog (witnessSizes w hp) w x =
      fun l' : Fin 25 ↦ cellOf (tableAt w 5) x (15 + l'.val) :=
    funext fun l' ↦ inLaneOf_eq w hp x l'
  rw [hin] at h1
  exact h1

/-- **A column of an opcode table that is no output lane** is the table's cells, a padding row
zero. -/
theorem column_toArray_table (j : Fin 6) (i : Fin (width (opIdx j)))
    (hout : ¬ IsOut ⟨opIdx j, i⟩) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
        ⟨opIdx j, i⟩).values.toArray =
      Array.ofFn (n := 2 ^ (witnessSizes w hp).τ j) fun x ↦
        cellOf (tableAt w ⟨j, by omega⟩) x i := by
  by_cases hv : IsVirtual ⟨opIdx j, i⟩
  · obtain rfl : j = 5 := opIdx_inj hv.1
    rcases hv.lane_or_spare with hl | hs
    · have h13 : 15 ≤ i.val := hl.2.1
      have h38 : i.val < 40 := Nat.lt_of_not_le fun h ↦ hout ⟨rfl, h, hl.2.2⟩
      refine (congrArg (fun c : Col ↦ ((leanIsaInstance prog (witnessSizes w hp)).column
        (stackOf prog (witnessSizes w hp) w) c).values.toArray) (eq_inCol h13 h38)).trans ?_
      refine Array.ext (by simp only [Vector.size_toArray, Array.size_ofFn]; rfl)
        fun x h1 h2 ↦ ?_
      have hx : x < 2 ^ (witnessSizes w hp).τ 5 := by simpa using h2
      rw [Array.getElem_ofFn, Vector.getElem_toArray]
      exact (column_getElem_in w hp ⟨i.val - 15, by omega⟩ x hx).trans
        (congrArg (cellOf (tableAt w 5) x) (by simp; omega))
    · refine Array.ext (by simp only [Vector.size_toArray, Array.size_ofFn]; rfl)
        fun x h1 h2 ↦ ?_
      have hx : x < 2 ^ (witnessSizes w hp).τ 5 := by simpa using h2
      rw [Array.getElem_ofFn, Vector.getElem_toArray]
      exact column_getElem_spare w hp _ hs x hx
  · exact (column_toArray_committed w hp _ hv).trans rfl

end

end LeanVM.Prover

end

-- LeanVM/Prover/WitnessColumns.lean
section

/-!
# The columns of an execution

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

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction Common
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Halting
open Air.Flat (EnsembleWitness)

@[expose] public section

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-! ## The specification's witness and the executable pass -/

/-- What `skelWitness` needs of an execution: its memory within the address space and every
opcode's rows within the rows' cap (Clean's tables hold at most `2^64` rows). A valid execution
within the committed-size cap has them (`traceBounds_of`). -/
def TraceBounds (t : Execution prog) : Prop :=
  t.logMemorySize ≤ maxLogMem ∧ ∀ op, Skel.count op t.runSkels ≤ 2 ^ maxLogRows

/-- A valid execution within the committed-size cap is within `skelWitness`'s bounds. -/
theorem traceBounds_of (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30) :
    TraceBounds t := by
  refine ⟨(withinLimits_of_committedSize hv.1 hcap).2, fun op ↦ ?_⟩
  have hcount : ∀ op, t.opcodeCount op = t.runRows op := Execution.count_eq_runRows hv.2
  have hheight : 2 ^ Nat.clog 2 (t.opcodeCount op) ≤ t.committedSize := by
    have : 0 < 2 ^ prog.logSize := Nat.two_pow_pos _
    have hk : 2 ^ Nat.clog 2 (t.opcodeCount .keccak) ≤ 2 ^ max (Nat.clog 2 (t.opcodeCount
        .keccak)) 9 :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    simp only [Execution.committedSize]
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
noncomputable def traceRows (t : Execution prog) : Rows :=
  rowsOf (powIndex t.logMemorySize) t.memory prog.logSize (traceSteps t).toArray

/-- A memory within `skelWitness`'s bounds is within `addressIndex?`'s address space. -/
theorem κ_lt_of_bounds (hb : TraceBounds t) : t.logMemorySize < 64 := by
  have := hb.1; unfold maxLogMem at this; omega

/-- The pass over a valid run keeps the invariant at the run's skeletons. -/
theorem rowsInv_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    RowsInv t.memory prog.logSize (traceRows t) t.runSkels := by
  have := rowsInv_rowsOf (κ_lt_of_bounds hb) t.memory (traceSteps t) (stepOk_traceSteps hv.2)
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
  have h := (rowsInv_trace hv hb).tabs (tableOpcode j)
  rw [tableOf_tableOpcode] at h
  rw [h, traceWitness_eq hb, tableAt_skelWitness]
  rfl

/-! ## The sizes -/

/-- The witness's memory log-size is the trace's. -/
theorem traceWitness_logSize (hb : TraceBounds t) :
    (imageOf (traceWitness prog input t).data).1 = t.logMemorySize := by
  rw [traceWitness_eq hb, imageOf_skelWitness]

/-- The witness has at least two memory cells. -/
theorem traceWitness_pos (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    0 < (imageOf (traceWitness prog input t).data).1 := by
  rw [traceWitness_logSize hb]
  exact HoldsPublicInput.one_le_logMemorySize hv.1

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
  have h6 := (rowsInv_trace hv hb).tabs_size
  apply List.ext_getElem (by simp [h6])
  intro i h1 h2
  have hi : i < 6 := by simpa [h6] using h1
  rw [List.getElem_map, List.getElem_ofFn, rows_trace hv hb ⟨i, hi⟩, Array.getElem_toList]
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (h6 ▸ hi)]

/-! ## Cells -/

/-- A table read through the pass is the witness's table. -/
theorem cellAt_eq {R : Array (Array K)} {T : Air.Flat.Table K} (h : R.toList = T.table) (x i : ℕ) :
    cellAt R x i = cellOf T x i := by
  unfold cellAt cellOf
  rw [← h, Array.getElem?_toList]

/-- The twelve-round states of the pass. -/
theorem midStates_getD (R : Array (Array K)) (h x : ℕ) (hx : x < 2 ^ h) :
    (midStates R h).getD x zeroState =
      keccakSegment 0 (laneState fun l : Fin 25 ↦ cellAt R x (15 + l.val)) := by
  simp only [midStates, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hx, dite_true,
    Option.getD_some]
  split_ifs with hr
  · rfl
  · have hz : (fun l : Fin 25 ↦ cellAt R x (15 + l.val)) = fun _ ↦ 0 := funext fun l ↦ by
      simp [cellAt, Array.getElem?_eq_none (Nat.not_lt.mp hr)]
    rw [hz, laneState_zero]
    rfl

/-- The twenty-four-round states of the pass. -/
theorem outStates_getD (R : Array (Array K)) (h x : ℕ) (hx : x < 2 ^ h) :
    (outStates R (midStates R h)).getD x zeroState =
      keccakSegment 1 (keccakSegment 0 (laneState fun l : Fin 25 ↦ cellAt R x (15 + l.val))) := by
  have hm := midStates_getD R h x hx
  have hsize : (midStates R h).size = 2 ^ h := by simp [midStates]
  have hx' : x < (midStates R h).size := by rw [hsize]; exact hx
  have hm' : (midStates R h)[x]'hx' =
      keccakSegment 0 (laneState fun l : Fin 25 ↦ cellAt R x (15 + l.val)) := by
    rw [← hm, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hx', Option.getD_some]
  simp only [outStates, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hx', dite_true,
    Option.getD_some, Fin.getElem_fin]
  split_ifs with hr
  · rw [hm']
    rfl
  · have hz : (fun l : Fin 25 ↦ cellAt R x (15 + l.val)) = fun _ ↦ 0 := funext fun l ↦ by
      simp [cellAt, Array.getElem?_eq_none (Nat.not_lt.mp hr)]
    rw [hz, laneState_zero]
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

end LeanVM.Prover

end

-- LeanVM/Prover/WitnessCols.lean
section

/-!
# Every column

`cols_trace`: on a valid execution, `colsOf` at `refCol c` is the instance's column `c` read off
`stackOf` of the specification witness, for every column `c`: the memory's (its limbs and its
finalize counts), `BYTECODE_FINAL_COUNTERS`, `QKECCAK` (`qkeccak_trace`), the opcode tables' columns, the `KECCAK`
input lanes and spare columns among them, and the `KECCAK` output lanes, which the instance
derives (`column_toArray_out`).
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction Common
open LeanVM.Protocol LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Verifier
open Air.Flat (EnsembleWitness)

@[expose] public section

/-! ## The executable dispatch -/

/-- Each opcode table's width. -/
def tableWidth : ℕ → ℕ
  | 0 => 13
  | 1 => 13
  | 2 => 7
  | 3 => 14
  | 4 => 14
  | 5 => 92
  | _ => 92

/-- The instance's opcode tables have these widths. -/
theorem width_opIdx_eq : ∀ j : Fin 6, width (opIdx j) = tableWidth j := by decide +kernel

/-- Each opcode table's first global column (`GLOBAL_COLUMN_BASES`), as numbers. -/
def tableBase : ℕ → ℕ
  | 0 => 5
  | 1 => 18
  | 2 => 31
  | 3 => 38
  | 4 => 52
  | 5 => 66
  | _ => 66

/-- The verifier's table bases are `tableBase`. -/
theorem globalColumnBases_getD : ∀ j : Fin 6, globalColumnBases.getD j 0 = tableBase j := by
  decide +kernel

/-- The columns, by number. -/
theorem colsOf_getD {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ) (n : ℕ)
    (hn : n < 158) :
    (colsOf img acc logs).getD n #[] =
      columnAt img acc logs (midStates (acc.tabs.getD 5 #[]) (logs.getD 5 0))
        (outStates (acc.tabs.getD 5 #[]) (midStates (acc.tabs.getD 5 #[]) (logs.getD 5 0))) n := by
  simp only [colsOf, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hn, dite_true,
    Option.getD_some]

/-- The column of an opcode table's column number: an output lane derived, the table's column
otherwise. -/
theorem columnAt_base {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids outs : Array KeccakState) (j : ℕ) (hj : j < 6) (i : ℕ) (hi : i < tableWidth j) :
    columnAt img acc logs mids outs (tableBase j + i) =
      if j = 5 ∧ 40 ≤ i ∧ i < 65 then
        Array.ofFn (n := 2 ^ logs.getD 5 0) fun x ↦ laneK (outs.getD x.val zeroState) (i - 40)
      else tableColumn (acc.tabs.getD j #[]) (logs.getD j 0) i := by
  have hb : 5 ≤ tableBase j := by interval_cases j <;> decide
  have hidx : tableIndexOf (tableBase j + i) = j := by
    interval_cases j <;> simp only [tableBase, tableWidth] at hi ⊢ <;> unfold tableIndexOf <;>
      split_ifs <;> omega
  have hg : globalColumnBases.getD j 0 = tableBase j := globalColumnBases_getD ⟨j, hj⟩
  unfold columnAt
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [hidx, hg, Nat.add_sub_cancel_left]

/-- The memory's limb columns, by number. -/
theorem columnAt_limb {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids outs : Array KeccakState) (k : ℕ) (hk : k < 2) :
    columnAt img acc logs mids outs k = Array.ofFn (n := 2 ^ κ) fun x ↦ (img x).limb ⟨k, hk⟩ := by
  interval_cases k <;> rfl

theorem columnAt_two {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids outs : Array KeccakState) : columnAt img acc logs mids outs 2 = acc.mem := rfl

theorem columnAt_three {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids outs : Array KeccakState) : columnAt img acc logs mids outs 3 = acc.bc := rfl

theorem columnAt_four {κ : ℕ} (img : MemoryImage κ) (acc : Rows) (logs : List ℕ)
    (mids outs : Array KeccakState) :
    columnAt img acc logs mids outs 4 = qkeccakColumn (acc.tabs.getD 5 #[]) (logs.getD 5 0) mids :=
  rfl

/-! ## The output lanes -/

section Out

variable {prog : LeanIsaProgram} {κ : ℕ} (w : EnsembleWitness (leanIsaEnsemble prog κ))
  (hp : 0 < (imageOf w.data).1)

/-- **An output lane of the stack**, as an array: the last twelve rounds of the first twelve of
each row's input lanes. -/
theorem column_toArray_out (c : Col) (h : IsOut c) :
    ((leanIsaInstance prog (witnessSizes w hp)).column (stackOf prog (witnessSizes w hp) w)
        c).values.toArray =
      Array.ofFn (n := 2 ^ (witnessSizes w hp).τ 5) fun x ↦
        stateLanes (keccakSegment 1 (keccakSegment 0
          (laneState fun l : Fin 25 ↦ cellOf (tableAt w 5) x (15 + l.val))))
          ⟨c.2.val - 40, by have := h.2.2; omega⟩ := by
  obtain ⟨j, i⟩ := c
  obtain ⟨hj, h38, h63⟩ := h
  change j = opIdx 5 at hj
  subst hj
  refine (congrArg (fun c : Col ↦ ((leanIsaInstance prog (witnessSizes w hp)).column
    (stackOf prog (witnessSizes w hp) w) c).values.toArray) (eq_outCol (i := i) h38 h63)).trans ?_
  refine Array.ext (by simp only [Vector.size_toArray, Array.size_ofFn]; rfl) fun x h1 h2 ↦ ?_
  have hx : x < 2 ^ (witnessSizes w hp).τ 5 := by simpa using h2
  rw [Vector.getElem_toArray, Array.getElem_ofFn]
  exact column_getElem_out w hp _ x hx

end Out

/-! ## Every column of an execution -/

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-- The pass's tables, by number. -/
theorem tabs_trace' (hv : ValidExecution prog input t) (hb : TraceBounds t) (j : ℕ) (hj : j < 6) :
    ((traceRows t).tabs.getD j #[]).toList =
      (tableAt (traceWitness prog input t) ⟨j, by omega⟩).table :=
  tabs_trace hv hb ⟨j, hj⟩

/-- **The memory columns**, computed: the image's limbs and the finalize counts. -/
theorem memColumn_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (logs : List ℕ)
    (mids outs : Array KeccakState) (k : Fin 3) :
    columnAt t.memory (traceRows t) logs mids outs k =
      (witnessColumn prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
        (traceWitness prog input t) (memCol k)).toArray := by
  have hlog := traceWitness_logSize (input := input) hb
  have hI := rowsInv_trace (input := input) hv hb
  apply Array.ext_getElem?
  intro x
  have hR : (witnessColumn prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
      (traceWitness prog input t) (memCol k)).toArray[x]? =
      if x < 2 ^ t.logMemorySize then some (cellOf (tableAt (traceWitness prog input t) 6) x (memRowCell k))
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
    · rw [columnAt_limb _ _ _ _ _ k hk2, Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hx)]
      interval_cases k <;> simp [memRowCell]
    · obtain rfl : k = 2 := by omega
      rw [columnAt_two, Array.getElem?_eq_getElem (by rw [hI.mem.1]; exact hx), hI.mem.2]
      simp [memRowCell, skelMemFin]
  · rw [ite_eq_right hx]
    by_cases hk2 : k < 2
    · rw [columnAt_limb _ _ _ _ _ k hk2, Array.getElem?_ofFn, dite_eq_right_of_eq_false (eq_false hx)]
    · obtain rfl : k = 2 := by omega
      rw [columnAt_two, Array.getElem?_eq_none (by rw [hI.mem.1]; omega)]

/-- **The bytecode's finalize counts**, computed. -/
theorem bfcntColumn_trace (hv : ValidExecution prog input t) (hb : TraceBounds t) (logs : List ℕ)
    (mids outs : Array KeccakState) :
    columnAt t.memory (traceRows t) logs mids outs 3 =
      (witnessColumn prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
        (traceWitness prog input t) bfcntCol).toArray := by
  have hI := rowsInv_trace (input := input) hv hb
  rw [columnAt_three]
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
  rw [hl]
  unfold qkeccakColumn keccakWitness
  rw [Vector.toArray_ofFn]
  dsimp only
  refine congrArg Array.ofFn (funext fun i ↦ ?_)
  have hx : i.val % 2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5 <
      2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5 :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  split_ifs with h1 h2
  · rw [inLaneOf_eq _ (traceWitness_pos hv hb)]
    exact cellAt_eq hR _ _
  · rw [midStates_getD _ _ _ hx]
    have hin : (fun l : Fin 25 ↦ cellAt ((traceRows t).tabs.getD 5 #[])
        (i.val % 2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5)
        (15 + l.val)) = inLaneOf prog (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))
          (traceWitness prog input t)
          (i.val % 2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5) :=
      funext fun l ↦ by rw [inLaneOf_eq _ (traceWitness_pos hv hb)]; exact cellAt_eq hR _ _
    exact congrArg (fun L ↦ laneK (keccakSegment 0 (laneState L))
      (i.val / 2 ^ (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5 - 25)) hin
  · exact cellAt_eq hR _ _

/-- **Every column of an execution.** On a valid execution, the executable columns at the
verifier's number of an instance column are that column of the stack of the specification witness
at its sizes: the committed columns, the `KECCAK` input lanes and spare columns, and the derived
`KECCAK` output lanes. -/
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
  generalize tableLogs (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)) = logs at hl
  have hI := rowsInv_trace hv hb
  rcases c with ⟨⟨j, hj⟩, i⟩
  match j, hj, i with
  | 0, _, i =>
    have hnv : ¬ IsVirtual (memCol i) := fun hk ↦ by
      have := congrArg Fin.val hk.1; simp [memCol, opIdx] at this
    exact (congrArg (columnAt t.memory (traceRows t) logs _ _) (refCol_memCol i)).trans
      ((memColumn_trace hv hb _ _ _ i).trans (column_toArray_committed _ _ _ hnv).symm)
  | 1, _, i =>
    obtain ⟨i, hi1⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi1; omega
    exact (congrArg (columnAt t.memory (traceRows t) logs _ _) refCol_bfcntCol).trans
      ((bfcntColumn_trace hv hb _ _ _).trans
        (column_toArray_committed _ _ bfcntCol (by decide)).symm)
  | 2, _, i =>
    obtain ⟨i, hi1⟩ := i
    obtain rfl : i = 0 := by change i < 1 at hi1; omega
    exact (congrArg (columnAt t.memory (traceRows t) logs _ _) refCol_keccakCol).trans
      ((columnAt_four _ _ _ _ _).trans ((qkeccak_trace hv hb (hl 5 (by omega))).trans
        (column_toArray_committed _ _ keccakCol not_isVirtual_keccakCol).symm))
  | j + 3, hj, i =>
    have hj6 : j < 6 := by omega
    obtain ⟨i, hi⟩ := i
    have hiw : i < tableWidth j :=
      calc i < width (opIdx ⟨j, hj6⟩) := hi
        _ = tableWidth j := width_opIdx_eq ⟨j, hj6⟩
    have hpy : refCol ⟨⟨j + 3, hj⟩, ⟨i, hi⟩⟩ = tableBase j + i :=
      (refCol_opIdx ⟨j, hj6⟩ ⟨i, hi⟩).trans (congrArg (· + i) (globalColumnBases_getD ⟨j, hj6⟩))
    refine (congrArg (columnAt t.memory (traceRows t) logs _ _) hpy).trans
      ((columnAt_base _ _ _ _ _ j hj6 i hiw).trans ?_)
    by_cases hout : j = 5 ∧ 40 ≤ i ∧ i < 65
    · rw [ite_eq_left hout]
      obtain ⟨rfl, h38, h63⟩ := hout
      have hO : IsOut ⟨opIdx 5, ⟨i, hi⟩⟩ := ⟨rfl, h38, h63⟩
      have hl5 : logs.getD 5 0 =
          (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).τ 5 := hl 5 (by omega)
      refine Eq.trans ?_ (column_toArray_out _ _ _ hO).symm
      rw [hl5]
      refine congrArg Array.ofFn (funext fun x ↦ ?_)
      rw [outStates_getD _ _ _ x.isLt]
      have hin : (fun l : Fin 25 ↦ cellAt ((traceRows t).tabs.getD 5 #[]) x.val (15 + l.val)) =
          fun l : Fin 25 ↦ cellOf (tableAt (traceWitness prog input t) 5) x (15 + l.val) :=
        funext fun l ↦ cellAt_eq (tabs_trace' hv hb 5 (by omega)) _ _
      exact congrArg (fun L ↦ laneK (keccakSegment 1 (keccakSegment 0 (laneState L)))
        (i - 40)) hin
    · rw [ite_eq_right hout]
      have hO : ¬ IsOut ⟨opIdx ⟨j, hj6⟩, ⟨i, hi⟩⟩ := fun h ↦ hout ⟨by
        have := congrArg Fin.val h.1; simp [opIdx] at this; omega, h.2⟩
      refine Eq.trans ?_ (column_toArray_table _ _ ⟨j, hj6⟩ ⟨i, hi⟩ hO).symm
      rw [← hl j hj6]
      unfold tableColumn
      congr 1
      funext x
      exact cellAt_eq (tabs_trace' hv hb j hj6) _ _

end

end LeanVM.Prover

end

-- LeanVM/Prover/WitnessStack.lean
section

/-!
# The stack

`stackArray_eq`: the stack the prover writes (`stackArray`: each column with a placement written
from its placement's index on, over zeros) is the stack `q` its columns are read off, given each
column's array is the instance's column of `q` and `q` is zero past the blocks: a committed
column sits at its block's offset (`placement_committed`, `column_committed`), a column with a
slot at its slot of `QKECCAK` (`placement_slot`, the cells `QKECCAK` holds), and every cell below
the blocks' total lies in a committed column's block (`exists_inWindow`).
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Common.Parameters
open LeanVM.Protocol Iop LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Verifier
open Air.Flat (EnsembleWitness)

@[expose] public section

/-! ## Writes -/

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

/-! ## The placements -/

/-- The global numbers are distinct. -/
theorem nodup_columns : columns.Nodup := by decide +kernel

/-- The global number of the column at a global number is that number. -/
theorem refCol_getElem_columns (i : ℕ) (hi : i < columns.length) : refCol columns[i] = i :=
  nodup_columns.idxOf_getElem i hi

variable (prog : LeanIsaProgram) (s : Sizes)

/-- A column but an output lane has its placement. -/
theorem placements_getD_some (c : Col) (h : ¬ IsOut c) :
    (verifierLayout prog s).placements.getD (refCol c) none =
      some ((verifierLayout prog s).placement (refCol c)) := by
  have hno : refCol c ∉ keccakOutputColumns := (mem_keccakOutputColumns_pyCol c).not.mpr h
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
theorem column_slot (q : Column (leanIsaμ prog s)) (c : Col) (h : IsVirtual c ∧ ¬ IsOut c)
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
  · have hb : 15 ≤ k.val ∧ k.val < 40 := by
      have h1 : k.val < 65 := h.1.2.1
      have h1' : k.val ≠ 14 := h.1.2.2
      have h2 : ¬ (40 ≤ k.val ∧ k.val < 65) := fun hh ↦ h.2 ⟨rfl, hh⟩
      have h3 : ¬ (k.val < 14) := fun hh ↦ hsp ⟨rfl, hh⟩
      omega
    obtain ⟨l, rfl⟩ : ∃ l : Fin 25, k = (inCol l).2 :=
      ⟨⟨k.val - 15, by omega⟩, Fin.ext (by simp only [inCol]; omega)⟩
    have hq : (qSlot (⟨opIdx 5, (inCol l).2⟩ : Col)).val = l.val :=
      congrArg Fin.val (qSlot_inCol l)
    simp only [hq]
    exact column_inCol_stack prog s q l ⟨i, hi⟩

/-- **A column at its placement is the stack's cells there**: cell `i` of a column but an output
lane is the stack's cell `i` past its placement's index. -/
theorem column_at_placement (q : Column (leanIsaμ prog s)) (c : Col) (h : ¬ IsOut c) (i : ℕ)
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
theorem mem_zip_placements {cols : Array (Array K)} (hsize : cols.size = 158) :
    ∀ a, a ∈ (verifierLayout prog s).placements.zip cols.toList ↔ ∃ c : Col,
      a = ((verifierLayout prog s).placements.getD (refCol c) none, cols.getD (refCol c) #[]) := by
  have hlen : (verifierLayout prog s).placements.length = 158 := by
    show (placementsOf (refKappas prog s)).1.length = 158
    rw [placementsOf_pyKappas]
    simp [length_pyKappas]
  have hz : ((verifierLayout prog s).placements.zip cols.toList).length = 158 := by
    simp [hlen, hsize]
  have hget : ∀ i (hi : i < 158),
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
    (hsize : cols.size = 158)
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
    by_cases ho : IsOut c
    · rw [placements_outLane prog s c ho]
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

end LeanVM.Prover

end

-- Executable/Prover/Witness.lean
section

/-!
# The witness of an execution

The specification prover runs at `traceWitness prog input t` (`skelWitness` of the run's
skeletons) and `traceSizes prog input t` (the sizes it carries, `witnessSizes`), with the stack
`stackOf prog s w`. The executable prover runs `witness?` (`Executable/Statement/Prover/Columns.lean`).

* `checkTrace_iff` (`Witness.lean`): `checkTrace` is a valid execution whose committed size is
  at most `2^30`; `isSome_witness?_iff`: `witness?` returns exactly when it holds.
* `witness?_spec`: then `witness?` returns data meeting `WitnessSpec`: the row counts of
  `traceSizes`, the verifier's layout of them, every column at its verifier's number the instance's
  column of `stackOf` (the `KECCAK` output lanes included), the stack `stackOf`'s cells, and the
  announcement `announce`.
* `childFor_trace`: the specification witness at its sizes is a child's witness at every valid
  rate: honest (`HonestFor`), with the execution's committed size as its stack's.
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol Iop LeanVM.Protocol.LeanIsa LeanVM.Protocol.EndToEnd.Front
open LeanVM.Protocol.EndToEnd.Complete LeanVM.Protocol.Halting LeanVM.Protocol.Verifier
  Common.Parameters
open Air.Flat (EnsembleWitness)

@[expose] public section

variable {prog : LeanIsaProgram} {input : PublicInput} {t : Execution prog}

/-! ## The specification witness is a child's -/

/-- The run's skeletons are sound. -/
theorem skelOk_runSkels (hv : ValidExecution prog input t) :
    ∀ sk ∈ t.runSkels, SkelOk prog t.memory sk := by
  intro sk hsk
  rw [runSkels_eq hv.2] at hsk
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hsk
  exact skAt_ok hv.2 (List.mem_range.mp hk)

/-- The specification witness's opcode tables hold the run's rows. -/
theorem length_traceWitness (hb : TraceBounds t) (j : Fin 6) :
    (tableAt (traceWitness prog input t) ⟨j, by omega⟩).table.length =
      Skel.count (tableOpcode j) t.runSkels := by
  rw [traceWitness_eq hb, tableAt_skelWitness, opRows, List.length_map, skelRows,
    length_filter_mkRows]

/-- The specification witness carries its sizes. -/
theorem ofWitness_traceWitness (hv : ValidExecution prog input t) (hb : TraceBounds t) :
    Sizes.ofWitness (traceWitness prog input t) = some (traceSizes prog input t) := by
  rw [traceSizes_eq hv hb]
  unfold Sizes.ofWitness
  simp only [traceWitness_pos hv hb, dite_true]
  rfl

/-- **The specification witness is a child's witness** (`ChildFor`, unfolded), for a valid
execution within the cap and a valid rate. -/
theorem childFor_trace (hv : ValidExecution prog input t)
    (hbudget : t.committedSize ≤ 2 ^ 30) {ρ : ℕ} (hρ : validRate ρ) :
    HonestFor prog input t ρ (traceWitness prog input t) (traceSizes prog input t) ∧
      (LeanIsa.blocks prog (traceSizes prog input t)).total = t.committedSize := by
  have hb : TraceBounds t := traceBounds_of hv hbudget
  have hcount : ∀ op, t.opcodeCount op = t.runRows op := Execution.count_eq_runRows hv.2
  have hheight : ∀ op, 2 ^ Nat.clog 2 (t.opcodeCount op) ≤ t.committedSize := by
    intro op
    have : 0 < 2 ^ prog.logSize := Nat.two_pow_pos _
    have hk : 2 ^ Nat.clog 2 (t.opcodeCount .keccak) ≤ 2 ^ max (Nat.clog 2 (t.opcodeCount
        .keccak)) 9 :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    simp only [Execution.committedSize]
    cases op <;> omega
  have hcap : (2 : ℕ) ^ 30 ≤ 2 ^ maxLogRows := Nat.pow_le_pow_right (by norm_num) (by decide)
  have hrows : ∀ op, t.runRows op ≤ 2 ^ maxLogRows := fun op ↦ by
    rw [← hcount]
    exact (Nat.le_pow_clog (by norm_num) _).trans (((hheight op).trans hbudget).trans hcap)
  obtain ⟨⟨hw0, hw1⟩, hrun⟩ := hv
  obtain ⟨hmin, hκ⟩ := withinLimits_of_committedSize ⟨hw0, hw1⟩ hbudget
  have hS := skelOk_runSkels (input := input) ⟨⟨hw0, hw1⟩, hrun⟩
  have hw : SatisfiedBy prog input (traceWitness prog input t) := by
    rw [traceWitness_eq hb]
    exact skelWitness_satisfiedBy prog input t.memory _ hmin hκ hS (runSkels_state_perm hrun)
      hb.2 hw0 hw1
  have hrep : AssignmentRepresents (traceWitness prog input t) t := by
    rw [traceWitness_eq hb]
    refine skelWitness_represents prog input hκ hrun _ hb.2 (fun sk hsk ↦ (hS sk hsk).2) ?_
    intro k hk
    rw [runSkels_eq hrun]
    exact List.mem_map_of_mem (List.mem_range.mpr hk)
  have hv : ValidExecution prog input t := ⟨⟨hw0, hw1⟩, hrun⟩
  have hs0 := ofWitness_traceWitness hv hb
  rw [traceSizes_eq hv hb] at hs0 ⊢
  have hmem : (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).logMem = t.logMemorySize :=
    hrep.κ_eq
  have hr : ∀ j : Fin 6,
      (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb)).rows j =
        t.opcodeCount (tableOpcode j) :=
    fun j ↦ (length_traceWitness hb j).trans ((t.count_runSkels _).trans (hcount _).symm)
  have htotal : (LeanIsa.blocks prog
      (witnessSizes (traceWitness prog input t) (traceWitness_pos hv hb))).total =
      t.committedSize := by
    have e : tableOpcode 0 = .xor ∧ tableOpcode 1 = .mulNative ∧ tableOpcode 2 = .setConstant ∧
        tableOpcode 3 = .deref ∧ tableOpcode 4 = .jump ∧ tableOpcode 5 = .keccak := by decide
    rw [blocks_total_eq, hmem, pow_add 2 _ 6]
    simp only [Sizes.τ, hr, e, Execution.committedSize]
    have f0 : tableLogFloors.getD ((0 : Fin 6) : ℕ) 0 = 0 := rfl
    have f1 : tableLogFloors.getD ((1 : Fin 6) : ℕ) 0 = 0 := rfl
    have f2 : tableLogFloors.getD ((2 : Fin 6) : ℕ) 0 = 0 := rfl
    have f3 : tableLogFloors.getD ((3 : Fin 6) : ℕ) 0 = 0 := rfl
    have f4 : tableLogFloors.getD ((4 : Fin 6) : ℕ) 0 = 0 := rfl
    have f5 : tableLogFloors.getD ((5 : Fin 6) : ℕ) 0 = 9 := rfl
    simp only [f0, f1, f2, f3, f4, f5, Nat.max_zero]
    ring
  refine ⟨⟨hρ, hw, hs0, ⟨?_, ?_, fun j ↦ (hr j).trans_le (by rw [hcount]; exact hrows _),
    leanIsaμ_le_of_total_le (htotal ▸ hbudget)⟩, hrep⟩, htotal⟩
  · rw [hmem]
    exact hmin
  · rw [hmem]
    exact hκ

/-! ## The executable data -/

/-- **What the executable data of an execution is**: the row counts of the specification
witness (`traceSizes`), the verifier's layout of its sizes, every column of the instance read off
its stack by the verifier's column number, the stack's cells, and the announcement. -/
structure WitnessSpec (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog)
    (W : Witness) : Prop where
  /-- The six row counts. -/
  rows : W.rows = List.ofFn (traceSizes prog input t).rows
  /-- The verifier's layout. -/
  layout : W.layout = verifierLayout prog (traceSizes prog input t)
  /-- Every column, the `KECCAK` output lanes included. -/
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
theorem buildWitness_spec (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30) :
    WitnessSpec prog input t
      (buildWitness t.memory (traceRows t) (verifierLayout prog (traceSizes prog input t))) := by
  have hb := traceBounds_of hv hcap
  obtain ⟨hL, hC, hS⟩ := buildWitness_fields t.memory (traceRows t)
    (verifierLayout prog (traceSizes prog input t))
  rw [verifierLayout_tableLogHeights] at hC hS
  have hsize :
      (colsOf t.memory (traceRows t) (tableLogs (traceSizes prog input t))).size = 158 := by
    unfold colsOf; exact Array.size_ofFn
  refine ⟨rowsList_trace hv hb, hL, fun c ↦ by rw [hC]; exact cols_trace hv hb c, ?_, fun ρ ↦ ?_⟩
  · rw [hS]
    refine stackArray_eq prog _ _ _ hsize (cols_trace hv hb) fun x hx h ↦ ?_
    exact Blocks.stackAt_getElem_of_total_le _ _ _ hx h
  · show (((traceSizes prog input t).logMem :: (traceRows t).tabs.toList.map (·.size)) ++
      [ρ]).map eOfNat = _
    rw [rowsList_trace hv hb]
    rfl

/-- The verifier's layout of a valid execution's sizes within the cap is built. -/
theorem buildLayout_trace (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30) :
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
theorem witness?_eq (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30) :
    witness? prog input t =
      some (buildWitness t.memory (traceRows t) (verifierLayout prog (traceSizes prog input t))) := by
  unfold witness?
  rw [ite_eq_left ((boundaryOK_iff input t).mpr ⟨hv.1, withinLimits_of_committedSize hv.1 hcap⟩)]
  simp only
  rw [runSteps_eq t (κ_lt_of_bounds (traceBounds_of hv hcap)), ite_eq_left hv.2]
  simp only
  rw [committedSizeOf_eq t (opCount_traceSteps hv.2), ite_eq_left (show _ ≤ maxCommitted from hcap)]
  exact congrArg (Option.map _) (buildLayout_trace hv hcap)

/-- **The executable witness** of a valid execution within the cap meets `WitnessSpec`. -/
theorem witness?_spec (hv : ValidExecution prog input t) (hcap : t.committedSize ≤ 2 ^ 30) :
    ∃ W, witness? prog input t = some W ∧ WitnessSpec prog input t W :=
  ⟨_, witness?_eq hv hcap, buildWitness_spec hv hcap⟩

/-- `witness?` returns only where `checkTrace` holds. -/
theorem checkTrace_of_isSome (h : (witness? prog input t).isSome = true) :
    checkTrace prog input t = true := by
  unfold witness? at h
  unfold checkTrace
  by_cases hb : boundaryOK input t = true
  · simp only [hb, Bool.true_and, ↓reduceIte] at h ⊢
    cases hr : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t with
    | none => simp [hr] at h
    | some steps =>
      by_cases hc : committedSizeOf prog.logSize t.logMemorySize (opCount steps) ≤ maxCommitted
      · simp [hc]
      · simp [hr, hc] at h
  · simp [hb] at h

/-- `witness?` returns exactly on a valid execution within the cap. -/
theorem isSome_witness?_iff (prog : LeanIsaProgram) (input : PublicInput) (t : Execution prog) :
    (witness? prog input t).isSome = true ↔
      ValidExecution prog input t ∧ t.committedSize ≤ 2 ^ 30 :=
  ⟨fun h ↦ (checkTrace_iff input t).mp (checkTrace_of_isSome h),
    fun ⟨hv, hcap⟩ ↦ by rw [witness?_eq hv hcap]; rfl⟩

end

end LeanVM.Prover

end
