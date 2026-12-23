module

public import ProverAsm.Model.Segments.Bisim
public import ProverAsm.Model.Execute.Equiv
public import ProverAsm.Model.Execute.ErrSim
public import ProverAsm.Model.Execute.Count
import all Init.Data.Nat.Power2.Basic

/-!
# `execute_as` with segments computes `Exec.execute`

`execute_once` with segments (`execute.rs:818`, `segments = true`) makes the checks and the
memory `execute_once` without them makes (`Execute.executeOnce`), then runs `segments::run`
(`Loops`) from it, and builds the execution from where it ends (`ExecuteOnceSeg`); `execute_as`
(`execute.rs:800`) reruns without segments when a segment's check failed (`ExecuteAsSeg`).

`executeAsSeg_simE`: under the merge's claim (`DispatchSoundRel`) and the hypotheses of
`Execute.executeOnce_simE`, it gives what `execute_once` without segments gives: when the
statement's run halts, an execution with no unwritten read, the same step count, the same memory
image and the lane states of the statement's `KECCAK` steps (`Execute.executeOnce_keccaks`); when
it fails, an error at its `pc` with a fault of its code, or, where it read an unwritten cell, an
error or an execution that records an unwritten read (`Execute.executeOnce_simE`).
-/

namespace ProverAsm.Model.Segments

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Execute (WalkState Plan Run Mem GPowTable LawfulGPowTable Arms StRelG
  MemRel GInj PlanRel StreamRel ExecError Execution givenTwice maxCells)

@[expose] public section

variable {T : Type} [GPowTable T] [LawfulGPowTable T] {G : Type}

/-- The memory `execute_once` reserves before the public input. -/
def initMem (T : Type) [GPowTable T] (plan : Plan) : Mem T :=
  (Mem.new (GPowTable.new (max (plan.prog.size + 2) plan.mainFrame) : T)).ensure
    (max plan.mainFrame 2 - 1)

/-- The memory with the public input in cells `0` and `1` (`execute.rs:848`). -/
def startMem (T : Type) [GPowTable T] (plan : Plan) (input : E × E) : Except ExecError (Mem T) := do
  let m ← ((initMem T plan).put 0 input.1).mapError (⟨0, ·⟩)
  (m.put 1 input.2).mapError (⟨0, ·⟩)

/-- The run `execute_once` starts (`execute.rs:851`). -/
def run0 (plan : Plan) : Run := ⟨0, 0, plan.mainFrame, 0, plan.streams, fun _ ↦ 0⟩

/-- The execution `execute_once` builds from where the run ends (`execute.rs:867-916`). -/
def toExecution (x : WalkState T) : Execution :=
  ⟨⟨x.1.cells, x.1.pages, x.1.used.nextPowerOfTwo⟩, x.2.1.steps, x.1.used, x.1.unwrittenReads,
    x.2.2⟩

/-- **`execute_once` with segments** (`execute.rs:818`): the execution, or `ok none` when a
segment's check failed. -/
def ExecuteOnceSeg (T : Type) [GPowTable T] (plan : Plan)
    (M : SegMachine (WalkState T) ExecError Arg G)
    (threads : Nat) (witness : List (String × List (List E))) (input : E × E)
    (res : Except ExecError (Option Execution)) : Prop :=
  if maxCells ≤ plan.mainFrame then res = .error ⟨0, .outOfMemory⟩
  else if givenTwice witness then res = .error ⟨0, .witness .givenTwice⟩
  else match startMem T plan input with
    | .error e => res = .error e
    | .ok m => ∃ r, Loops (execDriver plan) M threads (m, run0 plan, #[]) r ∧
        res = r.map (Option.map toExecution)

/-- **`execute_as` with segments** (`execute.rs:800`): a run with segments, and the run without
them when a segment's check failed. -/
def ExecuteAsSeg (T : Type) [GPowTable T] (plan : Plan)
    (M : SegMachine (WalkState T) ExecError Arg G)
    (threads : Nat) (witness : List (String × List (List E))) (input : E × E)
    (res : Except ExecError Execution) : Prop :=
  ∃ o, ExecuteOnceSeg T plan M threads witness input o ∧
    match o with
    | .error e => res = .error e
    | .ok (some x) => res = .ok x
    | .ok none => res = Execute.executeOnce T plan witness input

/-- **`execute_as` with segments computes `Exec.execute`, failing alike**, under the merge's claim
and the hypotheses of `Execute.executeOnce_simE`: where `Exec.execute` gives an execution, it
gives one with no unwritten read, the same step count and memory image, and the lane states of
`Exec.execute`'s `KECCAK` steps (`Execute.execKeccaks`); where `Exec.execute` fails with fault `f`
at `p`, it fails at `p` with a fault of `f`'s code, or `f` is a read of an unwritten cell and it
fails or ends with an unconstrained read. -/
theorem executeAsSeg_simE {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C)
    {names : Array String} {plan : Plan} (hP : PlanRel names plan C)
    (hstr : StreamRel names C plan.streams ∅) (hmf : plan.mainFrame = adv.mainFrame)
    {witness : List (String × List (List E))} (hw : (witness.map (·.1)).Nodup)
    {M : SegMachine (WalkState T) ExecError Arg G} {threads : Nat}
    (hD : DispatchSoundRel names C plan M threads) {res : Except ExecError Execution}
    (h : ExecuteAsSeg T plan M threads witness (pi.word0, pi.word1) res) :
    Execute.SimW (fun x : Execution ↦ x.unconstrainedReads ≠ #[])
      (fun x (e : LeanVM.Semantics.Execution prog) ↦ x.unconstrainedReads = #[] ∧
        x.cycles = e.stepCount ∧ x.mem.len = 2 ^ e.logMemorySize ∧
        (∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i) ∧
        x.keccakSteps.size = Execute.execKeccaks prog pi adv)
      res (Exec.execute prog pi adv) := by
  have hg := Execute.gInj
  have A := Execute.arms T
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Execute.Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by
    rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  have hgt := Execute.givenTwice_eq_false hw
  obtain ⟨o, ho, hres⟩ := h
  -- The rerun is `execute_once` without segments.
  have hnone : o = .ok none → Execute.SimW (fun x : Execution ↦ x.unconstrainedReads ≠ #[])
      (fun x (e : LeanVM.Semantics.Execution prog) ↦ x.unconstrainedReads = #[] ∧
        x.cycles = e.stepCount ∧ x.mem.len = 2 ^ e.logMemorySize ∧
        (∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i) ∧
        x.keccakSteps.size = Execute.execKeccaks prog pi adv)
      res (Exec.execute prog pi adv) := by
    rintro rfl
    rw [hres]
    have h1 := Execute.executeOnce_simE (T := T) (pi := pi) hlog hC hP hstr hmf hw
    cases hS : Exec.execute prog pi adv with
    | ok e =>
      rw [hS] at h1
      obtain ⟨x, hx, h1, h2, h3, h4⟩ := h1
      exact ⟨x, hx, h1, h2, h3, h4, Execute.executeOnce_keccaks hlog hC hP hstr hmf hw hx hS⟩
    | error e => rw [hS] at h1; exact h1
  by_cases hm : Exec.maxCells ≤ adv.mainFrame
  · have hS : Exec.execute prog pi adv = .error (0, .outOfMemory) := by
      unfold Exec.execute; simp only [hC, bind, Except.bind, hm, ↓reduceIte]; rfl
    have hm' : maxCells ≤ plan.mainFrame := hmf ▸ hm
    unfold ExecuteOnceSeg at ho
    simp only [hm', ↓reduceIte] at ho
    subst ho
    simp only at hres
    subst hres
    rw [hS]
    exact .inl ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
  have hm' : ¬ maxCells ≤ plan.mainFrame := hmf ▸ hm
  unfold ExecuteOnceSeg at ho
  simp only [hm', hgt, Bool.false_eq_true, ↓reduceIte] at ho
  -- The starting memories.
  have hN : max (plan.prog.size + 2) adv.mainFrame < Execute.maxIndex := by
    unfold Execute.maxIndex; unfold maxCells at hm'; omega
  have h0 := Execute.MemRel.init (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)
    (n0 := max adv.mainFrame 2) (by omega)
  have hstart : startMem T plan (pi.word0, pi.word1) =
      ((((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
        (max adv.mainFrame 2 - 1)).put 0 pi.word0).mapError (⟨0, ·⟩)) >>=
        fun m ↦ (m.put 1 pi.word1).mapError (⟨0, ·⟩) := by
    rw [startMem, initMem, hmf]
  have hS := Execute.execute_bind (pi := pi) hC hm
  set sp := ((Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind
    (·.put 1 pi.word1)).mapError (0, ·) with hsp
  have hE0 : ∀ e e', Execute.FaultMatch e e' → Execute.ExecErrMatch ⟨0, e⟩ (0, e') :=
    fun _ _ h ↦ Execute.execErrMatch_of h 0
  have hsim : Execute.SimW (fun _ ↦ False)
      (fun (rm : Mem T) sm ↦ MemRel rm sm ∧ LawfulGPowTable.Inv rm.g)
      (startMem T plan (pi.word0, pi.word1)) sp := by
    rw [hsp, Execute.mapError_bind, hstart]
    refine Execute.simG_bind'
      ((Execute.put_simE (Execute.memFacts T) h0).mapError hE0 fun _ h ↦ h) ?_
    rintro rm1 sm1 ⟨h1, hg1⟩
    refine ((Execute.put_simE (Execute.memFacts T) h1).mapError hE0 fun _ h ↦ h).mono
      (fun _ h ↦ h) ?_
    rintro rm2 sm2 ⟨h2, hg2⟩
    refine ⟨h2, ?_⟩
    rw [hg2, hg1, Execute.Mem.g_ensure]
    exact LawfulGPowTable.inv_new hN
  rcases hspe : sp with e | sm2
  · -- The public input's writes fail.
    have hE : Exec.execute prog pi adv = .error e := by rw [hS, hspe]; rfl
    rw [hspe] at hsim
    rcases hsim with ⟨e', he', hm0⟩ | ⟨_, _, _, hf⟩
    · rw [he'] at ho; dsimp only at ho
      subst ho
      simp only at hres
      subst hres
      rw [hE]
      exact .inl ⟨e', rfl, hm0⟩
    · exact hf.elim
  rw [hspe] at hsim
  obtain ⟨rm2, hrm2, hrel2, hinv2⟩ := hsim
  rw [hrm2] at ho
  obtain ⟨r, hl, rfl⟩ := ho
  have hdl : Execute.Dlog.Good (Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame)) :=
    Execute.Dlog.good_grow Execute.Dlog.good_empty
      (by have := hP.size; unfold maxCells at hm'; omega)
  set σ0 : Exec.St :=
    ⟨sm2, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩
  have hst : StRelG names C rm2 (run0 plan) σ0 :=
    ⟨⟨hrel2, hdl, rfl, rfl, hmf, rfl, hstr, show 0 < maxCells from Nat.two_pow_pos 28,
      show adv.mainFrame ≤ maxCells by rw [← hmf]; omega⟩, hinv2⟩
  have hc2 : rm2.SerialOk := by
    rw [hstart] at hrm2
    rcases h1 : ((Mem.new (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)).ensure
        (max adv.mainFrame 2 - 1)).put 0 pi.word0 with e | m1
    · rw [h1] at hrm2; cases hrm2
    · rw [h1] at hrm2
      change Except.mapError _ (m1.put 1 pi.word1) = Except.ok rm2 at hrm2
      rcases h2 : m1.put 1 pi.word1 with e | m2
      · rw [h2] at hrm2; cases hrm2
      · rw [h2] at hrm2
        cases hrm2
        exact ((Mem.serialOk_new _).ensure _).put h1 |>.put h2
  have hL := loops_spec hg A hP hsz hpos hD hl (K := specKeccaks C σ0) (σ := σ0)
    (.inl ⟨hst, by simp⟩) (.inr hc2)
  have hrun : specRun C σ0 = Exec.loop C Exec.maxSteps σ0 := by
    show Exec.loop C (Execute.maxSteps - 0) σ0 = _
    rw [Nat.sub_zero, Execute.maxSteps_eq]
  have hE : Exec.execute prog pi adv = (specRun C σ0).bind fun s ↦
      let ⟨κ, img⟩ := s.mem.image
      pure ⟨κ, img, s.steps⟩ := by
    rw [hS, hspe, hrun]; rfl
  -- The statement's `KECCAK` steps are those of its run from `σ0`.
  have hK : Execute.execKeccaks prog pi adv = specKeccaks C σ0 := by
    have hmem := Execute.mapError_eq_ok hspe
    unfold Execute.execKeccaks
    rw [hC]
    dsimp only
    rw [hmem]
    show _ = Execute.loopKeccaks C (Execute.maxSteps - 0) σ0
    rw [Nat.sub_zero]
    rfl
  rcases r with e | _ | w
  · -- `segments::run` fails, where the statement fails, alike.
    obtain ⟨e', he', hm0⟩ := hL
    simp only [Except.map] at hres
    subst hres
    rw [hE, he']
    exact .inl ⟨e, rfl, hm0⟩
  · exact hnone rfl
  · simp only [Except.map, Option.map_some] at hres
    rcases hL with ⟨σ', hσ', hw', hk⟩ | ⟨hbad, e', he', hu⟩
    · rw [hE, hσ', hres]
      refine ⟨toExecution w, rfl, hw'.1.mem.reads, hw'.1.steps, ?_, fun i ↦ ?_, ?_⟩
      · show w.1.used.nextPowerOfTwo = 2 ^ Nat.log2 σ'.mem.used.nextPowerOfTwo
        obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo σ'.mem.used
        rw [hw'.1.mem.used, hk, Nat.log2_two_pow]
      · exact hw'.1.mem.image_word i
      · show w.2.2.size = _
        rw [hK]; exact hk
    · rw [hE, he']
      exact .inr ⟨hu, toExecution w, hres, hbad⟩

end

end ProverAsm.Model.Segments
