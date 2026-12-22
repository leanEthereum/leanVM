module

public import LeanVM.Prover.Witness
public import LeanVM.Prover.ExecuteSound
import LeanVM.Protocol.Extraction.Run

/-!
# What the executor's execution gives the prover's replay

`execute_replay`: from an execution `Exec.execute` returns, the replay `runSteps` through the
address indices ends in the final state, with the executor's steps (`runSteps_eq`); at most
`maxSteps ≤ 2^30` of them (`execute_stepCount_le`); the public boundary `boundaryOK` holds
(`boundaryOK_iff` against `execute_sound`); and each of the six tables `rowsOf` builds has as many
rows as its opcode has steps (`rowsOf_sizes`, in the order of `opTableIdx`).
-/

namespace LeanVM.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Extraction
open LeanVM.Protocol.Halting LeanVM.Protocol.Verifier

@[expose] public section

/-! ### The sizes of the tables -/

/-- **The tables' sizes**: over steps that each fetch and execute, the six tables `rowsOf` builds
have as many rows as their opcodes have steps, in the ensemble's order. -/
theorem rowsOf_sizes {κ : ℕ} (hκ : κ < 64) {prog : LeanIsaProgram} (img : MemoryImage κ)
    (L : List Step) (hL : ∀ st ∈ L, StepOk prog img st) :
    (rowsOf (powIndex κ) img prog.logSize L.toArray).tabs.toList.map (·.size) =
      [opCount L.toArray .xor, opCount L.toArray .mulNative, opCount L.toArray .setConstant,
        opCount L.toArray .deref, opCount L.toArray .jump, opCount L.toArray .keccak] := by
  have h := rowsInv_rowsOf hκ img L hL
  have hsz : ∀ op, ((rowsOf (powIndex κ) img prog.logSize L.toArray).tabs.getD
      (opTableIdx op) #[]).size = opCount L.toArray op := by
    intro op
    have := congrArg List.length (h.tabs op)
    rw [Array.length_toList, List.length_map, length_filter_mkRows] at this
    rw [this]
    unfold opCount Skel.count Skel.onTable
    rw [List.countP_toArray, List.countP_eq_length_filter, List.filter_map, List.length_map]
    rfl
  have h6 := h.tabs_size
  apply List.ext_getElem
  · simp [h6]
  · intro i hi _
    have hi6 : i < 6 := by simpa [h6] using hi
    have e : ∀ op, opTableIdx op = i → ((rowsOf (powIndex κ) img prog.logSize L.toArray).tabs[i]'
        (by omega)).size = opCount L.toArray op := fun op hop ↦ by
      have := hsz op
      rw [hop, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)] at this
      simpa using this
    simp only [List.getElem_map, Array.getElem_toList]
    interval_cases i
    · exact e .xor rfl
    · exact e .mulNative rfl
    · exact e .setConstant rfl
    · exact e .deref rfl
    · exact e .jump rfl
    · exact e .keccak rfl

/-! ### The executor's step bound -/

namespace Exec

/-- **A loop that ends takes at most its fuel in steps.** -/
theorem loop_steps_le {prog : LeanIsaProgram} {C : Ctx} (hsize : C.ops.size = 2 ^ prog.logSize)
    (hdec : ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size),
      OpOf (prog.instructions ⟨i, hi⟩) C.ops[i]) (n : ℕ) :
    ∀ (s sf : St), s.Good → s.mem.Sound → s.fp < maxCells → s.pc ≤ C.ops.size →
      loop C n s = .ok sf → sf.steps ≤ s.steps + n := by
  induction n with
  | zero =>
    intro s sf _ _ _ _ e
    rw [loop.eq_def] at e
    dsimp only at e
    split_ifs at e with hh
    · simp only [pure_ok] at e; subst e; omega
  | succ n ih =>
    intro s sf hs hS hfp hpc e
    rw [loop.eq_def] at e
    dsimp only at e
    split_ifs at e with hh hout
    · simp only [pure_ok] at e; subst e; omega
    rw [bind_ok] at e
    obtain ⟨s1, h1, e⟩ := e
    have hpc' : s.pc < C.ops.size := by
      have : 1 ≤ C.ops.size := hsize ▸ Nat.one_le_two_pow
      omega
    have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc'
    have sp := step_spec (ins := prog.instructions ⟨s.pc, hpc2⟩) hs hfp hpc' (fun op hop ↦ by
      obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hop
      exact hdec s.pc hpc2 h) h1
    have := ih s1 sf sp.good (step_sound hs hS h1) sp.fp sp.pc e
    rw [sp.steps] at this
    omega

/-- **An execution the executor returns takes at most `maxSteps` steps.** -/
theorem execute_stepCount_le {prog : LeanIsaProgram} {input : PublicInput} {adv : Advice}
    {t : Execution prog} (h : execute prog input adv = .ok t) : t.stepCount ≤ maxSteps := by
  simp only [execute, bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨hsize, hdec⟩ := ctx_of_spec hC
  split_ifs at h with hmf
  · simp [bind_ok] at h
  simp only [bind_ok] at h
  obtain ⟨mem, hmem, s, hloop, h⟩ := h
  simp only [pure_ok] at h; subst h
  rw [mapError_ok, exbind_ok] at hmem
  obtain ⟨m1, hm1, hmem⟩ := hmem
  have hA0 : Agree ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ (fun _ ↦ 0) :=
    ⟨⟨⟨fun c k h ↦ by simp [Mem.cellOf] at h, fun c h ↦ by simp [Mem.cellOf] at h⟩,
      fun c v h ↦ by simp [Mem.get] at h, fun c d k h ↦ by simp [Mem.cellOf] at h,
      fun c k h ↦ by simp [Mem.cellOf] at h, rfl,
      show max adv.mainFrame 2 ≤ maxCells by unfold maxCells at hmf ⊢; omega⟩,
      fun p hp ↦ by simp at hp⟩
  have hS1 := hA0.self.put (by unfold maxCells; norm_num) hm1
  have hS2 := hS1.put (by unfold maxCells; norm_num) hmem
  have := loop_steps_le hsize hdec maxSteps _ s
    ⟨hS2.wf, Dlog.ok_empty.grow _⟩ hS2 (by unfold maxCells; norm_num) (Nat.zero_le _) hloop
  rw [Nat.zero_add] at this
  exact this

end Exec

/-! ### The replay's facts -/

/-- **The boundary of an execution the executor returns**: `boundaryOK` decides
`HoldsPublicInput`, which `execute_sound` gives. -/
theorem boundaryOK_of_execute {prog : LeanIsaProgram} {input : PublicInput} {adv : Exec.Advice}
    {t : Execution prog} (h : Exec.execute prog input adv = .ok t) : boundaryOK input t = true :=
  (boundaryOK_iff input t).mpr (Exec.execute_sound h).1

/-- **The replay of an execution the executor returns**: the boundary holds, the replay through
the address indices ends in the final state with `steps`, at most `2^30` of them, and `rowsOf`'s six
tables have as many rows as their opcodes have steps. -/
theorem execute_replay {prog : LeanIsaProgram} {input : PublicInput} {adv : Exec.Advice}
    {t : Execution prog} (h : Exec.execute prog input adv = .ok t) :
    boundaryOK input t = true ∧
      ∃ steps, runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps ∧
        steps.size ≤ 2 ^ 30 ∧
        (rowsOf (powIndex t.logMemorySize) t.memory prog.logSize steps).tabs.toList.map (·.size) =
          [opCount steps .xor, opCount steps .mulNative, opCount steps .setConstant,
            opCount steps .deref, opCount steps .jump, opCount steps .keccak] := by
  have hv := Exec.execute_sound h
  refine ⟨(boundaryOK_iff input t).mpr hv.1, (traceSteps t).toArray, ?_, ?_, ?_⟩
  · rw [runSteps_eq t (κ_lt_of_valid hv), ite_eq_left hv.2]
  · have hs := Exec.execute_stepCount_le h
    have : (traceSteps t).toArray.size = t.stepCount := by simp [traceSteps]
    have h30 : Exec.maxSteps ≤ 2 ^ 30 := by unfold Exec.maxSteps; omega
    omega
  · exact rowsOf_sizes (κ_lt_of_valid hv) t.memory _ (stepOk_traceSteps hv.2)

end

end LeanVM.Prover
