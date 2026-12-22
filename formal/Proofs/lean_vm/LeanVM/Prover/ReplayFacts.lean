module

public import LeanVM.Prover.Witness
public import LeanVM.Prover.ExecuteSound
import LeanVM.Protocol.Extraction.Run
import LeanVM.Parameters.Generator

/-!
# What the executor's execution gives the prover's replay

`execute_replay`: from an execution `Exec.execute` returns, the replay `runSteps` through the
address indices ends in the final state, with the executor's steps (`runSteps_eq`); at most
`maxSteps ≤ 2^30` of them (`execute_stepCount_le`); the public boundary `boundaryOK` holds
(`boundaryOK_iff` against `execute_sound`); and each of the six tables `rowsOf` builds has as many
rows as its opcode has steps (`rowsOf_sizes`, in the order of `opTableIdx`); and its `KECCAK` steps are
those of the executor's loop (`opCount_keccak_eq_execKeccaks`, `loopKeccaks`).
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

/-! ### The `KECCAK` steps of the executor's loop -/

/-- Whether a statement's instruction is a `KECCAK`. -/
def execIsKeccak : Exec.Op → Bool
  | .keccak .. => true
  | _ => false

/-- **The `KECCAK` steps of the statement's loop** `Exec.loop C n s`: the steps it takes whose
instruction is a `KECCAK`, up to its halt or its first failure. -/
def loopKeccaks (C : Exec.Ctx) : Nat → Exec.St → Nat
  | n, s =>
    if s.pc = C.ops.size - 1 ∧ s.fp = 0 then 0
    else if C.ops.size - 1 < s.pc then 0
    else match n with
      | 0 => 0
      | n + 1 =>
        match Exec.step C s with
        | .ok s' => (if execIsKeccak (C.ops[s.pc]?.getD default) then 1 else 0) + loopKeccaks C n s'
        | .error _ => 0

/-- **The `KECCAK` steps of `Exec.execute prog pi adv`**: its loop's (`loopKeccaks`), from the state
`Exec.execute` starts it in. -/
def execKeccaks (prog : LeanIsaProgram) (pi : PublicInput) (adv : Exec.Advice) : Nat :=
  match Exec.Ctx.of prog adv with
  | .error _ => 0
  | .ok C =>
    match (Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 pi.word0).bind
        (·.put 1 pi.word1) with
    | .error _ => 0
    | .ok mem => loopKeccaks C Exec.maxSteps
        ⟨mem, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩

namespace Exec

theorem OpOf.isKeccak {ins : LeanIsaInstruction} {op : Op} (h : OpOf ins op) :
    execIsKeccak op = true ↔ ins.opcode = .keccak := by
  cases ins <;> cases op <;> simp_all [OpOf, execIsKeccak, LeanIsaInstruction.opcode]

/-- **The loop's run counts the loop's `KECCAK` steps**: the run `loop_spec` gives, on every final
memory extending the loop's last state, counts `loopKeccaks` `KECCAK` steps. -/
theorem loop_keccaks {prog : LeanIsaProgram} {C : Ctx} (hsize : C.ops.size = 2 ^ prog.logSize)
    (hdec : ∀ (i : ℕ) (hi : i < 2 ^ prog.logSize) (hi' : i < C.ops.size),
      OpOf (prog.instructions ⟨i, hi⟩) C.ops[i]) (n : ℕ) :
    ∀ (s sf : St), s.Good → s.mem.Sound → s.fp < maxCells → s.pc ≤ C.ops.size →
      loop C n s = .ok sf → s.mem ≤ sf.mem ∧ ∃ k, sf.steps = s.steps + k ∧
        ∀ (M : Mem) {κ : ℕ} (img : MemoryImage κ), sf.mem ≤ M → Final M img.read →
          run prog img k ⟨g ^ s.pc, g ^ s.fp⟩ = some (Registers.final prog) ∧
            opcodeCountInRun prog img .keccak k ⟨g ^ s.pc, g ^ s.fp⟩ = loopKeccaks C n s := by
  have hsz : C.ops.size ≤ 2 ^ 30 := hsize ▸ Nat.pow_le_pow_right (by norm_num) prog.logSize_le
  have halt : ∀ s : St, s.pc = C.ops.size - 1 ∧ s.fp = 0 → ∀ n,
      loopKeccaks C n s = 0 := fun s hh n ↦ by
    unfold loopKeccaks; simp [hh]
  induction n with
  | zero =>
    intro s sf hs hS hfp hpc e
    rw [loop.eq_def] at e
    dsimp only at e
    split_ifs at e with hh
    · simp only [pure_ok] at e; subst e
      refine ⟨Mem.le_refl _, 0, rfl, fun M κ img _ _ ↦ ⟨?_, ?_⟩⟩
      · rw [run_zero, hh.1, hh.2, hsize, pow_zero]; rfl
      · rw [halt _ hh]; rfl
  | succ n ih =>
    intro s sf hs hS hfp hpc e
    rw [loop.eq_def] at e
    dsimp only at e
    split_ifs at e with hh hout
    · simp only [pure_ok] at e; subst e
      refine ⟨Mem.le_refl _, 0, rfl, fun M κ img _ _ ↦ ⟨?_, ?_⟩⟩
      · rw [run_zero, hh.1, hh.2, hsize, pow_zero]; rfl
      · rw [halt _ hh]; rfl
    rw [bind_ok] at e
    obtain ⟨s1, h1, e⟩ := e
    have hpc' : s.pc < C.ops.size := by
      have : 1 ≤ C.ops.size := hsize ▸ Nat.one_le_two_pow
      omega
    have hpc2 : s.pc < 2 ^ prog.logSize := hsize ▸ hpc'
    have hop : ∀ op, C.ops[s.pc]? = some op → OpOf (prog.instructions ⟨s.pc, hpc2⟩) op := by
      intro op hop
      obtain ⟨h, rfl⟩ := Array.getElem?_eq_some_iff.mp hop
      exact hdec s.pc hpc2 h
    have sp := step_spec (ins := prog.instructions ⟨s.pc, hpc2⟩) hs hfp hpc' hop h1
    obtain ⟨le1, k, hk, hrun⟩ := ih s1 sf sp.good (step_sound hs hS h1) sp.fp sp.pc e
    refine ⟨Mem.le_trans sp.le le1, k + 1, by rw [hk, sp.steps]; omega, fun M κ img hM hF ↦ ?_⟩
    obtain ⟨hr, hc⟩ := hrun M img hM hF
    have hne : (⟨g ^ s.pc, g ^ s.fp⟩ : Registers K) ≠ Registers.final prog := by
      intro hr
      simp only [Registers.final, LeanIsaProgram.pcFinal, Registers.mk.injEq] at hr
      refine hh ⟨?_, ?_⟩
      · rw [hsize]
        exact gpow_injOn (gpow_lt _ (lt_of_lt_of_le hpc' hsz))
          (gpow_lt _ (by rw [← hsize]; omega)) hr.1
      · exact gpow_injOn (gpow_lt _ (lt_trans hfp (by unfold maxCells; norm_num)))
          (gpow_lt 0 (by norm_num)) (hr.2.trans (pow_zero g).symm)
    have hfetch := prog.fetch_gpow ⟨s.pc, hpc2⟩
    have hstep : LeanVM.Semantics.step prog img ⟨g ^ s.pc, g ^ s.fp⟩ =
        some ⟨g ^ s1.pc, g ^ s1.fp⟩ := by
      rw [step_of_fetch_eq_some hfetch, LeanVM.Semantics.execute,
        sp.exec M img.read (Mem.le_trans le1 hM) hF]
    have hK : (if (prog.instructions ⟨s.pc, hpc2⟩).opcode = .keccak then 1 else 0) =
        (if execIsKeccak (C.ops[s.pc]?.getD default) then 1 else 0) := by
      obtain ⟨op, hop'⟩ : ∃ op, C.ops[s.pc]? = some op := ⟨_, Array.getElem?_eq_getElem hpc'⟩
      rw [hop', Option.getD_some]
      have := (hop op hop').isKeccak
      by_cases hk : execIsKeccak op = true
      · rw [ite_eq_left (this.mp hk), ite_eq_left hk]
      · rw [ite_eq_right (fun h' ↦ hk (this.mpr h')), ite_eq_right hk]
    refine ⟨?_, ?_⟩
    · rw [run_succ_of_ne_final hne, hstep]; exact hr
    · have hL : loopKeccaks C (n + 1) s =
          (if execIsKeccak (C.ops[s.pc]?.getD default) then 1 else 0) + loopKeccaks C n s1 := by
        conv_lhs => unfold loopKeccaks
        simp only [hh, hout, ↓reduceIte, h1]
      rw [hL, ← hc, ← hK]
      simp only [opcodeCountInRun, hfetch, hstep]

end Exec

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

/-- **The replay's `KECCAK` count is the executor loop's**: the `KECCAK` steps of the replay of an
execution `Exec.execute` returns are `execKeccaks`. -/
theorem opCount_keccak_eq_execKeccaks {prog : LeanIsaProgram} {input : PublicInput}
    {adv : Exec.Advice} {t : Execution prog} {steps : Array Step}
    (h : Exec.execute prog input adv = .ok t)
    (hs : runSteps (powIndex t.logMemorySize) (powIndex prog.logSize) prog t = some steps) :
    opCount steps .keccak = execKeccaks prog input adv := by
  have hv := Exec.execute_sound h
  rw [runSteps_eq t (κ_lt_of_valid hv), ite_eq_left hv.2] at hs
  cases hs
  rw [opCount_traceSteps hv.2]
  simp only [Exec.execute, Exec.bind_ok] at h
  obtain ⟨C, hC, h⟩ := h
  obtain ⟨hsize, hdec⟩ := Exec.ctx_of_spec hC
  split_ifs at h with hmf
  · simp [Exec.bind_ok] at h
  simp only [Exec.bind_ok] at h
  obtain ⟨mem, hmem, s, hloop, h⟩ := h
  simp only [Exec.pure_ok] at h; subst h
  rw [Exec.mapError_ok, Exec.exbind_ok] at hmem
  obtain ⟨m1, hm1, hmem⟩ := hmem
  have hA0 : Exec.Agree ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ (fun _ ↦ 0) :=
    ⟨⟨⟨fun c k h ↦ by simp [Exec.Mem.cellOf] at h, fun c h ↦ by simp [Exec.Mem.cellOf] at h⟩,
      fun c v h ↦ by simp [Exec.Mem.get] at h, fun c d k h ↦ by simp [Exec.Mem.cellOf] at h,
      fun c k h ↦ by simp [Exec.Mem.cellOf] at h, rfl,
      show max adv.mainFrame 2 ≤ Exec.maxCells by unfold Exec.maxCells at hmf ⊢; omega⟩,
      fun p hp ↦ by simp at hp⟩
  have hS1 := hA0.self.put (by unfold Exec.maxCells; norm_num) hm1
  have hS2 := hS1.put (by unfold Exec.maxCells; norm_num) hmem
  obtain ⟨le1, -, g1⟩ := Exec.Mem.put_ok hA0.wf hm1
  obtain ⟨le2, -, g2⟩ := Exec.Mem.put_ok hS1.wf hmem
  obtain ⟨gs, hSf, les, -, -, -⟩ := Exec.loop_spec hsize hdec Exec.maxSteps _ s
    ⟨hS2.wf, Exec.Dlog.ok_empty.grow _⟩ hS2 (by unfold Exec.maxCells; norm_num) (Nat.zero_le _)
    hloop
  have hu2 : 2 ≤ s.mem.used :=
    le_trans (le_max_right _ _) (le_trans le1.used (le_trans le2.used les.used))
  have hF := Exec.final_image gs.wf hu2 hSf.used fun p hp ↦ (hSf.links p hp).1
  obtain ⟨-, k, hk, hrun⟩ := Exec.loop_keccaks hsize hdec Exec.maxSteps _ s
    ⟨hS2.wf, Exec.Dlog.ok_empty.grow _⟩ hS2 (by unfold Exec.maxCells; norm_num) (Nat.zero_le _)
    hloop
  have hk' : k = s.steps := by simpa using hk.symm
  have hrc := (hrun s.mem s.mem.image.snd (Exec.Mem.le_refl _) hF).2
  have hinit : (Registers.initial : Registers K) = ⟨g ^ 0, g ^ 0⟩ := by rw [pow_zero]; rfl
  have hb : ((Exec.Mem.put ⟨#[], #[], #[], #[], max adv.mainFrame 2⟩ 0 input.word0).bind
      (·.put 1 input.word1)) = .ok mem := by rw [hm1]; exact hmem
  unfold execKeccaks
  rw [hC]
  dsimp only
  rw [hb]
  dsimp only
  show opcodeCountInRun prog s.mem.image.snd .keccak s.steps Registers.initial = _
  rw [hinit, ← hk']
  exact hrc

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
