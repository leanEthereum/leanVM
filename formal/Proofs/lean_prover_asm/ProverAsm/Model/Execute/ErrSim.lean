module

public import ProverAsm.Model.Execute.Arms
import all Init.Data.Nat.Power2.Basic

/-!
# `execute_once` fails where `Exec.execute` does, with its fault

`executeOnce_spec` (`ProverAsm.Model.Execute.Arms`) relates the model's `execute_once` to the
statement's `Exec.execute` where the statement succeeds. `executeOnce_err` relates their failures:
where `Exec.execute` fails with fault `f` at `pc` `p`,

* the model fails with an `ExecError` at `p` whose fault has `f`'s code (`specCode`, the `FAULT_*`
  statuses), or
* `f` is a read of an unwritten cell (`Unwritten`), which the model reads as zero, records in
  `unconstrainedReads`, and runs on from: it then fails in any way, or halts with the read
  recorded.

The proof follows `walk_sim` and `executeOnce_eq` with `SimG`, which relates the errors: each
instruction and hint fails alike (`runOp_simE`, `runOp_keccakE`, `runHint_simE`), and the walk's
errors carry the step's `pc` on both sides (`ExecErrMatch`).
-/

namespace ProverAsm.Model.Execute

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover

@[expose] public section

/-- The model's run error against the statement's: past an unwritten read, any; else the same `pc`
and a fault of the same code. -/
def ExecErrMatch (e : ExecError) (e' : Nat × Exec.Fault) : Prop :=
  Unwritten e'.2 ∨ (e.pc = e'.1 ∧ specCode e'.2 = some e.fault.code)

/-- The statement's run error is a read of an unwritten cell. -/
def UnwrittenAt (e' : Nat × Exec.Fault) : Prop := Unwritten e'.2

/-- `SimG` of runs: the errors match (`ExecErrMatch`); the model is bad only past an unwritten
read. -/
abbrev SimW {α β : Type} (bad : α → Prop) (R : α → β → Prop) (re : Except ExecError α)
    (se : Except (Nat × Exec.Fault) β) : Prop :=
  SimG ExecErrMatch UnwrittenAt bad R re se

/-- A step's fault, its `pc` attached on both sides. -/
theorem execErrMatch_of {e : Fault} {e' : Exec.Fault} (h : FaultMatch e e') (pc : Nat) :
    ExecErrMatch ⟨pc, e⟩ (pc, e') := by
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨rfl, h⟩

variable {T : Type} [GPowTable T] [LawfulGPowTable T]

/-! ## An instruction -/

/-- Every instruction arm, failing alike. -/
theorem runOp_simE' (hg : GInj) (H : MemFacts T) {names : Array String} {C : Exec.Ctx}
    {plan : Plan} {ks : Array KeccakState} {m : Mem T} {r : Run} {s : Exec.St} {op : Op}
    {op' : Exec.Op} (hsz : plan.prog.size = C.ops.size) (hsize : plan.prog.size ≤ maxIndex)
    (hpc : r.pc + 2 < maxIndex) (hop : OpRel op op') (hs : StRelG names C m r s) :
    SimE (fun x ↦ Mem.Bad x.1) (fun x s' ↦ StRelG names C x.1 x.2.1 s') (runOp plan ks m r op)
      (Exec.runOp C s op') := by
  by_cases hk : ∃ mo tail b8 cap out x flags, op = .keccak mo tail b8 cap out x flags
  · obtain ⟨mo, tail, b8, cap, out, x, flags, rfl⟩ := hk
    exact runOp_keccakE H hs hop
  · push Not at hk
    exact (runOp_simE hg H hsz hsize hpc hop hk hs).mono (fun _ h ↦ h) fun _ _ h ↦ h.1

/-! ## A step -/

section Step

variable {names : Array String} {C : Exec.Ctx} {plan : Plan}

/-- The hints of a `pc`, folded, failing alike. -/
theorem hintsFold_simE (hg : GInj) (hn : names.toList.Nodup) :
    ∀ {hs : List (RHint × Nat)} {hs' : List Exec.Hint},
    List.Forall₂ (fun (x : RHint × Nat) h' ↦ HintRel names x.1 x.2 h') hs hs' →
    ∀ {m : Mem T} {r : Run} {s : Exec.St}, StRelG names C m r s →
    SimE' (fun x s' ↦ StRelG names C x.1 x.2 s') (hs.foldlM hintStep (m, r))
      (hs'.foldlM (Exec.runHint C) s)
  | [], [], .nil, m, r, s, h => simG_pure h
  | x :: xs, x' :: xs', .cons hx hxs, m, r, s, h => by
    rw [List.foldlM_cons, List.foldlM_cons]
    exact simG_bind' (runHint_simE hg (memFacts T) hn hx h) fun a b hab ↦
      hintsFold_simE hg hn hxs hab

/-- A pass of `walk`'s loop against the statement's step, failing alike. -/
theorem walkStep_simE (hg : GInj) (A : Arms T) (hP : PlanRel names plan C)
    (hsz : plan.prog.size ≤ 2 ^ 29) {ks : Array KeccakState} {m : Mem T} {r : Run} {s : Exec.St}
    (h : StRelG names C m r s) (hpc : r.pc < plan.prog.size) (hst : r.steps < maxSteps) :
    SimW (fun x ↦ Mem.Bad x.1) (fun x s' ↦ StRelG names C x.1 x.2.1 s') (walkStep plan ks m r)
      (Exec.step C s) := by
  have hpcs : r.pc = s.pc := h.1.pc
  have hF := hintsFold_simE (C := C) hg hP.names (hP.hints r.pc hpc) h
  have hW : walkStep plan ks m r = (match stepAt plan ks m r with
      | .error f => throw ⟨r.pc, f⟩
      | .ok (m', r', ks') => pure (m', { r' with steps := r.steps + 1 }, ks')) := by
    unfold walkStep; split_ifs with hh
    · omega
    · rfl
  rcases hs1 : (C.hints[r.pc]?.getD []).foldlM (Exec.runHint C) s with e | s1
  · -- the hints fail
    rw [hs1] at hF
    obtain ⟨e', he', hm⟩ | ⟨_, _, _, ⟨⟩⟩ := hF
    have hR : walkStep plan ks m r = .error ⟨r.pc, e'⟩ := by
      rw [hW, stepAt_eq]; simp only [bind, Except.bind, he']; rfl
    have hS : Exec.step C s = .error (r.pc, e) := by
      unfold Exec.step; rw [← hpcs]; simp only [bind, Except.bind, Except.mapError, hs1]
    rw [hR, hS]
    exact .inl ⟨_, rfl, execErrMatch_of hm r.pc⟩
  · rw [hs1] at hF
    obtain ⟨⟨m1, r1⟩, he1, h1⟩ := hF
    obtain ⟨f1, f2, f3, _, _⟩ := hintsFold_frame A he1
    have hopS : C.ops[r.pc]? = some (C.ops[r.pc]'(hP.size ▸ hpc)) :=
      Array.getElem?_eq_getElem _
    have hopR : plan.prog[r1.pc]! = plan.prog[r.pc] := by
      rw [f1]; exact getElem!_pos plan.prog r.pc hpc
    have hrel := hP.ops r.pc hpc
    have hfp1 : r1.fp < maxCells := by
      have h5 := h1.1.fpLt
      have e : r1.fp = s1.fp := h1.1.fp
      omega
    have hk : max (r1.pc + 2) r1.fp < maxIndex := by
      rw [f1]
      unfold maxIndex; unfold maxCells at hfp1
      omega
    let r2 : Run := { r1 with bytecodeCount := fun i ↦
          if i = r1.pc then r1.bytecodeCount i + 1 else r1.bytecodeCount i }
    have h2 : StRelG names C (m1.gGrow (max (r1.pc + 2) r1.fp)) r2 s1 :=
      let g := h1.gGrow hk
      ⟨⟨g.1.mem, g.1.dl, g.1.pc, g.1.fp, g.1.nextFree, g.1.steps, g.1.streams, g.1.fpLt,
        g.1.nextFreeLe⟩, g.2⟩
    have hOp := runOp_simE' hg (memFacts T) (ks := ks) hP.size
      (le_trans hsz (by unfold maxIndex; decide))
      (show r2.pc + 2 < maxIndex by
        show r1.pc + 2 < maxIndex
        rw [f1]; unfold maxIndex; omega) hrel h2
    have hstep : stepAt plan ks m r = runOp plan ks (m1.gGrow (max (r1.pc + 2) r1.fp)) r2
        plan.prog[r.pc] := by
      rw [stepAt_eq]; simp only [bind, Except.bind, he1, hopR]; rfl
    have hspec : Exec.step C s = (do
        let s ← (Exec.runOp C s1 (C.ops[r.pc]'(hP.size ▸ hpc))).mapError (r.pc, ·)
        pure { s with steps := s.steps + 1 }) := by
      unfold Exec.step; rw [← hpcs]; simp only [bind, Except.bind, Except.mapError, hs1, hopS]
    rw [hW, hstep, hspec]
    rcases hs2 : Exec.runOp C s1 (C.ops[r.pc]'(hP.size ▸ hpc)) with e | s2
    · rw [hs2] at hOp
      rcases hOp with ⟨e', he', hm⟩ | ⟨hu, ⟨m', r', ks'⟩, he', hbad⟩
      · rw [he']
        exact .inl ⟨_, rfl, execErrMatch_of hm r.pc⟩
      · rw [he']
        exact .inr ⟨hu, _, rfl, hbad⟩
    · rw [hs2] at hOp
      obtain ⟨⟨m', r', ks'⟩, he', h3⟩ := hOp
      have hsteps := (A.opFrame he').1
      rw [he']
      refine ⟨(m', { r' with steps := r.steps + 1 }, ks'), rfl, ?_⟩
      exact ⟨⟨h3.1.mem, h3.1.dl, h3.1.pc, h3.1.fp, h3.1.nextFree,
        by dsimp only; rw [← h3.1.steps, hsteps]; show r.steps + 1 = r1.steps + 1; rw [f3],
        h3.1.streams, h3.1.fpLt, h3.1.nextFreeLe⟩, h3.2⟩

end Step

/-! ## The loop -/

section Loop

variable {names : Array String} {C : Exec.Ctx} {plan : Plan}

/-- **The serial run is the statement's loop, failing alike.** -/
theorem walk_simE (hg : GInj) (A : Arms T) (hP : PlanRel names plan C)
    (hsz : plan.prog.size ≤ 2 ^ 29) (hpos : 0 < plan.prog.size) : ∀ (n : Nat)
    {ks : Array KeccakState} {m : Mem T} {r : Run}
    {s : Exec.St}, StRelG names C m r s → s.steps + n = maxSteps →
    SimW (fun x ↦ Mem.Bad x.2.1) (fun x s' ↦ StRelG names C x.2.1 x.2.2.1 s')
      (walk plan .never ks m r) (Exec.loop C n s)
  | n, ks, m, r, s, h, hn => by
    have hpc : r.pc = s.pc := h.1.pc
    have hfp : r.fp = s.fp := h.1.fp
    have hsize := hP.size
    have hreach : plan.reached .never r = false := by
      unfold Plan.reached; split <;> rfl
    by_cases hhalt : s.pc = C.ops.size - 1 ∧ s.fp = 0
    · have hR : walk plan .never ks m r = .ok (false, m, r, ks) := by
        rw [walk]; unfold walkHead; simp only [hsize, hpc, hfp, hhalt, and_self, ↓reduceIte]; rfl
      have hS : Exec.loop C n s = .ok s := by
        unfold Exec.loop; simp only [hhalt, and_self, ↓reduceIte]; rfl
      rw [hR, hS]; exact ⟨_, rfl, h⟩
    by_cases hout : C.ops.size - 1 < s.pc
    · have hR : walk plan .never ks m r = .error ⟨C.ops.size - 1, .haltOutsideMain s.fp⟩ := by
        rw [walk]; unfold walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl
      have hS : Exec.loop C n s = .error (C.ops.size - 1, .haltOutsideMain s.fp) := by
        unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
      rw [hR, hS]
      exact .inl ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
    have hH : walkHead plan r = .ok false := by
      unfold walkHead; simp only [hsize, hpc, hfp, hhalt, hout, ↓reduceIte]; rfl
    have hpc' : r.pc < plan.prog.size := by rw [hsize, hpc]; omega
    rw [walk_eq_step hH hreach]
    cases n with
    | zero =>
      have hst : maxSteps ≤ r.steps := by rw [h.1.steps]; omega
      have hR : walkStep plan ks m r = .error ⟨r.pc, .stepLimit⟩ := by
        unfold walkStep; rw [ite_eq_left hst]; rfl
      have hS : Exec.loop C 0 s = .error (s.pc, .stepLimit) := by
        unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
      rw [hR, hS]
      exact .inl ⟨_, rfl, .inr ⟨hpc, rfl⟩⟩
    | succ n =>
      have hst : r.steps < maxSteps := by rw [h.1.steps]; omega
      have hS := walkStep_simE hg A hP hsz (ks := ks) h hpc' hst
      have hL : Exec.loop C (n + 1) s = (Exec.step C s).bind (Exec.loop C n) := by
        unfold Exec.loop; simp only [hhalt, hout, ↓reduceIte]; rfl
      rw [hL]
      rcases hw : walkStep plan ks m r with e | ⟨m1, r1, ks1⟩ <;> rw [hw] at hS
      · rcases hstep : Exec.step C s with e' | s'
        · rw [hstep] at hS
          obtain ⟨_, he, hm⟩ | ⟨_, _, h', _⟩ := hS
          · cases he; exact .inl ⟨_, rfl, hm⟩
          · cases h'
        · rw [hstep] at hS; obtain ⟨_, h', _⟩ := hS; cases h'
      · have hsteps := (walkStep_steps hw).1
        rcases hstep : Exec.step C s with e' | s'
        · rw [hstep] at hS
          rcases hS with ⟨_, h', _⟩ | ⟨hu, _, h', hbad⟩
          · cases h'
          · cases h'
            simp only [Except.bind]
            rcases hw2 : walk plan .never ks1 m1 r1 with e2 | ⟨b, m2, r2, ks2⟩
            · exact .inl ⟨_, rfl, .inl hu⟩
            · exact .inr ⟨hu, _, rfl, walk_bad A .never _ le_rfl hbad hw2⟩
        · rw [hstep] at hS
          obtain ⟨_, h', hrel⟩ := hS
          cases h'
          have hs' : s'.steps = s.steps + 1 := by
            rw [← hrel.1.steps, hsteps, h.1.steps]
          simp only [Except.bind]
          exact walk_simE hg A hP hsz hpos n hrel (by omega)

end Loop

/-! ## `execute_once` -/

/-- **`execute_once` fails where `Exec.execute` does, with its fault.** On a program of fewer than
`2^30` instructions whose witness streams have distinct names, from a plan of its tabulated
program: where `Exec.execute` gives an execution, the model gives one with no unwritten read;
where `Exec.execute` fails with fault `f` at `p`, the model fails at `p` with a fault of `f`'s code,
or `f` is a read of an unwritten cell, and the model fails or halts with an unconstrained read. -/
theorem executeOnce_simE {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String}
    {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {witness : List (String × List (List E))}
    (hw : (witness.map (·.1)).Nodup) :
    SimW (fun x : Execution ↦ x.unconstrainedReads ≠ #[])
      (fun x (e : LeanVM.Semantics.Execution prog) ↦ x.unconstrainedReads = #[] ∧
        x.cycles = e.stepCount ∧ x.mem.len = 2 ^ e.logMemorySize ∧
        ∀ i : Fin (2 ^ e.logMemorySize), x.mem.word i = e.memory i)
      (executeOnce T plan witness (pi.word0, pi.word1)) (Exec.execute prog pi adv) := by
  have hg := gInj
  have A := arms T
  have hsize := hP.size
  have hs : plan.prog.size = 2 ^ prog.logSize := hP.size.trans (Ctx.of_size hC)
  have hsz : plan.prog.size ≤ 2 ^ 29 := by rw [hs]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < plan.prog.size := by rw [hs]; exact Nat.two_pow_pos _
  have hgt := givenTwice_eq_false hw
  by_cases hm : Exec.maxCells ≤ adv.mainFrame
  · have hS : Exec.execute prog pi adv = .error (0, .outOfMemory) := by
      unfold Exec.execute; simp only [hC, bind, Except.bind, hm, ↓reduceIte]; rfl
    have hm' : maxCells ≤ plan.mainFrame := hmf ▸ hm
    have hR : executeOnce T plan witness (pi.word0, pi.word1) = .error ⟨0, .outOfMemory⟩ := by
      unfold executeOnce; simp only [hm', ↓reduceIte]; rfl
    rw [hR, hS]
    exact .inl ⟨_, rfl, .inr ⟨rfl, rfl⟩⟩
  have hm' : ¬ maxCells ≤ adv.mainFrame := hm
  have hN : max (plan.prog.size + 2) adv.mainFrame < maxIndex := by
    unfold maxIndex; unfold maxCells at hm'; omega
  have h0 := MemRel.init (GPowTable.new (max (plan.prog.size + 2) adv.mainFrame) : T)
    (n0 := max adv.mainFrame 2) (by omega)
  have hR := executeOnce_bind (T := T) hmf hm' hgt (input := (pi.word0, pi.word1))
  have hS := execute_bind (pi := pi) hC hm
  rw [hR, hS, mapError_bind]
  simp only [bind_assoc]
  have hE : ∀ e e', FaultMatch e e' → ExecErrMatch ⟨0, e⟩ (0, e') :=
    fun _ _ h ↦ execErrMatch_of h 0
  refine simG_bind' ((put_simE (memFacts T) h0).mapError hE fun _ h ↦ h) ?_
  rintro rm1 sm1 ⟨h1, hg1⟩
  refine simG_bind' ((put_simE (memFacts T) h1).mapError hE fun _ h ↦ h) ?_
  rintro rm2 sm2 ⟨h2, hg2⟩
  have hInv : LawfulGPowTable.Inv rm2.g := by
    rw [hg2, hg1, Mem.g_ensure]; exact LawfulGPowTable.inv_new hN
  have hdl : Dlog.Good (Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame)) :=
    Dlog.good_grow Dlog.good_empty (by unfold maxCells at hm'; omega)
  have hst : StRelG names C rm2 ⟨0, 0, adv.mainFrame, 0, plan.streams, fun _ ↦ 0⟩
      ⟨sm2, Exec.Dlog.empty.grow (max (C.ops.size + 2) adv.mainFrame), 0, 0, adv.mainFrame, ∅, 0⟩ :=
    ⟨⟨h2, hdl, rfl, rfl, rfl, rfl, hstr, show 0 < maxCells from Nat.two_pow_pos 28,
      show adv.mainFrame ≤ maxCells by omega⟩, hInv⟩
  refine simG_bind (walk_simE hg A hP hsz hpos Exec.maxSteps hst (by rw [Nat.zero_add, maxSteps_eq]))
    ?_ ?_
  · rintro ⟨b, m, r, ks⟩ sf hrel
    refine ⟨_, rfl, hrel.1.mem.reads, hrel.1.steps, ?_, fun i ↦ ?_⟩
    · show m.used.nextPowerOfTwo = 2 ^ Nat.log2 sf.mem.used.nextPowerOfTwo
      obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo sf.mem.used
      rw [hrel.1.mem.used, hk, Nat.log2_two_pow]
    · exact hrel.1.mem.image_word i
  · rintro ⟨b, m, r, ks⟩ hb e' hu
    exact .inr ⟨hu, _, rfl, hb⟩

/-- **`execute_once` fails where `Exec.execute` does**, as cases: where `Exec.execute` fails with
fault `f` at `p` and `f` is not a read of an unwritten cell, the model fails at `p` with a fault of
`f`'s code; where `f` is a read of an unwritten cell, the model fails or halts with an
unconstrained read. -/
theorem executeOnce_err {prog : LeanIsaProgram} {pi : PublicInput} (hlog : prog.logSize < 30)
    {adv : Exec.Advice} {C : Exec.Ctx} (hC : Exec.Ctx.of prog adv = .ok C) {names : Array String}
    {plan : Plan} (hP : PlanRel names plan C) (hstr : StreamRel names C plan.streams ∅)
    (hmf : plan.mainFrame = adv.mainFrame) {witness : List (String × List (List E))}
    (hw : (witness.map (·.1)).Nodup) {p : Nat} {f : Exec.Fault}
    (he : Exec.execute prog pi adv = .error (p, f)) :
    (¬ Unwritten f → ∃ e : Fault, executeOnce T plan witness (pi.word0, pi.word1) = .error ⟨p, e⟩ ∧
        specCode f = some e.code) ∧
    (Unwritten f → (∃ e, executeOnce T plan witness (pi.word0, pi.word1) = .error e) ∨
        ∃ x, executeOnce T plan witness (pi.word0, pi.word1) = .ok x ∧
          x.unconstrainedReads ≠ #[]) := by
  have h := executeOnce_simE (T := T) (pi := pi) hlog hC hP hstr hmf hw
  rw [he] at h
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · rcases h with ⟨⟨p', e⟩, hr, hm | ⟨hp, hc⟩⟩ | ⟨hu', -⟩
    · exact absurd hm hu
    · exact ⟨e, by rw [hr]; cases hp; rfl, hc⟩
    · exact absurd hu' hu
  · rcases h with ⟨e, hr, -⟩ | ⟨-, h⟩
    · exact .inl ⟨e, hr⟩
    · exact .inr h

end

end ProverAsm.Model.Execute
